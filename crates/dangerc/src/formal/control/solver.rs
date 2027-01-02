//! One incremental Z3 process with a strict line protocol: anything but an exact verdict is a
//! failure. Searches are limited in units of work, which Z3 counts alike on every machine.

pub(super) mod answers;
mod before;
pub mod once;
pub(crate) mod own;
pub mod recent;
pub mod second;
mod talk;
mod tiring;
mod whole;
#[allow(dead_code)]
pub use z3_dg;

use super::saved::trail;
use before::Before;
pub use tiring::Tiring;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// Each way to answer a query and the work it may take, cheapest first. The incremental solver
/// settles most queries at once. The integers settle orders and sums of words, which stall every
/// other solver at 64 bits. The solver that keeps nothing between questions settles most of the rest, and
/// arrays. Bit-blasting comes last: it takes the longest by far to give up, and settles the order facts
/// over 64-bit words that stall the others.
const LADDER: [(&str, u64); 5] = [
    ("(check-sat)", 300_000),
    (INTEGERS, 1_000_000),
    (SMT, 3_000_000),
    (BIT_BLAST, 3_000_000),
    (BIT_BLAST, 12_000_000),
];
/// The rungs of [`Solver::check_aside`].
const ASIDE: [(&str, u64); 2] = [("(check-sat)", 300_000), (FREED, 500_000)];
/// The rungs of [`Solver::check_case`].
const CASES: [(&str, u64); 3] = [("(check-sat)", 20_000_000), (INTEGERS, 2_000_000), (BIT_BLAST, 20_000_000)];
/// For a run of many steps, whose bits take long to make and in random specs never showed one.
const RUN: [(&str, u64); 3] = [("(check-sat)", 300_000), (INTEGERS, 1_000_000), (SMT, 2_000_000)];
/// The same for a division of long words by one that is not a number, which has too many bits to
/// blast.
///
/// Often the question has a counterexample that the integers miss, since they know little of the
/// multiples of a free number. With a small number in its place the same is easy to find. They have twice the work
/// that they have elsewhere, since what they settle here with a little more, the others give up on.
const DIVIDING: [(&str, u64); 4] = [(INTEGERS, 2_000_000), (PINNED, 2_000_000), (FLAT, 1_000_000), (FLAT_SMT, 3_000_000)];
/// The same where a proof is looked for. Most such questions have a counterexample, mostly one where every divisor is 4:
/// such a division takes no circuit, so its bits say so in a tenth of the time that a free divisor takes. What stays
/// open is asked once more with twice the work of [`DIVIDING`].
const BRISK: [(&str, u64); 3] = [(INTEGERS, 10_000), (BY_FOUR, 300_000), (FLAT, 1_000_000)];
/// Every work limit of a proof, times [`scale`]: `DANGER_PROVE_WORK` is the work of one claim that
/// reads only params, [`DEFAULT_WORK`] unless it is set, and every other limit grows with it. Each
/// limit counts z3's own units, so a verdict does not depend on how busy the machine is.
pub const DEFAULT_WORK: u64 = 100_000_000;

/// The work of one claim that reads only params.
pub fn claim_work() -> u64 {
    static WORK: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *WORK.get_or_init(|| std::env::var("DANGER_PROVE_WORK").ok().and_then(|s| s.trim().replace('_', "").parse().ok()).filter(|&n: &u64| n > 0).unwrap_or(DEFAULT_WORK))
}

/// `limit` grown as `DANGER_PROVE_WORK` grows the work of a claim.
pub fn scale(limit: u64) -> u64 {
    grown(limit, claim_work(), DEFAULT_WORK)
}

/// The arithmetic of [`scale`], on the two inputs a test can name: identity at the default work,
/// linear growth otherwise, saturated at [`u64::MAX`], never below one.
pub fn grown(limit: u64, work: u64, default: u64) -> u64 {
    if work == default {
        return limit;
    }
    u64::try_from(u128::from(limit) * u128::from(work) / u128::from(default)).unwrap_or(u64::MAX).max(1)
}

/// The most work z3 takes for one query: its `:rlimit` option is an unsigned 32-bit int.
pub const Z3_MOST: u64 = u32::MAX as u64;

/// The `:rlimit` sent to z3 for a query of `most` work: `most`, capped at [`Z3_MOST`]. The limit
/// is per query, so a larger budget only caps that query; the claim's own meter still counts all.
pub fn sent(most: u64) -> u64 {
    most.min(Z3_MOST)
}

/// Whether `DANGER_PROVE_TRACE` asks for a line on standard error for each step that the prover
/// reads and each query that it asks, with what each cost.
pub fn tracing() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DANGER_PROVE_TRACE").is_some_and(|v| !v.is_empty() && v != "0"))
}

#[derive(Clone, Copy)]
enum AskKind {
    Query,
    Model,
    Core,
}

#[derive(Default)]
struct Bucket {
    count: AtomicU64,
    units: AtomicU64,
    nanos: AtomicU64,
}

impl Bucket {
    fn reset(&self) {
        self.count.store(0, Relaxed);
        self.units.store(0, Relaxed);
        self.nanos.store(0, Relaxed);
    }

    fn record(&self, units: u64, elapsed: Duration) {
        self.count.fetch_add(1, Relaxed);
        self.units.fetch_add(units, Relaxed);
        self.nanos.fetch_add(u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX), Relaxed);
    }

    fn snap(&self) -> (u64, u64, u64) {
        (self.count.load(Relaxed), self.units.load(Relaxed), self.nanos.load(Relaxed))
    }
}

#[derive(Default)]
struct TraceStats {
    local_hit: Bucket,
    local_miss: Bucket,
    z3_query: Bucket,
    z3_model: Bucket,
    core_local: Bucket,
    core_z3: Bucket,
}

impl TraceStats {
    fn reset(&self) {
        self.local_hit.reset();
        self.local_miss.reset();
        self.z3_query.reset();
        self.z3_model.reset();
        self.core_local.reset();
        self.core_z3.reset();
    }

    fn format(&self) -> String {
        let fmt_bucket = |name: &str, b: &Bucket| {
            let (count, units, nanos) = b.snap();
            format!("{name}={count} ({units} units, {:.1} ms)", nanos as f64 / 1e6)
        };
        format!(
            "danger prove: solver work summary: {}, {}, {}, {}, {}, {}",
            fmt_bucket("local_hit", &self.local_hit),
            fmt_bucket("local_miss", &self.local_miss),
            fmt_bucket("z3_query", &self.z3_query),
            fmt_bucket("z3_model", &self.z3_model),
            fmt_bucket("core_local", &self.core_local),
            fmt_bucket("core_z3", &self.core_z3),
        )
    }
}

static TRACE_STATS: TraceStats = TraceStats {
    local_hit: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
    local_miss: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
    z3_query: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
    z3_model: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
    core_local: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
    core_z3: Bucket { count: AtomicU64::new(0), units: AtomicU64::new(0), nanos: AtomicU64::new(0) },
};

pub fn reset_trace_stats() {
    TRACE_STATS.reset();
}

pub fn trace_summary() -> Option<String> {
    tracing().then(|| TRACE_STATS.format())
}

struct KindGuard(AskKind);

impl KindGuard {
    fn enter(kind: AskKind) -> Self {
        let prev = ASK_KIND.with(|k| k.replace(kind));
        Self(prev)
    }
}

impl Drop for KindGuard {
    fn drop(&mut self) {
        ASK_KIND.with(|k| k.set(self.0));
    }
}

thread_local! {
    /// What the queries of this thread are about, for [`dump`].
    static LABEL: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
    static ASK_KIND: std::cell::Cell<AskKind> = const { std::cell::Cell::new(AskKind::Query) };
}

/// Runs `f` with its queries labelled `label` in a dump.
pub fn labelled<R>(label: &str, f: impl FnOnce() -> R) -> R {
    let before = LABEL.with(|l| std::mem::replace(&mut *l.borrow_mut(), label.to_owned()));
    let out = f();
    LABEL.with(|l| *l.borrow_mut() = before);
    out
}

/// Writes a question to where `DANGER_PROVE_DUMP` says, or else beside other temporary files.
pub fn keep(question: &str) -> Option<std::path::PathBuf> {
    let dir = dumps().map_or_else(std::env::temp_dir, Into::into);
    std::fs::create_dir_all(&dir).ok()?;
    let file = dir.join(format!("danger-question-{}.smt2", std::process::id()));
    std::fs::write(&file, format!("(set-logic ALL)\n{question}(check-sat)\n")).ok()?;
    Some(file)
}

/// The directory that `DANGER_PROVE_DUMP` names.
fn dumps() -> Option<&'static std::path::Path> {
    static DIR: std::sync::OnceLock<Option<std::path::PathBuf>> = std::sync::OnceLock::new();
    DIR.get_or_init(|| std::env::var_os("DANGER_PROVE_DUMP").filter(|d| !d.is_empty()).map(Into::into)).as_deref()
}

/// With `DANGER_PROVE_DUMP=DIR`, writes a query that z3 did not decide, or that killed it, to
/// `DIR/LABEL-N.smt2`: the query, the commands tried with their work limits, and what came of it.
/// `z3 -smt2 FILE` runs it again.
fn dump(script: &str, tried: &[(&str, u64)], outcome: &str) {
    static COUNT: AtomicU64 = AtomicU64::new(0);
    let Some(dir) = dumps() else { return };
    let label = LABEL.with(|l| l.borrow().clone());
    let label: String = if label.is_empty() { "query".into() } else { label };
    let label: String = label.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' || c == '-' { c } else { '_' }).collect();
    let n = COUNT.fetch_add(1, Relaxed);
    let mut text = format!("; danger prove: {label}\n; outcome: {outcome}\n");
    let limit = |most: u64| if most == REST { "the rest of the claim's work".to_owned() } else { sent(scale(most)).to_string() };
    for (command, most) in tried {
        text.push_str(&format!("; tried: {command} with rlimit {}\n", limit(*most)));
    }
    text.push_str(script);
    let last = tried.last().map_or("(check-sat)", |t| t.0);
    let last = match last {
        FLAT => "(check-sat)",
        INTEGERS | FLAT_SMT | PINNED | BY_FOUR => SMT,
        last => last,
    };
    let most = tried.last().map_or(0, |t| t.1);
    text.push_str(&format!("(set-option :rlimit {})\n{last}\n(get-info :reason-unknown)\n", if most == REST { 0 } else { sent(scale(most)) }));
    let _ = std::fs::create_dir_all(dir);
    let _ = std::fs::write(dir.join(format!("{label}-{}-{n}.smt2", std::process::id())), text);
}

/// The same for a question put to z3 by itself, for which it simplifies the whole problem first.
/// The first [`SHORT`] are cheap. [`SPLIT`] comes after the others: it settles few questions that
/// they do not, and takes the longest by far to give up.
const ALONE: [(&str, u64); 14] = [
    ("(check-sat)", 100_000),
    (SOLVED, 1_000_000),
    ("(check-sat)", 3_000_000),
    (EXPANDED, 1_000_000),
    (INTEGERS, 1_000_000),
    (BIT_BLAST, 3_000_000),
    (EXPANDED, 3_000_000),
    ("(check-sat)", 12_000_000),
    (BIT_BLAST, 12_000_000),
    (EXPANDED, 12_000_000),
    (SPLIT, 1_000_000),
    (SPLIT, 6_000_000),
    (BIT_BLAST, 250_000_000),
    (BIT_BLAST, REST),
];
/// The same for one step of a proof, which has many hypotheses, and mostly some that do not matter.
/// The first [`BRIEF`] are cheap.
const STEP: [(&str, u64); 15] = [
    (FREED, 100_000),
    (SMT, 1_000_000),
    ("(check-sat)", 1_000_000),
    (FREED, 3_000_000),
    (EXPANDED, 1_000_000),
    (INTEGERS, 1_000_000),
    (BIT_BLAST, 3_000_000),
    (EXPANDED, 3_000_000),
    ("(check-sat)", 12_000_000),
    (BIT_BLAST, 12_000_000),
    (EXPANDED, 12_000_000),
    (SPLIT, 1_000_000),
    (SPLIT, 6_000_000),
    (BIT_BLAST, 250_000_000),
    (BIT_BLAST, REST),
];
const BRIEF: usize = 7;
/// Like [`STEP`] for a large pure bit-vector question, where bit-blasting settles in a fraction of
/// the time that the general SMT rungs take to give up. A saved proof names a way by its place here,
/// so a new one goes to the end. [`ORDER_BV`] says when each is tried.
const STEP_BV: [(&str, u64); 8] = [
    (FREED, 100_000),
    (BV_BLAST, 3_000_000),
    ("(check-sat)", 3_000_000),
    (BV_BLAST, 12_000_000),
    ("(check-sat)", 12_000_000),
    (INTEGERS, 1_000_000),
    (BV_BLAST, 250_000_000),
    (BV_BLAST, REST),
];
const ORDER_BV: [usize; 8] = [0, 1, 5, 2, 3, 4, 6, 7];
const BRIEF_BV: usize = 5;
/// The same for a question that the process has just answered with fewer hypotheses. The plain command
/// goes on from what it learned then, and any other starts over.
const AGAIN: [(&str, u64); 5] = [("(check-sat)", 300_000), (FREED, 1_000_000), (SMT, 1_000_000), (EXPANDED, 1_000_000), (INTEGERS, 1_000_000)];
/// Like [`AGAIN`] for a large pure bit-vector question.
const AGAIN_BV: [(&str, u64); 4] = [("(check-sat)", 300_000), (FREED, 1_000_000), (BV_BLAST, 8_000_000), (INTEGERS, 1_000_000)];
/// The most work for a way that a file names.
const HINTED: u64 = 12_000_000;
/// The work limit of a rung that may take all the work that the claim has left.
const REST: u64 = u64::MAX;
/// The same for whether many guesses hold at once.
const MANY: [(&str, u64); 2] = [(SMT, 3_000_000), (BIT_BLAST, 3_000_000)];
const SHORT: usize = 6;
/// How many times less than its limit a way has to take for no other to be tried.
const CHEAP: u64 = 8;
/// Puts what equalities say in place first. Of 60 questions that the first rung left open it settled 36,
/// at half the time of any other, and the plain solver 22 of the rest.
const SOLVED: &str = "(check-sat-using (then simplify propagate-values solve-eqs smt))";
/// Puts what equalities say in place first, and drops what a word that occurs once can always make
/// true. It takes a quarter of the time of the plain command on the questions of two protocols.
const FREED: &str = "(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr simplify smt))";
/// Goes through the cases of a few clauses, and simplifies each case.
const SPLIT: &str = "(check-sat-using (then simplify propagate-values solve-eqs (repeat (then split-clause simplify propagate-values solve-eqs) 4) smt))";
const SMT: &str = "(check-sat-using smt)";
/// The solver after array reads at literal places are expanded, which settles reads of a long array
/// through stores and `ite`s that the plain solver and bit-blasting both stall on. It is a rung of
/// its own: as a setting of every solver it slows others down.
const EXPANDED: &str = "(check-sat-using (then (using-params simplify :expand_select_store true :expand_select_ite true) smt))";
/// Reads of an array at literal places after stores and `ite`s are expanded before anything else: a
/// step function over long fixed arrays unrolls into exactly those, and without the expansion z3
/// blasts every whole array.
const BIT_BLAST: &str = "(check-sat-using (then (using-params simplify :expand_select_store true :expand_select_ite true) propagate-values solve-eqs (using-params simplify :expand_select_store true :expand_select_ite true) bit-blast sat))";
/// Bit-blasting that changes no hypothesis into another, so it can tell which it used.
const NAMED: &str = "(check-sat-using (then simplify propagate-values bit-blast sat))";
/// Like [`BIT_BLAST`] for a pure bit-vector question with no arrays, dropping unconstrained words
/// before blasting.
const BV_BLAST: &str = "(check-sat-using (then simplify propagate-values solve-eqs elim-uncnstr simplify bit-blast sat))";
/// Size above which [`SPLIT`] blows up and pure bit-vector questions use [`STEP_BV`] / [`AGAIN_BV`].
const LARGE_SCRIPT: usize = 32 * 1024;
const INTEGERS: &str = "integers";
/// The same questions to a process that is told all of them in one scope. At a `(push)` z3 turns
/// everything before it into bits as it stands, so into a circuit for each division, which takes far
/// longer than most answers and counts as no work.
const FLAT: &str = "flat";
const FLAT_SMT: &str = "flat smt";
const PINNED: &str = "divisors pinned";
/// Every divisor is 4, and the words are turned into bits.
const BY_FOUR: &str = "divisors four";
const OWN: &str = "own";
/// The most work on a question without z3, about 20 ms, since what takes longer seldom ends, and how
/// much of it counts as one unit of z3's.
const MOST: u64 = 300_000;
/// The most work on what a question rests on, which is asked of few and saves much.
const CORE: u64 = 10_000_000;
/// The same where z3 is asked next. What takes longer than this seldom ends, and z3 mostly has it in a third of the time.
const RESTS: u64 = 3_000_000;
const SCALE: u64 = 50;
/// What it may take to try a model of the integers on the words.
const TRIAL: u64 = 300_000;
/// A hang guard, far beyond what the work limit allows on a slow machine. Only [`Halt::Clock`]
/// may come of it, never a verdict.
pub const GUARD: Duration = Duration::from_secs(900);

/// [`GUARD`], or the seconds in `DANGER_PROVE_GUARD` for a machine too slow or busy for it. The
/// work limit still decides every verdict, so a longer guard only lets the same answer arrive.
pub fn hang_guard() -> Duration {
    std::env::var("DANGER_PROVE_GUARD").ok().and_then(|s| s.trim().parse().ok()).filter(|&n: &u64| n > 0).map_or(GUARD, Duration::from_secs)
}

pub const SPENT: &str = "the search for helper facts spent its work limit";

/// Why a search ended without an answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    /// This machine took longer than [`GUARD`], so the result would depend on its speed.
    Clock,
    Work,
    Failed(String),
}

impl From<String> for Halt {
    fn from(reason: String) -> Self {
        Halt::Failed(reason)
    }
}

impl From<super::syntax::Refusal> for Halt {
    fn from(refusal: super::syntax::Refusal) -> Self {
        Halt::Failed(refusal.into())
    }
}

impl std::fmt::Display for Halt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Halt::Clock => write!(
                f,
                "undecided: time ran out on this machine after {} minutes, before the search spent its work. A faster or less busy machine may decide it, or a longer DANGER_PROVE_GUARD (in seconds)",
                hang_guard().as_secs() / 60
            ),
            Halt::Work => write!(f, "cannot prove: {SPENT}"),
            Halt::Failed(reason) => write!(f, "cannot prove: {reason}"),
        }
    }
}

/// The work that one attempt may spend, in Z3's resource units (about ten million a second).
///
/// Workers charge it in any order. The total they need does not depend on that order, and any
/// total above the limit halts, so whether an attempt halts does not depend on it either.
pub struct Meter {
    limit: AtomicU64,
    spent: AtomicU64,
    guard: Guard,
    /// What the attempt's costly questions needed so far.
    notes: Mutex<Vec<trail::Note>>,
    /// A question asked ahead may have needed a note that it did not leave.
    unnoted: AtomicBool,
}

/// Whether something ended early for a reason that another run need not have: time, or a lost z3.
static CUT: AtomicBool = AtomicBool::new(false);

pub fn was_cut() -> bool {
    CUT.load(Relaxed)
}

/// When to give up whatever work is left.
#[derive(Clone, Copy)]
pub struct Guard {
    until: Instant,
    /// Set once nobody wants the answer any more.
    unwanted: Option<&'static Unwanted>,
    /// What is asked is only asked ahead, so it leaves no notes: how far it came depends on time.
    mute: bool,
    /// It is asked as a check of the file will ask it, so what it needs is noted at once.
    filed: bool,
    /// A proof is looked for, where most questions are about what does not hold.
    brisk: bool,
}

/// Raised once nobody wants an answer any more, or once nobody wants what it is for.
#[derive(Default)]
pub struct Unwanted {
    raised: AtomicBool,
    within: Option<&'static Unwanted>,
}

impl Unwanted {
    pub fn raise(&self) {
        self.raised.store(true, Relaxed);
    }

    pub fn is_raised(&self) -> bool {
        self.raised.load(Relaxed) || self.within.is_some_and(Unwanted::is_raised)
    }
}

impl From<Instant> for Guard {
    fn from(until: Instant) -> Self {
        Guard { until, unwanted: None, mute: false, filed: false, brisk: false }
    }
}

impl Guard {
    /// The same, but also once the flag is set.
    pub fn unless(self) -> (Self, &'static Unwanted) {
        let unwanted: &Unwanted = Box::leak(Box::new(Unwanted { raised: AtomicBool::new(false), within: self.unwanted }));
        (Guard { unwanted: Some(unwanted), ..self }, unwanted)
    }

    pub fn mute(self) -> Self {
        Guard { mute: true, ..self }
    }

    /// For a search, which gains more by many quick answers than by every answer.
    pub fn brisk(self) -> Self {
        Guard { brisk: true, ..self }
    }

    /// For what is asked of the facts that a file will hold.
    pub fn filed(self) -> Self {
        Guard { filed: true, ..self }
    }
}

impl Meter {
    pub fn new(limit: u64, guard: impl Into<Guard>) -> Self {
        Meter { limit: AtomicU64::new(limit), spent: AtomicU64::new(0), guard: guard.into(), notes: Mutex::default(), unnoted: AtomicBool::new(false) }
    }

    /// Brings the limit down to `most`. What was spent beyond it counts as too much, whenever that was.
    pub fn lower(&self, most: u64) {
        self.limit.fetch_min(most, Relaxed);
    }

    pub fn limit(&self) -> u64 {
        self.limit.load(Relaxed)
    }

    /// Whether everything that was spent is within the limit as it is now.
    pub fn is_within(&self) -> bool {
        self.spent.load(Relaxed) <= self.limit.load(Relaxed)
    }

    pub fn note(&self, note: trail::Note) {
        self.notes.lock().unwrap().push(note);
    }

    /// Takes over what `part` noted, which came to its end.
    pub fn absorb(&self, part: &Meter) {
        self.notes.lock().unwrap().append(&mut part.notes.lock().unwrap());
        self.unnoted.fetch_or(part.unnoted.load(Relaxed), Relaxed);
    }

    /// Whether to note now what a question needs that rests on all facts at once.
    pub fn notes_whole(&self) -> bool {
        let noted = self.guard.filed || (!self.guard.mute && trail::notes_whole());
        self.unnoted.fetch_or(!noted, Relaxed);
        noted
    }

    /// What was noted so far, and whether a note is missing.
    pub fn noted(&self) -> (Vec<trail::Note>, bool) {
        (self.notes.lock().unwrap().clone(), self.unnoted.load(Relaxed))
    }

    /// What the attempt noted counts if it `ended` by itself. How far another one came depends on time.
    pub fn settle(&self, ended: bool) {
        let notes = std::mem::take(&mut *self.notes.lock().unwrap());
        if ended && !self.guard.mute {
            notes.into_iter().for_each(trail::note);
        }
    }

    /// One with a limit of its own that ends with this one's attempt.
    pub fn apart(&self, limit: u64) -> Self {
        Meter::new(limit, self.guard)
    }

    /// One for what a file that is about to be written needs to know, which ends once the flag is set too. Nothing if
    /// none is.
    pub fn aside(&self) -> Option<(Self, &'static Unwanted)> {
        let (guard, unwanted) = self.guard.filed.then(|| self.guard.unless())?;
        Some((Meter::new(self.limit.load(Relaxed), guard), unwanted))
    }

    /// One for what is only asked ahead, with as much as is left, which ends once the flag is set too.
    pub fn ahead(&self) -> (Self, &'static Unwanted) {
        let (guard, unwanted) = self.guard.mute().unless();
        (Meter::new(self.left(), guard), unwanted)
    }

    pub fn charge(&self, work: u64) -> Result<(), Halt> {
        if self.guard.unwanted.is_some_and(Unwanted::is_raised) {
            return Err(Halt::Clock);
        }
        if Instant::now() > self.guard.until {
            CUT.store(true, Relaxed);
            return Err(Halt::Clock);
        }
        if self.spent.fetch_add(work, Relaxed) + work > self.limit.load(Relaxed) { Err(Halt::Work) } else { Ok(()) }
    }

    /// Spends all that is left, and more.
    pub fn exhaust(&self) -> Result<(), Halt> {
        self.charge(self.left() + 1)
    }

    /// Whether a question that the cheap ways leave open is better left open. A check has nothing else to try.
    pub fn is_brisk(&self) -> bool {
        self.guard.brisk
    }

    pub fn guard(&self) -> Instant {
        self.guard.until
    }

    /// What may still be spent.
    pub fn left(&self) -> u64 {
        self.limit.load(Relaxed).saturating_sub(self.spent.load(Relaxed))
    }

    pub fn spent(&self) -> u64 {
        self.spent.load(Relaxed).min(self.limit.load(Relaxed))
    }
}

pub struct Solver {
    talk: talk::Talk,
    guard: Instant,
    /// Z3's running count of work.
    counted: u64,
    /// The work of every question so far.
    pub work: u64,
    /// The work of the last query alone.
    took: u64,
    written: u64,
    /// The command that settled the last query.
    answered: &'static str,
    /// Which command of its ladder that was.
    rung: usize,
    /// Every command since the last reset.
    script: String,
    /// Byte offsets in `script` where open [`Self::push`] scopes began.
    scopes: Vec<usize>,
    /// The script over integers, if it was read for this query already.
    whole: Option<Option<whole::Whole>>,
    /// The solver that reads the same queries over integers.
    integers: Option<Box<Solver>>,
    /// The one that reads them in one scope, and what it read or will read of this one.
    plain: Option<Box<Solver>>,
    flat: String,
    /// The model of the integers that satisfies the words too, if that was seen without z3.
    tried: Option<Tried>,
    /// Whether the last model stands in a scope of its own.
    fixed: bool,
    /// What the question divides long words by that is not a number.
    divisors: Vec<(String, u32)>,
    /// Answers without z3 what it can.
    own: own::Own,
    /// Whether its last answer was kept, so that it has no values yet.
    unread: bool,
    /// Its last question, if what is said of that is kept.
    before: Option<Before>,
    pub alone: Alone,
    /// Whether to ask z3 everything.
    pub off: bool,
    /// A file says that there is no counterexample, which only z3 can show.
    pub expected: bool,
    /// Whether to leave open what the cheap ways do.
    pub brisk: bool,
}

/// A value for every word of a question, tried without z3.
struct Tried {
    /// The assertion that gives them.
    fixed: String,
    /// The question with it, if what is said of that is kept.
    before: Option<Before>,
    /// Whether the answer was kept, so that there is no model yet.
    unread: bool,
}

/// What counts without z3's word for it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Alone {
    /// A checked counterexample or refutation for a proof obligation.
    Shown,
    /// Any answer: it only chooses what a search looks at next.
    Any,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

/// How much work a question asked by itself is worth.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ask {
    Glance,
    Short,
    Full,
    Many,
    /// So many that it is cheaper to ask about each half than to try harder.
    Most,
}

impl Solver {
    pub fn start(guard: Instant) -> Result<Self, Halt> {
        Ok(Solver { talk: talk::Talk::new()?, guard, counted: 0, work: 0, took: 0, written: 0, answered: "", rung: 0, script: String::new(), scopes: Vec::new(), whole: None, integers: None, plain: None, flat: String::new(), tried: None, fixed: false, divisors: Vec::new(), own: own::Own::new(), unread: false, before: None, alone: Alone::Shown, off: !own::wanted(), expected: false, brisk: false })
    }

    /// Gives up at `guard` from here on.
    pub fn wait_until(&mut self, guard: Instant) {
        self.guard = guard;
    }

    /// Whether the `z3` on PATH answers as this protocol needs.
    pub fn probe(guard: Instant) -> Result<(), Halt> {
        let mut solver = Solver::start(guard)?;
        solver.send("(set-option :rlimit 1000)\n(check-sat)\n(get-info :rlimit)\n")?;
        solver.flush()?;
        solver.talk.close();
        match solver.line()?.as_str() {
            "sat" => solver.count().and_then(|_| solver.talk.understood()),
            other => Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
        }
    }

    /// Forgets everything asserted and learned, so the next answers do not depend on earlier ones.
    pub fn reset(&mut self) -> Result<(), Halt> {
        self.fixed = false;
        self.written = 0;
        self.talk.reset();
        self.own.forget();
        self.script.clear();
        self.scopes.clear();
        self.whole = None;
        self.flat.clear();
        self.tried = None;
        self.counted = 0;
        Ok(())
    }

    /// Starts a new process that knows every command of the query, after the last one died.
    fn again(&mut self) -> Result<(), Halt> {
        self.fixed = false;
        self.talk.reset();
        self.counted = 0;
        (self.integers, self.plain) = (None, None);
        let script = self.script.clone();
        self.write(&script)
    }

    /// Whether an answer was not kept yet, though the next one will be.
    pub fn missed(&self) -> bool {
        answers::wanted() == answers::Use::On
            && (self.talk.missed || self.integers.iter().chain(&self.plain).any(|z3| z3.missed()))
    }

    /// Opens an incremental scope that [`Self::pop`] discards without growing `self.script`.
    pub fn push(&mut self) -> Result<(), Halt> {
        if std::mem::take(&mut self.fixed) {
            self.write("(pop)\n")?;
        }
        self.scopes.push(self.script.len());
        self.script.push_str("(push)\n");
        self.whole = None;
        self.flat.clear();
        self.tried = None;
        self.write("(push)\n")
    }

    /// Closes the scope opened by the matching [`Self::push`], restoring `self.script`.
    pub fn pop(&mut self) -> Result<(), Halt> {
        if std::mem::take(&mut self.fixed) {
            self.write("(pop)\n")?;
        }
        let Some(mark) = self.scopes.pop() else {
            return Ok(());
        };
        self.script.truncate(mark);
        self.own.forget();
        self.unread = false;
        self.before = None;
        self.whole = None;
        self.flat.clear();
        self.tried = None;
        self.write("(pop)\n")
    }

    pub fn in_fixed_model(&self) -> bool {
        self.fixed
    }

    /// Declares terms needed to read values from an already-found model without popping `self.fixed`.
    pub fn declare_for_model(&mut self, text: &str) -> Result<(), Halt> {
        self.script.push_str(text);
        self.write(text)
    }

    pub fn send(&mut self, text: &str) -> Result<(), Halt> {
        if std::mem::take(&mut self.fixed) {
            self.write("(pop)\n")?;
        }
        self.script.push_str(text);
        self.whole = None;
        self.flat.clear();
        self.tried = None;
        self.write(text)
    }

    /// Sends what is no part of the query.
    fn write(&mut self, text: &str) -> Result<(), Halt> {
        self.written += text.len() as u64;
        self.talk.write(text);
        Ok(())
    }

    fn flush(&mut self) -> Result<(), Halt> {
        self.talk.ask(self.guard)
    }

    fn line(&mut self) -> Result<String, Halt> {
        self.talk.line(self.guard)
    }

    fn count(&mut self) -> Result<u64, Halt> {
        let line = self.line()?;
        let count = line.strip_prefix("(:rlimit ").and_then(|l| l.strip_suffix(')')).and_then(|n| n.trim().parse().ok());
        count.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))
    }

    /// Whether a way that can tell what it used proves the question within `most`. [`Self::core`] says what that was.
    pub fn shows(&mut self, most: u64, meter: &Meter) -> Result<bool, Halt> {
        for command in [LADDER[0].0, NAMED] {
            (self.answered, self.rung) = (command, 0);
            if self.ask(meter, command, most)? == Verdict::Unsat {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What z3 says within `most` of the question over integers. `Unsat` holds for the words too, and [`Self::core`]
    /// tells from what. `Sat` need not, and [`Self::numbers`] tells where.
    pub fn check_integers(&mut self, most: u64, meter: &Meter) -> Result<Verdict, Halt> {
        meter.charge(std::mem::take(&mut self.written))?;
        let Some(whole) = whole::read(&self.script) else { return Ok(Verdict::Unknown) };
        (self.answered, self.rung) = (INTEGERS, 0);
        match self.over_integers(meter, most, &whole) {
            // As in a ladder, a process that dies says nothing of the question.
            Err(Halt::Failed(why)) if died(&why) => {
                meter.charge(most)?;
                self.again()?;
                Ok(Verdict::Unknown)
            }
            said => said,
        }
    }

    /// The words that `names` stand for in the last model over integers, where there is one below 2^64.
    pub fn numbers(&mut self, names: &[String]) -> Result<Vec<Option<u64>>, Halt> {
        let Some(z3) = &mut self.integers else { return Ok(vec![None; names.len()]) };
        let values = z3.values(names)?;
        Ok(values.iter().map(|v| match v.as_str() {
            "true" => Some(1),
            "false" => Some(0),
            v => v.parse().ok(),
        }).collect())
    }

    /// Which way of [`Self::check_step`] proves the question with the least work, and at most `most`: zero if
    /// it takes no z3, and nothing if none does.
    pub fn cheapest(&mut self, most: u64, meter: &Meter) -> Result<Option<u32>, Halt> {
        if self.by_itself(meter)? == Some(Verdict::Unsat) {
            return Ok(Some(0));
        }
        let (mut best, mut found) = (most, None);
        for command in [LADDER[0].0, FREED, BIT_BLAST] {
            // What another could save is less than what asking it takes.
            if best < most / CHEAP {
                break;
            }
            if self.ask(meter, command, best)? == Verdict::Unsat && self.took <= best {
                (self.answered, best) = (command, self.took);
                found = Some(self.way()).filter(|way| *way > 0).or(found);
            }
        }
        Ok(found)
    }

    /// The numbers `n` of the assertions named `h{n}` that the last answer, `unsat`, rests on. None
    /// if it came from a tactic that does not say.
    pub fn core(&mut self) -> Result<Option<Vec<usize>>, Halt> {
        if self.answered == OWN {
            let started = tracing().then(Instant::now);
            let (core, work) = self.own_core();
            let units = work / SCALE;
            self.written += units;
            if core.is_some() {
                if let Some(started) = started {
                    TRACE_STATS.core_local.record(units, started.elapsed());
                }
                return Ok(core);
            }
            // Without a core, a proof keeps every fact, and each of them has to be proved again.
            let (command, most) = LADDER[0];
            let _kind = KindGuard::enter(AskKind::Core);
            match self.ask(&Meter::new(REST, self.guard), command, most)? {
                Verdict::Unsat => self.answered = command,
                Verdict::Unknown => return Ok(None),
                Verdict::Sat => return Err(Halt::Failed("z3 has a counterexample where there was said to be none".into())),
            }
        }
        if self.answered == INTEGERS {
            return self.integers.as_mut().map_or(Ok(None), |z3| z3.named());
        }
        if self.answered == FLAT {
            return self.plain.as_mut().map_or(Ok(None), |z3| z3.core());
        }
        if ![LADDER[0].0, NAMED].contains(&self.answered) {
            return Ok(None);
        }
        self.named()
    }

    fn named(&mut self) -> Result<Option<Vec<usize>>, Halt> {
        let started = tracing().then(Instant::now);
        self.write("(get-unsat-core)\n")?;
        self.flush()?;
        let line = self.line()?;
        let names = line.strip_prefix('(').and_then(|l| l.strip_suffix(')'));
        let names = names.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))?;
        self.talk.understood()?;
        if let Some(started) = started {
            TRACE_STATS.core_z3.record(0, started.elapsed());
        }
        Ok(names.split_whitespace().map(|n| n.strip_prefix('h').and_then(|n| n.parse().ok())).collect())
    }

    /// The core of the last question without z3, if one is found, and the work that took.
    fn own_core(&mut self) -> (Option<Vec<usize>>, u64) {
        let before = self.before.as_ref().map(|b| b.and("core"));
        let kept = before.as_ref().and_then(Before::lines).and_then(|lines| {
            let [found, names, work] = &lines[..] else { return None };
            let names: Vec<usize> = names.split_whitespace().map(|n| n.parse().ok()).collect::<Option<_>>()?;
            Some(((found == "found").then_some(names), work.parse().ok()?))
        });
        kept.unwrap_or_else(|| {
            let (core, work) = (self.own.core(&self.script, CORE, MOST), self.own.work());
            let names: Vec<String> = core.iter().flatten().map(usize::to_string).collect();
            let found = if core.is_some() { "found" } else { "none" };
            before.iter().for_each(|b| b.keep(&[found.to_owned(), names.join(" "), work.to_string()]));
            (core, work)
        })
    }

    /// Whether the script reads a long word by a division that is not a number, which the
    /// [`DIVIDING`] ladder settles and the [`LADDER`] does not.
    fn divides(&mut self) -> bool {
        self.whole = self.script.contains("(bvurem ").then(|| whole::read(&self.script));
        self.divisors = self.whole.iter_mut().flatten().flat_map(|w| std::mem::take(&mut w.divisors)).collect();
        self.flat = self.whole.iter_mut().flatten().map(|w| std::mem::take(&mut w.flat)).collect();
        matches!(&self.whole, Some(Some(w)) if w.divides)
    }

    pub fn check(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let divides = self.divides();
        let ladder: &[(&'static str, u64)] = match divides {
            true if self.brisk => &BRISK,
            true => &DIVIDING,
            false => &LADDER,
        };
        self.climb(ladder, meter)
    }

    /// The same question once more, with every rung's limit doubled, for one that [`Self::check`]
    /// gave up on. Charged to `meter` like any other ask, so no attempt spends past its meter.
    pub fn check_doubled(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let ladder = if self.divides() { &DIVIDING[..] } else { &LADDER[..] };
        let doubled: Vec<(&'static str, u64)> = ladder.iter().map(|&(command, most)| (command, most.saturating_mul(2))).collect();
        self.climb(&doubled, meter)
    }

    /// For something that is worth knowing if it is seen soon, and that nothing waits for.
    pub fn check_aside(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        self.climb(&ASIDE, meter)
    }

    /// Like [`Self::check`], but it never bit-blasts: what only the longest rungs would settle
    /// gives up here, so that settling a large pool of guesses keeps the attempt's share. A guess
    /// so dropped weakens the proof that carried it; it never proves what is false.
    pub fn check_shallow(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let ladder = if self.divides() { &DIVIDING[..3] } else { &LADDER[..3] };
        self.climb(ladder, meter)
    }

    /// For a proof by cases, whose queries are large and plain: z3's own search first, with room to
    /// finish, then bit-blasting.
    pub fn check_case(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        self.climb(&CASES, meter)
    }

    /// Whether some steps lead to a state, where nothing rests on an answer that there are none.
    pub fn check_run(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        self.climb(&RUN, meter)
    }

    /// Like [`Self::check`], where nothing was pushed since the last reset.
    pub fn check_alone(&mut self, effort: Ask, meter: &Meter) -> Result<Verdict, Halt> {
        let ladder: &[(&'static str, u64)] = match effort {
            Ask::Glance => &ALONE[..1],
            Ask::Short => &ALONE[..SHORT],
            Ask::Full => &ALONE,
            Ask::Many => &MANY,
            Ask::Most => &MANY[..1],
        };
        self.climb(ladder, meter)
    }

    /// The same for a step of a proof, one of several questions that are much alike. What settled the last one, `from`, is
    /// tried first, since what gave up on that one mostly gives up on this one too.
    pub fn check_step(&mut self, effort: Ask, from: &mut usize, meter: &Meter) -> Result<Verdict, Halt> {
        let bv = self.script.len() >= LARGE_SCRIPT && pure_bv(&self.script);
        let in_order = ORDER_BV.map(|way| STEP_BV[way]);
        let ladder: &[(&'static str, u64)] = match effort {
            Ask::Glance => &STEP[..1],
            Ask::Short if bv => &in_order[..BRIEF_BV],
            Ask::Short => &STEP[..BRIEF],
            Ask::Full if bv => &in_order,
            Ask::Full => &STEP,
            Ask::Many => &MANY,
            Ask::Most => &MANY[..1],
        };
        // What a file says of a question may be a way that others of its effort do not take. No file may ask for more.
        let every: &[(&'static str, u64)] = if bv { &STEP_BV } else { &STEP };
        let told = every.get(*from).copied();
        let place = told.and_then(|way| ladder.iter().position(|rung| *rung == way));
        let ways = match (place, told) {
            (Some(first), _) => [&ladder[first..], &ladder[..first]].concat(),
            (None, Some(way)) if *from > 0 && way.1 <= HINTED => [&[way], ladder].concat(),
            _ => ladder.to_vec(),
        };
        let verdict = self.climb(&ways, meter)?;
        if verdict != Verdict::Unknown && self.answered != OWN {
            *from = every.iter().position(|way| *way == ways[self.rung]).unwrap_or(0);
        }
        Ok(verdict)
    }

    /// The same after a few more hypotheses, where nothing was reset.
    pub fn check_again(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let ladder: &[(&'static str, u64)] = if self.script.len() >= LARGE_SCRIPT && pure_bv(&self.script) { &AGAIN_BV } else { &AGAIN };
        self.climb(ladder, meter)
    }

    /// The rung of [`Self::check_step`], counted from one, that would settle by itself what was settled last.
    /// Zero where no z3 was needed.
    pub fn way(&self) -> u32 {
        if self.answered == OWN {
            return 0;
        }
        let ladder: &[(&'static str, u64)] = if self.script.len() >= LARGE_SCRIPT && pure_bv(&self.script) { &STEP_BV } else { &STEP };
        let found = ladder.iter().position(|(command, most)| *command == self.answered && (self.took <= scale(*most) || *command == INTEGERS));
        found.map_or(0, |rung| rung as u32 + 1)
    }

    fn climb(&mut self, ladder: &[(&'static str, u64)], meter: &Meter) -> Result<Verdict, Halt> {
        meter.charge(std::mem::take(&mut self.written))?;
        if let Some(verdict) = self.by_itself(meter)? {
            return Ok(verdict);
        }
        let has_select = self.script.contains("(select ");
        let large = self.script.len() >= LARGE_SCRIPT;
        let is_blast = |c: &str| c == BIT_BLAST || c == BV_BLAST;
        // Bits that z3 cannot make of the question give up far below the limit, and do so with any other.
        let mut barren = false;
        for (k, &(command, most)) in ladder.iter().enumerate() {
            if barren && is_blast(command) {
                continue;
            }
            if command == EXPANDED && !has_select {
                continue;
            }
            if command == SPLIT && large {
                continue;
            }
            // The next command does the same with what the claim has left, which is less.
            if ladder.get(k + 1) == Some(&(command, REST)) && scale(most) > meter.left() {
                continue;
            }
            let before = meter.spent();
            let asked = match command {
                INTEGERS => self.integers(meter, most),
                PINNED => self.pinned(meter, most),
                BY_FOUR => self.by_four(meter, most),
                FLAT => self.flatly(meter, LADDER[0].0, most, ""),
                FLAT_SMT => self.flatly(meter, SMT, most, ""),
                _ => self.ask(meter, command, most),
            };
            let verdict = match asked {
                // A process that dies, as z3 does when it runs out of memory, says nothing of the
                // query: the next command asks a new process the same.
                Err(Halt::Failed(why)) if died(&why) => {
                    dump(&self.script, &ladder[..=k], &format!("z3 died at the last command: {why}; going on with the next"));
                    meter.charge(most)?;
                    self.again()?;
                    continue;
                }
                Err(Halt::Failed(why)) => {
                    dump(&self.script, &ladder[..=k], &why);
                    return Err(Halt::Failed(why));
                }
                Err(Halt::Work) => {
                    dump(&self.script, &ladder[..=k], "the work limit of the claim ran out");
                    return Err(Halt::Work);
                }
                asked => asked?,
            };
            if verdict == Verdict::Unsat {
                second::note(&self.script);
            }
            if verdict != Verdict::Unknown {
                (self.answered, self.rung) = (command, k);
                return Ok(verdict);
            }
            barren |= is_blast(command) && meter.spent() - before < scale(most) / 2;
        }
        dump(&self.script, ladder, "unknown after every command");
        self.send("(set-option :rlimit 0)\n")?;
        Ok(Verdict::Unknown)
    }

    /// The answer without z3, if there is one. It may only choose what to ask next.
    pub fn seems(&mut self, meter: &Meter) -> Result<Option<Verdict>, Halt> {
        let alone = std::mem::replace(&mut self.alone, Alone::Any);
        let found = self.by_itself(meter);
        self.alone = alone;
        found
    }

    /// What the question rests on, if it is found without z3 that it has no answer: a few of the assertions named `h{n}`
    /// with `n` below `choices`, and those of the other named ones that count, where that is known. Otherwise whether
    /// it has one, if that is known. With `glance` only what is seen at once counts.
    pub fn rests(&mut self, choices: usize, glance: bool, meter: &Meter) -> Result<Result<own::Blamed, Option<bool>>, Halt> {
        if self.off {
            return Ok(Err(None));
        }
        let most = if glance { 0 } else { scale(RESTS) };
        let found = self.own.rests(&self.script, choices, (most, most.min(scale(MOST))));
        meter.charge(self.own.work() / SCALE)?;
        Ok(found.map(|rests| (rests.few, rests.given)))
    }

    /// Like [`Self::check`], but gives up as soon as z3 does not see the answer at once.
    pub fn check_once(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let ladder = if self.divides() { &[(FLAT, LADDER[0].1)] } else { &LADDER[..1] };
        self.climb(ladder, meter)
    }

    /// Runs one default check bounded directly by `meter` (unscaled by `DANGER_PROVE_WORK`).
    pub fn check_budget(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        self.climb(&[(LADDER[0].0, REST)], meter)
    }

    /// The answer without z3, if there is one that counts here.
    fn by_itself(&mut self, meter: &Meter) -> Result<Option<Verdict>, Halt> {
        if self.off || self.expected && self.alone == Alone::Shown {
            return Ok(None);
        }
        let started = tracing().then(Instant::now);
        let most = scale(MOST);
        let mut unread = true;
        let before = Before::of(&self.script, most);
        let (found, work) = before.as_ref().and_then(Before::known).unwrap_or_else(|| {
            let said = (self.own.check(&self.script, most), self.own.work());
            unread = false;
            before.iter().for_each(|b| b.learn(said));
            said
        });
        (self.unread, self.before) = (unread, before);
        let units = work / SCALE;
        meter.charge(units)?;
        let verdict = match found {
            Some(true) => Verdict::Sat,
            Some(false) if self.alone == Alone::Any => Verdict::Unsat,
            _ => {
                if let Some(started) = started {
                    TRACE_STATS.local_miss.record(units, started.elapsed());
                }
                return Ok(None);
            }
        };
        if let Some(started) = started {
            TRACE_STATS.local_hit.record(units, started.elapsed());
        }
        self.answered = OWN;
        Ok(Some(verdict))
    }

    fn ask(&mut self, meter: &Meter, command: &str, most: u64) -> Result<Verdict, Halt> {
        // Every rung grows with `DANGER_PROVE_WORK` like the doc at `scale` promises; `REST` stays
        // the claim's own remainder.
        // z3 refuses an `:rlimit` above `u32::MAX`, so the query is capped at what it takes.
        let most = sent(if most == REST { meter.left() } else { scale(most) });
        if most == 0 {
            return Err(Halt::Work);
        }
        let started = tracing().then(Instant::now);
        self.write(&format!("(set-option :rlimit {most})\n{command}\n(set-option :rlimit 0)\n(get-info :rlimit)\n"))?;
        self.flush()?;
        let kept = !self.talk.put;
        let traced = TracedAsk { started, label: LABEL.with(|l| l.borrow().clone()), bytes: self.script.len(), command, most, before: self.counted };
        let verdict = match self.line()?.as_str() {
            "sat" => Verdict::Sat,
            "unsat" => Verdict::Unsat,
            "unknown" => Verdict::Unknown,
            gave_up if gave_up.starts_with("(error \"tactic failed") => Verdict::Unknown,
            other => return Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
        };
        let before = self.counted;
        self.counted = self.count()?;
        self.talk.understood()?;
        traced.done(verdict, self.counted, kept);
        self.took = self.counted.saturating_sub(before);
        if let Some(started) = started {
            let bucket = match ASK_KIND.with(|k| k.get()) {
                AskKind::Query => &TRACE_STATS.z3_query,
                AskKind::Model => &TRACE_STATS.z3_model,
                AskKind::Core => &TRACE_STATS.core_z3,
            };
            bucket.record(self.took, started.elapsed());
        }
        self.work += self.took;
        meter.charge(self.took)?;
        Ok(verdict)
    }

    /// Asks for a counterexample in which every divisor is two. That there is none says nothing.
    fn pinned(&mut self, meter: &Meter, most: u64) -> Result<Verdict, Halt> {
        if self.divisors.is_empty() {
            return Ok(Verdict::Unknown);
        }
        let all: Vec<String> = self.divisors.iter().map(|(name, w)| format!("(= {name} (_ bv2 {w}))")).collect();
        // Over integers a remainder by a number is exact, which one by a word is not.
        let pinned = self.divided_by(2);
        if let Some(whole) = whole::read(&pinned) {
            if self.supposed(meter, most, &whole)? == Verdict::Sat {
                return Ok(Verdict::Sat);
            }
        }
        let verdict = self.flatly(meter, SMT, most, &format!("(assert (and true {}))\n", all.join(" ")))?;
        Ok(if verdict == Verdict::Sat { verdict } else { Verdict::Unknown })
    }

    /// The question with `n` for every divisor.
    fn divided_by(&self, n: u32) -> String {
        let mut text = self.flat.clone();
        for (name, w) in &self.divisors {
            for by in ["bvurem", "bvudiv"] {
                text = by_number(&text, by, name, &format!("(_ bv{n} {w})"));
            }
        }
        for (name, w) in &self.divisors {
            text.push_str(&format!("(assert (= {name} (_ bv{n} {w})))\n"));
        }
        text
    }

    /// A counterexample in which every divisor is 4, if there is one. That there is none says nothing of other divisors.
    fn by_four(&mut self, meter: &Meter, most: u64) -> Result<Verdict, Halt> {
        if self.divisors.is_empty() {
            return Ok(Verdict::Unknown);
        }
        let four = self.divided_by(4);
        let verdict = self.plainly(meter, LADDER[0].0, most, &[&four])?;
        Ok(if verdict == Verdict::Sat { verdict } else { Verdict::Unknown })
    }

    /// Asks a process that is told everything in one scope, and `more`.
    fn flatly(&mut self, meter: &Meter, command: &'static str, most: u64, more: &str) -> Result<Verdict, Halt> {
        let flat = std::mem::take(&mut self.flat);
        let verdict = self.plainly(meter, command, most, &[&flat, more]);
        self.flat = flat;
        verdict
    }

    /// `question` put to the solver that is told all of it in one scope.
    fn plainly(&mut self, meter: &Meter, command: &'static str, most: u64, question: &[&str]) -> Result<Verdict, Halt> {
        self.tried = None;
        let mut z3 = match self.plain.take() {
            Some(z3) => z3,
            None => Box::new(Solver::start(self.guard)?),
        };
        z3.reset()?;
        for part in question {
            z3.write(part)?;
        }
        meter.charge(std::mem::take(&mut z3.written))?;
        let verdict = z3.ask(meter, command, most)?;
        z3.answered = command;
        self.took = z3.took;
        self.work += z3.took;
        self.plain = Some(z3);
        Ok(verdict)
    }

    /// Asks about the integers. Their model counts only once the words agree to it.
    fn integers(&mut self, meter: &Meter, most: u64) -> Result<Verdict, Halt> {
        let Some(whole) = self.whole.take().unwrap_or_else(|| whole::read(&self.script)) else { return Ok(Verdict::Unknown) };
        self.supposed(meter, most, &whole)
    }

    fn over_integers(&mut self, meter: &Meter, most: u64, whole: &whole::Whole) -> Result<Verdict, Halt> {
        let mut z3 = match self.integers.take() {
            Some(z3) => z3,
            None => Box::new(Solver::start(self.guard)?),
        };
        z3.reset()?;
        z3.write(&whole.script)?;
        meter.charge(std::mem::take(&mut z3.written))?;
        let verdict = z3.ask(meter, SMT, most)?;
        z3.answered = SMT;
        self.took = z3.took;
        self.work += z3.took;
        self.integers = Some(z3);
        Ok(verdict)
    }

    fn supposed(&mut self, meter: &Meter, most: u64, whole: &whole::Whole) -> Result<Verdict, Halt> {
        let verdict = self.over_integers(meter, most, whole)?;
        let values = match &mut self.integers {
            Some(z3) if verdict == Verdict::Sat => z3.values(&whole.words.iter().map(|w| w.whole.clone()).collect::<Vec<_>>())?,
            _ => Vec::new(),
        };
        if verdict != Verdict::Sat {
            return Ok(verdict);
        }
        let Some(all) = whole.words.iter().zip(&values).map(|(w, v)| w.is(v)).collect::<Option<Vec<String>>>() else { return Ok(Verdict::Unknown) };
        if !self.flat.is_empty() {
            let fixed = format!("(assert (and true {}))\n", all.join(" "));
            if let Some(holds) = self.try_out(&fixed, meter)? {
                return Ok(if holds { Verdict::Sat } else { Verdict::Unknown });
            }
            let verdict = self.flatly(meter, LADDER[0].0, TRIAL, &fixed)?;
            return Ok(if verdict == Verdict::Sat { verdict } else { Verdict::Unknown });
        }
        self.write(&format!("(push)\n(assert (and true {}))\n", all.join(" ")))?;
        let verdict = self.ask(meter, LADDER[0].0, TRIAL)?;
        self.fixed = true;
        if verdict != Verdict::Sat {
            self.write("(pop)\n")?;
            self.fixed = false;
            return Ok(Verdict::Unknown);
        }
        Ok(verdict)
    }

    /// Whether the question holds for the values that `fixed` gives, if that is known without z3. It
    /// costs as much as telling z3 the question does, so that a search comes as far either way.
    fn try_out(&mut self, fixed: &str, meter: &Meter) -> Result<Option<bool>, Halt> {
        self.tried = None;
        if self.off {
            return Ok(None);
        }
        let most = scale(MOST);
        let before = Before::of(&format!("{}{fixed}", self.script), most);
        let known = before.as_ref().and_then(Before::known);
        let (found, work) = known.unwrap_or_else(|| {
            let said = (self.own.check_with(&self.script, fixed, most), self.own.work());
            before.iter().for_each(|b| b.learn(said));
            said
        });
        if found.is_none() {
            meter.charge(work / SCALE)?;
            return Ok(None);
        }
        meter.charge((self.flat.len() + fixed.len()) as u64)?;
        self.took = 0;
        self.tried = (found == Some(true)).then(|| Tried { fixed: fixed.to_owned(), before, unread: known.is_some() });
        Ok(found)
    }

    /// The values of `terms` in the model that was tried, or nothing if they cannot be read.
    fn told_by(&mut self, tried: &Tried, terms: &[String]) -> Option<Vec<String>> {
        let before = tried.before.as_ref().map(|b| b.and(&terms.join("\n")));
        if let Some(told) = before.as_ref().and_then(Before::lines).filter(|told| told.len() == terms.len()) {
            return Some(told);
        }
        if tried.unread {
            // The work was charged with the answer.
            self.own.check_with(&self.script, &tried.fixed, scale(MOST));
            self.own.work();
        }
        let told = self.own.told(terms)?;
        before.iter().for_each(|b| b.keep(&told));
        Some(told)
    }

    /// The value of each term in the last model, as Z3 writes it.
    pub fn values(&mut self, terms: &[String]) -> Result<Vec<String>, Halt> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        if self.answered == OWN {
            let before = self.before.as_ref().map(|b| b.and(&terms.join("\n")));
            if let Some(told) = before.as_ref().and_then(Before::lines).filter(|told| told.len() == terms.len()) {
                return Ok(told);
            }
            if std::mem::take(&mut self.unread) {
                // The work was charged with the answer.
                self.own.check(&self.script, MOST);
                self.own.work();
            }
            if let Some(told) = self.own.told(terms) {
                before.iter().for_each(|b| b.keep(&told));
                return Ok(told);
            }
            // z3 finds a counterexample too, if not the same.
            let meter = Meter::new(REST, self.guard);
            let _kind = KindGuard::enter(AskKind::Model);
            // The integers may have a model that the words have not.
            let verdict = LADDER.iter().filter(|(command, _)| *command != INTEGERS).find_map(|&(command, most)| match self.ask(&meter, command, most) {
                Ok(Verdict::Unknown) => None,
                said => Some(said),
            });
            match verdict {
                Some(Ok(Verdict::Sat)) => self.answered = LADDER[0].0,
                Some(Err(halt)) => return Err(halt),
                _ => return Err(Halt::Failed("z3 does not find the counterexample that there is".into())),
            }
        }
        if matches!(self.answered, FLAT | FLAT_SMT | PINNED | BY_FOUR) || self.answered == INTEGERS && !self.flat.is_empty() {
            if let Some(tried) = self.tried.take() {
                if let Some(told) = self.told_by(&tried, terms) {
                    self.tried = Some(tried);
                    return Ok(told);
                }
                let meter = Meter::new(REST, self.guard);
                if self.flatly(&meter, LADDER[0].0, TRIAL, &tried.fixed)? != Verdict::Sat {
                    return Err(Halt::Failed("z3 does not find the counterexample that there is".into()));
                }
            }
            return self.plain.as_mut().map_or_else(|| Err(Halt::Failed("no process has the model".into())), |z3| z3.values(terms));
        }
        self.write(&format!("(get-value ({}))\n(echo \"end\")\n", terms.join(" ")))?;
        self.talk.values(self.guard, terms.len())
    }
}

/// Whether `script` is pure quantifier-free bit-vectors without arrays or division, where
/// [`BV_BLAST`] applies directly and `:expand_select_*` is a no-op.
fn pure_bv(script: &str) -> bool {
    !script.contains("(Array ")
        && !script.contains("(select ")
        && !script.contains("(bvudiv ")
        && !script.contains("(bvurem ")
        && !script.contains("(bvsdiv ")
        && !script.contains("(bvsrem ")
        && !script.contains("(forall ")
        && !script.contains("(exists ")
}

/// `text` with `value` in place of the word `name` wherever `by` divides by it.
fn by_number(text: &str, by: &str, name: &str, value: &str) -> String {
    let (start, end) = (format!("({by} "), format!(" {name})"));
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        // Each part of a question has a line and a name of its own, so a division ends at the name.
        match line.contains(&start).then(|| line.find(&end)).flatten() {
            Some(k) => out.extend([&line[..k], " ", value, &line[k + end.len() - 1..]]),
            None => out.push_str(line),
        }
    }
    out
}

/// A query being asked, for [`tracing`].
struct TracedAsk<'c> {
    started: Option<Instant>,
    label: String,
    bytes: usize,
    command: &'c str,
    most: u64,
    before: u64,
}

impl TracedAsk<'_> {
    fn done(&self, verdict: Verdict, counted: u64, kept: bool) {
        let Some(started) = self.started else { return };
        let command: String = self.command.chars().take(48).collect();
        eprintln!(
            "danger prove: query [{}] {} KB, {command}.. rlimit {}: {verdict:?}, {} units, {:.0} ms{}",
            if self.label.is_empty() { "query" } else { &self.label },
            self.bytes / 1024,
            self.most,
            counted.saturating_sub(self.before),
            started.elapsed().as_secs_f64() * 1e3,
            if kept { ", known" } else { "" }
        );
    }
}

/// Whether `why` says that the z3 process ended, or ran out of memory, before it answered.
pub(super) fn died(why: &str) -> bool {
    why.starts_with("z3 stopped") || why.contains("out of memory")
}

fn pairs(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let (mut depth, mut starts) = (0, Vec::new());
    let mut k = 0;
    while k < bytes.len() {
        match bytes[k] {
            b'(' => {
                depth += 1;
                if depth == 3 {
                    starts.push(k);
                }
            }
            b')' => {
                depth -= 1;
                if depth == 2 {
                    starts.push(k + 1);
                } else if depth == 1 {
                    if let [.., from, to] = starts.as_slice() {
                        out.push(text[*from..*to].to_owned());
                    }
                    starts.clear();
                }
            }
            b' ' => {}
            _ if depth == 2 => {
                let from = k;
                while k < bytes.len() && !matches!(bytes[k], b' ' | b'(' | b')') {
                    k += 1;
                }
                starts.extend([from, k]);
                continue;
            }
            _ => {}
        }
        k += 1;
    }
    out
}

/// A bit-vector or Boolean value as a number.
pub fn number(text: &str) -> Option<u64> {
    match text {
        "true" => return Some(1),
        "false" => return Some(0),
        _ => {}
    }
    if let Some(hex) = text.strip_prefix("#x") {
        return u64::from_str_radix(hex, 16).ok();
    }
    text.strip_prefix("#b").and_then(|bits| u64::from_str_radix(bits, 2).ok())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_proof_takes_counterexamples_from_the_built_in_solver_but_not_refutations() {
        let meter = Meter::new(1_000_000, Instant::now() + GUARD);
        let Ok(mut solver) = Solver::start(meter.guard()) else { return };
        solver.off = false;
        solver.send("(declare-const x (_ BitVec 8))\n(assert (= x #x02))\n").unwrap();
        assert_eq!(solver.by_itself(&meter).unwrap(), Some(Verdict::Sat));
        solver.send("(assert (= x #x03))\n").unwrap();
        assert_eq!(solver.by_itself(&meter).unwrap(), None);
        solver.alone = Alone::Any;
        assert_eq!(solver.by_itself(&meter).unwrap(), Some(Verdict::Unsat));
    }

    /// What is left of an answer would be read as that to the next question.
    #[test]
    fn an_answer_that_was_not_understood_is_never_part_of_the_next() {
        let meter = Meter::new(1_000_000, Instant::now() + GUARD);
        let Ok(mut solver) = Solver::start(meter.guard()) else { return };
        solver.off = true;
        solver.send("(declare-const x (_ BitVec 8))\n(assert (= x #x01))\n").unwrap();
        // It answers this with an error, and then says how much work it did.
        assert!(solver.ask(&meter, "integers", 1000).is_err());
        assert!(matches!(solver.ask(&meter, "(check-sat)", 1000), Err(Halt::Failed(why)) if died(&why)));
        assert_eq!(solver.check(&meter).unwrap(), Verdict::Sat);
        solver.send("(assert (= x #x02))\n").unwrap();
        assert_eq!(solver.check(&meter).unwrap(), Verdict::Unsat);
    }

    #[test]
    fn push_and_pop_keep_own_solver_in_sync() {
        let meter = Meter::new(1_000_000, Instant::now() + GUARD);
        let Ok(mut solver) = Solver::start(meter.guard()) else { return };
        solver.off = false;
        solver.send("(declare-const x (_ BitVec 8))\n").unwrap();
        solver.push().unwrap();
        solver.send("(assert (= x #x01))\n").unwrap();
        assert_eq!(solver.by_itself(&meter).unwrap(), Some(Verdict::Sat));
        solver.pop().unwrap();
        solver.push().unwrap();
        solver.send("(assert (and (= x #x02) (= x #x03)))\n").unwrap();
        solver.alone = Alone::Any;
        assert_eq!(solver.by_itself(&meter).unwrap(), Some(Verdict::Unsat));
        solver.pop().unwrap();
        solver.send("(assert (= x #x02))\n").unwrap();
        assert_eq!(solver.by_itself(&meter).unwrap(), Some(Verdict::Sat));
    }

    /// Each word is at most the one before it, and no other solver sees that the last is at most the first in as
    /// little work.
    #[test]
    fn integers_order_long_words_in_little_work_and_say_from_what() {
        let Ok(mut solver) = Solver::start(Instant::now() + GUARD) else { return };
        let meter = Meter::new(100_000_000, Instant::now() + GUARD);
        let words: String = (0..40).map(|n| format!("(declare-const x{n} (_ BitVec 64))\n")).collect();
        let order: String = (1..40).map(|n| format!("(assert (! (bvule x{} x{n}) :named h{n}))\n", n - 1)).collect();
        let ask = |solver: &mut Solver, from: usize| {
            solver.reset().unwrap();
            solver.send(&format!("(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n{words}{order}(assert (bvult x39 x{from}))\n")).unwrap();
        };
        ask(&mut solver, 30);
        assert_eq!(solver.check_integers(1_000_000, &meter).unwrap(), Verdict::Unsat);
        let less = solver.work;
        let mut core = solver.core().unwrap().unwrap();
        core.sort_unstable();
        assert_eq!(core, (31..40).collect::<Vec<_>>());
        assert_eq!(solver.check_integers(1, &meter).unwrap(), Verdict::Unknown);
        let before = solver.work;
        assert_eq!(solver.ask(&meter, FREED, 50_000_000).unwrap(), Verdict::Unsat);
        assert!(less * 4 < solver.work - before, "{less} {}", solver.work - before);
        solver.reset().unwrap();
        solver.send("(declare-const x (_ BitVec 64))\n(declare-const b Bool)\n(assert b)\n(assert (= (bvadd x (_ bv2 64)) (_ bv1 64)))\n").unwrap();
        assert_eq!(solver.check_integers(1_000_000, &meter).unwrap(), Verdict::Sat);
        assert_eq!(solver.numbers(&["x".into(), "b".into()]).unwrap(), [Some(u64::MAX), Some(1)]);
    }

    /// How far any other came before it ended depends on time, and a file must not.
    #[test]
    fn only_an_attempt_that_ends_by_itself_says_what_its_questions_needed() {
        let said = |n: usize| trail::walked(&trail::Trail::new(), true).values().filter(|needed| needed.parts.iter().any(|part| part.places == [n as u32])).count();
        let run = |n: usize, ended: bool, guard: Guard| {
            let meter = Meter::new(100, guard);
            meter.note((trail::Name::of(n), trail::Needed { parts: vec![trail::Part { way: 0, places: vec![n as u32] }] }, u64::MAX));
            meter.settle(ended);
        };
        let guard = Guard::from(Instant::now() + GUARD);
        run(7_000_001, true, guard);
        run(7_000_002, false, guard);
        run(7_000_003, true, guard.mute());
        assert_eq!([7_000_001, 7_000_002, 7_000_003].map(said), [1, 0, 0]);
        assert!(!Meter::new(100, guard.mute()).apart(100).notes_whole(), "what is asked ahead changes what a file says");
    }

    /// No two numbers from 2 to 16383 have a prime of 27 bits as their product, which takes the solver past the first rung.
    #[test]
    fn what_settled_a_question_settles_it_at_once_the_next_time() {
        let Ok(mut solver) = Solver::start(Instant::now() + GUARD) else { return };
        solver.off = true;
        let mut ask = |from: usize| {
            let meter = Meter::new(100_000_000, Instant::now() + GUARD);
            solver.reset().unwrap();
            let factor = |x: &str| format!("(declare-const {x} (_ BitVec 28))\n(assert (bvult #x0000001 {x}))\n(assert (bvult {x} #x0004000))\n");
            solver.send(&format!("{}{}(assert (= (bvmul x y) #x7fffffd))\n(assert (bvule x y))\n", factor("x"), factor("y"))).unwrap();
            let verdict = solver.check_step(Ask::Full, &mut from.clone(), &meter).unwrap();
            (verdict, solver.way() as usize, meter.spent())
        };
        let (verdict, way, work) = ask(0);
        assert_eq!(verdict, Verdict::Unsat);
        assert!(way > 1, "{way}");
        let (again, same, less) = ask(way - 1);
        assert_eq!((again, same), (verdict, way));
        assert!(less < work, "{less} {work}");
    }

    #[test]
    fn values_are_read_from_nested_answers() {
        let text = "((v1 #x0a) ((select v2 #x00) true) (v3 ((as const (Array A B)) #b1)))";
        assert_eq!(pairs(text), ["#x0a", "true", "((as const (Array A B)) #b1)"]);
        assert_eq!(number("#x0a"), Some(10));
    }

    #[test]
    fn every_limit_grows_with_the_work_of_a_claim() {
        // At the default work a rung is what it was: `DANGER_PROVE_WORK` unset changes nothing.
        assert_eq!(grown(1_000_000, DEFAULT_WORK, DEFAULT_WORK), 1_000_000);
        assert_eq!(grown(12_000_000, DEFAULT_WORK, DEFAULT_WORK), 12_000_000);
        // Ten times the work, ten times the rung: the scaled ladder the whole-lock-region asks need.
        assert_eq!(grown(1_000_000, 10 * DEFAULT_WORK, DEFAULT_WORK), 10_000_000);
        assert_eq!(grown(3_000_000, 10 * DEFAULT_WORK, DEFAULT_WORK), 30_000_000);
        // The grow is saturation-safe and never below one.
        assert_eq!(grown(u64::MAX, u64::MAX, DEFAULT_WORK), u64::MAX);
        assert_eq!(grown(1, u64::MAX, DEFAULT_WORK), u64::MAX / DEFAULT_WORK);
    }

    #[test]
    fn a_work_budget_above_what_z3_takes_is_capped_per_query() {
        // `DANGER_PROVE_WORK=32000000000` grows a 20M rung to 6.4G, which z3 rejects as an
        // `:rlimit`: what is sent is capped at `u32::MAX`, and smaller limits pass unchanged.
        assert_eq!(sent(grown(20_000_000, 32_000_000_000, DEFAULT_WORK)), 4_294_967_295);
        assert_eq!(sent(u64::MAX), u64::from(u32::MAX));
        assert_eq!(sent(Z3_MOST + 1), Z3_MOST);
        assert_eq!(sent(Z3_MOST), Z3_MOST);
        assert_eq!(sent(20_000_000), 20_000_000);
        assert_eq!(sent(0), 0);
    }

    #[test]
    fn a_total_above_the_limit_halts_in_every_order() {
        let guard = Instant::now() + GUARD;
        for order in [[5, 1, 3], [1, 3, 5], [3, 5, 1]] {
            let within = Meter::new(9, guard);
            assert!(order.iter().all(|w| within.charge(*w).is_ok()));
            let beyond = Meter::new(8, guard);
            assert!(order.iter().any(|w| beyond.charge(*w) == Err(Halt::Work)));
            assert_eq!(beyond.spent(), 8);
        }
        assert_eq!(Meter::new(9, Instant::now() - Duration::from_secs(1)).charge(1), Err(Halt::Clock));
        assert!(Halt::Clock.to_string().starts_with("undecided: ") && Halt::Work.to_string().starts_with("cannot prove: "));
    }

    /// Which factors a prime has takes any solver longer than the budget.
    #[test]
    fn a_hard_question_never_takes_more_than_its_claim_has_left() {
        let meter = Meter::new(45_000_000, Instant::now() + GUARD);
        let Ok(mut solver) = Solver::start(meter.guard()) else { return };
        let few = |x: &str| format!("(assert (and (bvugt {x} #x0000000000000001) (bvult {x} #x0000000100000000)))\n");
        let text = format!(
            "(declare-const a (_ BitVec 64))\n(declare-const b (_ BitVec 64))\n{}{}(assert (= (bvadd (bvmul a b) a) #x7fffffffffffffe7))\n",
            few("a"),
            few("b")
        );
        solver.send(&text).unwrap();
        assert_eq!(solver.check_alone(Ask::Full, &meter).ok(), Some(Verdict::Unknown), "it ran out of work");
    }

    /// A step ask whose first ladder gave up is asked once more with every rung doubled, and the
    /// doubled ladder settles it. The formula is the pigeonhole of 10 pigeons in 9 holes: on the
    /// built-in solver its refutation counts about 13.7M units, past the last rung's 12M, so plain
    /// `check` gives up and doubled limits have room. A meter that cannot pay for the asking
    /// gives up too. The solver answers the first run keeps, so the second run of this test is quick;
    /// the first takes a while.
    #[test]
    fn an_ask_that_the_ladder_gave_up_on_is_settled_by_the_doubled_one() {
        // 4294967291 is prime (0xfffffffb); factoring it in 36-bit BV with 17-bit bounds takes
        // ~14.8M units (above the 12M plain ladder cap and below the 24M doubled ladder cap).
        let script = "(declare-const a (_ BitVec 36))\n\
            (declare-const b (_ BitVec 36))\n\
            (assert (bvugt a (_ bv1 36)))\n\
            (assert (bvugt b (_ bv1 36)))\n\
            (assert (bvule a (_ bv131071 36)))\n\
            (assert (bvule b (_ bv131071 36)))\n\
            (assert (= (bvmul a b) (_ bv4294967291 36)))\n";
        if crate::formal::z3::prepare().is_err() {
            return;
        }
        let guard = Instant::now() + GUARD;
        let meter = Meter::new(100_000_000, guard);
        let Ok(mut z3) = Solver::start(guard) else { return };
        z3.send(script).unwrap();
        assert_eq!(z3.check(&meter).unwrap(), Verdict::Unknown);
        assert_eq!(z3.check_doubled(&meter).unwrap(), Verdict::Unsat);
        assert!(meter.spent() >= 18_000_000, "the asking was charged to the meter, {}", meter.spent());
        let Ok(mut again) = Solver::start(guard) else { return };
        again.send(script).unwrap();
        assert_eq!(again.check_doubled(&Meter::new(1000, guard)), Err(Halt::Work));
    }

    #[test]
    fn a_quick_question_finds_a_counterexample_where_every_divisor_is_four() {
        let guard = Instant::now() + GUARD;
        let Ok(mut z3) = Solver::start(guard) else { return };
        let meter = Meter::new(100_000_000, guard);
        (z3.off, z3.brisk) = (true, true);
        // Ten cells of a ring, of which each position takes one; the integers alone do not find such positions in little work.
        let ask = |z3: &mut Solver, more: &str| {
            let mut text = String::from("(declare-const n (_ BitVec 64))\n(assert (bvule (_ bv2 64) n))\n");
            for k in 0..10 {
                text.push_str(&format!("(declare-const a{k} (_ BitVec 64))\n(define-fun r{k} () (_ BitVec 64) (bvurem a{k} n))\n"));
                text.push_str(&format!("(assert (= (bvand (bvxor a{k} r{k}) (_ bv12 64)) (_ bv{} 64)))\n", 4 * (k % 3)));
            }
            z3.reset().unwrap();
            z3.send(&(text + more)).unwrap();
            z3.check(&meter).unwrap()
        };
        assert_eq!(ask(&mut z3, "(assert (bvult a0 a1))\n"), Verdict::Sat);
        assert_eq!(z3.answered, BY_FOUR);
        let values = z3.values(&["n", "a1", "r1"].map(str::to_owned)).unwrap();
        let [n, of, rest] = [0, 1, 2].map(|k| number(&values[k]).unwrap());
        assert_eq!((n, of % 4), (4, rest), "{values:?}");
        // What no divisor of 4 gives may still be there for another.
        assert_eq!(ask(&mut z3, "(assert (= r0 (_ bv6 64)))\n(assert (bvult a0 (_ bv64 64)))\n"), Verdict::Sat);
        assert_ne!(z3.answered, BY_FOUR);
        assert_ne!(ask(&mut z3, "(assert (bvule n r0))\n"), Verdict::Sat);
    }

    /// The integers know too little of a multiple of `n` to have a true counterexample.
    #[test]
    fn a_question_that_divides_by_a_free_number_gets_its_counterexample() {
        let guard = Instant::now() + GUARD;
        let Ok(mut z3) = Solver::start(guard) else { return };
        let meter = Meter::new(100_000_000, guard);
        z3.off = true;
        let mut text = String::from("(declare-const n (_ BitVec 64))\n(assert (bvule (_ bv2 64) n))\n");
        for k in 0..8 {
            text.push_str(&format!("(declare-const a{k} (_ BitVec 64))\n(assert (bvult (_ bv{} 64) a{k}))\n", (1u64 << 40) + 1000 * k));
            text.push_str(&format!("(define-fun r{k} () (_ BitVec 64) (bvurem a{k} n))\n(assert (= r{k} (_ bv1 64)))\n"));
        }
        let distinct: Vec<String> = (0..8).flat_map(|k| (0..k).map(move |j| format!("(assert (not (= a{j} a{k})))\n"))).collect();
        z3.send(&(text + &distinct.concat() + "(push)\n(assert (not (= a0 a1)))\n")).unwrap();
        assert_eq!(z3.check(&meter).unwrap(), Verdict::Sat);
        let values = z3.values(&["n", "a0", "a7", "r7"].map(str::to_owned)).unwrap();
        let [n, first, last, rest] = [0, 1, 2, 3].map(|k| number(&values[k]).unwrap());
        assert_eq!((first % n, last % n, rest), (1, 1, 1), "{values:?}");
        assert!(meter.spent() < 4_000_000, "{}", meter.spent());
    }

    /// Unsat cores must still be available after a reset.
    #[test]
    fn a_reset_solver_still_gives_unsat_cores() {
        let meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let Ok(mut z3) = Solver::start(meter.guard()) else { return };
        z3.send("(declare-const a (_ BitVec 8))\n(assert (= a #x01))\n").unwrap();
        assert_eq!(z3.check(&meter).unwrap(), Verdict::Sat);
        z3.reset().unwrap();
        z3.send("(set-option :produce-unsat-cores true)\n(declare-const b (_ BitVec 8))\n").unwrap();
        z3.send("(assert (! (= b #x01) :named h0))\n(assert (! (= b #x02) :named h1))\n(assert (! (bvult b #xff) :named h2))\n").unwrap();
        assert_eq!(z3.check(&meter).unwrap(), Verdict::Unsat);
        let core = z3.core().unwrap().expect("the first tactic gives a core");
        assert!(core.contains(&0) && core.contains(&1), "{core:?}");
    }

    /// What was asked before a reset must not show in the answer or in its work, or a proof would
    /// depend on which worker asked what. Kept answers would hide it, so these are asked directly.
    #[test]
    fn nothing_outlasts_a_reset() {
        let meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let words = |salt: u32| (0..6).map(|n| format!("(declare-const w{n} (_ BitVec 32))\n(assert (bvult (bvmul w{n} #x0000000{}) (bvadd w{} #x{salt:08x})))\n", n + 3, n / 2)).collect::<String>();
        let salt = std::process::id();
        let Ok(mut fresh) = Solver::start(meter.guard()) else { return };
        fresh.send(&words(salt)).unwrap();
        let first = (fresh.check(&meter).unwrap(), fresh.counted);
        let mut used = Solver::start(meter.guard()).unwrap();
        used.send(&format!("(set-option :produce-unsat-cores true)\n(set-option :smt.core.minimize true)\n{}", words(salt ^ 1))).unwrap();
        used.check(&meter).unwrap();
        used.reset().unwrap();
        used.talk.forget_answers();
        used.send(&words(salt)).unwrap();
        assert_eq!((used.check(&meter).unwrap(), used.counted), first);
    }

    /// The same for a process that was told the same settings, and so has this conversation too:
    /// verdict, work, core and model are those of a new one, whatever it was asked before.
    /// The second time the answer is kept, and its values and what it rests on are found again.
    #[test]
    fn an_answer_that_was_kept_says_as_much_as_a_new_one() {
        let meter = Meter::new(1_000_000_000, Instant::now() + Duration::from_secs(300));
        let salt = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().subsec_nanos();
        for n in 0..8 {
            let mut text = String::from("(set-option :produce-unsat-cores true)\n");
            (0..40).for_each(|k| text.push_str(&format!("(declare-const w{k} (_ BitVec 16))\n")));
            for k in 0..39 {
                let c = salt.rotate_left(k) & 0x3fff;
                text.push_str(&format!("(assert (! (bvult w{k} (bvadd w{} #x{c:04x})) :named h{k}))\n", k + 1));
            }
            if n % 2 == 1 {
                text.push_str("(assert (! (bvult w3 w2) :named h39))\n(assert (! (bvult w2 w3) :named h40))\n");
            }
            text.push_str(&format!("(assert (bvult w0 #x{:04x}))\n", 0x7000 + n));
            let ask = || -> Option<(Verdict, Vec<String>, bool)> {
                let mut z3 = Solver::start(meter.guard()).ok()?;
                z3.alone = Alone::Any;
                // An answer to something else comes first, whose values must not be taken for these.
                z3.send("(declare-const w0 (_ BitVec 16))\n(assert (= w0 #x0007))\n").unwrap();
                assert_eq!(z3.check(&meter).unwrap(), Verdict::Sat);
                z3.reset().unwrap();
                z3.send(&text).unwrap();
                let (verdict, kept) = (z3.check(&meter).unwrap(), z3.unread);
                let names: Vec<String> = (0..40).map(|k| format!("w{k}")).collect();
                let said = if verdict == Verdict::Sat { z3.values(&names).unwrap() } else { vec![format!("{:?}", z3.core().unwrap())] };
                Some((verdict, said, kept))
            };
            let (Some(first), Some(second)) = (ask(), ask()) else { return };
            assert_eq!((&first.0, &first.1), (&second.0, &second.1), "question {n}");
            let keeps = own::wanted() && answers::wanted() == answers::Use::On;
            assert_eq!((first.2, second.2), (false, keeps));
        }
    }

    #[test]
    fn a_process_that_forgot_answers_as_a_new_one_does() {
        let meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let salt = std::process::id();
        // A setting that no other test tells z3, so that none of them takes the process.
        let start = "(set-option :produce-unsat-cores true)\n(set-option :smt.random_seed 0)\n";
        let words = |n: u32| {
            let mut text = start.to_owned();
            text.push_str("(declare-const a (Array (_ BitVec 16) (_ BitVec 16)))\n");
            for k in 0..5 {
                text.push_str(&format!("(declare-const w{k} (_ BitVec 16))\n"));
            }
            for k in 0..5 {
                let c = (salt.wrapping_mul(31) ^ (n * 2_654_435)).wrapping_mul(k + 3) & 0xffff;
                text.push_str(&format!("(assert (! (bvult (bvmul w{k} (select a w{})) (bvadd w{} #x{c:04x})) :named h{k}))\n", (k + 1) % 5, (k + 2) % 5));
            }
            if n % 2 == 1 {
                text.push_str("(assert (! (bvult w1 w0) :named h5))\n(assert (! (bvult w0 w1) :named h6))\n");
            }
            text
        };
        let ask = |z3: &mut Solver, n: u32| {
            z3.reset().unwrap();
            z3.talk.forget_answers();
            z3.off = true;
            z3.send(&words(n)).unwrap();
            let verdict = z3.check(&meter).unwrap();
            let names: Vec<String> = (0..5).map(|k| format!("w{k}")).collect();
            let said = match verdict {
                Verdict::Sat => z3.values(&names).unwrap(),
                _ => vec![format!("{:?}", z3.core().unwrap())],
            };
            (verdict, z3.counted, said)
        };
        let Ok(mut one) = Solver::start(meter.guard()) else { return };
        let mut again = 0;
        for n in 0..12 {
            let known = ask(&mut one, n);
            again += usize::from(one.talk.reused());
            let mut new = Solver::start(meter.guard()).unwrap();
            assert_eq!(ask(&mut new, n), known, "question {n}");
            assert!(!new.talk.reused());
        }
        assert_eq!(again, 11);
    }

    /// Random formulas over words of one width, half that width, and arrays.
    struct Maker {
        dice: u64,
        width: u64,
        /// Sums, two products of theirs and a quotient of one have names.
        named: bool,
    }

    impl Maker {
        fn roll(&mut self, n: u64) -> u64 {
            self.dice ^= self.dice << 13;
            self.dice ^= self.dice >> 7;
            self.dice ^= self.dice << 17;
            (self.dice >> 11) % n
        }

        fn of<'t>(&mut self, all: &[&'t str]) -> &'t str {
            all[self.roll(all.len() as u64) as usize]
        }

        fn word(&mut self, half: bool, deep: u32) -> String {
            let (full, part) = (self.width, self.width / 2);
            let w = if half { part } else { full };
            match if deep == 0 { self.roll(4) } else { 4 + self.roll(16) } {
                0 => {
                    let most = u64::MAX >> (64 - w);
                    let any = self.roll(u64::MAX) & most;
                    let n = [0, 1, 2, 3, most, most / 2, most / 2 + 1, any][self.roll(8) as usize] & most;
                    format!("(_ bv{n} {w})")
                }
                1 if !half => format!("(select {} {})", self.of(&["m", "k", "g"]), self.of(&["a", "b"])),
                1..=3 if half => self.of(&["e", "f"]).to_owned(),
                1..=3 if self.named && self.roll(2) == 0 => self.of(&["s", "t", "p", "o", "q"]).to_owned(),
                1..=3 => self.of(&["a", "b", "c", "d"]).to_owned(),
                4..=13 => {
                    let op = self.of(&["bvadd", "bvadd", "bvadd", "bvsub", "bvsub", "bvmul", "bvand", "bvor", "bvxor", "bvshl", "bvlshr", "bvurem", "bvudiv", "bvsdiv", "bvsrem"]);
                    format!("({op} {} {})", self.word(half, deep - 1), self.word(half, deep - 1))
                }
                14..=16 => format!("(ite {} {} {})", self.truth(deep - 1), self.word(half, deep - 1), self.word(half, deep - 1)),
                _ if half => format!("((_ extract {} 0) {})", part - 1, self.word(false, deep - 1)),
                17 => format!("(select {} {})", self.array(deep), self.word(false, deep - 1)),
                _ => format!("((_ {} {part}) {})", self.of(&["zero_extend", "sign_extend"]), self.word(true, deep - 1)),
            }
        }

        fn array(&mut self, deep: u32) -> String {
            if deep == 0 || self.roll(5) < 2 {
                return self.of(&["m", "k"]).to_owned();
            }
            format!("(store {} {} {})", self.array(deep - 1), self.word(false, deep - 1), self.word(false, deep - 1))
        }

        fn truth(&mut self, deep: u32) -> String {
            match if deep == 0 { 0 } else { self.roll(10) } {
                0..=5 => {
                    let (op, half) = (self.of(&["=", "bvult", "bvule", "bvult", "bvule", "bvslt", "bvsle"]), self.roll(4) == 0);
                    format!("({op} {} {})", self.word(half, deep), self.word(half, deep))
                }
                6 => format!("(= {} {})", self.array(deep), self.array(deep)),
                7 => format!("(not {})", self.truth(deep - 1)),
                _ => format!("({} {} {})", self.of(&["and", "or", "=>"]), self.truth(deep - 1), self.truth(deep - 1)),
            }
        }
    }

    /// `DANGER_SOUNDNESS_WORDS` and `DANGER_SOUNDNESS_SEED` widen the search.
    #[test]
    fn the_integers_never_rule_out_what_the_words_allow() {
        let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
        let mut meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let Ok(mut z3) = Solver::start(meter.guard()) else { return };
        let count = setting("DANGER_SOUNDNESS_WORDS", 300);
        let (mut sat, mut unsat, mut divided) = (0, 0, 0);
        for seed in setting("DANGER_SOUNDNESS_SEED", 4000)..setting("DANGER_SOUNDNESS_SEED", 4000) + count {
            if seed % 200 == 0 {
                meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
                z3 = Solver::start(meter.guard()).unwrap();
            }
            let mut make = Maker { dice: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, width: 0, named: false };
            make.width = [4, 6, 8, 16, 64][make.roll(5) as usize];
            let (w, half) = (make.width, make.width / 2);
            let mut text = String::new();
            for name in ["a", "b", "c", "d"] {
                text.push_str(&format!("(declare-const {name} (_ BitVec {w}))\n"));
            }
            text.push_str(&format!("(declare-const e (_ BitVec {half}))\n(declare-const f (_ BitVec {half}))\n"));
            for name in ["m", "k"] {
                text.push_str(&format!("(declare-const {name} (Array (_ BitVec {w}) (_ BitVec {w})))\n"));
            }
            text.push_str(&format!("(define-fun g () (Array (_ BitVec {w}) (_ BitVec {w})) (lambda ((b (_ BitVec {w}))) {}))\n", make.word(false, 1).replace("(select g ", "(select m ")));
            if make.roll(3) == 0 {
                let mut parts = |all: &[&'static str]| (make.of(all), make.of(all));
                let any = ["a", "b", "c", "s", "t", "u"];
                let ((a, b), (c, d), (x, y), (z, _)) = (parts(&["a", "b", "c", "(_ bv1 W)"]), parts(&["a", "b", "s", "(_ bv3 W)"]), parts(&any), parts(&any));
                for (name, is) in [("s", format!("(bvadd {a} {b})")), ("t", format!("(bvsub {c} {d})")), ("u", format!("(ite (bvult a b) {c} s)")), ("p", format!("(bvmul {x} {y})")), ("o", format!("(bvmul {z} {y})")), ("q", format!("(bvudiv p {y})"))] {
                    text.push_str(&format!("(define-fun {name} () (_ BitVec {w}) {is})\n").replace('W', &w.to_string()));
                }
                make.named = true;
            }
            for _ in 0..2 + make.roll(7) {
                let deep = 1 + make.roll(2) as u32;
                text.push_str(&format!("(assert {})\n", make.truth(deep)));
            }
            z3.reset().unwrap();
            z3.send(&text).unwrap();
            let whole = z3.integers(&meter, 200_000).unwrap();
            z3.send("").unwrap();
            let words = z3.ask(&meter, LADDER[0].0, 2_000_000).unwrap();
            assert!(!matches!((whole, words), (Verdict::Sat, Verdict::Unsat) | (Verdict::Unsat, Verdict::Sat)), "seed {seed}: {whole:?} over integers, {words:?} over words\n{text}");
            z3.send("").unwrap();
            z3.off = true;
            let climbed = if z3.divides() { z3.check(&meter).unwrap() } else { Verdict::Unknown };
            assert!(!matches!((climbed, words), (Verdict::Sat, Verdict::Unsat) | (Verdict::Unsat, Verdict::Sat)), "seed {seed}: {climbed:?} by every step, {words:?} over words\n{text}");
            divided += u64::from(climbed != Verdict::Unknown);
            sat += u64::from(whole == Verdict::Sat);
            unsat += u64::from(whole == Verdict::Unsat && words == Verdict::Unsat);
        }
        println!("words: {count} formulas, {sat} with a model of the integers, {unsat} without one, as the words agree, {divided} that divide by a word");
        assert!(divided > 0, "no question that divides by a word was decided");
        assert!(sat * 10 > count && unsat * 20 > count, "too few to mean anything: {sat}, {unsat} of {count}");
    }

    /// Questions with a value for every word, which need no search, come to the same with z3 and without,
    /// and so do the ones they were made from afterwards.
    #[test]
    fn values_for_every_word_are_tried_as_z3_does() {
        let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
        let meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let Ok(mut z3) = Solver::start(meter.guard()) else { return };
        let first = setting("DANGER_SOUNDNESS_SEED", 4000);
        let (mut holds, mut fails) = (0, 0);
        let count = setting("DANGER_SOUNDNESS_WORDS", 400);
        for seed in first..first + count {
            let mut make = Maker { dice: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1, width: 0, named: false };
            make.width = [4, 6, 8, 16, 64][make.roll(5) as usize];
            let (w, half) = (make.width, make.width / 2);
            let mut text: String = ["a", "b", "c", "d"].iter().map(|name| format!("(declare-const {name} (_ BitVec {w}))\n")).collect();
            text.push_str(&format!("(declare-const e (_ BitVec {half}))\n(declare-const f (_ BitVec {half}))\n"));
            for name in ["m", "k", "g"] {
                text.push_str(&format!("(declare-const {name} (Array (_ BitVec {w}) (_ BitVec {w})))\n"));
            }
            let truth = make.truth(2);
            text.push_str(&format!("(assert {truth})\n"));
            let mut fixed = String::from("(assert (and true");
            for name in ["a", "b", "c", "d"] {
                fixed.push_str(&format!(" (= {name} (_ bv{} {w}))", make.roll(1 << w.min(5))));
            }
            for name in ["e", "f"] {
                fixed.push_str(&format!(" (= {name} (_ bv{} {half}))", make.roll(1 << half.min(5))));
            }
            fixed.push_str("))\n");
            z3.reset().unwrap();
            z3.send(&text).unwrap();
            let alone = z3.own.check(&text, 300_000);
            let Some(tried) = z3.own.check_with(&text, &fixed, 300_000) else { continue };
            let told = z3.own.told(&["a".to_owned()]);
            assert_eq!(told.is_some(), tried, "seed {seed}");
            let after = z3.own.check(&text, 300_000);
            assert_eq!(alone, after, "seed {seed}: what was tried is still believed\n{text}{fixed}");
            z3.send(&fixed).unwrap();
            let said = z3.ask(&meter, LADDER[0].0, 2_000_000).unwrap();
            assert_ne!(said, if tried { Verdict::Unsat } else { Verdict::Sat }, "seed {seed}: {tried} without z3\n{text}{fixed}");
            (holds, fails) = (holds + u64::from(tried), fails + u64::from(!tried));
        }
        assert!(holds * 10 > count && fails * 10 > count, "too few to mean anything: {holds} hold and {fails} do not, of {count}");
    }

    #[test]
    fn trace_stats_formats_all_six_buckets_and_resets() {
        let stats = TraceStats::default();
        stats.local_hit.record(12, Duration::from_millis(3));
        stats.local_miss.record(4, Duration::from_millis(1));
        stats.z3_query.record(250, Duration::from_millis(15));
        stats.z3_model.record(80, Duration::from_millis(5));
        stats.core_local.record(6, Duration::from_millis(2));
        stats.core_z3.record(40, Duration::from_millis(7));
        let line = stats.format();
        assert!(line.contains("solver work summary"), "{line}");
        for expected in [
            "local_hit=1 (12 units, 3.0 ms)",
            "local_miss=1 (4 units, 1.0 ms)",
            "z3_query=1 (250 units, 15.0 ms)",
            "z3_model=1 (80 units, 5.0 ms)",
            "core_local=1 (6 units, 2.0 ms)",
            "core_z3=1 (40 units, 7.0 ms)",
        ] {
            assert!(line.contains(expected), "{line}");
        }
        stats.reset();
        let cleared = stats.format();
        assert!(cleared.contains("local_hit=0 (0 units, 0.0 ms)"), "{cleared}");
        assert!(cleared.contains("core_z3=0 (0 units, 0.0 ms)"), "{cleared}");
    }
}
