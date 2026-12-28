//! One incremental Z3 process with a strict line protocol: anything but an exact verdict is a
//! failure. Searches are limited in units of work, which Z3 counts alike on every machine.

mod whole;

use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

/// Each way to answer a query and the work it may take, cheapest first. The incremental solver
/// settles most queries at once. The integers settle orders and sums of words, which stall every
/// other solver at 64 bits. Bit-blasting settles the order facts over 64-bit words that stall
/// it, and the last solver those that stall bit-blasting or need arrays.
const LADDER: [(&str, u64); 5] = [
    ("(check-sat)", 300_000),
    (INTEGERS, 1_000_000),
    (BIT_BLAST, 3_000_000),
    (SMT, 3_000_000),
    (BIT_BLAST, 12_000_000),
];
/// The same for a division of long words by one that is not a number, which has too many bits to
/// blast.
const DIVIDING: [(&str, u64); 3] = [
    (INTEGERS, 1_000_000),
    ("(check-sat-using smt)", 3_000_000),
    ("(check-sat)", 1_000_000),
];
/// The same for a question put to z3 by itself, for which it simplifies the whole problem first.
/// The first [`SHORT`] are cheap.
const ALONE: [(&str, u64); 6] = [
    ("(check-sat)", 100_000),
    (BIT_BLAST, 3_000_000),
    (SPLIT, 1_000_000),
    ("(check-sat)", 12_000_000),
    (SPLIT, 6_000_000),
    (BIT_BLAST, 12_000_000),
];
/// The same for whether many guesses hold at once.
const MANY: [(&str, u64); 3] = [(SMT, 400_000), (SMT, 3_000_000), (BIT_BLAST, 3_000_000)];
const SHORT: usize = 3;
/// Goes through the cases of a few clauses, and simplifies each case.
const SPLIT: &str = "(check-sat-using (then simplify propagate-values solve-eqs (repeat (then split-clause simplify propagate-values solve-eqs) 4) smt))";
const SMT: &str = "(check-sat-using smt)";
const BIT_BLAST: &str =
    "(check-sat-using (then simplify propagate-values solve-eqs simplify bit-blast sat))";
const INTEGERS: &str = "integers";
/// What it may take to try a model of the integers on the words.
const TRIAL: u64 = 300_000;
/// A hang guard, far beyond what the work limit allows on a slow machine. Only [`Halt::Clock`]
/// may come of it, never a verdict.
pub const GUARD: Duration = Duration::from_secs(900);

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
                "undecided: time ran out on this machine after {} minutes, before the search spent its work. A faster or less busy machine may decide it",
                GUARD.as_secs() / 60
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
    limit: u64,
    spent: AtomicU64,
    guard: Instant,
}

impl Meter {
    pub fn new(limit: u64, guard: Instant) -> Self {
        Meter {
            limit,
            spent: AtomicU64::new(0),
            guard,
        }
    }

    pub fn charge(&self, work: u64) -> Result<(), Halt> {
        if Instant::now() > self.guard {
            return Err(Halt::Clock);
        }
        if self.spent.fetch_add(work, Relaxed) + work > self.limit {
            Err(Halt::Work)
        } else {
            Ok(())
        }
    }

    pub fn guard(&self) -> Instant {
        self.guard
    }

    pub fn spent(&self) -> u64 {
        self.spent.load(Relaxed).min(self.limit)
    }
}

pub struct Solver {
    child: Child,
    input: Option<ChildStdin>,
    lines: Receiver<String>,
    guard: Instant,
    /// Z3's running count of work.
    counted: u64,
    written: u64,
    /// The command that settled the last query.
    answered: &'static str,
    /// Every command since the last reset.
    script: String,
    /// The solver that reads the same queries over integers.
    integers: Option<Box<Solver>>,
    /// Whether the last model stands in a scope of its own.
    fixed: bool,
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
}

impl Solver {
    pub fn start(guard: Instant) -> Result<Self, Halt> {
        let mut child = Command::new("z3")
            .args([
                "-in",
                "-smt2",
                &format!("-T:{}", GUARD.as_secs()),
                "-memory:1500",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot run `z3`: {e}. Install it and put it on PATH"))?;
        let input = child.stdin.take();
        let output = BufReader::new(
            child
                .stdout
                .take()
                .ok_or_else(|| "z3 has no stdout".to_owned())?,
        );
        let (answers, lines) = channel();
        std::thread::spawn(move || {
            for line in output.lines().map_while(Result::ok) {
                if answers.send(line.trim().to_owned()).is_err() {
                    break;
                }
            }
        });
        Ok(Solver {
            child,
            input,
            lines,
            guard,
            counted: 0,
            written: 0,
            answered: "",
            script: String::new(),
            integers: None,
            fixed: false,
        })
    }

    /// Whether the `z3` on PATH answers as this protocol needs.
    pub fn probe(guard: Instant) -> Result<(), Halt> {
        let mut solver = Solver::start(guard)?;
        solver.send("(set-option :rlimit 1000)\n(check-sat)\n(get-info :rlimit)\n")?;
        solver.flush()?;
        solver.input = None;
        match solver.line()?.as_str() {
            "sat" => solver.count().map(drop),
            other => Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
        }
    }

    /// Forgets everything asserted and learned, so the next answers do not depend on earlier ones.
    pub fn reset(&mut self) -> Result<(), Halt> {
        self.fixed = false;
        self.send("(reset)\n(get-info :rlimit)\n")?;
        self.script.clear();
        self.flush()?;
        self.counted = self.count()?;
        Ok(())
    }

    pub fn send(&mut self, text: &str) -> Result<(), Halt> {
        if std::mem::take(&mut self.fixed) {
            self.write("(pop)\n")?;
        }
        self.script.push_str(text);
        self.write(text)
    }

    /// Sends what is no part of the query.
    fn write(&mut self, text: &str) -> Result<(), Halt> {
        self.written += text.len() as u64;
        let input = self
            .input
            .as_mut()
            .ok_or_else(|| "z3 has no stdin".to_owned())?;
        input
            .write_all(text.as_bytes())
            .map_err(|e| self.stopped(&e.to_string()))
    }

    fn flush(&mut self) -> Result<(), Halt> {
        let input = self
            .input
            .as_mut()
            .ok_or_else(|| "z3 has no stdin".to_owned())?;
        input.flush().map_err(|e| self.stopped(&e.to_string()))
    }

    fn stopped(&self, why: &str) -> Halt {
        if Instant::now() > self.guard {
            Halt::Clock
        } else {
            Halt::Failed(format!("z3 stopped: {why}"))
        }
    }

    fn line(&mut self) -> Result<String, Halt> {
        let left = self.guard.saturating_duration_since(Instant::now());
        self.lines.recv_timeout(left).map_err(|e| match e {
            RecvTimeoutError::Timeout => Halt::Clock,
            RecvTimeoutError::Disconnected => self.stopped("no answer"),
        })
    }

    fn count(&mut self) -> Result<u64, Halt> {
        let line = self.line()?;
        let count = line
            .strip_prefix("(:rlimit ")
            .and_then(|l| l.strip_suffix(')'))
            .and_then(|n| n.trim().parse().ok());
        count.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))
    }

    /// The numbers `n` of the assertions named `h{n}` that the last answer, `unsat`, rests on. None
    /// if it came from a tactic that does not say.
    pub fn core(&mut self) -> Result<Option<Vec<usize>>, Halt> {
        if self.answered == INTEGERS {
            return self.integers.as_mut().map_or(Ok(None), |z3| z3.core());
        }
        if self.answered != LADDER[0].0 {
            return Ok(None);
        }
        self.write("(get-unsat-core)\n")?;
        self.flush()?;
        let line = self.line()?;
        let names = line.strip_prefix('(').and_then(|l| l.strip_suffix(')'));
        let names = names.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))?;
        Ok(names
            .split_whitespace()
            .map(|n| n.strip_prefix('h').and_then(|n| n.parse().ok()))
            .collect())
    }

    pub fn check(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        let divides = self.script.contains("(bvurem ")
            && whole::read(&self.script).is_some_and(|w| w.divides);
        self.climb(if divides { &DIVIDING } else { &LADDER }, meter)
    }

    /// Like [`Self::check`], where nothing was pushed since the last reset.
    pub fn check_alone(&mut self, effort: Ask, meter: &Meter) -> Result<Verdict, Halt> {
        self.climb(
            match effort {
                Ask::Glance => &ALONE[..1],
                Ask::Short => &ALONE[..SHORT],
                Ask::Full => &ALONE,
                Ask::Many => &MANY,
            },
            meter,
        )
    }

    fn climb(&mut self, ladder: &[(&'static str, u64)], meter: &Meter) -> Result<Verdict, Halt> {
        meter.charge(std::mem::take(&mut self.written))?;
        for &(command, most) in ladder {
            let verdict = if command == INTEGERS {
                self.integers(meter, most)?
            } else {
                self.ask(meter, command, most)?
            };
            if verdict != Verdict::Unknown {
                self.answered = command;
                return Ok(verdict);
            }
        }
        self.send("(set-option :rlimit 0)\n")?;
        Ok(Verdict::Unknown)
    }

    fn ask(&mut self, meter: &Meter, command: &str, most: u64) -> Result<Verdict, Halt> {
        self.write(&format!(
            "(set-option :rlimit {most})\n{command}\n(set-option :rlimit 0)\n(get-info :rlimit)\n"
        ))?;
        self.flush()?;
        let verdict = match self.line()?.as_str() {
            "sat" => Verdict::Sat,
            "unsat" => Verdict::Unsat,
            "unknown" => Verdict::Unknown,
            gave_up if gave_up.starts_with("(error \"tactic failed") => Verdict::Unknown,
            other => return Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
        };
        let before = self.counted;
        self.counted = self.count()?;
        meter.charge(self.counted.saturating_sub(before))?;
        Ok(verdict)
    }

    /// Asks about the integers. Their model counts only once the words agree to it.
    fn integers(&mut self, meter: &Meter, most: u64) -> Result<Verdict, Halt> {
        let Some(whole) = whole::read(&self.script) else {
            return Ok(Verdict::Unknown);
        };
        let mut z3 = match self.integers.take() {
            Some(z3) => z3,
            None => Box::new(Solver::start(self.guard)?),
        };
        z3.reset()?;
        z3.write(&whole.script)?;
        meter.charge(std::mem::take(&mut z3.written))?;
        let verdict = z3.ask(meter, LADDER[0].0, most)?;
        z3.answered = LADDER[0].0;
        let values = if verdict == Verdict::Sat {
            z3.values(
                &whole
                    .words
                    .iter()
                    .map(|w| w.whole.clone())
                    .collect::<Vec<_>>(),
            )?
        } else {
            Vec::new()
        };
        self.integers = Some(z3);
        if verdict != Verdict::Sat {
            return Ok(verdict);
        }
        let Some(all) = whole
            .words
            .iter()
            .zip(&values)
            .map(|(w, v)| w.is(v))
            .collect::<Option<Vec<String>>>()
        else {
            return Ok(Verdict::Unknown);
        };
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

    /// The value of each term in the last model, as Z3 writes it.
    pub fn values(&mut self, terms: &[String]) -> Result<Vec<String>, Halt> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        self.write(&format!(
            "(get-value ({}))\n(echo \"end\")\n",
            terms.join(" ")
        ))?;
        self.flush()?;
        let mut text = String::new();
        loop {
            let line = self.line()?;
            if line == "end" {
                break;
            }
            text.push_str(&line);
            text.push(' ');
        }
        let out: Vec<String> = pairs(&text).into_iter().collect();
        if out.len() == terms.len() {
            Ok(out)
        } else {
            Err(Halt::Failed(format!("unexpected z3 model: {text}")))
        }
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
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
    text.strip_prefix("#b")
        .and_then(|bits| u64::from_str_radix(bits, 2).ok())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_read_from_nested_answers() {
        let text = "((v1 #x0a) ((select v2 #x00) true) (v3 ((as const (Array A B)) #b1)))";
        assert_eq!(
            pairs(text),
            ["#x0a", "true", "((as const (Array A B)) #b1)"]
        );
        assert_eq!(number("#x0a"), Some(10));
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
        assert_eq!(
            Meter::new(9, Instant::now() - Duration::from_secs(1)).charge(1),
            Err(Halt::Clock)
        );
        assert!(
            Halt::Clock.to_string().starts_with("undecided: ")
                && Halt::Work.to_string().starts_with("cannot prove: ")
        );
    }

    /// Random formulas over words of one width, half that width, and arrays.
    struct Maker {
        dice: u64,
        width: u64,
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
            match if deep == 0 {
                self.roll(4)
            } else {
                4 + self.roll(16)
            } {
                0 => {
                    let most = u64::MAX >> (64 - w);
                    let any = self.roll(u64::MAX) & most;
                    let n = [0, 1, 2, 3, most, most / 2, most / 2 + 1, any][self.roll(8) as usize]
                        & most;
                    format!("(_ bv{n} {w})")
                }
                1 if !half => format!(
                    "(select {} {})",
                    self.of(&["m", "k", "g"]),
                    self.of(&["a", "b"])
                ),
                1..=3 if half => self.of(&["e", "f"]).to_owned(),
                1..=3 => self.of(&["a", "b", "c", "d"]).to_owned(),
                4..=13 => {
                    let op = self.of(&[
                        "bvadd", "bvadd", "bvadd", "bvsub", "bvsub", "bvmul", "bvand", "bvor",
                        "bvxor", "bvshl", "bvlshr", "bvurem", "bvudiv", "bvsdiv", "bvsrem",
                    ]);
                    format!(
                        "({op} {} {})",
                        self.word(half, deep - 1),
                        self.word(half, deep - 1)
                    )
                }
                14..=16 => format!(
                    "(ite {} {} {})",
                    self.truth(deep - 1),
                    self.word(half, deep - 1),
                    self.word(half, deep - 1)
                ),
                _ if half => format!(
                    "((_ extract {} 0) {})",
                    part - 1,
                    self.word(false, deep - 1)
                ),
                17 => format!(
                    "(select {} {})",
                    self.array(deep),
                    self.word(false, deep - 1)
                ),
                _ => format!(
                    "((_ {} {part}) {})",
                    self.of(&["zero_extend", "sign_extend"]),
                    self.word(true, deep - 1)
                ),
            }
        }

        fn array(&mut self, deep: u32) -> String {
            if deep == 0 || self.roll(5) < 2 {
                return self.of(&["m", "k"]).to_owned();
            }
            format!(
                "(store {} {} {})",
                self.array(deep - 1),
                self.word(false, deep - 1),
                self.word(false, deep - 1)
            )
        }

        fn truth(&mut self, deep: u32) -> String {
            match if deep == 0 { 0 } else { self.roll(10) } {
                0..=5 => {
                    let (op, half) = (
                        self.of(&["=", "bvult", "bvule", "bvult", "bvule", "bvslt", "bvsle"]),
                        self.roll(4) == 0,
                    );
                    format!("({op} {} {})", self.word(half, deep), self.word(half, deep))
                }
                6 => format!("(= {} {})", self.array(deep), self.array(deep)),
                7 => format!("(not {})", self.truth(deep - 1)),
                _ => format!(
                    "({} {} {})",
                    self.of(&["and", "or", "=>"]),
                    self.truth(deep - 1),
                    self.truth(deep - 1)
                ),
            }
        }
    }

    /// `DANGER_SOUNDNESS_WORDS` and `DANGER_SOUNDNESS_SEED` widen the search.
    #[test]
    fn the_integers_never_rule_out_what_the_words_allow() {
        let setting =
            |name: &str, default: u64| std::env::var(name).map_or(default, |v| v.parse().unwrap());
        let _alone = super::super::alone();
        let mut meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
        let Ok(mut z3) = Solver::start(meter.guard()) else {
            return;
        };
        let count = setting("DANGER_SOUNDNESS_WORDS", 300);
        let (mut sat, mut unsat) = (0, 0);
        for seed in
            setting("DANGER_SOUNDNESS_SEED", 4000)..setting("DANGER_SOUNDNESS_SEED", 4000) + count
        {
            if seed % 200 == 0 {
                meter = Meter::new(u64::MAX / 2, Instant::now() + GUARD);
                z3 = Solver::start(meter.guard()).unwrap();
            }
            let mut make = Maker {
                dice: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
                width: 0,
            };
            make.width = [4, 6, 8, 16, 64][make.roll(5) as usize];
            let (w, half) = (make.width, make.width / 2);
            let mut text = String::new();
            for name in ["a", "b", "c", "d"] {
                text.push_str(&format!("(declare-const {name} (_ BitVec {w}))\n"));
            }
            text.push_str(&format!(
                "(declare-const e (_ BitVec {half}))\n(declare-const f (_ BitVec {half}))\n"
            ));
            for name in ["m", "k"] {
                text.push_str(&format!(
                    "(declare-const {name} (Array (_ BitVec {w}) (_ BitVec {w})))\n"
                ));
            }
            text.push_str(&format!("(define-fun g () (Array (_ BitVec {w}) (_ BitVec {w})) (lambda ((b (_ BitVec {w}))) {}))\n", make.word(false, 1).replace("(select g ", "(select m ")));
            for _ in 0..2 + make.roll(7) {
                let deep = 1 + make.roll(2) as u32;
                text.push_str(&format!("(assert {})\n", make.truth(deep)));
            }
            z3.reset().unwrap();
            z3.send(&text).unwrap();
            let whole = z3.integers(&meter, 200_000).unwrap();
            z3.send("").unwrap();
            let words = z3.ask(&meter, LADDER[0].0, 2_000_000).unwrap();
            assert!(
                !matches!(
                    (whole, words),
                    (Verdict::Sat, Verdict::Unsat) | (Verdict::Unsat, Verdict::Sat)
                ),
                "seed {seed}: {whole:?} over integers, {words:?} over words\n{text}"
            );
            sat += u64::from(whole == Verdict::Sat);
            unsat += u64::from(whole == Verdict::Unsat && words == Verdict::Unsat);
        }
        println!("words: {count} formulas, {sat} with a model of the integers, {unsat} without one, as the words agree");
        assert!(
            sat * 10 > count && unsat * 20 > count,
            "too few to mean anything: {sat}, {unsat} of {count}"
        );
    }
}
