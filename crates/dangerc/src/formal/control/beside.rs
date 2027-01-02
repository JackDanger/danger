//! The claims that every program makes, without a declaration: no panic, no overflow, no deadlock
//! and no leak. One induction proves them together with the declared claims, and starts from the
//! facts that proved those.

use std::collections::{BTreeMap, BTreeSet};

use danger_rt::claims;

use super::super::claims::Subject;
use super::super::{Arithmetic, Certificate, Engine, Finding, MemoryOrder, ParamScope};
use super::eval::Kind;
use super::infer::{self, Gap, Id, Overflow, Plan, Say, Source};
use super::saved::{Fact, Seeds};
use super::shared::{Pumped, Turn};
use super::solver::{scale, Halt, Meter, Tiring, SPENT};
use super::steps::{self, Setup};
use super::term::Terms;
use super::pure::Decided;
use super::saved::{command, ByClaim};
use super::{elsewhere, other_model, Attempts, Fate, Job, UPGRADE};
use crate::ast::Program;

/// The share of the budget for these claims.
const SHARE: u64 = 4;
/// The most work of a search for what these claims need, as a multiple of what proved the declared ones, and the least
/// that it has. The first attempt with guesses takes half. Of the examples, those that prove something take nine times
/// as much as the declared claims, or a quarter of the least. One that fails spends all it has, so a search for what easy
/// claims do not lead to ends soon.
const AS_HARD: u64 = 20;
const AT_LEAST: u64 = 80_000_000;
/// What a search has to cost for a file to say what it found, so that a check need not repeat it.
const COSTLY: u64 = 10_000_000;
/// The same where a program has messages or sets.
const WIDE: u64 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum About {
    /// A declared claim, by its number.
    Goal(usize),
    Every(Id),
}

const EVERY: [Id; 3] = [Id::Panic, Id::Overflow, Id::Deadlock];

/// What an attempt found of a claim.
#[derive(Clone, Debug)]
pub(super) struct Answer {
    about: About,
    proof: Result<Covers, Gap>,
    /// A run at other params than the model's shows the gap.
    elsewhere: bool,
}

impl Answer {
    /// Says why it leaves a claim open, for a trace.
    pub(super) fn told(&self) {
        if let (About::Every(id), Err(gap)) = (self.about, &self.proof) {
            eprintln!("danger prove: open: `{}`{}: {}", kind(id).slug(), gap.line.map(|l| format!(" at line {l}")).unwrap_or_default(), gap.reason);
        }
    }
}

/// The runs that a proof covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Covers {
    /// The params held at the model's value.
    held: Vec<String>,
    /// Constraints on the params.
    assumed: Vec<String>,
    /// Limits on the params that the model's values meet.
    bounds: Vec<String>,
    /// The built-in claims it takes for granted.
    given: Vec<Id>,
}

impl Covers {
    fn within(&self, other: &Covers) -> bool {
        let less = |a: &[String], b: &[String]| a.iter().all(|x| b.contains(x));
        less(&other.held, &self.held)
            && less(&other.assumed, &self.assumed)
            && less(&other.bounds, &self.bounds)
            && other.given.iter().all(|g| self.given.contains(g))
    }
}

/// Every answer worth reporting: each proof that covers a run no other does, or else why there is
/// none.
#[derive(Clone, Default)]
pub(super) struct Answers(BTreeMap<About, Vec<Answer>>);

impl Answers {
    pub(super) fn add(&mut self, new: Vec<Answer>) {
        for answer in new {
            let known = self.0.entry(answer.about).or_default();
            match &answer.proof {
                Ok(covers) => {
                    if known.iter().any(|k| k.proof.as_ref().is_ok_and(|k| covers.within(k))) {
                        continue;
                    }
                    known.retain(|k| k.proof.as_ref().is_ok_and(|k| !k.within(covers)));
                    known.push(answer);
                }
                Err(gap) => {
                    let open = known.iter().all(|k| k.proof.as_ref().is_err_and(|k| !k.real));
                    if known.is_empty() || (gap.real && open) {
                        *known = vec![answer];
                    }
                }
            }
        }
    }

    /// A claim that reads only params is judged by itself, but the explorer evaluates it at every state,
    /// so one that may panic or overflow there leaves that claim of the program open.
    fn lacks(&mut self, decided: &[Decided<'_>]) {
        for (id, gap, elsewhere) in decided.iter().flat_map(|d| &d.gaps) {
            let known = self.0.entry(About::Every(*id)).or_default();
            if !known.iter().any(|a| a.proof.as_ref().is_err_and(|g| g.real || !gap.real)) {
                *known = vec![Answer { about: About::Every(*id), proof: Err(gap.clone()), elsewhere: *elsewhere }];
            }
        }
    }

    fn of(&self, id: Id) -> &[Answer] {
        self.0.get(&About::Every(id)).map_or(&[], Vec::as_slice)
    }

    /// Whether both prove the same, for the same runs.
    fn same(&self, other: &Answers) -> bool {
        let within = |a: &Answers, b: &Answers| {
            a.0.iter().all(|(about, known)| {
                let there = b.0.get(about).map_or(&[][..], Vec::as_slice);
                known.iter().filter_map(|k| k.proof.as_ref().ok()).all(|k| there.iter().any(|t| t.proof.as_ref().is_ok_and(|t| k.within(t))))
            })
        };
        within(self, other) && within(other, self)
    }

    /// The claims that no proof and no run settles.
    fn wanting(&self) -> BTreeSet<Id> {
        let open = |a: &Answer| a.proof.as_ref().is_err_and(|gap| !gap.real && !gap.sure);
        EVERY.into_iter().filter(|id| !self.of(*id).is_empty() && self.of(*id).iter().all(open)).collect()
    }

    /// The claims without a proof that holds no param but `pinned`, each with those that a proof of it
    /// holds, or none if there is no proof.
    fn short(&self, pinned: &[String]) -> Vec<(Id, Vec<String>)> {
        let mut out = Vec::new();
        for id in EVERY {
            let known = self.of(id);
            let proofs = || known.iter().filter_map(|a| a.proof.as_ref().ok());
            if known.is_empty() || known.iter().any(|a| a.proof.as_ref().is_err_and(|gap| gap.real || gap.sure)) || proofs().any(|c| c.held.iter().all(|p| pinned.contains(p))) {
                continue;
            }
            out.push((id, proofs().map(|c| c.held.clone()).min_by_key(Vec::len).unwrap_or_default()));
        }
        out
    }

    /// Whether all that no proof settles is what the prover cannot read, where another attempt from the same
    /// facts finds no more.
    fn unread(&self) -> bool {
        !self.0.is_empty() && self.wanting().into_iter().all(|id| self.of(id).iter().all(|a| a.proof.as_ref().is_err_and(|gap| gap.kind == Some(Kind::Unread))))
    }

    /// Whether another attempt could add nothing worth its work. With `limited` counters no proof
    /// covers every number of processes.
    fn finished(&self, limited: bool) -> bool {
        self.covered(&[], limited)
    }

    /// Whether every built-in claim already has a proof covering at least `pinned` (or a real
    /// counterexample).
    fn covered(&self, pinned: &[String], limited: bool) -> bool {
        EVERY.into_iter().all(|id| self.covers(id, pinned, limited))
    }

    fn covers(&self, id: Id, pinned: &[String], limited: bool) -> bool {
        self.of(id).iter().any(|a| match &a.proof {
            Ok(covers) => {
                covers.held.iter().all(|p| pinned.contains(p))
                    && covers.given.is_empty()
                    && (limited || (covers.assumed.is_empty() && covers.bounds.is_empty()))
            }
            Err(gap) => gap.real || gap.sure,
        })
    }

    /// Whether a proof that holds no param but `pinned` shows that nothing overflows.
    fn rules_out_overflow(&self, pinned: &[String]) -> bool {
        self.of(Id::Overflow).iter().any(|a| a.proof.as_ref().is_ok_and(|c| c.held.iter().all(|p| pinned.contains(p))))
    }

    fn overflows(&self) -> bool {
        self.of(Id::Overflow).iter().any(|a| a.proof.as_ref().is_err_and(|gap| gap.real))
    }
}

/// The claims that an attempt proved, and the built-in ones that it did not. Facts, claims and the
/// absence of a panic or overflow hold at a step together, so one proof carries them all. What it
/// leaves open is `given` to the rest.
pub(super) fn answers(program: &Program, goals: usize, system: &steps::System<'_>, outcome: &infer::Outcome, overflow: Overflow) -> Vec<Answer> {
    if outcome.builtins.is_empty() {
        return Vec::new();
    }
    let free = |name: &str| system.params.iter().any(|(n, _, _)| n == name);
    let covers = |id: Option<Id>| {
        let used = [(Id::Overflow, Kind::Overflow, overflow == Overflow::Excluded), (Id::Panic, Kind::Panic, true)];
        let open = |kind: Kind| outcome.open.iter().any(|(_, k)| *k == kind);
        Covers {
            held: program.params.iter().map(|p| p.name.clone()).filter(|n| !free(n)).collect(),
            assumed: system.assumed.clone(),
            bounds: system.bounds.clone(),
            given: used.into_iter().filter(|(other, kind, used)| *used && Some(*other) != id && open(*kind)).map(|(other, ..)| other).collect(),
        }
    };
    let goals = (0..goals).filter(|g| !outcome.failures.contains_key(g));
    let goals = goals.map(|g| Answer { about: About::Goal(g), proof: Ok(covers(None)), elsewhere: false });
    let every = outcome.builtins.iter().map(|b| Answer {
        about: About::Every(b.id),
        proof: match b.gaps.first() {
            Some(gap) => Err(gap.clone()),
            None if b.trivial => Ok(Covers { given: Vec::new(), bounds: Vec::new(), ..covers(None) }),
            None => Ok(covers(Some(b.id))),
        },
        elsewhere: b.gaps.first().is_some_and(|gap| gap.real && elsewhere(system, &gap.values)),
    });
    goals.chain(every).collect()
}

/// The plain guesses that a [`Source::Sifted`] attempt proved, by the params held. None if it ended early.
type Sifted = BTreeMap<Vec<String>, Option<Vec<super::facts::Fact>>>;

/// Whether an attempt at all claims leaves nothing open but overflows. Then [`turns`] starts no other from the plain guesses.
pub(super) fn is_settled_but_for_overflows((held, tried): &(Vec<String>, super::Tried)) -> bool {
    let mut found = Answers::default();
    found.add(tried.answers.clone());
    [Id::Panic, Id::Deadlock].into_iter().all(|id| found.covers(id, held, true))
}

/// The same as [`turns`]. With `before` the claims are asked once more, now that messages keep their order, and
/// what held without that holds still. That only counts if it rules out more, and what rules out an overflow need
/// not go on past one.
/// In a program without mailboxes an attempt keeps about one core busy, so a search looks at the
/// sizes of the model meanwhile, which are up next if the claims hold for no others.
fn beside(all: &mut Attempts<'_, '_>, seeds: Option<&Seeds>, before: Option<&Sifted>) -> Result<(Answers, Sifted), Halt> {
    let mailboxes = all.job.program.procs.iter().any(|p| p.mailbox.is_some());
    if all.job.reduce.is_none() || mailboxes || all.pins.params.is_empty() || seeds.is_some_and(|s| !s.held.is_empty()) {
        return turns(all, seeds, None, before);
    }
    let pins = all.pins.params.clone();
    super::meanwhile(all, |all| turns(all, seeds, None, before), |mut own| drop(turns(&mut own, seeds, Some(&pins), before)))
}

/// Proves the built-in claims, with witnesses that say which process another waits for.
///
/// Wrapping comes first: such a proof rests on nothing. With narrow counters it covers only so many
/// processes, so there a proof that nothing overflows comes before it. Where an overflow is
/// reachable, a proof up to it could never be settled, so none is tried.
///
/// With `ahead` only the attempts with guesses that hold these params are made.
fn turns(all: &mut Attempts<'_, '_>, seeds: Option<&Seeds>, ahead: Option<&[String]>, before: Option<&Sifted>) -> Result<(Answers, Sifted), Halt> {
    let mut found = Answers::default();
    let Job { program, selected, budget, .. } = *all.job;
    all.left = budget / SHARE;
    let pins = all.pins.params.clone();
    let held: Vec<String> = seeds
        .into_iter()
        .flat_map(|s| &s.held)
        .filter(|h| program.params.iter().any(|p| p.name == **h))
        .cloned()
        .collect();
    macro_rules! build {
        ($pinned:expr, $witnesses:expr, $terms:expr) => {
            steps::build(
                &Setup {
                    program,
                    selected,
                    unlimited: false,
                    pinned: $pinned,
                    offsets: &all.offsets,
                    witnesses: $witnesses,
                    promise: None,
                    asked: &[],
                    most: None,
                    facts: Vec::new(),
                    ordered: all.ordered,
                },
                $terms,
            )
        };
    }
    let meter = Meter::new(all.left / 4, all.guard);
    let probe_pin = if !held.is_empty() { held.as_slice() } else { &[] };
    let mut terms = Terms::default();
    let system = match build!(probe_pin, false, &mut terms) {
        Ok(system) => system,
        Err(_) if !pins.is_empty() && probe_pin != pins.as_slice() => {
            terms = Terms::default();
            build!(&pins, false, &mut terms)?
        }
        Err(refusal) => return Err(refusal.into()),
    };
    let partial = system.partial();
    if partial {
        all.left = budget / WIDE;
    }
    let weak_count = system.world.weak.len();
    let mut pumped_res = pumped(all, probe_pin, &system, terms, &meter, false);
    if matches!(pumped_res, Ok(None)) && weak_count > 0 {
        let mut sc_terms = Terms::default();
        macro_rules! build_sc_for {
            ($pinned:expr, $terms:expr) => {
                steps::build_sc(
                    &Setup {
                        program,
                        selected,
                        unlimited: false,
                        pinned: $pinned,
                        offsets: &all.offsets,
                        witnesses: false,
                        promise: None,
                        asked: &[],
                        most: None,
                        facts: Vec::new(),
                        ordered: false,
                    },
                    $terms,
                )
            };
        }
        let (sc_pin, sc_system) = match build_sc_for!(probe_pin, &mut sc_terms) {
            Ok(system) => (probe_pin, Ok(system)),
            Err(_) if !pins.is_empty() && probe_pin != pins.as_slice() => {
                sc_terms = Terms::default();
                (pins.as_slice(), build_sc_for!(&pins, &mut sc_terms))
            }
            Err(refusal) => (probe_pin, Err(refusal)),
        };
        if let Ok(sc_system) = sc_system {
            if sc_system.world.weak.len() < weak_count {
                pumped_res = pumped(all, sc_pin, &sc_system, sc_terms, &meter, true);
            }
        }
    }
    match pumped_res {
        Ok(Some(gap)) => found.add(vec![Answer { about: About::Every(Id::Overflow), proof: Err(gap), elsewhere: false }]),
        Ok(None) | Err(Halt::Work) => {}
        Err(halt) => return Err(halt),
    }
    let narrow = {
        let mut terms = Terms::default();
        let system = match build!(probe_pin, true, &mut terms) {
            Ok(system) => system,
            Err(_) if !pins.is_empty() && probe_pin != pins.as_slice() => {
                terms = Terms::default();
                build!(&pins, true, &mut terms)?
            }
            Err(refusal) => return Err(refusal.into()),
        };
        system.witnesses.narrow(&system.world, &terms, &system.state)
    };
    all.left -= meter.spent();
    let most = narrow.map(|w| if found.overflows() { 1 << w } else { (1 << w) - 1 });
    let none: &[String] = &[];
    let mut contexts: Vec<&[String]> = Vec::new();
    if !held.is_empty() {
        contexts.push(&held);
    } else {
        contexts.push(none);
    }
    if !pins.is_empty() && !contexts.contains(&pins.as_slice()) {
        contexts.push(&pins);
    }
    // Where the declared claims hold only up to an overflow, they need no proof in an attempt that ends there too.
    let until: Vec<&[String]> = contexts.iter().copied().filter(|c| all.only_until(c)).collect();
    let overflows = |c: &[String]| if narrow.is_some() || until.contains(&c) { [Overflow::Excluded, Overflow::Wraps] } else { [Overflow::Wraps, Overflow::Excluded] };
    let plan: Vec<(&[String], Overflow)> = contexts.iter().flat_map(|c| overflows(c).into_iter().map(move |o| (*c, o))).filter(|(_, o)| before.is_none() || found.overflows() || *o == Overflow::Excluded).collect();
    // Where the attempt up to an overflow comes first, it is often the only one.
    let shared = narrow.is_none() && until.is_empty() && program.procs.iter().any(|p| p.mailbox.is_some());
    let mut spent = false;
    let mut sifted: Sifted = before.cloned().unwrap_or_default();
    let mut witnessed: BTreeMap<(Vec<String>, bool), Vec<super::facts::Fact>> = BTreeMap::new();
    let mut last = Err(Halt::Failed(SPENT.into()));
    // A proof that is to be saved first shows whether it needs them.
    let given = seeds.filter(|s| all.job.reduce.is_none() && !s.beside.is_empty()).map(|s| s.with(&s.beside));
    let seeds = given.as_ref().or(seeds);
    let mut lost: BTreeSet<String> = given.iter().flat_map(|s| s.beside.values()).flatten().map(|f| f.text.clone()).collect();
    // Fast pass: try proving built-in claims directly from proved invariants/lemmas + saved `.proof`
    // facts before burning budget on `plain::guesses` in `Source::Witnessed`.
    let only_builtins = !all.goals.is_empty()
        && all.goals.iter().any(|g| g.given)
        && all.goals.iter().all(|g| g.given || g.name == "__dg_only");
    let mut tried_unlimited: BTreeSet<&[String]> = BTreeSet::new();
    let has_known = !all.goals.is_empty() || !all.helpers.is_empty() || seeds.is_some_and(|s| !s.facts.is_empty());
    if has_known && ahead.is_none() {
        for (turn, &(pinned, overflow)) in plan.iter().enumerate() {
            let ok_limited = (narrow.is_some() && turn > 1) || (narrow.is_none() && (all.bounded(seeds) || tried_unlimited.contains(pinned)));
            if found.covered(pinned, ok_limited)
                || (overflow == Overflow::Excluded && (found.overflows() || (partial && found.rules_out_overflow(pinned))))
            {
                continue;
            }
            if overflow == Overflow::Wraps && until.contains(&pinned) && found.unread() {
                continue;
            }
            let checked_share = if all.job.spec || only_builtins { all.left * 3 / 4 } else { all.left / 4 };
            let meter = Meter::new(checked_share, all.guard);
            // Another turn proves what the file says to hold only there.
            let there = |unless: &Vec<String>, c: &[String]| unless.iter().all(|p| c.contains(p));
            let later = seeds.filter(|_| all.job.reduce.is_none()).and_then(|s| s.open.get(kind(Id::Deadlock).slug())).is_some_and(|u| !there(u, pinned) && contexts.iter().any(|c| there(u, c)));
            // The lock ranks of S6 settle `deadlock` for every size, so no attempt asks it again.
            let ranked = crate::discipline::ranked(all.job.program).is_ok();
            let asked = EVERY.into_iter().filter(|id| !((later || all.job.spec || ranked) && *id == Id::Deadlock)).collect();
            let source = Source::Checked(all.helpers.clone(), most.filter(|_| overflow == Overflow::Wraps), asked);
            let tried = assuming(all, pinned, &Plan { source, reduce: None, say: Say::Names }, overflow, seeds, &meter);
            all.left -= meter.spent();
            match tried {
                Ok(tried) => {
                    for (fact, _) in tried.fates.iter().filter(|(_, fate)| matches!(fate, Fate::Proved { .. })) {
                        lost.remove(&fact.text);
                    }
                    found.add(tried.answers);
                    if (all.job.spec || ranked) && found.of(Id::Deadlock).is_empty() {
                        found.add(vec![Answer {
                            about: About::Every(Id::Deadlock),
                            proof: Ok(Covers { held: Vec::new(), assumed: Vec::new(), bounds: Vec::new(), given: Vec::new() }),
                            elsewhere: false,
                        }]);
                    }
                    if tried.limited && !all.bounded(seeds) {
                        found.add(unlimited(all, pinned, overflow, most, seeds, false)?);
                        tried_unlimited.insert(pinned);
                    }
                }
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(Halt::Work) => last = Err(Halt::Work),
                Err(halt) => last = Err(halt),
            }
        }
    }
    let sure = |id: Id| found.of(id).iter().any(|a| a.proof.as_ref().is_err_and(|gap| gap.sure));
    if (only_builtins || (all.job.spec && all.goals.len() >= 8)) && !found.0.is_empty() {
        all.lost = !lost.is_empty();
        return Ok((found, sifted));
    }
    if has_known && found.wanting().is_empty() && sure(Id::Overflow) {
        // A search could only drop a limit of a proof, and what cannot be read leaves one in any case.
        all.lost = !lost.is_empty();
        return Ok((found, sifted));
    }
    if all.job.reduce.is_some() && all.needed > 0 {
        all.left = all.left.min(all.needed.saturating_mul(AS_HARD).max(scale(AT_LEAST)));
    }
    let budgeted = all.left;
    // What the facts of a file give, once they are all there. A search that gave no more left the rest open,
    // and the file says so.
    let mut quick = found.clone();
    let left = quick.short(contexts[0]);
    let told = |(id, held): &(Id, Vec<String>)| seeds.and_then(|s| s.open.get(kind(*id).slug())).is_some_and(|unless| held == unless);
    if all.job.reduce.is_none() && !left.is_empty() && left.iter().all(told) {
        all.lost = !lost.is_empty();
        return Ok((found, sifted));
    }
    // The sizes held where even the attempt that ends at an overflow ran out of work. One that goes on asks for more.
    let mut tired: Vec<&[String]> = Vec::new();
    if ahead.is_some() {
        // The attempt before it takes its whole half, or else this one is not needed.
        all.left /= 2;
    }
    let turns = plan.len();
    let mailboxes = program.procs.iter().any(|p| p.mailbox.is_some());
    for (turn, (pinned, overflow)) in plan.into_iter().enumerate().filter(|(_, (pinned, _))| ahead.is_none_or(|only| only == *pinned)) {
        // One that goes on past an overflow rules out no more of them than one that ends there.
        let settled_limited = narrow.is_some() || all.bounded(seeds) || tried_unlimited.contains(pinned);
        let ok_limited = (narrow.is_some() && turn > 1) || (narrow.is_none() && (all.bounded(seeds) || tried_unlimited.contains(pinned)));
        let done_limited = (narrow.is_some() && turn > 1) || (narrow.is_none() && (all.bounded(seeds) || tried_unlimited.contains(none)));
        let settled = overflow == Overflow::Wraps
            && witnessed.contains_key(&(pinned.to_vec(), true))
            && [Id::Panic, Id::Deadlock].into_iter().all(|id| found.covers(id, pinned, settled_limited));
        let skip_excluded = overflow == Overflow::Excluded && (found.overflows() || (partial && found.rules_out_overflow(pinned) && !found.wanting().contains(&Id::Panic)));
        if found.covered(pinned, ok_limited)
            || found.finished(done_limited)
            || skip_excluded
            || settled
            || (overflow == Overflow::Wraps && tired.contains(&pinned))
        {
            continue;
        }
        // A proof up to an overflow is one of every run where nothing overflows.
        let whole = all.whole.as_ref().filter(|whole| before.is_none() && whole.0 == pinned && (overflow == Overflow::Excluded || !whole.1.overflows)).map(|whole| whole.1.clone());
        if whole.is_none() && shared && !sifted.contains_key(pinned) {
            spent = false;
            let meter = Meter::new(all.left / 2, all.guard);
            let tried = all.once(pinned, &Plan { source: Source::Sifted, reduce: None, say: Say::Names }, Overflow::Wraps, seeds, &meter);
            all.left -= meter.spent();
            let found = match tried {
                Ok(tried) => Some(tried.helpers),
                Err(Halt::Clock) => return Err(Halt::Clock),
                Err(halt) => {
                    spent = matches!(halt, Halt::Work);
                    None
                }
            };
            sifted.insert(pinned.to_vec(), found);
        }
        // It would run out of work over the same guesses.
        if spent && overflow == Overflow::Wraps {
            continue;
        }
        let known = sifted.get(pinned).and_then(|known| known.clone());
        let meter = Meter::new(if before.is_some() { (all.left / 2).min(AGAIN) } else { all.left / 2 }, all.guard);
        let source = Source::Witnessed(all.helpers.clone(), most.filter(|_| overflow == Overflow::Wraps), known);
        // Facts are chosen for the panics and the overflows, not for a deadlock.
        let reduce = all.job.reduce.filter(|_| has_known && !quick.wanting().is_empty() && !quick.wanting().contains(&Id::Deadlock));
        let plan = Plan { source, reduce, say: Say::Names };
        // If it takes its whole half, and so does one for each other size after it, facts are worked back next.
        let others = contexts.iter().skip_while(|c| **c != pinned).count();
        let costly = whole.is_some();
        let tried = if let Some(whole) = whole {
            Ok(whole)
        } else if ahead.is_none() && all.job.reduce.is_some() && (!mailboxes || turn + 1 == turns) {
            let mut then = found.clone();
            // Then nothing is left but to work facts back, from what is known now.
            let is_last = |tried: &Result<super::Tried, Halt>| turn + 1 == turns && others == 1 && matches!(tried, Err(Halt::Work));
            super::unless(all, |all| assuming(all, pinned, &plan, overflow, seeds, &meter), is_last, |mut own| {
                own.left >>= others;
                drop(deeper(&mut own, &mut then, most, seeds, &sifted, &witnessed));
            })
        } else {
            assuming(all, pinned, &plan, overflow, seeds, &meter)
        };
        all.left -= meter.spent();
        match tried {
            Ok(tried) => {
                for (fact, _) in tried.fates.iter().filter(|(_, fate)| matches!(fate, Fate::Proved { .. })) {
                    lost.remove(&fact.text);
                }
                found.add(tried.answers);
                let news: BTreeSet<Id> = quick.wanting().difference(&found.wanting()).copied().collect();
                if reduce.is_some() && !news.is_empty() && (costly || meter.spent() > scale(COSTLY)) {
                    spelled(all, &mut quick, &news, (pinned, overflow, most), seeds, tried.facts.sites)?;
                }
                witnessed.insert((pinned.to_vec(), overflow == Overflow::Excluded), tried.helpers);
                if tried.limited && !all.bounded(seeds) {
                    found.add(unlimited(all, pinned, overflow, most, seeds, true)?);
                }
            }
            Err(Halt::Clock) => return Err(Halt::Clock),
            Err(Halt::Work) => {
                last = Err(Halt::Work);
                tired.extend((overflow == Overflow::Excluded).then_some(pinned));
            }
            Err(halt) => last = Err(halt),
        }
    }
    if ahead.is_some() {
        return Ok((found, sifted));
    }
    all.lost = !lost.is_empty();
    let same = quick.same(&found);
    deeper(all, &mut found, most, seeds, &sifted, &witnessed)?;
    if all.job.reduce.is_some() && same && budgeted - all.left > scale(COSTLY) {
        all.unproved = found.short(contexts[0]).into_iter().map(|(id, held)| (kind(id).slug().to_owned(), held)).collect();
    }
    if found.0.is_empty() { last } else { Ok((found, sifted)) }
}

/// A run too long to walk that ends in an overflow, which does not depend on what is known of the claims.
fn pumped(all: &Attempts<'_, '_>, pinned: &[String], system: &steps::System<'_>, terms: Terms, meter: &Meter, sc: bool) -> Result<Option<Gap>, Halt> {
    let Job { program, selected, shared, .. } = all.job;
    let Some(shared) = shared.filter(|_| Tiring::is_kept_for_later()) else { return infer::pumped(system, terms, meter) };
    let name = format!("{program:?}\n{selected:?}\n{:?}\n{}\n{pinned:?}\n{}\n{sc}", all.offsets, all.ordered, meter.left());
    match shared.pumps.take(&name, meter)? {
        Turn::Known(known) => {
            meter.charge(known.spent)?;
            Ok(known.gap.clone())
        }
        Turn::Ours(duty) => {
            let found = infer::pumped(system, terms, meter);
            if !matches!(found, Err(Halt::Clock | Halt::Failed(_))) {
                duty.done(Pumped { gap: found.as_ref().ok().cloned().flatten(), spent: meter.spent() });
            }
            found
        }
    }
}

/// Keeps `facts` for a file if they give a proof of `news` without the guesses that found it.
fn spelled(
    all: &mut Attempts<'_, '_>,
    quick: &mut Answers,
    news: &BTreeSet<Id>,
    (pinned, overflow, most): (&[String], Overflow, Option<u64>),
    seeds: Option<&Seeds>,
    mut facts: Vec<Fact>,
) -> Result<(), Halt> {
    facts.retain(|f| !seeds.is_some_and(|s| s.facts.iter().any(|known| known.text == f.text)));
    let Some(first) = news.first().filter(|_| !facts.is_empty()) else { return Ok(()) };
    // The file says them of every process of a set where it can.
    let slug = kind(*first).slug().to_owned();
    let few = ByClaim::from([(slug.clone(), facts)]);
    for facts in command::wider(all.job.program, &few).into_iter().chain([few]) {
        let given = seeds.cloned().unwrap_or_default().with(&facts);
        let meter = Meter::new(all.left / 4, all.guard);
        let source = Source::Checked(all.helpers.clone(), most.filter(|_| overflow == Overflow::Wraps), news.clone());
        let tried = assuming(all, pinned, &Plan { source, reduce: None, say: Say::Names }, overflow, Some(&given), &meter);
        all.left -= meter.spent();
        match tried {
            Ok(tried) if tried.fates.iter().all(|(_, fate)| matches!(fate, Fate::Proved { .. })) => {
                quick.add(tried.answers);
                if quick.wanting().is_disjoint(news) {
                    all.deeper.extend(facts);
                    return Ok(());
                }
            }
            Err(Halt::Clock) => return Err(Halt::Clock),
            _ => {}
        }
    }
    Ok(())
}

/// Another attempt at each claim that is open for want of a fact, with facts worked back from where
/// it may fail. They are proved as the source writes them, so a file can keep them.
fn deeper(
    all: &mut Attempts<'_, '_>,
    found: &mut Answers,
    most: Option<u64>,
    seeds: Option<&Seeds>,
    sifted: &Sifted,
    witnessed: &BTreeMap<(Vec<String>, bool), Vec<super::facts::Fact>>,
) -> Result<(), Halt> {
    let pins = all.pins.params.clone();
    let held: Vec<String> = seeds
        .into_iter()
        .flat_map(|s| &s.held)
        .filter(|h| all.job.program.params.iter().any(|p| p.name == **h))
        .cloned()
        .collect();
    let mut contexts = if !held.is_empty() { vec![held] } else { vec![Vec::new()] };
    if !pins.is_empty() && !contexts.contains(&pins) {
        contexts.push(pins);
    }
    for pinned in contexts {
        let ids = found.wanting();
        if ids.is_empty() {
            return Ok(());
        }
        let sifted = sifted.get(&pinned).and_then(|known| known.as_deref());
        let overflow = if found.overflows() { Overflow::Wraps } else { Overflow::Excluded };
        let proved = witnessed
            .get(&(pinned.clone(), overflow == Overflow::Excluded))
            .or_else(|| witnessed.get(&(pinned.clone(), false)))
            .map(Vec::as_slice)
            .or(sifted);
        for id in ids {
            let one = BTreeSet::from([id]);
            // Those of the last time are few already, and finding them takes longest.
            let known: Vec<Fact> = seeds.filter(|_| all.job.reduce.is_some()).into_iter().flat_map(|s| s.beside.get(kind(id).slug())).flatten().cloned().collect();
            for search in [false, true] {
                let facts = if search { demanded(all, &pinned, &one, found, seeds, proved)? } else { known.clone() };
                if !facts.is_empty() && settled(all, found, (&pinned, &one), facts, most, seeds, sifted)? {
                    break;
                }
            }
        }
    }
    Ok(())
}

/// The most work for finding facts back from where a built-in claim may fail. Of the examples, those that find some
/// take 5 million at most.
const BACK: u64 = 30_000_000;
/// The most work for the guesses of a second round, almost all of which failed in the first.
const AGAIN: u64 = 30_000_000;

/// Facts that rule out each state in which one of `ids` may fail, if the search ends.
fn demanded(
    all: &mut Attempts<'_, '_>,
    pinned: &[String],
    ids: &BTreeSet<Id>,
    found: &Answers,
    seeds: Option<&Seeds>,
    sifted: Option<&[super::facts::Fact]>,
) -> Result<Vec<Fact>, Halt> {
    let overflow = if found.overflows() { Overflow::Wraps } else { Overflow::Excluded };
    let meter = Meter::new((all.left / 2).min(BACK), all.guard);
    let source = Source::Demanded(ids.clone(), sifted.unwrap_or_default().to_vec());
    let tried = all.once(pinned, &Plan { source, reduce: None, say: Say::Names }, overflow, seeds, &meter);
    all.left -= meter.spent();
    match tried {
        Ok(tried) => Ok(tried.facts.all),
        Err(Halt::Clock) => Err(Halt::Clock),
        Err(_) => Ok(Vec::new()),
    }
}

/// Whether `facts` prove any of `ids`. A proof that is to be saved then keeps as few as it can.
fn settled(
    all: &mut Attempts<'_, '_>,
    found: &mut Answers,
    (pinned, ids): (&[String], &BTreeSet<Id>),
    facts: Vec<Fact>,
    most: Option<u64>,
    seeds: Option<&Seeds>,
    sifted: Option<&[super::facts::Fact]>,
) -> Result<bool, Halt> {
    let settles = |answers: &[Answer]| ids.iter().filter(|id| answers.iter().any(|a| a.about == About::Every(**id) && a.proof.is_ok())).count();
    let mut few = facts;
    let mut any = false;
    for overflow in [Overflow::Wraps, Overflow::Excluded] {
        if found.wanting().is_disjoint(ids) || (overflow == Overflow::Excluded && found.overflows()) {
            break;
        }
        let Some(answers) = beyond(all, pinned, &few, overflow, most, seeds, sifted)? else { continue };
        let good = settles(&answers);
        found.add(answers);
        if good == 0 {
            continue;
        }
        any = true;
        let mut size = if all.job.reduce.is_some() { few.len().div_ceil(2) } else { 0 };
        while size > 0 {
            let mut at = 0;
            while at < few.len() {
                let left: Vec<Fact> = few[..at].iter().chain(few.get(at + size..).unwrap_or_default()).cloned().collect();
                match beyond(all, pinned, &left, overflow, most, seeds, sifted)? {
                    Some(answers) if settles(&answers) == good => few = left,
                    _ => at += size,
                }
            }
            size = if size == 1 { 0 } else { size.div_ceil(2) };
        }
    }
    if let Some(first) = ids.first().filter(|_| any && all.job.reduce.is_some()) {
        // The file says them of every process of a set where it can.
        let proved = |found: &Answers| ids.iter().filter(|id| found.of(**id).iter().any(|a| a.proof.is_ok())).count();
        for wide in command::wider(all.job.program, &ByClaim::from([(kind(*first).slug().to_owned(), few.clone())])) {
            let (wide, mut now) = (wide.into_values().flatten().collect::<Vec<Fact>>(), Answers::default());
            for overflow in [Overflow::Wraps, Overflow::Excluded] {
                now.add(beyond(all, pinned, &wide, overflow, most, seeds, sifted)?.unwrap_or_default());
            }
            if proved(&now) >= proved(found) {
                few = wide;
                break;
            }
        }
    }
    if let Some(first) = ids.first().filter(|_| any) {
        all.deeper.insert(kind(*first).slug().to_owned(), few);
    }
    Ok(any)
}

/// What the plain guesses prove of the claims that every program makes, with `facts` given as well.
fn beyond(
    all: &mut Attempts<'_, '_>,
    pinned: &[String],
    facts: &[Fact],
    overflow: Overflow,
    most: Option<u64>,
    seeds: Option<&Seeds>,
    sifted: Option<&[super::facts::Fact]>,
) -> Result<Option<Vec<Answer>>, Halt> {
    let mut given = seeds.cloned().unwrap_or_default();
    given.add(facts);
    let source = Source::Witnessed(all.helpers.clone(), most.filter(|_| overflow == Overflow::Wraps), sifted.map(ToOwned::to_owned));
    let meter = Meter::new(all.left / 2, all.guard);
    let tried = assuming(all, pinned, &Plan { source, reduce: None, say: Say::Names }, overflow, Some(&given), &meter);
    all.left -= meter.spent();
    match tried {
        Ok(tried) => Ok(Some(tried.answers)),
        Err(Halt::Clock) => Err(Halt::Clock),
        Err(_) => Ok(None),
    }
}

/// An attempt at the built-in claims, which takes for granted what is known of the declared ones.
fn assuming(all: &mut Attempts<'_, '_>, pinned: &[String], plan: &Plan, overflow: Overflow, seeds: Option<&Seeds>, meter: &Meter) -> Result<super::Tried, Halt> {
    let (claims, facts) = all.known(pinned, overflow);
    // The search that wrote the file found no proof of these that outlives an overflow.
    let until = |g: &super::Goal<'_>| seeds.is_some_and(|s| s.until(g.name));
    if all.job.reduce.is_none() && overflow == Overflow::Wraps {
        all.refuted = claims.iter().enumerate().filter(|(_, g)| !g.given && until(g)).map(|(k, _)| (k, infer::Failure::untried())).collect();
    }
    let stated = std::mem::replace(&mut all.goals, claims);
    all.sure = facts;
    let tried = all.once(pinned, plan, overflow, seeds, meter);
    all.refuted.clear();
    all.goals = stated;
    all.sure.clear();
    tried
}

/// The claims that need none of the model's constraints on its params.
fn unlimited(all: &mut Attempts<'_, '_>, pinned: &[String], overflow: Overflow, most: Option<u64>, seeds: Option<&Seeds>, witnessed: bool) -> Result<Vec<Answer>, Halt> {
    let meter = Meter::new((all.left / 4).min(UPGRADE), all.guard);
    let most = most.filter(|_| overflow == Overflow::Wraps);
    let source = if witnessed {
        Source::Witnessed(all.helpers.clone(), most, None)
    } else {
        Source::Checked(all.helpers.clone(), most, BTreeSet::from(EVERY))
    };
    let plan = Plan { source, reduce: None, say: Say::Names };
    all.unlimited = true;
    let tried = all.once(pinned, &plan, overflow, seeds, &meter);
    all.unlimited = false;
    all.left -= meter.spent();
    match tried {
        Ok(tried) => Ok(tried.answers.into_iter().filter(|a| a.proof.is_ok()).collect()),
        Err(Halt::Clock) => Err(Halt::Clock),
        Err(_) => Ok(Vec::new()),
    }
}

/// What to say of the built-in claims once the declared ones are decided, and each proof of a
/// declared one that came with them. Also the lemmas whose every proof ends at an overflow.
pub(super) fn settle(all: &mut Attempts<'_, '_>, seeds: Option<&Seeds>) -> (Vec<Finding>, BTreeSet<String>) {
    let Job { module, program, selected, .. } = *all.job;
    all.refuted.clear();
    let may_order = all.job.search != super::Effort::None && !all.ordered && super::mail::in_order(all.job.program);
    let decided = all.decided.clone();
    let wants_order = |found: &Answers| {
        let mut found = found.clone();
        found.lacks(&decided);
        let wanting = found.wanting();
        may_order && (wanting.contains(&Id::Panic) || wanting.contains(&Id::Overflow))
    };
    let gaps = all.whole.as_ref().is_some_and(|whole| {
        let mut found = Answers::default();
        found.add(whole.1.answers.clone());
        wants_order(&found)
    });
    // What one attempt left open of all claims mostly stays so. Then no guesses are sifted before messages keep their
    // order, so what is asked after that is known already.
    let first = if gaps && all.job.reduce.is_some() {
        let comes = |first: &Result<(Answers, Sifted), Halt>| first.as_ref().is_ok_and(|(found, _)| wants_order(found));
        super::unless(all, |all| beside(all, seeds, None), comes, |mut own| {
            own.ordered = true;
            drop(beside(&mut own, seeds, Some(&Sifted::default())));
        })
    } else {
        beside(all, seeds, None)
    };
    let (found, halt) = match first {
        Ok((mut found, sifted)) => {
            let again = wants_order(&found);
            found.lacks(&all.decided);
            if again {
                all.ordered = true;
                match beside(all, seeds, Some(&sifted)) {
                    Ok((mut second, _)) => {
                        second.lacks(&all.decided);
                        if second.wanting().len() < found.wanting().len() {
                            (second, Halt::Failed(SPENT.into()))
                        } else {
                            all.ordered = false;
                            (found, Halt::Failed(SPENT.into()))
                        }
                    }
                    Err(Halt::Clock) => {
                        all.ordered = false;
                        (Answers::default(), Halt::Clock)
                    }
                    Err(_) => {
                        all.ordered = false;
                        (found, Halt::Failed(SPENT.into()))
                    }
                }
            } else {
                (found, Halt::Failed(SPENT.into()))
            }
        }
        Err(halt) => (Answers::default(), halt),
    };
    let mut findings = every(module, program, selected, &found, &halt);
    let ends = |a: &Answer| a.proof.as_ref().map_or(true, |covers| covers.given.contains(&Id::Overflow));
    let only = !found.0.is_empty() && !all.outright.is_empty() && all.outright.iter().all(|o| o.until);
    let until = |(g, goal): &(usize, &super::Goal<'_>)| only && goal.lemma && found.0.get(&About::Goal(*g)).is_none_or(|all| all.iter().all(ends));
    let until = all.goals.iter().enumerate().filter(until).map(|(_, goal)| goal.name.to_owned()).collect();
    for (about, answers) in &found.0 {
        let About::Goal(g) = about else { continue };
        let goal = &all.goals[*g];
        if !goal.lemma {
            let kind = if goal.step { claims::Kind::Transition } else { claims::Kind::Invariant };
            let proofs = answers.iter().filter_map(|a| a.proof.as_ref().ok());
            findings.extend(proofs.map(|covers| proof(module, program, selected, kind, goal.name, Some(goal.line), covers)));
        }
    }
    findings.extend(all.decided.iter().filter(|d| d.proved && !d.goal.lemma).map(|d| d.finding.clone()));
    (findings, until)
}

fn kind(id: Id) -> claims::Kind {
    match id {
        Id::Panic => claims::Kind::Panic,
        Id::Overflow => claims::Kind::Overflow,
        Id::Deadlock => claims::Kind::Deadlock,
    }
}

fn proof(module: &str, program: &Program, variants: &[String], kind: claims::Kind, id: &str, line: Option<u32>, covers: &Covers) -> Finding {
    let scope = |p: &crate::ast::Param| {
        if covers.held.contains(&p.name) { ParamScope::Only(crate::lexer::render(&p.value)) } else { ParamScope::Every }
    };
    let ordered = !any_weak(program);
    let certificate = Certificate {
        kind,
        invariant: id.to_owned(),
        engine: Engine::Control,
        variants: variants.to_vec(),
        params: program.params.iter().map(|p| (p.name.clone(), scope(p))).collect(),
        assumptions: covers.assumed.clone(),
        bounds: covers.bounds.clone(),
        order: if ordered { MemoryOrder::SequentiallyConsistent } else { MemoryOrder::Weaker },
        arithmetic: if covers.given.contains(&Id::Overflow) { Arithmetic::UntilOverflow } else { Arithmetic::Wraps },
        outlives_panics: !covers.given.contains(&Id::Panic),
        given: Vec::new(),
    };
    let mut text = format!("`{id}`: {}", super::super::claims::covers(&certificate, program));
    let given: Vec<String> = covers.given.iter().map(|g| format!("`{}`", self::kind(*g).slug())).collect();
    if !given.is_empty() {
        text.push_str(&format!(", provided {} holds", given.join(" and ")));
    }
    Finding::pass(module, "induction", line, text).certified(certificate)
}

fn any_weak(program: &Program) -> bool {
    crate::sema::analyze(program).map_or(true, |(symbols, _)| !symbols.weak.is_empty() || !symbols.havoc.is_empty())
}

/// What to say of each built-in claim. `halt` says why one that no attempt answered is open.
pub(super) fn every(module: &str, program: &Program, variants: &[String], found: &Answers, halt: &Halt) -> Vec<Finding> {
    let mut out = Vec::new();
    let ranks = crate::discipline::ranked(program);
    for id in EVERY {
        let slug = kind(id).slug();
        if id == Id::Deadlock && !found.of(id).iter().any(|a| a.proof.as_ref().is_err_and(|gap| gap.real)) {
            if let Ok(needs) = &ranks {
                out.push(ranked(module, program, variants, needs));
                continue;
            }
        }
        let obstacle = match (&ranks, id) {
            (Err((line, why)), Id::Deadlock) if *line > 0 => format!("; the lock ranks of S6 do not settle it, since line {line}: {why}"),
            _ => String::new(),
        };
        let open = |gap: &Gap, elsewhere: bool, next: String| {
            let Gap { line, mut reason, example: stuck, .. } = gap.clone();
            reason.push_str(&obstacle);
            let run = (gap.real && !gap.pumped).then(|| gap.values.clone());
            Finding::warn(module, "induction", line, format!("`{slug}` is not proved: {reason}")).about(Subject { kind: kind(id), id: slug.into(), reason, stuck, elsewhere, run, movers: Vec::new(), taken: false, declined: false, cause: None, trace: None, next })
        };
        if found.of(id).is_empty() {
            let cause = matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit);
            let about = Subject { kind: kind(id), id: slug.into(), reason: halt.to_string(), stuck: None, elsewhere: false, run: None, movers: Vec::new(), taken: false, declined: true, cause, trace: None, next: String::new() };
            out.push(Finding::warn(module, "induction", None, format!("`{slug}` is not proved: {halt}")).about(about));
        }
        for answer in found.of(id) {
            out.push(match &answer.proof {
                Ok(covers) => proof(module, program, variants, kind(id), slug, None, covers),
                Err(gap) => open(gap, answer.elsewhere, if answer.elsewhere { other_model(&gap.values) } else { next(id, gap) }),
            });
        }
    }
    if program.procs.iter().all(|p| p.mailbox.is_none()) && !found.0.is_empty() {
        let covers = Covers { held: Vec::new(), assumed: Vec::new(), bounds: Vec::new(), given: Vec::new() };
        out.push(proof(module, program, variants, claims::Kind::Leak, claims::Kind::Leak.slug(), None, &covers));
    }
    out
}

/// `deadlock` settled by the lock ranks of S6, for every value of every param.
fn ranked(module: &str, program: &Program, variants: &[String], needs: &[String]) -> Finding {
    let covers = Covers { held: Vec::new(), assumed: needs.to_vec(), bounds: Vec::new(), given: Vec::new() };
    let mut finding = proof(module, program, variants, claims::Kind::Deadlock, claims::Kind::Deadlock.slug(), None, &covers);
    let place = if needs.is_empty() { String::new() } else { format!(" where {}", needs.join(" and ")) };
    // A wait for the clock ends when the clock ticks, which it does whenever no other thread can step.
    let clock = if program.procs.iter().any(|p| p.name == "clock") { " or for the clock, which ticks whenever no other thread can step" } else { "" };
    finding.message = format!(
        "`deadlock`: no set of processes waits for one another, for any number of processes, elements and units{place}: every wait is for a leveled lock or a semaphore's units{clock}, so the lock ranks of S6 rule it out (proofs/src/LockRanks.antt, `no_stuck_set`)"
    );
    finding
}

fn next(id: Id, gap: &Gap) -> String {
    let at = gap.line.map_or_else(|| "the program".to_owned(), |l| format!("line {l}"));
    match (id, gap.real) {
        (_, true) if gap.pumped => "if no run lasts that long, write `accept overflow: \"REASON\";` with the reason".into(),
        (_, true) => format!("fix {at}: with the values shown, the program does this"),
        (Id::Overflow, _) => format!("state what bounds the operands at {at} as a `lemma`"),
        (Id::Panic, _) => format!("state what {at} relies on as a `lemma`"),
        (Id::Deadlock, _) => "state which process can step in the state shown, or why no run reaches it, as a `lemma`".into(),
    }
}
