//! The claims every program makes: no step panics or overflows, and some process can always step.
//!
//! They are read off the finished induction, so each is proved together with the facts it uses:
//! if every fact holds at a state, no step from it goes wrong, and so every fact holds after it.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::super::eval::{Kind, Reading, Site, State, Val};
use super::super::facts::{view, Atom, Fact, Keys, Order, Shape, Who, Word};
use super::super::solver::{Halt, Solver, Verdict};
use super::super::steps::witness::{count_name, ghostly, inside, size, INDEX};
use super::super::steps::System;
use super::super::term::{Env, Sort, Terms, Value, T};
use super::{all_instances, claim, Case, Goal, Overflow, Search};

/// Orders of two processes that a stuck state must show beside the one that waits.
const BESIDE: usize = 2;
const PICKS: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Id {
    Panic,
    Overflow,
    Deadlock,
}

/// Something that keeps a claim from being proved.
#[derive(Clone, Debug)]
pub struct Gap {
    pub line: Option<u32>,
    pub kind: Option<Kind>,
    /// A run reaches it.
    pub real: bool,
    /// That run is far too long to explore.
    pub pumped: bool,
    pub reason: String,
    pub example: Option<String>,
    /// The values of the params in that run.
    pub values: Vec<(String, u64)>,
}

/// One claim, proved when nothing stands in its way.
#[derive(Clone, Debug)]
pub struct Builtin {
    pub id: Id,
    pub gaps: Vec<Gap>,
    /// The program has no place at which it could fail.
    pub trivial: bool,
}

/// Whether what happens at such a site breaks the claim.
fn breaks(kind: Kind, id: Id) -> bool {
    match kind {
        Kind::Overflow => id == Id::Overflow,
        Kind::Panic | Kind::Ghost => id == Id::Panic,
        Kind::Unread => id != Id::Deadlock,
    }
}

fn what(kind: Kind) -> &'static str {
    match kind {
        Kind::Overflow => "the arithmetic may overflow",
        Kind::Panic => "the step may panic",
        Kind::Ghost => "the check in `aux` code may fail",
        Kind::Unread => "the code here may overflow or panic: the prover cannot read it, or only a build runs it",
    }
}

const BOUNDS: [Order; 5] = [Order::Eq, Order::Ne, Order::Le, Order::Lt, Order::Ge];

/// Guesses about the numbers that the program mentions, and about the witnesses that [`super::super::steps::witness`] adds.
pub(super) fn witnessed(terms: &mut Terms, system: &System<'_>) -> Vec<Fact> {
    let mut out = Vec::new();
    let global = |name: &str| Word::Global(name.to_owned());
    let mut put = |who: &[Who], at: &[u64], any: &[Atom]| {
        let places = at
            .iter()
            .enumerate()
            .map(|(role, at)| Atom::Here(role, *at, false));
        out.push(Fact::new(
            who.to_vec(),
            Vec::new(),
            places.chain(any.iter().cloned()).collect(),
        ));
    };
    let sets = system.world.procs.len();
    let whos: Vec<(usize, Who)> = {
        let mut seen = BTreeSet::new();
        let who = |(k, set): (usize, usize)| {
            (
                set,
                if system.world.procs[set].symbolic {
                    Who::Any(set)
                } else {
                    Who::Slot(k)
                },
            )
        };
        system
            .state
            .slots
            .iter()
            .map(|s| s.set)
            .enumerate()
            .map(who)
            .filter(|w| seen.insert(*w))
            .collect()
    };
    let places = |set: usize| -> Vec<u64> {
        let boundary = system.locations[set]
            .iter()
            .enumerate()
            .filter(|(_, l)| l.boundary)
            .map(|(k, _)| k as u64);
        boundary.chain([system.world.procs[set].done]).collect()
    };
    let word = |state: &State, name: &str| match state.globals.get(name) {
        Some(Val::Int { t, .. }) => Some(*t),
        _ => None,
    };
    let absent = |pointer: &super::super::steps::witness::Pointer, set: usize| {
        [
            Atom::Is(global(&pointer.of(set)), false),
            Atom::Compare(
                Order::Ne,
                global(&pointer.index()),
                Word::Local(0, INDEX.into()),
            ),
        ]
    };
    for (k, count) in system.witnesses.counts.iter().enumerate() {
        let Some(first) = count.up.as_ref().or(count.down.as_ref()) else {
            continue;
        };
        let Some(width) = word(&system.state, first).map(|t| terms.width(t)) else {
            continue;
        };
        let starts = |name: &Option<String>| -> Vec<Word> {
            name.iter()
                .filter_map(|n| word(&system.init, n))
                .map(Word::Fixed)
                .collect()
        };
        let named =
            |name: &Option<String>| -> Vec<Word> { name.iter().map(|n| global(n)).collect() };
        let counted: Vec<Word> = count
            .within
            .keys()
            .map(|set| global(&count_name(k, *set)))
            .collect();
        let total = Word::Sum(counted.clone(), Vec::new());
        let narrow: Vec<Word> = counted
            .iter()
            .map(|c| Word::Sized(Box::new(c.clone()), width))
            .collect();
        let mut more: Vec<Word> = (0..count.scale).flat_map(|_| narrow.clone()).collect();
        more.extend(named(&count.down));
        more.extend(starts(&count.up));
        let mut less = named(&count.up);
        less.extend(starts(&count.down));
        let zero = terms.bv(width, 0);
        put(
            &[],
            &[],
            &[Atom::Compare(
                Order::Eq,
                Word::Sum(more, less),
                Word::Fixed(zero),
            )],
        );
        let wide = |r: Word| Word::Sized(Box::new(r), 64);
        if let Some(up) = &count.up {
            put(
                &[],
                &[],
                &[Atom::Compare(Order::Le, total.clone(), wide(global(up)))],
            );
        }
        let (Some(up), Some(down), 1) = (&count.up, &count.down, count.scale) else {
            continue;
        };
        let ahead = |r: Word| wide(Word::Sum(vec![r], vec![global(down)]));
        let mine: Vec<(usize, &String)> = system
            .witnesses
            .takes
            .iter()
            .filter(|(_, w, _)| w == up)
            .map(|(set, _, x)| (*set, x))
            .collect();
        for (set, who) in &whos {
            let Some(within) = count.within.get(set) else {
                continue;
            };
            for (_, x) in mine.iter().filter(|(s, _)| s == set) {
                for at in within {
                    put(
                        std::slice::from_ref(who),
                        &[*at],
                        &[Atom::Compare(
                            Order::Lt,
                            ahead(Word::Local(0, (*x).clone())),
                            total.clone(),
                        )],
                    );
                    for (other, beside) in &whos {
                        for (_, y) in mine.iter().filter(|(s, _)| s == other) {
                            for by in count
                                .within
                                .get(other)
                                .into_iter()
                                .flatten()
                                .filter(|by| other != set || at <= by)
                            {
                                let apart = Atom::Compare(
                                    Order::Ne,
                                    Word::Local(0, (*x).clone()),
                                    Word::Local(1, (*y).clone()),
                                );
                                put(&[*who, *beside], &[*at, *by], &[apart]);
                            }
                        }
                    }
                }
            }
        }
        let Some(pointer) = system
            .witnesses
            .pointers
            .iter()
            .find(|p| p.took && p.word == *up)
        else {
            continue;
        };
        let outside = Atom::Compare(Order::Ge, ahead(global(&pointer.pick())), total.clone());
        let mut known = vec![outside.clone()];
        known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
        put(&[], &[], &known);
        for (set, who) in &whos {
            let mut unless = vec![outside.clone()];
            unless.extend(absent(pointer, *set));
            for at in places(*set) {
                put(std::slice::from_ref(who), &[at], &unless);
                for (_, x) in mine.iter().filter(|(s, _)| s == set) {
                    let mut held = unless.clone();
                    held.push(Atom::Compare(
                        Order::Eq,
                        Word::Local(0, (*x).clone()),
                        global(&pointer.pick()),
                    ));
                    put(std::slice::from_ref(who), &[at], &held);
                }
            }
        }
    }
    for (up, down) in &system.witnesses.lines {
        let Some(pointer) = system
            .witnesses
            .pointers
            .iter()
            .find(|p| p.took && p.word == *up)
        else {
            continue;
        };
        let pick = global(&pointer.pick());
        let outside = [
            Atom::Compare(Order::Lt, pick.clone(), global(down)),
            Atom::Compare(Order::Ge, pick.clone(), global(up)),
        ];
        let mut known = outside.to_vec();
        known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
        put(&[], &[], &known);
        for (set, who) in &whos {
            let mut unless = outside.to_vec();
            unless.extend(absent(pointer, *set));
            for at in places(*set) {
                put(std::slice::from_ref(who), &[at], &unless);
                for (_, _, x) in system
                    .witnesses
                    .takes
                    .iter()
                    .filter(|(s, w, _)| s == set && w == up)
                {
                    let mut held = unless.clone();
                    held.push(Atom::Compare(
                        Order::Eq,
                        Word::Local(0, x.clone()),
                        pick.clone(),
                    ));
                    put(std::slice::from_ref(who), &[at], &held);
                }
            }
        }
    }
    for pointer in system.witnesses.pointers.iter().filter(|p| !p.took) {
        let name = global(&pointer.word);
        let mut guards: Vec<Atom> = Vec::new();
        match &system.state.globals[&pointer.word] {
            Val::Bool(_) => guards.extend([Atom::Is(name.clone(), true), Atom::Is(name, false)]),
            Val::Int { t, .. } => {
                let width = terms.width(*t);
                for n in system
                    .witnesses
                    .literals
                    .iter()
                    .filter(|n| width == 64 || **n < 1 << width)
                    .take(6)
                {
                    let n = Word::Number(*n);
                    guards.extend(
                        [Order::Eq, Order::Ne].map(|op| Atom::Compare(op, name.clone(), n.clone())),
                    );
                }
            }
            _ => continue,
        }
        for guard in guards {
            let mut known = vec![guard.clone()];
            known.extend((0..sets).map(|set| Atom::Is(global(&pointer.of(set)), true)));
            put(&[], &[], &known);
            for (set, who) in &whos {
                let mut unless = vec![guard.clone()];
                unless.extend(absent(pointer, *set));
                for at in places(*set) {
                    put(std::slice::from_ref(who), &[at], &unless);
                }
            }
        }
    }
    let free = system
        .params
        .iter()
        .map(|(name, t, _)| (*t, Word::Param(name.clone())));
    let held = system
        .pinned
        .iter()
        .filter_map(|t| Some((*t, Word::Number(terms.as_bv(*t)?))));
    let params: Vec<(T, Word)> = free.chain(held).collect();
    for (set, who) in &whos {
        let Some(slot) = system.state.slots.iter().find(|s| s.set == *set) else {
            continue;
        };
        for (name, v) in slot
            .locals
            .iter()
            .filter(|(n, _)| system.stepped[*set].contains(*n))
        {
            let Val::Int { t, .. } = v else { continue };
            let width = terms.width(*t);
            for (t, p) in &params {
                if terms.width(*t) != width {
                    continue;
                }
                let (mine, most) = (Word::Local(0, name.clone()), p.clone());
                let below = Atom::Compare(Order::Lt, mine.clone(), most.clone());
                let started = vec![
                    below.clone(),
                    Atom::Compare(Order::Eq, mine.clone(), Word::Number(0)),
                ];
                for at in places(*set) {
                    for any in [
                        &vec![Atom::Compare(Order::Le, mine.clone(), most.clone())],
                        &vec![below.clone()],
                        &started,
                    ] {
                        put(std::slice::from_ref(who), &[at], any);
                    }
                }
            }
        }
    }
    let bounds = |word: Word, width: u32| -> Vec<Atom> {
        let numbers = system
            .witnesses
            .literals
            .iter()
            .filter(|n| width == 64 || **n < 1 << width);
        numbers
            .flat_map(|n| BOUNDS.map(|op| Atom::Compare(op, word.clone(), Word::Number(*n))))
            .collect()
    };
    let shown = view(terms, &system.state);
    for (name, (_, shape)) in shown.globals.iter().filter(|(n, _)| !ghostly(n)) {
        let Shape::Int(width, _) = shape else {
            continue;
        };
        for bound in bounds(global(name), *width) {
            put(&[], &[], &[bound]);
        }
    }
    for (set, who) in &whos {
        let Some(slot) = system.state.slots.iter().position(|s| s.set == *set) else {
            continue;
        };
        for (name, (_, shape)) in shown.slots[slot].locals.iter().filter(|(n, _)| !ghostly(n)) {
            let Shape::Int(width, _) = shape else {
                continue;
            };
            for bound in bounds(Word::Local(0, name.clone()), *width) {
                put(std::slice::from_ref(who), &[], std::slice::from_ref(&bound));
                for at in places(*set) {
                    put(
                        std::slice::from_ref(who),
                        &[at],
                        std::slice::from_ref(&bound),
                    );
                }
            }
        }
    }
    out
}

/// Whether the processes that a fact names are those of `system`: another attempt may have held
/// a size that is open here, or the other way round.
pub(super) fn fits(system: &System<'_>, fact: &Fact) -> bool {
    let symbolic = |set: usize| system.world.procs.get(set).map(|p| p.symbolic);
    fact.who.iter().all(|who| match who {
        Who::Slot(k) => system
            .state
            .slots
            .get(*k)
            .is_some_and(|s| symbolic(s.set) == Some(false)),
        Who::Any(set) => symbolic(*set).is_some(),
    })
}

/// Whether a guess can say something new. A location out of reach needs one fact, and two counters
/// that wrap have no order.
pub(super) fn telling(system: &System<'_>, guess: &Fact, overflow: Overflow) -> bool {
    let set = |who: &Who| match who {
        Who::Slot(k) => system.state.slots[*k].set,
        Who::Any(set) => *set,
    };
    let away = guess.any.iter().any(|a| match a {
        Atom::Here(role, at, false) => {
            let set = set(&guess.who[*role]);
            *at != system.world.procs[set].done && !system.graphs[set].contains_key(at)
        }
        _ => false,
    });
    if away {
        return guess.who.len() == 1 && guess.any.len() == 1;
    }
    let paired = |name: &String| {
        system
            .witnesses
            .counts
            .iter()
            .any(|c| c.down.is_some() && c.up.as_ref() == Some(name))
    };
    let counts = |w: &Word| match w {
        Word::Global(name) => paired(name),
        Word::Local(_, name) => system
            .witnesses
            .takes
            .iter()
            .any(|(_, w, x)| x == name && paired(w)),
        _ => false,
    };
    let ordered = |a: &Atom| matches!(a, Atom::Compare(Order::Lt | Order::Le | Order::Gt | Order::Ge, a, b) if counts(a) || counts(b));
    !(overflow == Overflow::Wraps && guess.any.iter().any(ordered))
}

/// What the finished induction says of a state.
struct Known<'k> {
    pool: &'k [Fact],
    alive: &'k [bool],
    proving: &'k [bool],
}

impl Search<'_, '_> {
    /// Everything proved of `state`, with the claims' quantifiers read at the indexes in `roots`.
    fn holds(&mut self, state: &State, known: &Known<'_>, roots: &[T]) -> Result<Vec<T>, Halt> {
        let system = self.system;
        let mut out = system.shape.clone();
        let now = view(&self.terms, state);
        let mut at: Vec<T> = self
            .terms
            .indexes(roots)
            .into_iter()
            .filter(|t| self.terms.width(*t) == 64)
            .collect();
        at.extend(system.state.slots.iter().map(|s| s.index));
        at.sort_unstable();
        at.dedup();
        at.truncate(40);
        for (guess, _) in known
            .pool
            .iter()
            .zip(known.alive)
            .filter(|(_, alive)| **alive)
        {
            out.extend(
                all_instances(&mut self.terms, system, &now, guess, &at)
                    .into_iter()
                    .flatten(),
            );
        }
        for (g, goal) in self.goals.iter().enumerate() {
            if known.proving[g] && !goal.step {
                out.push(
                    claim(
                        system,
                        &mut self.terms,
                        (state, None),
                        goal,
                        Reading::Assume(at.clone()),
                        Overflow::Wraps,
                        (&Keys::new(), &[]),
                    )?
                    .holds,
                );
            }
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|t| self.terms.as_bool(*t) != Some(true));
        Ok(out)
    }

    /// The sites that some state satisfying `given` can reach, each assuming that the earlier
    /// ones, which would have ended the run, were passed.
    fn passes(
        &mut self,
        given: Vec<T>,
        sites: &[Site],
        shown: bool,
        overflow: Overflow,
        gaps: &mut Vec<Gap>,
    ) -> Result<(), Halt> {
        if sites.is_empty() {
            return Ok(());
        }
        let mut z3 = self.solver()?;
        z3.reset()?;
        let mut declared = HashSet::new();
        self.assume(&mut z3, &given, &mut declared)?;
        for site in sites {
            let safe = self.terms.not(site.when);
            let example = match self.refute(&mut z3, &[safe], &mut declared) {
                Ok(Verdict::Unsat) => None,
                Ok(Verdict::Sat) if shown => {
                    Some(self.example(&mut z3, &mut declared).ok().flatten())
                }
                Ok(_) | Err(Halt::Work) => Some(None),
                Err(halt) => return Err(halt),
            };
            z3.send("(pop)\n")?;
            if let Some(example) = example {
                let kind = Some(site.kind);
                gaps.push(Gap {
                    line: Some(site.line),
                    kind,
                    real: false,
                    pumped: false,
                    reason: what(site.kind).into(),
                    example,
                    values: Vec::new(),
                });
            }
            if site.kind == Kind::Panic
                || (site.kind == Kind::Overflow && overflow == Overflow::Excluded)
            {
                self.assume(&mut z3, &[safe], &mut declared)?;
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn builtins(
        &mut self,
        start: &Case,
        cases: &[Case],
        pool: &[Fact],
        alive: &[bool],
        proving: &[bool],
        overflow: Overflow,
    ) -> Result<Vec<Builtin>, Halt> {
        let system = self.system;
        let reached = self.walked();
        let known = Known {
            pool,
            alive,
            proving,
        };
        let mut gaps: Vec<Gap> = Vec::new();
        let mut opening = system.shape.clone();
        opening.extend(&system.starts);
        self.passes(opening, &system.start_sites, false, overflow, &mut gaps)?;
        for stop in &system.stops {
            let set = system.state.slots[stop.slot].set;
            let first = system.state.slots.iter().position(|s| s.set == set) == Some(stop.slot);
            if stop.sites.is_empty() || (system.world.procs[set].symbolic && !first) {
                continue;
            }
            let mut here = system.state.clone();
            here.slots[stop.slot].pc = self.terms.bv(16, stop.from as u64);
            let mut roots: Vec<T> = stop.sites.iter().map(|s| s.when).collect();
            roots.extend(&stop.facts);
            let mut given = self.holds(&here, &known, &roots)?;
            given.extend(stop.here.iter().chain(&stop.facts));
            self.passes(given, &stop.sites, true, overflow, &mut gaps)?;
        }
        let evaluated = self.predicates(start, cases, &known, overflow, &mut gaps)?;
        let mut out = Vec::new();
        for id in [Id::Panic, Id::Overflow] {
            let mut mine: Vec<Gap> = reached.get(&id).cloned().into_iter().collect();
            mine.extend(
                gaps.iter()
                    .filter(|g| g.kind.is_none_or(|k| breaks(k, id)))
                    .cloned(),
            );
            let mut seen = BTreeSet::new();
            mine.retain(|g| seen.insert((g.line, g.kind)));
            let sites = system
                .start_sites
                .iter()
                .chain(system.stops.iter().flat_map(|s| &s.sites));
            let trivial = mine.is_empty()
                && !sites
                    .into_iter()
                    .map(|s| &s.kind)
                    .chain(&evaluated)
                    .any(|k| breaks(*k, id));
            out.push(Builtin {
                id,
                gaps: mine,
                trivial,
            });
        }
        let stuck = match reached.get(&Id::Deadlock) {
            Some(gap) => vec![gap.clone()],
            None => self.stuck(&known)?,
        };
        out.push(Builtin {
            id: Id::Deadlock,
            gaps: stuck,
            trivial: false,
        });
        Ok(out)
    }

    /// The explorer evaluates every declared predicate at every state, so one of them can panic
    /// or overflow as a step can. Returns which of the two some predicate could do.
    ///
    /// Up to the first overflow, all that is known of a state rests on the claims not overflowing
    /// there. So that is shown from the state before, or from what the program starts with.
    fn predicates(
        &mut self,
        start: &Case,
        cases: &[Case],
        known: &Known<'_>,
        overflow: Overflow,
        gaps: &mut Vec<Gap>,
    ) -> Result<BTreeSet<Kind>, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let mut sites = Vec::new();
        let mut evaluated: BTreeSet<Kind> = cases
            .iter()
            .flat_map(|c| c.risky.iter().map(|(_, s)| s.kind))
            .collect();
        for (g, goal) in self
            .goals
            .iter()
            .enumerate()
            .filter(|(_, goal)| !goal.step && !goal.helper)
        {
            let c = claim(
                system,
                &mut self.terms,
                (&state, None),
                goal,
                Reading::Claim(Vec::new()),
                Overflow::Wraps,
                (&Keys::new(), &[]),
            )?;
            let shown = known.proving[g];
            evaluated.extend(c.panics.iter().chain(&c.overflows).map(|s| s.kind));
            if !shown {
                sites.extend(c.panics);
                sites.extend(c.overflows);
            }
        }
        for (name, expr) in &system.watched {
            let goal = Goal {
                name,
                line: expr.first().map_or(1, |t| t.line),
                expr,
                step: false,
                helper: false,
                lemma: false,
            };
            match claim(
                system,
                &mut self.terms,
                (&state, None),
                &goal,
                Reading::Claim(Vec::new()),
                Overflow::Wraps,
                (&Keys::new(), &[]),
            ) {
                Ok(c) => sites.extend(c.panics.into_iter().chain(c.overflows)),
                Err(refusal) => {
                    let reason = format!("`{name}` is only explored: {}", refusal.what);
                    gaps.push(Gap {
                        line: Some(goal.line),
                        kind: None,
                        real: false,
                        pumped: false,
                        reason,
                        example: None,
                        values: Vec::new(),
                    });
                }
            }
        }
        for name in &system.unread {
            gaps.push(Gap {
                line: None,
                kind: None,
                real: false,
                pumped: false,
                reason: format!("{name} is only explored"),
                example: None,
                values: Vec::new(),
            });
        }
        evaluated.extend(sites.iter().map(|s| s.kind));
        if !sites.is_empty() {
            let roots: Vec<T> = sites.iter().map(|s| s.when).collect();
            let given = self.holds(&state, known, &roots)?;
            for site in sites {
                self.passes(given.clone(), &[site], true, overflow, gaps)?;
            }
        }
        let steps = system.transitions.iter().map(|s| s.when.as_slice());
        for (case, when) in std::iter::once(start)
            .chain(cases)
            .zip(std::iter::once(system.starts.as_slice()).chain(steps))
        {
            let risky: Vec<Site> = case
                .risky
                .iter()
                .filter(|(g, _)| !known.proving[*g])
                .map(|(_, site)| site)
                .chain(&case.spilled)
                .cloned()
                .collect();
            if !risky.is_empty() {
                let given = self.hypotheses(
                    case,
                    when.iter().chain(&system.shape).copied().collect(),
                    known.alive,
                    known.proving,
                );
                for site in risky {
                    self.passes(given.clone(), &[site], true, overflow, gaps)?;
                }
            }
        }
        Ok(evaluated)
    }

    /// Shows that no state satisfying what is known leaves every process waiting.
    fn stuck(&mut self, known: &Known<'_>) -> Result<Vec<Gap>, Halt> {
        let system = self.system;
        let state = system.state.clone();
        let mut given = Vec::new();
        for stop in &system.stops {
            let mut steps = stop.here.clone();
            steps.push(stop.enabled);
            let steps = self.terms.and(&steps);
            given.push(self.terms.not(steps));
        }
        let roots = given.clone();
        given.extend(self.holds(&state, known, &roots)?);
        given.extend(system.witnesses.single(&mut self.terms, &state));
        let mut z3 = self.solver()?;
        let mut gaps = Vec::new();
        self.saturate(&mut z3, &mut given)?;
        for set in 0..system.world.procs.len() {
            let mut victims = Vec::new();
            for (k, _) in state.slots.iter().enumerate().filter(|(_, s)| s.set == set) {
                for stop in system.stops.iter().filter(|s| s.slot == k) {
                    let mut waits = stop.here.clone();
                    if system.daemons[set] {
                        waits.push(stop.locked);
                    }
                    victims.push(self.terms.and(&waits));
                }
                if system.world.procs[set].symbolic {
                    break;
                }
            }
            let victim = self.terms.or(&victims);
            if self.terms.as_bool(victim) == Some(false) {
                continue;
            }
            let mut example = None;
            let mut free = false;
            for mut extra in self.arrangements(&state) {
                extra.push(victim);
                z3.reset()?;
                let mut declared = HashSet::new();
                let mut all = given.clone();
                all.extend(extra);
                self.assume(&mut z3, &all, &mut declared)?;
                let no = self.terms.bool(false);
                match self.refute(&mut z3, &[no], &mut declared) {
                    Ok(Verdict::Unsat) => {
                        free = true;
                        break;
                    }
                    Ok(Verdict::Sat) => {
                        example = self.example(&mut z3, &mut declared).ok().flatten()
                    }
                    Ok(Verdict::Unknown) | Err(Halt::Work) => {}
                    Err(halt) => return Err(halt),
                }
            }
            if !free {
                let reason = format!(
                    "nothing shows that some process can step while a `{}` waits",
                    system.world.procs[set].name
                );
                gaps.push(Gap {
                    line: None,
                    kind: None,
                    real: false,
                    pumped: false,
                    reason,
                    example,
                    values: Vec::new(),
                });
            }
        }
        self.solvers.lock().unwrap().push(z3);
        Ok(gaps)
    }

    /// Adds what a stuck state says of the counts: a set none of whose processes can be outside
    /// the counted locations is in them as a whole.
    fn saturate(&mut self, z3: &mut Solver, given: &mut Vec<T>) -> Result<(), Halt> {
        let system = self.system;
        let mut open: Vec<(usize, usize, bool)> = system
            .witnesses
            .counts
            .iter()
            .enumerate()
            .flat_map(|(k, c)| {
                c.within
                    .keys()
                    .flat_map(move |s| [(k, *s, true), (k, *s, false)])
            })
            .collect();
        loop {
            let before = open.len();
            let mut left = Vec::new();
            for (k, set, whole) in open {
                let within = &system.witnesses.counts[k].within[&set];
                let Some(slot) = system.state.slots.iter().find(|s| s.set == set) else {
                    continue;
                };
                let here = inside(&mut self.terms, slot.pc, within);
                let against = if whole { self.terms.not(here) } else { here };
                z3.reset()?;
                let mut declared = HashSet::new();
                self.assume(z3, given, &mut declared)?;
                let none = self.terms.and(&[slot.exists, against]);
                let none = self.terms.not(none);
                match self.refute(z3, &[none], &mut declared) {
                    Ok(Verdict::Unsat) => {
                        let Val::Int { t, .. } = system.state.globals[&count_name(k, set)] else {
                            continue;
                        };
                        let n = if whole {
                            size(&system.world, &mut self.terms, set)
                        } else {
                            self.terms.bv(64, 0)
                        };
                        given.push(self.terms.eq(t, n));
                    }
                    Ok(_) | Err(Halt::Work) => left.push((k, set, whole)),
                    Err(halt) => return Err(halt),
                }
            }
            open = left;
            if open.is_empty() || open.len() == before {
                return Ok(());
            }
        }
    }

    /// Ways to choose which processes the slots of a stuck state show, and which value each
    /// pointer was asked about. Any one of them that is impossible rules the state out.
    fn arrangements(&mut self, state: &State) -> Vec<Vec<T>> {
        let system = self.system;
        let pointers = &system.witnesses.pointers;
        let symbolic = system.world.procs.iter().any(|p| p.symbolic);
        let mut chosen: Vec<Vec<usize>> = Vec::new();
        if !symbolic || pointers.len() <= BESIDE {
            chosen.push((0..pointers.len()).collect());
        } else {
            for a in 0..pointers.len() {
                chosen.extend((a + 1..pointers.len()).map(|b| vec![a, b]));
            }
        }
        let mut asked: Vec<Vec<T>> = vec![Vec::new()];
        for pointer in pointers.iter().filter(|p| p.took) {
            let Some(Val::Int { t: pick, .. }) = state.globals.get(&pointer.pick()) else {
                continue;
            };
            let mut downs: BTreeSet<&String> = system
                .witnesses
                .counts
                .iter()
                .filter(|c| c.up.as_ref() == Some(&pointer.word))
                .filter_map(|c| c.down.as_ref())
                .collect();
            downs.extend(
                system
                    .witnesses
                    .lines
                    .iter()
                    .filter(|(up, _)| *up == pointer.word)
                    .map(|(_, down)| down),
            );
            let mut next = Vec::new();
            for down in downs {
                let Some(Val::Int { t, .. }) = state.globals.get(down) else {
                    continue;
                };
                let same = self.terms.eq(*pick, *t);
                next.extend(
                    asked
                        .iter()
                        .map(|a| a.iter().copied().chain([same]).collect::<Vec<T>>()),
                );
            }
            next.truncate(PICKS);
            if !next.is_empty() {
                asked = next;
            }
        }
        let mut out = Vec::new();
        for some in &chosen {
            let mut shown = Vec::new();
            for p in some.iter().map(|k| &pointers[*k]) {
                let Some(Val::Int { t: index, .. }) = state.globals.get(&p.index()) else {
                    continue;
                };
                for set in 0..system.world.procs.len() {
                    let Some(Val::Bool(member)) = state.globals.get(&p.of(set)) else {
                        continue;
                    };
                    let mut either = vec![self.terms.not(*member)];
                    for slot in state.slots.iter().filter(|s| s.set == set) {
                        let same = self.terms.eq(slot.index, *index);
                        either.push(self.terms.and(&[slot.exists, same]));
                    }
                    shown.push(self.terms.or(&either));
                }
            }
            out.extend(
                asked
                    .iter()
                    .map(|a| a.iter().chain(&shown).copied().collect::<Vec<T>>()),
            );
        }
        out
    }

    /// The claims that a state of a small real run breaks.
    fn walked(&self) -> BTreeMap<Id, Gap> {
        let (system, mut reached) = (self.system, BTreeMap::new());
        if !system.world.weak.is_empty() {
            return reached;
        }
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut pick = |sort: Sort| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            match sort {
                Sort::Scalar(_) => Value::Word(seed % 4),
                Sort::Array(_) => Value::Words(BTreeMap::new(), 0),
                Sort::Map(_) => unreachable!("[`super::super::beside`] answers for such programs"),
            }
        };
        for env in &self.reached {
            let mut now = env.clone();
            let whole = system
                .world
                .procs
                .iter()
                .enumerate()
                .filter(|(_, p)| p.symbolic)
                .all(|(set, shape)| {
                    let mut end = |t: T| self.terms.value(t, &mut now, &mut pick).word();
                    let shown = system.state.slots.iter().filter(|s| s.set == set).count() as u64;
                    end(shape.hi).saturating_sub(end(shape.lo)) <= shown
                });
            self.fails(env, whole, &mut reached, &mut pick);
        }
        reached
    }

    /// Whether a walk knows too little to say what `t` is.
    fn guesses(&self, t: T) -> bool {
        super::super::facts::reads(&self.terms, t, &self.unknown)
    }

    /// Records the claims that a reached state breaks. `whole` says that it shows every process.
    fn fails(
        &self,
        env: &Env,
        whole: bool,
        reached: &mut BTreeMap<Id, Gap>,
        pick: &mut dyn FnMut(Sort) -> Value,
    ) {
        let system = self.system;
        let mut env = env.clone();
        let (mut moves, mut waits) = (false, false);
        let values: Vec<(String, u64)> = system
            .params
            .iter()
            .map(|(name, t, _)| (name.clone(), env.get(t).map_or(0, Value::word)))
            .collect();
        let values = || values.clone();
        for stop in &system.stops {
            if !stop
                .here
                .iter()
                .all(|t| self.terms.value(*t, &mut env, pick).word() == 1)
            {
                continue;
            }
            let set = system.state.slots[stop.slot].set;
            moves |= self.guesses(stop.enabled)
                || self.terms.value(stop.enabled, &mut env, pick).word() == 1;
            waits |=
                !system.daemons[set] || self.terms.value(stop.locked, &mut env, pick).word() == 1;
            let mut drawn = env.clone();
            if stop.drawn
                || stop.facts.iter().any(|t| self.guesses(*t))
                || !stop
                    .facts
                    .iter()
                    .all(|t| self.terms.value(*t, &mut drawn, pick).word() == 1)
            {
                continue;
            }
            let hit = stop.sites.iter().find(|s| {
                s.kind.ends()
                    && !self.guesses(s.when)
                    && self.terms.value(s.when, &mut drawn, pick).word() == 1
            });
            let Some(site) = hit else { continue };
            reached
                .entry(if site.kind == Kind::Overflow {
                    Id::Overflow
                } else {
                    Id::Panic
                })
                .or_insert_with(|| Gap {
                    line: Some(site.line),
                    kind: Some(site.kind),
                    real: true,
                    pumped: false,
                    reason: match site.kind {
                        Kind::Overflow => "a run reaches an overflow".into(),
                        _ => "a run reaches a panic".into(),
                    },
                    example: Some(self.shown(&env)),
                    values: values(),
                });
        }
        if whole && waits && !moves {
            let reason = "a run reaches a state in which no process can step".to_owned();
            reached.entry(Id::Deadlock).or_insert_with(|| Gap {
                line: None,
                kind: None,
                real: true,
                pumped: false,
                reason,
                example: Some(self.shown(&env)),
                values: values(),
            });
        }
    }
}
