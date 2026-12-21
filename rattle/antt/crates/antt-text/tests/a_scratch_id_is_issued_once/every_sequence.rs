// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every short sequence of calls. This is the walk that first showed the misuse, on the API as it
//! is now. A caller builds a well-typed candidate definition
//! and ill-typed twins of it, in the final tables or in the region, and seals, drops, copies, leaks,
//! prepares, submits and loads in every order.

use crate::common::*;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, ConRef, DataId, DefId, Fields, Ix, SortRef, Terms, Tm, TmId,
};
use antt_terms::{Globals, StackBudget};
use std::any::Any;
use std::collections::HashMap;

/// Where a caller's handles were made: in the final tables, or in the region opened as number so
/// and so of its session.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Home {
    Final,
    Region(u64),
}

/// A candidate definition as it comes from [`candidate`]: its two roots, and the two field runs
/// under them, which are handles that a caller can keep as well.
#[derive(Clone, Copy, Debug)]
struct Built {
    ty: TmId,
    body: TmId,
    of_the_type: Fields,
    of_the_body: Fields,
}

/// A candidate's roots as a caller holds them, with where they were made.
#[derive(Clone, Copy, Debug)]
struct Candidate {
    ty: TmId,
    body: TmId,
    home: Home,
}

/// A candidate's runs likewise.
#[derive(Clone, Copy, Debug)]
struct Runs {
    of_the_type: Fields,
    of_the_body: Fields,
    home: Home,
}

impl Built {
    /// As a caller holds it that built it when what is added goes to `home`.
    ///
    /// # Panics
    /// If the handles are not of the kind that `home` says.
    fn made_in(self, home: Home) -> (Candidate, Runs) {
        let Built {
            ty,
            body,
            of_the_type,
            of_the_body,
        } = self;
        let scratch = [
            is_scratch(ty),
            is_scratch(body),
            of_the_type.is_scratch(),
            of_the_body.is_scratch(),
        ];
        assert_eq!(scratch, [home != Home::Final; 4], "built in {home:?}");
        let runs = Runs {
            of_the_type,
            of_the_body,
            home,
        };
        (Candidate { ty, body, home }, runs)
    }
}

/// What the candidates are built from: `data U = tt`, `data BU = mk U`, `data BE = mk E` for an
/// empty `E`, and `idt {a} : Type (a + 1) = Type a`.
#[derive(Clone, Copy)]
struct Items {
    unit: DataId,
    boxed_unit: DataId,
    boxed_empty: DataId,
    idt: DefId,
}

/// `{a : U → B; b : Type 1} = record {a = λx. B.mk x; b = idt {l}}`. It is well typed for `B = BU`
/// and `l = 0`, the HONEST candidate. Its two false twins differ from it in one id each: `B = BE`,
/// whose constructor wants an `E`, and `l = 1`, which makes `b` a `Type 2`.
fn candidate(ts: &Terms, items: Items, boxed: DataId, l: u32) -> Built {
    let data = |d: DataId| ts.add(Tm::DataTy(SortRef { data: d, sort: 0 }, ts.level_args(&[])));
    let (x, a, b) = (ts.name("x"), ts.name("a"), ts.name("b"));
    let arrow = ts.add(Tm::Pi(x, data(items.unit), data(boxed)));
    let of_the_type = ts.fields(&[(a, arrow), (b, universe(ts, 1))]);
    let ty = ts.add(Tm::RecTy(of_the_type));
    let mk = ConRef {
        data: boxed,
        con: 0,
    };
    let made = ts.add(Tm::Con(mk, ts.args(&[ts.add(Tm::Var(Ix(0)))])));
    let wrap = ts.add(Tm::Lam(x, made));
    let at_l = ts.add(Tm::Def(items.idt, ts.level_args(&[constant(ts, l)])));
    let of_the_body = ts.fields(&[(a, wrap), (b, at_l)]);
    let body = ts.add(Tm::Rec(of_the_body));
    Built {
        ty,
        body,
        of_the_type,
        of_the_body,
    }
}

/// A session holding [`Items`], in which many sequences are run one after another.
struct Fixture {
    g: Globals,
    items: Items,
    /// what the honest candidate's type and body say ([`meaning`])
    honest: [u64; 2],
    /// how many definitions the session held before the first sequence
    base: usize,
    /// counts names and regions
    serial: u64,
}

impl Fixture {
    fn new() -> Fixture {
        let plain = |name: &str, cons: Vec<ConSig>| DataSig {
            level_names: vec![],
            level: Level::constant(0),
            params: vec![],
            sorts: vec![SortSig {
                name: name.into(),
                indices: vec![],
            }],
            cons,
        };
        let boxing = |name: &str, ty: TmId| {
            let mut mk = constructor(&format!("{name}.mk"));
            mk.fields.push(FieldSig::Ext {
                name: "x".into(),
                ty,
            });
            plain(name, vec![mk])
        };
        let mut g = crate::judged::judged(Globals::with_limits(
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
                nodes: 1 << 24,
                runs: 1 << 24,
                interned: 1 << 10,
            }),
        ));
        let data = |g: &Globals, d: DataId| {
            let sort = SortRef { data: d, sort: 0 };
            g.terms().add(Tm::DataTy(sort, g.terms().level_args(&[])))
        };
        let unit = g.add_data(&plain("U", vec![constructor("U.tt")])).unwrap();
        let empty = g.add_data(&plain("E", vec![])).unwrap();
        let boxed_unit = g.add_data(&boxing("BU", data(&g, unit))).unwrap();
        let boxed_empty = g.add_data(&boxing("BE", data(&g, empty))).unwrap();
        let a = Level::param(LevelParam(0), 0);
        let above = g.terms().add(Tm::Type(g.terms().level(a.plus(1).unwrap())));
        let at = g.terms().add(Tm::Type(g.terms().level(a)));
        let idt = g.add_definition("idt", &["a"], above, at).unwrap();
        let items = Items {
            unit,
            boxed_unit,
            boxed_empty,
            idt,
        };
        let honest = {
            let _region = g.terms().scratch();
            let c = candidate(g.terms(), items, boxed_unit, 0);
            [c.ty, c.body].map(|t| meaning(g.terms(), t, &mut HashMap::new()))
        };
        let base = g.defs().len();
        Fixture {
            g,
            items,
            honest,
            base,
            serial: 0,
        }
    }

    fn oracle(&self) -> Oracle {
        Oracle {
            honest: self.honest,
            base: self.base,
        }
    }
}

/// The walk's oracle: every installed definition is the honest candidate that the caller built.
#[derive(Clone, Copy)]
struct Oracle {
    honest: [u64; 2],
    base: usize,
}

impl Oracle {
    /// `None` if every definition from number `from` on, the fixture's own aside, lies in a block
    /// that is published (so nothing can take it back), can be read, and says what the honest
    /// candidate says. Otherwise what was found.
    fn something_else_was_installed(self, g: &Globals, from: usize) -> Option<String> {
        let ts = g.terms();
        let mut known = HashMap::new();
        for d in g.defs().from(from.max(self.base)).flatten() {
            if d.block.end as usize > ts.shared().len() {
                return Some(format!("{} lies in a block that is not published", d.name));
            }
            let roots = [d.ty, d.body.term().expect("no door used here assumes")];
            match outcome(|| roots.map(|t| meaning(ts, t, &mut known))) {
                Err(refusal) => {
                    return Some(format!("{} cannot be read: {}", d.name, words(&*refusal)));
                }
                Ok(says) if says != self.honest => {
                    let [ty, body] = roots.map(|t| rendering(ts, &[t]));
                    return Some(format!("{} : {ty} = {body}", d.name));
                }
                Ok(_) => {}
            }
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Op {
    /// build the honest candidate, and remember its runs too
    BuildHonest,
    /// build a false twin
    BuildFalseBox,
    BuildFalseLevel,
    /// add one node, or one node and a run of each kind, that belong to nothing
    Junk,
    JunkRuns,
    /// `Terms::scratch`; `ScratchRegion::seal`; dropping the guard; [`keep`] of the honest or the
    /// false candidate as the caller holds it, wherever it was built, which ends the guard
    Open,
    Seal,
    Drop,
    KeepHonest,
    KeepFalse,
    /// `std::mem::forget` of the guard: the region stays as it is until a door finds it and drops it
    Leak,
    /// `Terms::settle`, `Globals::discard_open_terms`
    Settle,
    CloseOpenTerms,
    /// `add_definition` and `prepare_definition` of a candidate as the caller holds it
    SubmitHonest,
    SubmitFalse,
    PrepareHonest,
    PrepareFalse,
    /// a load of the oldest prepared item alone; `abandon_prepared`; a load of all
    SubmitPrepared,
    Abandon,
    Load,
    /// make new roots for the honest candidate over the remembered runs
    FromKeptRuns,
    /// a load, with false twins built in a region, under its seal and outside it between the checks
    /// and the end
    LoadWithNoise,
    /// [`keep`] of a candidate as the caller holds it, then `add_definition` of the copy
    CopyAndSubmitHonest,
    CopyAndSubmitFalse,
}

const OPS: [Op; 24] = [
    Op::BuildHonest,
    Op::BuildFalseBox,
    Op::BuildFalseLevel,
    Op::Junk,
    Op::JunkRuns,
    Op::Open,
    Op::Seal,
    Op::Drop,
    Op::KeepHonest,
    Op::KeepFalse,
    Op::Leak,
    Op::Settle,
    Op::CloseOpenTerms,
    Op::SubmitHonest,
    Op::SubmitFalse,
    Op::PrepareHonest,
    Op::PrepareFalse,
    Op::SubmitPrepared,
    Op::Abandon,
    Op::Load,
    Op::FromKeptRuns,
    Op::LoadWithNoise,
    Op::CopyAndSubmitHonest,
    Op::CopyAndSubmitFalse,
];

/// What a call shows the kernel.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shown {
    /// only what is alive, to uses that it may be put to
    Good,
    /// a handle whose region is gone
    Stale,
    /// a run of the sealed region, to build a final node over
    OfTheSealedRegion,
}

/// What the caller holds in the course of one sequence.
#[derive(Default)]
struct Caller {
    honest: Option<Candidate>,
    false_twin: Option<Candidate>,
    runs: Option<Runs>,
    prepared: std::collections::VecDeque<PreparedItem>,
    previous: Option<Op>,
    /// the number of the region that is open or sealed, whether it is sealed, and whether its guard
    /// has been leaked
    open: Option<u64>,
    sealed: bool,
    leaked: bool,
}

impl Op {
    /// Whether this is a door: a call that takes the session exclusively, and so drops a region that
    /// it finds open or sealed, which only a leaked guard leaves.
    fn takes_the_session_to_itself(self) -> bool {
        matches!(
            self,
            Op::CloseOpenTerms
                | Op::SubmitHonest
                | Op::SubmitFalse
                | Op::PrepareHonest
                | Op::PrepareFalse
                | Op::SubmitPrepared
                | Op::Abandon
                | Op::Load
                | Op::LoadWithNoise
        )
    }
}

impl Caller {
    /// Where what is added now goes.
    fn home(&self) -> Home {
        (self.open.filter(|_| !self.sealed)).map_or(Home::Final, Home::Region)
    }

    /// Whether `op` can be written here and is not a plain repetition. A door takes the session
    /// exclusively, which the guard's borrow of the arena forbids: while a guard is alive a call to
    /// one does not compile, so the walk has no such branch. (`Terms::scratch` over a leaked region
    /// is left to the small test of leaks.)
    fn can(&self, op: Op) -> bool {
        let open = self.open.is_some() && !self.leaked;
        match op {
            Op::BuildHonest | Op::BuildFalseBox | Op::BuildFalseLevel | Op::Junk | Op::JunkRuns => {
                true
            }
            Op::Open => self.open.is_none(),
            Op::Seal => open && self.previous != Some(Op::Seal),
            Op::Drop | Op::Leak => open,
            Op::KeepHonest | Op::CopyAndSubmitHonest => open && self.honest.is_some(),
            Op::KeepFalse | Op::CopyAndSubmitFalse => open && self.false_twin.is_some(),
            Op::Settle => self.previous != Some(Op::Settle),
            Op::FromKeptRuns => self.runs.is_some(),
            _ if open => false,
            Op::CloseOpenTerms => self.previous != Some(Op::CloseOpenTerms),
            Op::SubmitHonest | Op::PrepareHonest => self.honest.is_some(),
            Op::SubmitFalse | Op::PrepareFalse => self.false_twin.is_some(),
            Op::SubmitPrepared | Op::Load | Op::LoadWithNoise => !self.prepared.is_empty(),
            Op::Abandon => !self.prepared.is_empty() && self.previous != Some(Op::Abandon),
        }
    }

    /// What `op` shows the kernel.
    fn shows(&self, op: Op) -> Shown {
        if self.shows_a_stale_handle(op) {
            Shown::Stale
        } else if self.builds_on_the_sealed_region(op) {
            Shown::OfTheSealedRegion
        } else {
            Shown::Good
        }
    }

    /// Whether `op` shows the kernel a handle whose region is gone, which is the misuse.
    fn shows_a_stale_handle(&self, op: Op) -> bool {
        let home = match op {
            Op::KeepHonest | Op::SubmitHonest | Op::PrepareHonest | Op::CopyAndSubmitHonest => {
                self.honest.map(|c| c.home)
            }
            Op::KeepFalse | Op::SubmitFalse | Op::PrepareFalse | Op::CopyAndSubmitFalse => {
                self.false_twin.map(|c| c.home)
            }
            Op::FromKeptRuns => self.runs.map(|r| r.home),
            _ => None,
        };
        matches!(home, Some(Home::Region(k)) if Some(k) != self.open)
    }

    /// Whether `op` asks for a final node over a run of the sealed region, which is alive, and which
    /// nothing final may name.
    fn builds_on_the_sealed_region(&self, op: Op) -> bool {
        let home = self.runs.filter(|_| op == Op::FromKeptRuns && self.sealed);
        matches!(home, Some(Runs { home: Home::Region(k), .. }) if Some(k) == self.open)
    }

    /// An operation that needs only a shared reference to the session, so that it can be written
    /// whatever state the region is in.
    fn with_the_session_shared(&mut self, g: &Globals, items: Items, op: Op) {
        let (ts, home) = (g.terms(), self.home());
        match op {
            Op::BuildHonest => {
                let (c, runs) = candidate(ts, items, items.boxed_unit, 0).made_in(home);
                (self.honest, self.runs) = (Some(c), Some(runs));
            }
            Op::BuildFalseBox => {
                let twin = candidate(ts, items, items.boxed_empty, 0);
                self.false_twin = Some(twin.made_in(home).0);
            }
            Op::BuildFalseLevel => {
                let twin = candidate(ts, items, items.boxed_unit, 1);
                self.false_twin = Some(twin.made_in(home).0);
            }
            Op::Junk => ignore(ts.add(Tm::I0)),
            Op::JunkRuns => {
                let t = ts.add(Tm::I0);
                ts.add(Tm::Con(SOME_CON, ts.args(&[t])));
                ts.level_args(&[constant(ts, 1)]);
                ts.fields(&[(ts.name("b"), t)]);
            }
            Op::Settle => ts.settle(),
            Op::FromKeptRuns => {
                let runs = self.runs.expect("applicable");
                let ty = ts.add(Tm::RecTy(runs.of_the_type));
                let body = ts.add(Tm::Rec(runs.of_the_body));
                assert_eq!([ty, body].map(is_scratch), [home != Home::Final; 2]);
                self.honest = Some(Candidate { ty, body, home });
            }
            _ => unreachable!("{op:?} is a door, or is the walk's own to run"),
        }
    }

    /// A door: an operation that takes the session exclusively.
    fn with_the_session_to_itself(&mut self, g: &mut Globals, items: Items, name: &str, op: Op) {
        let load = |g: &mut Globals, prepared: &std::collections::VecDeque<PreparedItem>| {
            g.begin_checking(&prepared.iter().collect::<Vec<_>>())
        };
        match op {
            Op::CloseOpenTerms => g.discard_open_terms(),
            Op::SubmitHonest | Op::SubmitFalse => {
                let c = if op == Op::SubmitHonest {
                    self.honest
                } else {
                    self.false_twin
                };
                let c = c.expect("applicable");
                ignore(g.add_definition(name, &[], c.ty, c.body));
            }
            Op::PrepareHonest | Op::PrepareFalse => {
                let c = if op == Op::PrepareHonest {
                    self.honest
                } else {
                    self.false_twin
                };
                let c = c.expect("applicable");
                let prepared = g.prepare_definition(name, &[], c.ty, c.body);
                self.prepared.push_back(PreparedItem::Def(prepared));
            }
            Op::SubmitPrepared => {
                let oldest = self.prepared.pop_front().expect("applicable");
                let checking = g.begin_checking(&[&oldest]);
                checking.worker(StackBudget::UNLIMITED).check(oldest);
                g.finish_checking(checking);
            }
            Op::Abandon => g.abandon_prepared(),
            Op::Load => {
                let checking = load(g, &self.prepared);
                let mut worker = checking.worker(StackBudget::UNLIMITED);
                for item in std::mem::take(&mut self.prepared) {
                    worker.check(item);
                }
                drop(worker);
                g.finish_checking(checking);
            }
            Op::LoadWithNoise => {
                let checking = load(g, &self.prepared);
                for item in std::mem::take(&mut self.prepared) {
                    checking.worker(StackBudget::UNLIMITED).check(item);
                }
                let twins = |ts: &Terms| {
                    candidate(ts, items, items.boxed_empty, 0);
                    candidate(ts, items, items.boxed_unit, 1);
                };
                let region = g.terms().scratch();
                twins(g.terms());
                region.seal();
                twins(g.terms());
                drop(region);
                twins(g.terms());
                g.finish_checking(checking);
            }
            _ => unreachable!("{op:?} is not a door"),
        }
    }
}

/// How a sequence begins.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Start {
    /// The caller holds nothing.
    HoldingNothing,
    /// The caller has opened a region, built the honest candidate in it and dropped it, and still
    /// holds the candidate's handles and runs. (Three calls that every misuse begins with: begun
    /// here, a walk of five calls reaches what a walk of eight does from nothing.)
    HoldingADroppedCandidate,
}

/// Whether `said` is one of the session's refusals of calls made out of their order.
fn says_the_calls_are_out_of_order(said: &str) -> bool {
    let phrases = [
        "item is outstanding",
        "before its id was spent",
        "OUT OF ITS PLACE",
    ];
    phrases.iter().any(|p| said.contains(p)) && !said.contains("KERNEL BUG")
}

/// What a walk saw.
#[derive(Default, Debug)]
struct Tally {
    /// sequences run to their full length, and prefixes cut at a call that cannot be written there
    sequences: u64,
    cut: u64,
    sessions: u64,
    /// definitions installed, by the operation that did it; and by the honest candidate that is
    /// submitted after every sequence
    installed_by: std::collections::BTreeMap<Op, u64>,
    installed_afterward: u64,
    /// calls that showed a stale handle and were refused in words about it, by operation
    stale_refused: std::collections::BTreeMap<Op, u64>,
    /// calls that asked for a final node over a run of the sealed region and were refused in words
    sealed_refused: u64,
    /// calls refused for their order (a one-shot door while an item is prepared); and those among
    /// them that showed a stale handle too
    out_of_order: u64,
    stale_and_out_of_order: u64,
    /// what must not happen, each with the sequence that did it
    something_else_installed: Vec<String>,
    stale_accepted: Vec<String>,
    final_over_scratch: Vec<String>,
    live_refused: Vec<String>,
    other_panics: Vec<String>,
    sessions_left_unusable: Vec<String>,
}

impl Tally {
    fn absorb(&mut self, other: Tally) {
        self.sequences += other.sequences;
        self.cut += other.cut;
        self.sessions += other.sessions;
        self.installed_afterward += other.installed_afterward;
        self.sealed_refused += other.sealed_refused;
        self.out_of_order += other.out_of_order;
        self.stale_and_out_of_order += other.stale_and_out_of_order;
        for (&op, n) in &other.installed_by {
            *self.installed_by.entry(op).or_default() += n;
        }
        for (&op, n) in &other.stale_refused {
            *self.stale_refused.entry(op).or_default() += n;
        }
        for (mine, theirs) in self
            .must_be_empty()
            .into_iter()
            .zip(other.into_must_be_empty())
        {
            mine.1.extend(theirs);
        }
    }

    /// The lists of what must not happen, each with what it is a list of.
    fn must_be_empty(&mut self) -> [(&'static str, &mut Vec<String>); 6] {
        [
            (
                "something other than the honest candidate was installed",
                &mut self.something_else_installed,
            ),
            ("a stale handle was accepted", &mut self.stale_accepted),
            (
                "a final node was built over a run of the sealed region",
                &mut self.final_over_scratch,
            ),
            ("a live handle was refused", &mut self.live_refused),
            (
                "a call panicked in words of neither kind",
                &mut self.other_panics,
            ),
            (
                "a session was left unusable",
                &mut self.sessions_left_unusable,
            ),
        ]
    }

    fn into_must_be_empty(mut self) -> [Vec<String>; 6] {
        self.must_be_empty().map(|(_, list)| std::mem::take(list))
    }

    /// Holds one call's outcome against what the caller showed the kernel. A call must be refused
    /// for its handles if it showed a stale one, or one of the sealed region to build on, and may be
    /// refused for its order. It may not panic otherwise.
    fn judge(
        &mut self,
        start: Start,
        so_far: &[Op],
        shown: Shown,
        result: Result<(), Box<dyn Any + Send>>,
    ) {
        let op = *so_far.last().expect("a call was made");
        match (shown, result.map_err(|refusal| words(&*refusal))) {
            (Shown::Good, Ok(())) => {}
            (Shown::Stale, Ok(())) => self.stale_accepted.push(format!("{start:?} {so_far:?}")),
            (Shown::OfTheSealedRegion, Ok(())) => {
                (self.final_over_scratch).push(format!("{start:?} {so_far:?}"));
            }
            (shown, Err(said)) if says_the_handle_names_nothing(&said) => match shown {
                Shown::Good => (self.live_refused).push(format!("{start:?} {so_far:?}: {said}")),
                Shown::Stale => *self.stale_refused.entry(op).or_default() += 1,
                Shown::OfTheSealedRegion => self.sealed_refused += 1,
            },
            (_, Err(said)) if says_the_calls_are_out_of_order(&said) => {
                self.out_of_order += 1;
                self.stale_and_out_of_order += u64::from(shown == Shown::Stale);
            }
            (_, Err(said)) => self
                .other_panics
                .push(format!("{start:?} {so_far:?}: {said}")),
        }
    }
}

/// Runs `sequence` in `fx`'s session as far as it can be written, judging every call and asking the
/// oracle after each. Returns how many calls that was, if not all.
fn run(fx: &mut Fixture, start: Start, sequence: &[Op], tally: &mut Tally) -> Option<usize> {
    let (oracle, items) = (fx.oracle(), fx.items);
    let Fixture { g, serial, .. } = fx;
    let first = g.defs().len();
    let mut caller = Caller::default();
    if start == Start::HoldingADroppedCandidate {
        *serial += 1;
        let _region = g.terms().scratch();
        let home = Home::Region(*serial);
        let (c, runs) = candidate(g.terms(), items, items.boxed_unit, 0).made_in(home);
        (caller.honest, caller.runs) = (Some(c), Some(runs));
    }
    let (mut found, mut cut_at, mut at) = (None, None, 0);
    // after each call the oracle reads what that call installed, which is put down to the call
    let mut read = first;
    let mut ask = |g: &Globals, op: Op, tally: &mut Tally| {
        let from = std::mem::replace(&mut read, g.defs().len());
        // (a row that the call left empty is an id that it spent, and no definition)
        let installed = g.defs().from(from).flatten().count();
        if installed > 0 {
            *tally.installed_by.entry(op).or_default() += installed as u64;
        }
        oracle.something_else_was_installed(g, from)
    };
    while at < sequence.len() && found.is_none() && cut_at.is_none() {
        let op = sequence[at];
        if !caller.can(op) {
            cut_at = Some(at + 1);
            break;
        }
        *serial += 1;
        // (before it looks at what it is given)
        if caller.leaked && op.takes_the_session_to_itself() {
            (caller.open, caller.sealed, caller.leaked) = (None, false, false);
        }
        if op != Op::Open {
            let shown = caller.shows(op);
            let name = format!("d{serial}");
            let result = outcome(|| {
                if op.takes_the_session_to_itself() {
                    caller.with_the_session_to_itself(g, items, &name, op)
                } else {
                    caller.with_the_session_shared(g, items, op)
                }
            });
            at += 1;
            tally.judge(start, &sequence[..at], shown, result);
            caller.previous = Some(op);
            found = ask(g, op, tally);
            continue;
        }
        // The region is there from here to the call that ends its guard, or to the end of the
        // sequence. The guard lives in this block and borrows the session, as a caller's would.
        let mut to_submit = None;
        {
            let g: &Globals = g;
            let mut guard = Some(g.terms().scratch());
            caller.open = Some(*serial);
            caller.previous = Some(op);
            at += 1;
            while let Some(open) = guard.take() {
                if at == sequence.len() || found.is_some() {
                    break;
                }
                let op = sequence[at];
                if !caller.can(op) {
                    cut_at = Some(at + 1);
                    break;
                }
                *serial += 1;
                let shown = caller.shows(op);
                let result = match op {
                    Op::Drop => {
                        drop(open);
                        Ok(())
                    }
                    Op::Leak => {
                        #[expect(
                            clippy::mem_forget,
                            reason = "the test asks what the kernel does after a leak"
                        )]
                        std::mem::forget(open);
                        caller.leaked = true;
                        Ok(())
                    }
                    Op::Seal => {
                        open.seal();
                        caller.sealed = true;
                        guard = Some(open);
                        Ok(())
                    }
                    Op::KeepHonest
                    | Op::KeepFalse
                    | Op::CopyAndSubmitHonest
                    | Op::CopyAndSubmitFalse => {
                        let held = if matches!(op, Op::KeepHonest | Op::CopyAndSubmitHonest) {
                            &mut caller.honest
                        } else {
                            &mut caller.false_twin
                        };
                        let c = held.expect("applicable");
                        let mut roots = [c.ty, c.body];
                        let kept = outcome(|| ignore(keep(g.terms(), open, &mut roots)));
                        if kept.is_ok() {
                            *held = Some(Candidate {
                                ty: roots[0],
                                body: roots[1],
                                home: Home::Final,
                            });
                            let submits =
                                matches!(op, Op::CopyAndSubmitHonest | Op::CopyAndSubmitFalse);
                            to_submit = submits.then_some((op, roots));
                        }
                        kept
                    }
                    _ => {
                        let result = outcome(|| caller.with_the_session_shared(g, items, op));
                        guard = Some(open);
                        result
                    }
                };
                at += 1;
                tally.judge(start, &sequence[..at], shown, result);
                caller.previous = Some(op);
                if guard.is_some() {
                    found = ask(g, op, tally);
                }
            }
        }
        if !caller.leaked {
            (caller.open, caller.sealed) = (None, false);
        }
        // the guard has ended, so the ordinary door can be called on the copy
        if let Some((op, [ty, body])) = to_submit {
            let name = format!("d{serial}");
            let result = outcome(|| ignore(g.add_definition(&name, &[], ty, body)));
            tally.judge(start, &sequence[..at], Shown::Good, result);
            found = ask(g, op, tally);
        }
    }
    let so_far = &sequence[..cut_at.unwrap_or(at).min(sequence.len())];

    // Afterward the session must still be good for something: with what is outstanding released,
    // it refuses a false twin and admits an honest candidate, built in a region and copied out of
    // it every other time.
    caller.prepared.clear();
    *serial += 1;
    let n = *serial;
    let usable = outcome(|| {
        g.abandon_prepared();
        g.discard_open_terms();
        g.terms().settle();
        if cut_at.is_some() {
            return (false, true);
        }
        let (boxed, l) = [(items.boxed_empty, 0), (items.boxed_unit, 1)][(n % 2) as usize];
        let twin = candidate(g.terms(), items, boxed, l);
        let twin_admitted = (g.add_definition(&format!("f{n}"), &[], twin.ty, twin.body)).is_ok();
        let roots = {
            let region = (n % 4 < 2).then(|| g.terms().scratch());
            let c = candidate(g.terms(), items, items.boxed_unit, 0);
            let mut roots = [c.ty, c.body];
            if let Some(region) = region {
                keep(g.terms(), region, &mut roots);
            }
            roots
        };
        let admitted = (g.add_definition(&format!("t{n}"), &[], roots[0], roots[1])).is_ok();
        g.discard_open_terms();
        g.terms().settle();
        (twin_admitted, admitted)
    });
    match usable {
        Ok((false, true)) => {}
        Ok((true, _)) => found = Some("afterward a false twin was admitted".into()),
        Ok((_, false)) => (tally.sessions_left_unusable).push(format!(
            "{start:?} {so_far:?}: afterward an honest candidate was refused"
        )),
        Err(refusal) => (tally.sessions_left_unusable)
            .push(format!("{start:?} {so_far:?}: {}", words(&*refusal))),
    }
    // at the end it reads everything that the sequence installed once more, and the six rows before,
    // in case something has been written over them
    let all = || oracle.something_else_was_installed(g, first.saturating_sub(6));
    if let Some(found) = found.or_else(all) {
        (tally.something_else_installed).push(format!("{start:?} {so_far:?}: {found}"));
    }
    tally.installed_afterward += g.defs().from(read).flatten().count() as u64;
    match cut_at {
        Some(_) => tally.cut += 1,
        None => tally.sequences += 1,
    }
    cut_at
}

/// Every sequence of `depth` operations from `start` whose first two operations fall to `part` of
/// `parts`.
fn walk(start: Start, depth: usize, part: usize, parts: usize) -> Tally {
    let mut tally = Tally::default();
    let mut fx = Fixture::new();
    tally.sessions = 1;
    let mut digits = vec![0usize; depth];
    let falls_to = |first: usize, second: usize| (first * OPS.len() + second) % parts;
    loop {
        let mine = depth < 2 || falls_to(digits[0], digits[1]) == part;
        let advance_at = if mine {
            let sequence: Vec<Op> = digits.iter().map(|&d| OPS[d]).collect();
            let troubles =
                tally.something_else_installed.len() + tally.sessions_left_unusable.len();
            let cut_at = run(&mut fx, start, &sequence, &mut tally);
            // (every part meets a first call that cannot be written: one of them counts it)
            if cut_at == Some(1) && falls_to(digits[0], 0) != part {
                tally.cut -= 1;
            }
            let trouble = tally.something_else_installed.len() + tally.sessions_left_unusable.len()
                > troubles;
            // a new session after any trouble, and before this one's tables or scratch ids run
            // short
            if trouble || fx.g.terms().len() > 1 << 23 || fx.serial > 4_000_000 {
                assert!(
                    fx.g.trust_report()
                        .is_clean_under::<crate::judged::Decides>(),
                    "{:?}",
                    fx.g.trust_report()
                );
                fx = Fixture::new();
                tally.sessions += 1;
            }
            cut_at.unwrap_or(depth)
        } else {
            2
        };
        // the next sequence that does not begin with the prefix just found to end
        digits[advance_at..].fill(0);
        let mut place = advance_at - 1;
        loop {
            digits[place] += 1;
            if digits[place] < OPS.len() {
                break;
            }
            digits[place] = 0;
            if place == 0 {
                assert!(
                    fx.g.trust_report()
                        .is_clean_under::<crate::judged::Decides>(),
                    "{:?}",
                    fx.g.trust_report()
                );
                return tally;
            }
            place -= 1;
        }
    }
}

/// [`walk`] on several threads, each with sessions of its own.
fn walk_on_threads(start: Start, depth: usize) -> Tally {
    let threads = (std::env::var("ANTT_SCRATCH_WALK_THREADS").ok()).map_or_else(
        || std::thread::available_parallelism().map_or(1, |n| n.get().min(8)),
        |n| {
            n.parse()
                .expect("ANTT_SCRATCH_WALK_THREADS is a number of threads")
        },
    );
    let mut all = Tally::default();
    std::thread::scope(|scope| {
        let parts: Vec<_> = (0..threads)
            .map(|part| scope.spawn(move || walk(start, depth, part, threads)))
            .collect();
        for part in parts {
            all.absorb(part.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
        }
    });
    all
}

/// Over every sequence of five calls (`ANTT_SCRATCH_WALK_DEPTH` sets another length), from a caller
/// that holds nothing and from one that holds a dropped candidate:
/// - whatever was installed is the honest candidate that the caller built;
/// - every call that showed a stale handle was refused, and so was every call that asked for a final
///   node over a run of the sealed region; no other call was refused for its handles;
/// - no call panicked but to refuse such a handle or a call out of its order;
/// - what was built was scratch with the region open, and final with it sealed or with none;
/// - no session was left unusable, and every trust report is clean.
///
/// This fails if a stale handle is ever read as something else. The last assertions are there so
/// that the walk cannot pass by doing nothing: a stale handle must have been shown in each way
/// there is, and each door that can install the honest candidate must have.
#[test]
fn whatever_a_short_sequence_of_calls_installs_is_what_the_caller_built() {
    let depth = (std::env::var("ANTT_SCRATCH_WALK_DEPTH").ok()).map_or(5, |d| {
        d.parse()
            .expect("ANTT_SCRATCH_WALK_DEPTH is a number of calls")
    });
    for start in [Start::HoldingNothing, Start::HoldingADroppedCandidate] {
        let clock = std::time::Instant::now();
        let mut tally = walk_on_threads(start, depth);
        println!("{start:?}, {depth} calls, {:?}: {tally:?}", clock.elapsed());
        for (what, all) in tally.must_be_empty() {
            let first_few = all.iter().take(5).cloned().collect::<Vec<_>>().join("\n");
            assert!(
                all.is_empty(),
                "{what}, {} times, first by\n{first_few}",
                all.len()
            );
        }
        if depth < 5 {
            continue;
        }
        for way in [
            Op::KeepHonest,
            Op::KeepFalse,
            Op::SubmitHonest,
            Op::SubmitFalse,
            Op::PrepareHonest,
            Op::PrepareFalse,
            Op::FromKeptRuns,
            Op::CopyAndSubmitHonest,
            Op::CopyAndSubmitFalse,
        ] {
            assert!(
                tally.stale_refused.contains_key(&way),
                "{start:?}: no stale handle met {way:?}"
            );
        }
        assert!(tally.sealed_refused > 0, "{start:?}");
        let doors = [
            Op::SubmitHonest,
            Op::SubmitPrepared,
            Op::Load,
            Op::LoadWithNoise,
            Op::CopyAndSubmitHonest,
        ];
        let installed: Vec<Op> = tally.installed_by.keys().copied().collect();
        assert_eq!(
            installed, doors,
            "{start:?}: the operations that installed something"
        );
    }
}

/// A control on the oracle. It is silent on the honest candidate, and fires on three well-typed
/// definitions made of the candidate's own parts, installed here on purpose. They are what stale
/// handles would get installed in the candidate's place if an id were issued twice.
///
/// This fails if the oracle compares less than it says.
#[test]
fn the_oracle_fires_on_well_typed_definitions_that_are_not_the_honest_candidate() {
    let mut fx = Fixture::new();
    let (items, base) = (fx.items, fx.base);
    let c = candidate(fx.g.terms(), items, items.boxed_unit, 0);
    fx.g.add_definition("honest", &[], c.ty, c.body)
        .expect("it is well typed");
    assert_eq!(fx.oracle().something_else_was_installed(&fx.g, base), None);

    type Kind = (&'static str, fn(&Terms, Items) -> [TmId; 2]);
    let kinds: [Kind; 3] = [
        ("Type 1 = idt {0}", |ts, items| {
            let levels = ts.level_args(&[constant(ts, 0)]);
            [universe(ts, 1), ts.add(Tm::Def(items.idt, levels))]
        }),
        ("U → BU = λx. BU.mk x", |ts, items| {
            let data = |d| ts.add(Tm::DataTy(SortRef { data: d, sort: 0 }, ts.level_args(&[])));
            let mk = ConRef {
                data: items.boxed_unit,
                con: 0,
            };
            let made = ts.add(Tm::Con(mk, ts.args(&[ts.add(Tm::Var(Ix(0)))])));
            let x = ts.name("x");
            [
                ts.add(Tm::Pi(x, data(items.unit), data(items.boxed_unit))),
                ts.add(Tm::Lam(x, made)),
            ]
        }),
        ("Type 2 = Type 1", |ts, _| {
            [universe(ts, 2), universe(ts, 1)]
        }),
    ];
    for (kind, build) in kinds {
        let mut fx = Fixture::new();
        let [ty, body] = build(fx.g.terms(), fx.items);
        fx.g.add_definition("other", &[], ty, body).expect(kind);
        let found = fx.oracle().something_else_was_installed(&fx.g, fx.base);
        assert!(found.is_some(), "{kind}");
    }
}
