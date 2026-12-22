// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A long random walk against a model.

use crate::common::*;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, Args, DefId, Fields, Ix, LevelArgs, LevelId, Lit, LitId, Name, Terms, Tm, TmId,
};
use std::any::Any;
use std::collections::HashMap;
use std::fmt::Debug;

/// A small generator of its own, so that a seed means the same walk on every machine and toolchain.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() >> 11) as usize % n
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}

/// Who made a thing: the driver in its final tables, the driver in its region number so and so, or
/// the task arena number so and so.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Maker {
    Final,
    Region(u64),
    Task(u64),
}

/// A handle of any kind as the model remembers it.
#[derive(Clone, Copy, Debug)]
struct Made<H> {
    handle: H,
    maker: Maker,
    /// for a final term or run, a length of its table at which it was in it
    end: usize,
}

/// An arena that a call is made on, and who is the maker of what it adds now.
#[derive(Clone, Copy)]
struct Seat<'a> {
    ts: &'a Terms,
    makes: Maker,
    /// for the driver under a seal, the region, which it still reads
    sealed: Option<Maker>,
    /// for a task's arena, how long the four final tables were when it was opened
    snapshot: Option<[usize; 4]>,
}

/// A task's arena, its number, and how long it saw the four final tables to be when it was opened.
struct Task {
    number: u64,
    arena: Terms,
    snapshot: [usize; 4],
}

/// The places of the four tables in `Terms::final_lengths`.
const NODES: usize = 0;
const FIELDS: usize = 1;
const LEVEL_ARGS: usize = 2;
const ARGS: usize = 3;

impl<'a> Seat<'a> {
    fn driver(ts: &'a Terms, makes: Maker) -> Seat<'a> {
        Seat {
            ts,
            makes,
            sealed: None,
            snapshot: None,
        }
    }

    /// The driver's seat while `region` is sealed: what it adds is final.
    fn under_the_seal(ts: &'a Terms, region: Maker) -> Seat<'a> {
        Seat {
            sealed: Some(region),
            ..Seat::driver(ts, Maker::Final)
        }
    }

    /// The seat of a task's arena, whose snapshot must not have moved.
    fn of(task: &'a Task) -> Seat<'a> {
        assert_eq!(task.arena.final_lengths(), task.snapshot);
        Seat {
            ts: &task.arena,
            makes: Maker::Task(task.number),
            sealed: None,
            snapshot: Some(task.snapshot),
        }
    }

    /// The model's rule. Whether the arena in this seat holds the thing: a scratch thing if the
    /// arena made it and has not dropped it; a final thing always in the driver, and in a task's
    /// arena if it lay within the snapshot of its `table`. (`None`: a name or a level that was
    /// published before the first task's arena was opened.) What an arena holds it reads, and may
    /// build on. Under a seal the driver does not hold what is in the region: it adds final things,
    /// which name final things only.
    fn holds<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
        match (made.maker, self.makes, table) {
            (Maker::Final, Maker::Task(_), Some(table)) => {
                made.end <= self.snapshot.expect("a task's arena has one")[table]
            }
            (Maker::Final, ..) => true,
            (scratch, makes, _) => scratch == makes,
        }
    }

    /// Whether the arena in this seat reads the thing: what it holds, and under a seal the region.
    fn reads<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
        self.holds(made, table) || self.sealed == Some(made.maker)
    }

    /// [`Seat::holds`] for a run to build a node over. An EMPTY scratch run names nothing, so it is
    /// never stale: whoever made it, any node that is itself scratch may be built over it.
    fn holds_run<R>(&self, run: &Made<R>, table: usize, empty: bool) -> bool {
        if empty && run.maker != Maker::Final {
            self.makes != Maker::Final
        } else {
            self.holds(run, Some(table))
        }
    }

    fn made<H>(&self, handle: H, table: usize) -> Made<H> {
        Made {
            handle,
            maker: self.makes,
            end: self.ts.final_lengths()[table],
        }
    }
}

struct TermMade {
    made: Made<TmId>,
    node: Tm,
    /// how deep the term is, which the walk bounds
    depth: u32,
}

/// A run, and what was put in it.
type RunMade<Run, Entry> = (Made<Run>, Vec<Entry>);

/// A run of any of the three kinds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Run {
    Fields(Fields),
    LevelArgs(LevelArgs),
    Args(Args),
}

impl Run {
    /// The run that a node names, if its form names one.
    fn of(node: Tm) -> Option<Run> {
        match table_of(node) {
            "OVER_FIELDS" | "OVER_LEVELS" | "OVER_ARGS" => {}
            _ => return None,
        }
        Some(match node {
            Tm::RecTy(r) | Tm::Rec(r) => Run::Fields(r),
            Tm::Def(_, r)
            | Tm::DataTy(_, r)
            | Tm::Elim(_, r)
            | Tm::PathCon(_, r)
            | Tm::RecordTy(_, r) => Run::LevelArgs(r),
            Tm::Con(_, r)
            | Tm::ExtApp(r)
            | Tm::Sys(r)
            | Tm::TCoe(r)
            | Tm::Spec(r)
            | Tm::HCom(r)
            | Tm::VIn(r)
            | Tm::VProj(r)
            | Tm::Box(r)
            | Tm::Cap(r) => Run::Args(r),
            _ => unreachable!("{node:?} is in none of the three tables"),
        })
    }

    fn is_scratch(self) -> bool {
        match self {
            Run::Fields(r) => r.is_scratch(),
            Run::LevelArgs(r) => r.is_scratch(),
            Run::Args(r) => r.is_scratch(),
        }
    }

    /// The place of its table in `Terms::final_lengths`, and how many entries it has.
    fn table_and_len(self) -> (usize, usize) {
        match self {
            Run::Fields(r) => (FIELDS, r.len()),
            Run::LevelArgs(r) => (LEVEL_ARGS, r.len()),
            Run::Args(r) => (ARGS, r.len()),
        }
    }
}

/// Everything that any arena of the session has handed the caller, and what it was handed for.
#[derive(Default)]
struct Model {
    seed: u64,
    calls: u64,
    refusals: u64,
    /// how often each kind of call was answered, and how often refused
    seen: std::collections::BTreeMap<String, [u64; 2]>,
    /// how many definitions the door admitted as they were built, and how many as copies of what
    /// was built in a region
    admitted: [u64; 2],
    serial: u64,
    terms: Vec<TermMade>,
    place: HashMap<TmId, usize>,
    /// the places in `terms` of each maker's terms, in the order they were issued
    of: HashMap<Maker, Vec<usize>>,
    args: Vec<RunMade<Args, TmId>>,
    fields: Vec<RunMade<Fields, (Name, TmId)>>,
    level_args: Vec<RunMade<LevelArgs, LevelId>>,
    /// all of these that are not empty, and those that are final
    runs_issued: std::collections::HashSet<Run>,
    final_runs: std::collections::HashSet<Run>,
    names: Vec<(Made<Name>, String)>,
    levels: Vec<(Made<LevelId>, Level)>,
    lits: Vec<(Made<LitId>, Lit)>,
    /// the place, in the three lists, of what each task's arena minted
    minted: HashMap<Maker, usize>,
}

const DEEPEST: u32 = 10;

impl Model {
    /// Holds one call against the rule: a call that shows the arena only what it holds must answer,
    /// and the answer comes back; any other must be refused in words.
    #[track_caller]
    fn call<R: Debug>(
        &mut self,
        what: &str,
        seat: Seat,
        allowed: bool,
        call: impl FnOnce() -> R,
    ) -> Option<R> {
        self.judge(what, seat.makes, allowed, outcome(call))
    }

    /// [`Model::call`] for a call that has been made, on the arena that makes `makes`.
    #[track_caller]
    fn judge<R: Debug>(
        &mut self,
        what: &str,
        makes: Maker,
        allowed: bool,
        result: Result<R, Box<dyn Any + Send>>,
    ) -> Option<R> {
        self.calls += 1;
        if !self.seen.contains_key(what) {
            self.seen.insert(what.to_string(), [0, 0]);
        }
        self.seen.get_mut(what).expect("just entered")[usize::from(!allowed)] += 1;
        let here = |model: &Model| {
            format!(
                "seed {}, call {}, {what} in the arena that makes {makes:?}",
                model.seed, model.calls
            )
        };
        match (allowed, result) {
            (true, Ok(answer)) => Some(answer),
            (false, Err(refusal)) => {
                let said = words(&*refusal);
                assert!(
                    says_the_handle_names_nothing(&said),
                    "{}: refused, but in these words: {said}",
                    here(self)
                );
                self.refusals += 1;
                None
            }
            (true, Err(refusal)) => panic!(
                "{}: everything shown was alive there, and it was refused: {}",
                here(self),
                words(&*refusal)
            ),
            (false, Ok(answer)) => panic!(
                "{}: something shown names nothing there, and it answered {answer:?}",
                here(self)
            ),
        }
    }

    /// Enters a term that an arena has just issued. No handle is issued twice.
    fn enter(&mut self, seat: Seat, t: TmId, node: Tm, depth: u32) {
        assert_eq!(
            is_scratch(t),
            seat.makes != Maker::Final,
            "{t:?} from {:?}",
            seat.makes
        );
        let again = self.place.insert(t, self.terms.len());
        assert_eq!(
            again, None,
            "seed {}, call {}: {t:?} was issued twice",
            self.seed, self.calls
        );
        self.of
            .entry(seat.makes)
            .or_default()
            .push(self.terms.len());
        self.terms.push(TermMade {
            made: seat.made(t, NODES),
            node,
            depth,
        });
    }

    /// Enters a run that an arena has just issued. No run but an empty one is issued twice.
    fn enter_run(&mut self, seat: Seat, run: Run) {
        assert_eq!(
            run.is_scratch(),
            seat.makes != Maker::Final,
            "{run:?} from {:?}",
            seat.makes
        );
        let again = run.table_and_len().1 > 0 && !self.runs_issued.insert(run);
        assert!(
            !again,
            "seed {}, call {}: {run:?} was issued twice",
            self.seed, self.calls
        );
        if seat.makes == Maker::Final {
            self.final_runs.insert(run);
        }
    }

    /// Enters a name, a level and a literal that `maker` has interned for values that are new to
    /// the session, at one place in the three lists. No id is issued twice.
    fn mints(
        &mut self,
        maker: Maker,
        name: (Name, String),
        level: (LevelId, Level),
        lit: (LitId, Lit),
    ) {
        let again = self.names.iter().any(|n| n.0.handle == name.0)
            || self.levels.iter().any(|l| l.0.handle == level.0)
            || self.lits.iter().any(|l| l.0.handle == lit.0);
        assert!(
            !again,
            "seed {}: {maker:?} was issued an id again",
            self.seed
        );
        if maker != Maker::Final {
            self.minted.insert(maker, self.names.len());
        }
        fn made<H>(handle: H, maker: Maker) -> Made<H> {
            let end = 0;
            Made { handle, maker, end }
        }
        self.names.push((made(name.0, maker), name.1));
        self.levels.push((made(level.0, maker), level.1));
        self.lits.push((made(lit.0, maker), lit.1));
    }

    /// Enters a term that the kernel itself has handed the caller, if the caller did not have it:
    /// from now on it must read as it does now. (As deep as a term may be, so that nothing is built
    /// on it: the model does not know what it names.)
    fn handed(&mut self, ts: &Terms, makes: Maker, t: Option<TmId>) {
        if let Some(t) = t.filter(|t| !self.place.contains_key(t)) {
            self.enter(Seat::driver(ts, makes), t, ts.get(t), DEEPEST);
        }
    }

    /// Adds a universe to the driver's arena.
    fn universe(&mut self, rng: &mut Rng, g: &Globals, makes: Maker) {
        let node = Tm::Type(self.levels[rng.below(3)].0.handle);
        let t = g.terms().add(node);
        self.enter(Seat::driver(g.terms(), makes), t, node, 1);
        self.calls += 1;
    }

    /// A term: one time in six any that was ever issued, otherwise one that the seat reads. Lately
    /// issued ones come more often.
    fn some_term(&self, rng: &mut Rng, seat: Seat) -> usize {
        let lately = |rng: &mut Rng, n: usize| {
            if rng.one_in(2) {
                n - 1 - rng.below(n.min(48))
            } else {
                rng.below(n)
            }
        };
        if rng.one_in(6) {
            return lately(rng, self.terms.len());
        }
        let nothing = Vec::new();
        let finals = &self.of[&Maker::Final];
        let seen = finals.partition_point(|&k| seat.holds(&self.terms[k].made, Some(NODES)));
        let scratch = seat.sealed.unwrap_or(seat.makes);
        let own = (self.of.get(&scratch))
            .filter(|_| scratch != Maker::Final)
            .unwrap_or(&nothing);
        match (own.len(), seen) {
            (0, 0) => lately(rng, self.terms.len()),
            (n, seen) if seen == 0 || (n > 0 && rng.one_in(2)) => own[lately(rng, n)],
            (_, seen) => finals[lately(rng, seen)],
        }
    }

    /// The place of a name in `names` and of a level in `levels`: one time in six any, otherwise
    /// one that the seat holds, which is one of the three published at the start or the one that
    /// its own arena minted.
    fn some_interned(&self, rng: &mut Rng, seat: Seat) -> usize {
        match self.minted.get(&seat.makes) {
            _ if rng.one_in(6) => rng.below(self.names.len()),
            Some(&own) if rng.one_in(2) => own,
            _ => rng.below(3),
        }
    }

    fn holds_term(&self, seat: Seat, t: TmId) -> bool {
        seat.holds(&self.terms[self.place[&t]].made, Some(NODES))
    }

    fn depth(&self, ts: &[TmId]) -> u32 {
        ts.iter()
            .map(|t| self.terms[self.place[t]].depth)
            .max()
            .unwrap_or(0)
    }

    /// One call on `seat`, drawn at random: a read or a use of handles drawn from everything ever
    /// issued.
    fn act(&mut self, rng: &mut Rng, seat: Seat) {
        let ts = seat.ts;
        let some_terms = |model: &Model, rng: &mut Rng, n: usize| -> Vec<TmId> {
            (0..n)
                .map(|_| model.terms[model.some_term(rng, seat)].made.handle)
                .collect()
        };
        match rng.below(20) {
            // read a term
            0..=5 => {
                let known = &self.terms[self.some_term(rng, seat)];
                let (t, node, allowed) = (
                    known.made.handle,
                    known.node,
                    seat.reads(&known.made, Some(NODES)),
                );
                let read = self.call("get", seat, allowed, || ts.get(t));
                self.agrees(read, node);
            }
            // add a leaf
            6 => {
                let k = self.some_interned(rng, seat);
                let (level, lit) = (self.levels[k].0, self.lits[k].0);
                let (node, allowed) = [
                    (Tm::I0, true),
                    (Tm::Var(Ix(rng.below(3) as u32)), true),
                    (Tm::Type(level.handle), seat.holds(&level, None)),
                    (Tm::Lit(lit.handle), seat.holds(&lit, None)),
                ][rng.below(4)];
                if let Some(t) = self.call("add of a leaf", seat, allowed, || ts.add(node)) {
                    self.enter(seat, t, node, 1);
                }
            }
            // add a node that names terms directly
            7..=11 => {
                let (form, n, node) = DIRECT[rng.below(DIRECT.len())];
                let children = some_terms(self, rng, n);
                let (name, _) = self.names[self.some_interned(rng, seat)].clone();
                // (the first name is held everywhere, so it is no matter whether the form names it)
                let names_it =
                    node(name.handle, &children) != node(self.names[0].0.handle, &children);
                let depth = 1 + self.depth(&children);
                if depth > DEEPEST {
                    return;
                }
                let allowed = children.iter().all(|&c| self.holds_term(seat, c))
                    && (!names_it || seat.holds(&name, None));
                let node = node(name.handle, &children);
                if let Some(t) =
                    self.call(&format!("add of {form}"), seat, allowed, || ts.add(node))
                {
                    self.enter(seat, t, node, depth);
                }
            }
            // make a run
            12..=14 => {
                let n = rng.below(5);
                let terms = some_terms(self, rng, n);
                let held = terms.iter().all(|&t| self.holds_term(seat, t));
                match rng.below(3) {
                    0 => {
                        if let Some(run) = self.call("args", seat, held, || ts.args(&terms)) {
                            self.args.push((seat.made(run, ARGS), terms));
                            self.enter_run(seat, Run::Args(run));
                        }
                    }
                    1 => {
                        let names: Vec<Made<Name>> = (0..n)
                            .map(|_| self.names[self.some_interned(rng, seat)].0)
                            .collect();
                        let allowed = held && names.iter().all(|x| seat.holds(x, None));
                        let fields: Vec<(Name, TmId)> =
                            names.iter().map(|x| x.handle).zip(terms).collect();
                        if let Some(run) = self.call("fields", seat, allowed, || ts.fields(&fields))
                        {
                            self.fields.push((seat.made(run, FIELDS), fields));
                            self.enter_run(seat, Run::Fields(run));
                        }
                    }
                    _ => {
                        let levels: Vec<Made<LevelId>> = (0..n)
                            .map(|_| self.levels[self.some_interned(rng, seat)].0)
                            .collect();
                        let allowed = levels.iter().all(|l| seat.holds(l, None));
                        let levels: Vec<LevelId> = levels.iter().map(|l| l.handle).collect();
                        if let Some(run) =
                            self.call("level_args", seat, allowed, || ts.level_args(&levels))
                        {
                            self.level_args.push((seat.made(run, LEVEL_ARGS), levels));
                            self.enter_run(seat, Run::LevelArgs(run));
                        }
                    }
                }
            }
            // add a node over a run, or read a run (an empty one has nothing to read)
            15..=18 => {
                let reading = rng.one_in(2);
                match rng.below(3) {
                    0 if !self.args.is_empty() => {
                        let k = some_run(rng, &self.args, |run| seat.reads(run, Some(ARGS)));
                        let (run, terms) = self.args[k].clone();
                        if reading && !terms.is_empty() {
                            let (held, i) = (seat.reads(&run, Some(ARGS)), rng.below(terms.len()));
                            let read = self.call("arg", seat, held, || ts.arg(run.handle, i));
                            self.agrees(read, terms[i]);
                            let read = self.call("arg_vec", seat, held, || ts.arg_vec(run.handle));
                            self.agrees(read, terms);
                            return;
                        }
                        let node = match terms.len() {
                            2 | 4 if rng.one_in(2) => Tm::Sys(run.handle),
                            2..=4 if rng.one_in(2) => Tm::ExtApp(run.handle),
                            _ => Tm::Con(SOME_CON, run.handle),
                        };
                        let held = seat.holds_run(&run, ARGS, terms.is_empty());
                        self.add_over("add over an argument run", seat, node, held, &terms);
                    }
                    1 if !self.fields.is_empty() => {
                        let k = some_run(rng, &self.fields, |run| seat.reads(run, Some(FIELDS)));
                        let (run, fields) = self.fields[k].clone();
                        if reading && !fields.is_empty() {
                            let (held, i) =
                                (seat.reads(&run, Some(FIELDS)), rng.below(fields.len()));
                            let read = self.call("field", seat, held, || ts.field(run.handle, i));
                            self.agrees(read, fields[i]);
                            return;
                        }
                        let node = [Tm::RecTy(run.handle), Tm::Rec(run.handle)][rng.below(2)];
                        let terms: Vec<TmId> = fields.iter().map(|f| f.1).collect();
                        let held = seat.holds_run(&run, FIELDS, terms.is_empty());
                        self.add_over("add over a field run", seat, node, held, &terms);
                    }
                    2 if !self.level_args.is_empty() => {
                        let held = |run: &Made<LevelArgs>| seat.reads(run, Some(LEVEL_ARGS));
                        let (run, levels) =
                            self.level_args[some_run(rng, &self.level_args, held)].clone();
                        if reading && !levels.is_empty() {
                            let (held, i) = (held(&run), rng.below(levels.len()));
                            let read = self.call("level_arg_id", seat, held, || {
                                ts.level_arg_id(run.handle, i)
                            });
                            self.agrees(read, levels[i]);
                            return;
                        }
                        let held = seat.holds_run(&run, LEVEL_ARGS, levels.is_empty());
                        let node = Tm::Def(DefId(0), run.handle);
                        self.add_over("add over a level run", seat, node, held, &[]);
                    }
                    _ => {}
                }
            }
            // read a name, a level and a literal
            _ => {
                let (name, spelled) = self.names[self.some_interned(rng, seat)].clone();
                let held = seat.holds(&name, None);
                let read = self.call("name_str", seat, held, || ts.name_str(name.handle));
                self.agrees(read.map(|s| s.to_string()), spelled);
                let (level, value) = self.levels[self.some_interned(rng, seat)].clone();
                let held = seat.holds(&level, None);
                let read = self.call("get_level", seat, held, || ts.get_level(level.handle));
                self.agrees(read, value);
                let (lit, payload) = self.lits[self.some_interned(rng, seat)].clone();
                let held = seat.holds(&lit, None);
                let read = self.call("get_lit", seat, held, || ts.get_lit(lit.handle));
                self.agrees(read, payload);
            }
        }
    }

    /// What a read answered, if it did, is what the model remembers.
    #[track_caller]
    fn agrees<T: PartialEq + Debug>(&self, read: Option<T>, remembered: T) {
        if let Some(read) = read {
            assert_eq!(read, remembered, "seed {}, call {}", self.seed, self.calls);
        }
    }

    /// Adds `node`, which is over a run of `terms`. The arena must hold the run (`held`). The DRIVER
    /// then holds the terms too, and the walk fails if it ever does not. A task's arena can hold a
    /// published run and not yet the terms it names: reading those is what it is then refused. It is
    /// added twice, with a third node that names both, so that a `keep` of the third
    /// meets one run under two nodes.
    fn add_over(&mut self, what: &str, seat: Seat, node: Tm, held: bool, terms: &[TmId]) {
        let depth = 1 + self.depth(terms);
        if depth >= DEEPEST {
            return;
        }
        assert!(
            !held || seat.snapshot.is_some() || terms.iter().all(|&t| self.holds_term(seat, t)),
            "seed {}, call {}: the driver holds a run and not a term it names",
            self.seed,
            self.calls
        );
        let Some(first) = self.call(what, seat, held, || seat.ts.add(node)) else {
            return;
        };
        self.enter(seat, first, node, depth);
        let second = seat.ts.add(node);
        self.enter(seat, second, node, depth);
        let both = Tm::App(first, second);
        self.enter(seat, seat.ts.add(both), both, depth + 1);
        self.calls += 2;
    }

    /// The first half of a [`keep`] of `given` by the driver, whose region is open or sealed: notes
    /// what they reach and say. The caller then makes the call on [`Keeping::held`].
    fn before_a_keep(&mut self, driver: Seat, given: Vec<TmId>) -> Keeping {
        let allowed =
            (given.iter()).all(|t| driver.reads(&self.terms[self.place[t]].made, Some(NODES)));
        let (mut said, mut runs) = (HashMap::new(), std::collections::HashSet::new());
        if allowed {
            for &t in given.iter().filter(|&&t| is_scratch(t)) {
                meaning(driver.ts, t, &mut said);
            }
            said.retain(|&t, _| is_scratch(t));
            runs.extend(said.keys().filter_map(|&t| Run::of(driver.ts.get(t))));
            runs.retain(|run| !self.final_runs.contains(run));
        }
        // one copy of each scratch term and of each scratch run that is reached
        let mut grows_by = [said.len(), 0, 0, 0];
        for (table, len) in runs.into_iter().map(Run::table_and_len) {
            grows_by[table] += len;
        }
        Keeping {
            held: given.clone(),
            given,
            allowed,
            said,
            lengths: driver.ts.final_lengths(),
            grows_by,
            region: driver.sealed.unwrap_or(driver.makes),
        }
    }

    /// The second half. If the driver read every term given, every scratch term they reach has a
    /// copy that says the same, the copies stand one after another in the originals' order, the
    /// final tables have grown by them and by one copy of each scratch run and no more, the handles
    /// are rewritten to the copies, and the copies are entered as final terms. If not, the call was
    /// refused in words and has left the handles and the final tables as they were. Returns
    /// whether it was answered.
    fn after_a_keep(
        &mut self,
        keeping: Keeping,
        ts: &Terms,
        result: Result<Vec<(TmId, TmId)>, Box<dyn Any + Send>>,
    ) -> bool {
        let Keeping {
            given,
            held,
            allowed,
            said,
            lengths,
            grows_by,
            region,
        } = keeping;
        let Some(copies) = self.judge("keep", region, allowed, result) else {
            self.agrees(Some((held, ts.final_lengths())), (given, lengths));
            return false;
        };
        let grown = [NODES, FIELDS, LEVEL_ARGS, ARGS].map(|k| ts.final_lengths()[k] - lengths[k]);
        self.agrees(Some(grown), grows_by);
        let mut reached: Vec<TmId> = said.keys().copied().collect();
        reached.sort_unstable();
        self.agrees(Some(copies.iter().map(|c| c.0).collect()), reached);
        let mut says = HashMap::new();
        for (k, &(old, new)) in copies.iter().enumerate() {
            self.agrees(Some(new.index() as usize), lengths[NODES] + k);
            self.agrees(Some(meaning(ts, new, &mut says)), said[&old]);
            let depth = self
                .place
                .get(&old)
                .map_or(DEEPEST, |&k| self.terms[k].depth);
            self.enter(Seat::driver(ts, Maker::Final), new, ts.get(new), depth);
        }
        let copy_of: HashMap<TmId, TmId> = copies.into_iter().collect();
        let rewritten: Vec<TmId> = (given.iter())
            .map(|old| *copy_of.get(old).unwrap_or(old))
            .collect();
        self.agrees(Some(held), rewritten);
        true
    }

    /// A type and a body to submit. With them, what they say, if the driver reads both: final
    /// ones, and ones of its region, which it can copy. One time in four they are `Type 1` and
    /// `Type 0`, newly built, which is admitted. Otherwise they are drawn at random.
    fn roots(&mut self, rng: &mut Rng, driver: Seat) -> ([TmId; 2], Option<[u64; 2]>) {
        let roots = if rng.one_in(4) {
            [1, 0].map(|n| {
                let node = Tm::Type(self.levels[n].0.handle);
                let t = driver.ts.add(node);
                self.enter(driver, t, node, 1);
                t
            })
        } else {
            [0, 1].map(|_| self.terms[self.some_term(rng, driver)].made.handle)
        };
        let read =
            (roots.iter()).all(|t| driver.reads(&self.terms[self.place[t]].made, Some(NODES)));
        let said = read.then(|| roots.map(|t| meaning(driver.ts, t, &mut HashMap::new())));
        (roots, said)
    }

    /// Submits `ty` and `body` at the session's door, with no region open. The door takes them if
    /// they are final (`said` is then what they say, or what they are copies of says), and what it
    /// installs says the same. `way` is the place in [`Model::admitted`] to count it in.
    fn submit(&mut self, g: &mut Globals, roots: [TmId; 2], said: Option<[u64; 2]>, way: usize) {
        self.serial += 1;
        let name = format!("d{}", self.serial);
        let result = outcome(|| g.add_definition(&name, &[], roots[0], roots[1]));
        // (a node that the wire has no bytes for is a panic, and nothing is installed)
        if matches!(&result, Err(it) if words(&**it).contains("the kernel does not answer")) {
            return;
        }
        match self.judge("add_definition", Maker::Final, said.is_some(), result) {
            // (a refusal may name a term: a handle that the kernel hands the caller)
            Some(Err(refusal)) => self.handed(g.terms(), Maker::Final, refusal.term),
            Some(Ok(d)) => {
                self.admitted[way] += 1;
                self.installed(g, d, said);
            }
            None => {}
        }
    }

    /// A definition that a door has admitted says what the caller gave the door.
    fn installed(&self, g: &Globals, d: DefId, said: Option<[u64; 2]>) {
        let d = g.def(d).expect("it was admitted");
        let roots = [d.ty, d.body.term().expect("it was given a body")];
        self.agrees(
            said,
            roots.map(|t| meaning(g.terms(), t, &mut HashMap::new())),
        );
    }
}

/// A [`keep`] between its two halves ([`Model::before_a_keep`]).
struct Keeping {
    given: Vec<TmId>,
    /// for the call to rewrite
    held: Vec<TmId>,
    allowed: bool,
    /// what each scratch term that the given ones reach says
    said: HashMap<TmId, u64>,
    lengths: [usize; 4],
    /// by how much the call should make each of the final tables grow
    grows_by: [usize; 4],
    region: Maker,
}

/// The place of a run in `all`: one time in six any, otherwise one that the seat holds, if a few
/// draws find one. Lately made ones come more often.
fn some_run<R, E>(rng: &mut Rng, all: &[(Made<R>, E)], held: impl Fn(&Made<R>) -> bool) -> usize {
    let n = all.len();
    let any = rng.one_in(6);
    let mut draw = || {
        if rng.one_in(2) {
            n - 1 - rng.below(n.min(24))
        } else {
            rng.below(n)
        }
    };
    (0..8)
        .map(|_| draw())
        .find(|&k| any || held(&all[k].0))
        .unwrap_or(0)
}

/// The walk. Returns how many calls it made and how many of them were refused.
///
/// # Panics
/// If a call's outcome is not what the model's rule says, or if some kind of call was never
/// answered or never refused (the walk would then say nothing about it).
fn random_walk(seed: u64, calls: u64) -> (u64, u64) {
    let mut g = crate::judged::judged(Globals::with_limits(
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
            nodes: 1 << 23,
            runs: 1 << 23,
            interned: 1 << 12,
        }),
    ));
    let rng = &mut Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut model = Model {
        seed,
        ..Default::default()
    };
    for (n, spelled) in ["x", "a", "b"].into_iter().enumerate() {
        let (value, payload) = (Level::constant(n as u32), literal(&[n as u8]));
        model.mints(
            Maker::Final,
            (g.terms().name(spelled), spelled.into()),
            (g.terms().level(value.clone()), value),
            (g.terms().lit(payload.clone()).0, payload),
        );
    }
    g.terms().settle();
    let first = g.terms().add(Tm::I0);
    model.enter(Seat::driver(g.terms(), Maker::Final), first, Tm::I0, 1);
    let mut tasks: Vec<Task> = Vec::new();

    // What is done the same way whether the region is open or not: a call on the driver or on one
    // of the task arenas, a task arena opened or dropped, a publication of what can be published.
    fn anywhere(model: &mut Model, rng: &mut Rng, driver: Seat, tasks: &mut Vec<Task>) {
        match rng.below(60) {
            0 if tasks.len() < 4 => {
                model.serial += 1;
                let (number, arena) = (model.serial, Terms::over(driver.ts.shared()));
                let snapshot = arena.final_lengths();
                assert_eq!(
                    snapshot[NODES],
                    driver.ts.shared().len(),
                    "what is published"
                );
                let spelled = format!("minted-{number}");
                let value = Level::param(LevelParam(number as u32), 1);
                let payload = literal(&number.to_le_bytes());
                model.mints(
                    Maker::Task(number),
                    (arena.name(&spelled), spelled),
                    (arena.level(value.clone()), value),
                    (arena.lit(payload.clone()).0, payload),
                );
                tasks.push(Task {
                    number,
                    arena,
                    snapshot,
                });
            }
            1 if !tasks.is_empty() => {
                tasks.remove(rng.below(tasks.len()));
            }
            2 => driver.ts.settle(),
            n if n % 2 == 0 && !tasks.is_empty() => {
                let task = &tasks[rng.below(tasks.len())];
                model.act(rng, Seat::of(task));
            }
            _ => model.act(rng, driver),
        }
    }

    while model.calls < calls {
        model.serial += 1;
        let serial = model.serial;
        let driver = Seat::driver(g.terms(), Maker::Final);
        match rng.below(100) {
            // close what is open and publish it
            0..=2 => {
                g.discard_open_terms();
                g.terms().settle();
            }
            // the session's door
            3..=8 => {
                let (roots, said) = model.roots(rng, driver);
                model.submit(&mut g, roots, said, 0);
            }
            9 => model.universe(rng, &g, Maker::Final),
            // the region, until its guard ends
            10..=14 => {
                let region = Maker::Region(serial);
                // a keep that ended the guard, and what its roots said if they are to be submitted
                let mut ended_by = None;
                {
                    let g: &Globals = &g;
                    let (mut guard, mut sealed) = (Some(g.terms().scratch()), false);
                    while let Some(open) = guard.take() {
                        let driver = if sealed {
                            Seat::under_the_seal(g.terms(), region)
                        } else {
                            Seat::driver(g.terms(), region)
                        };
                        match rng.below(50) {
                            0 => drop(open),
                            1 => {
                                let given = (0..rng.below(4))
                                    .map(|_| model.terms[model.some_term(rng, driver)].made.handle)
                                    .collect();
                                let mut keeping = model.before_a_keep(driver, given);
                                let result = outcome(|| keep(driver.ts, open, &mut keeping.held));
                                ended_by = Some((keeping, result, None));
                            }
                            2 | 3 => {
                                let (roots, said) = model.roots(rng, driver);
                                let mut keeping = model.before_a_keep(driver, roots.to_vec());
                                let result = outcome(|| keep(driver.ts, open, &mut keeping.held));
                                ended_by = Some((keeping, result, Some(said)));
                            }
                            4 | 5 => {
                                open.seal();
                                sealed = true;
                                guard = Some(open);
                            }
                            6 => {
                                model.universe(rng, g, driver.makes);
                                guard = Some(open);
                            }
                            _ => {
                                anywhere(&mut model, rng, driver, &mut tasks);
                                guard = Some(open);
                            }
                        }
                    }
                }
                if let Some((keeping, result, to_submit)) = ended_by {
                    let copies = [keeping.held.first(), keeping.held.last()].map(|t| t.copied());
                    let kept = model.after_a_keep(keeping, g.terms(), result);
                    if let (true, Some(said), [Some(ty), Some(body)]) = (kept, to_submit, copies) {
                        model.submit(&mut g, [ty, body], said, 1);
                    }
                }
            }
            _ => anywhere(&mut model, rng, driver, &mut tasks),
        }
    }
    assert!(
        g.trust_report().is_clean_under::<crate::judged::Decides>(),
        "{:?}",
        g.trust_report()
    );
    assert!(
        model.admitted.iter().all(|&n| n > 20),
        "seed {seed}: admitted as they were built, and as copies: {:?}",
        model.admitted
    );
    for (what, [answered, refused]) in &model.seen {
        assert!(
            *answered > 0 && *refused > 0,
            "seed {seed}: {what}: {answered} answered, {refused} refused"
        );
    }
    (model.calls, model.refusals)
}

/// Over a million calls, in four walks, on the driver and up to four task arenas, with handles of
/// every age and origin passed between them: whatever a read answers for a handle is what was added
/// under that handle, a call that shows an arena only what it holds is never refused, and every
/// other call is refused in words. No handle is issued twice. Under a seal the driver reads its
/// region and builds nothing on it, and what it copies out of the region says what the original said. (`ANTT_SCRATCH_WALK_CALLS` and `ANTT_SCRATCH_WALK_SEED` set the length of each
/// walk and the first seed.)
///
/// This fails if any arena ever answers for a handle that it did not issue or has dropped, whatever
/// lies in that place now.
#[test]
fn whatever_a_handle_reads_as_is_what_was_added_under_it() {
    let number = |name: &str, otherwise: u64| {
        (std::env::var(name).ok()).map_or(otherwise, |n| n.parse().expect("a number"))
    };
    let calls = number("ANTT_SCRATCH_WALK_CALLS", 250_000);
    let seed = number("ANTT_SCRATCH_WALK_SEED", 20_260_929);
    let clock = std::time::Instant::now();
    let walks: Vec<(u64, u64)> = std::thread::scope(|scope| {
        let walks: Vec<_> = (0..4)
            .map(|k| scope.spawn(move || random_walk(seed + k, calls)))
            .collect();
        (walks.into_iter())
            .map(|w| w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
            .collect()
    });
    println!(
        "four walks from seed {seed}: (calls, refusals) {walks:?}, {:?}",
        clock.elapsed()
    );
    // (so that the walk cannot pass by never showing an arena anything stale, or only that)
    for (calls, refusals) in walks {
        assert!(
            refusals > calls / 10 && refusals < calls / 2,
            "{refusals} refusals in {calls} calls"
        );
    }
}
