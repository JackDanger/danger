// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies on threads. The walk through a module publishes an abstract definition by its statement, as a promise, and queues its body.
//! When it needs a verdict, or the module ends, the queue is worked off by several threads, and the results are taken in in the order of the text.

use super::walks::{Of, Workers};
use super::*;
use crate::elab::hand::Stand;
use antt_terms::globals::{Kept, Promise};
use antt_terms::syntax::DefId;
use antt_text::digest::HashedAsStored as _;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

/// What the walk has promised of a definition.
#[derive(Clone)]
pub(super) struct Promised {
    pub symbol: DefId,
    symbols_name: String,
    pub holder: String,
    pub held: DefId,
    pub constant: DefId,
    constants_name: String,
    /// the symbol's number in the unfolding order
    pub number: u128,
    /// what the kernel took for the symbol, and for the constant
    pub took: [antt_terms::globals::TaskCost; 2],
}

impl Promised {
    /// of the symbol, the holder and the constant
    pub(super) fn names(&self) -> [&str; 3] {
        [&self.symbols_name, &self.holder, &self.constants_name]
    }
}

/// How the group in hand is admitted: in place, or through a promise.
#[derive(Default)]
pub(super) enum Turn {
    #[default]
    InPlace,
    /// the walk reads its signature; `Some` once it is promised
    Promising(Option<Box<(Promised, Promise)>>),
    /// another thread checks its body; `Some` once it has
    OnAHand(Box<Promised>, Option<Box<FunctionOutcome>>),
    /// the walk takes in what that thread left, and the panics that it caught
    TakingIn(Option<(Box<FunctionOutcome>, Vec<crate::report::Caught>)>),
}

/// A promised group, for the walk.
pub(super) struct Waiting {
    declared: Declared,
    keyed: Option<crate::incr::key::KeyParts>,
    record_use: RecordUse,
    sealed_as: SealedAs,
    row: GlobalId,
    is_built: bool,
    without_the_flag: Option<crate::records::RecordKey>,
    /// where the term arena stood
    at: u32,
    /// the places of its report, its reads and its items in the module's lists
    slots: [usize; 3],
    looked: Vec<GlobalId>,
    watched: [crate::elab::Watched; 2],
}

/// The same, for whoever checks its body.
struct Body {
    group: Scoped,
    stand: Stand,
    place: u32,
    rebinds: Vec<String>,
    promised: Promised,
    /// the earlier bodies of the queue that its text names
    cites: Vec<usize>,
    refused: AtomicBool,
    /// how many refusals the round had when nothing under it was found refused
    clear_at: AtomicUsize,
    is_built: bool,
    work: Mutex<Work>,
}

enum Work {
    Owed(Promise, Box<crate::incr::Recorder>),
    Done(Box<Done>),
    Taken,
}

struct Done {
    /// The type that the run kept, if it kept one, has the promised type's cache hash, which covers bound names and shared nodes, and the kernel did not refuse it ([`Ahead::type_was_not_taken`]).
    /// Less will not do: the promised constant keeps the promised type.
    type_is_as_promised: bool,
    outcome: Box<FunctionOutcome>,
    kept: Result<Kept, Promise>,
    recorder: crate::incr::Recorder,
    caught: Vec<crate::report::Caught>,
    looked: Vec<GlobalId>,
    watched: [crate::elab::Watched; 2],
    missed: Vec<(usize, u32)>,
    asked: Option<usize>,
    asked_around: std::collections::BTreeSet<String>,
    supposed: crate::elab::Supposing,
}

/// What [`Elaborating::admit_recorded`] goes on from, for a group that was promised.
pub(super) struct Resumed {
    pub row: GlobalId,
    pub record_use: RecordUse,
    /// `None`: the group is elaborated again, in place
    pub recorder: Option<crate::incr::Recorder>,
    pub items: Vec<DefId>,
    pub watched: [crate::elab::Watched; 2],
    pub missed: Vec<(usize, u32)>,
    pub supposed: crate::elab::Supposing,
}

/// What a group is run again from ([`Elaborating::may_run_again`]).
pub(super) struct Again {
    keyed: Option<crate::incr::key::KeyParts>,
    names: Vec<(TokIx, GlobalId)>,
    free_names: Vec<(String, Option<String>)>,
    asked: Option<usize>,
    asked_around: std::collections::BTreeSet<String>,
    found: Option<crate::records::RecordKey>,
}

/// What a module's walk has promised, and with what it decides to promise.
#[derive(Default)]
pub(super) struct Ahead {
    /// the group in hand ran in place past a promise, and is to be run again
    pub again: bool,
    /// [`super::to_come::ToCome::chain`]
    pub chain: usize,
    places: Option<Arc<dyn Places>>,
    workers: Option<Arc<Workers>>,
    #[cfg(test)]
    own_workers: Option<walks::Employed>,
    /// the walk's own place, and when it began or its last round ended
    own: Option<usize>,
    began: Option<Instant>,
    /// whoever submits the group in hand waits for its reports
    pub verdict_is_wanted: bool,
    pub turn: Turn,
    /// the kernel refused a body before it checked it, while it compared its type with the promised one. One thread makes no such comparison, so that refusal does not stand.
    pub type_was_not_taken: bool,
    pub resumed: Option<Resumed>,
    waiting: Vec<Waiting>,
    bodies: Vec<Body>,
    of_row: Map<GlobalId, usize>,
    /// the kernel's names of the promised definitions and of their symbols
    names: std::collections::BTreeSet<String>,
    /// what an abstract definition has lately taken
    lately: Duration,
    /// what the walk has spent on the promises that wait
    promising: Duration,
    /// what the rounds so far have taken with their promises, and what their bodies took one by one
    rounds: [Duration; 2],
    /// after how many rounds in a row the first was no less
    in_vain: u32,
    has_promised: bool,
    /// help was at hand when the group in hand came up (asked once, since what is settled for it goes by that)
    is_helped: bool,
    /// the panics that were caught in runs which did not count
    caught: Vec<crate::report::Caught>,
}

#[cfg(test)]
thread_local! {
    /// So many helpers in the checks that this thread runs, and every body that may be is promised, also with none.
    pub(crate) static HELPERS: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// a limit at which each body on this thread is said to have stopped once
    pub(crate) static STOPPED_ONCE: std::cell::Cell<Option<Limit>> = const { std::cell::Cell::new(None) };
    /// how many rounds there were
    pub(crate) static ROUNDS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// how many results were taken, and how many dropped
    pub(crate) static TAKEN: std::cell::Cell<[u32; 2]> = const { std::cell::Cell::new([0; 2]) };
}

#[cfg(test)]
struct Always(AtomicUsize);

#[cfg(test)]
impl Places for Always {
    fn jobs(&self) -> usize {
        1
    }
    fn one_is_idle(&self) -> bool {
        true
    }
    fn one_is_wanted(&self) -> bool {
        false
    }
    fn take(&self) -> Option<usize> {
        self.0
            .try_update(Relaxed, Relaxed, |n| n.checked_sub(1))
            .ok()
    }
    fn give_back(&self, _: usize) {
        self.0.fetch_add(1, Relaxed);
    }
    fn alone_for(&self) -> Duration {
        Duration::ZERO
    }
}

impl Ahead {
    /// A module's walk begins.
    pub(super) fn begins(&mut self, places: Option<Arc<dyn Places>>, workers: Arc<Workers>) {
        #[cfg(test)]
        let (places, workers) = HELPERS.get().map_or((places, workers), |n| {
            let own = walks::Employed::new(n, antt_terms::StackBudget::UNLIMITED, None);
            let workers = Arc::clone(&self.own_workers.insert(own).0);
            (Some(Arc::new(Always(AtomicUsize::new(n + 1)))), workers)
        });
        self.own = places.as_ref().and_then(|it| it.take());
        (self.places, self.began) = (places, Some(Instant::now()));
        self.workers = Some(workers);
    }

    /// [`Places::draws`]
    pub(super) fn is_drawn(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.draws().is_some())
    }

    /// A walk that began with no place takes one when there is one.
    pub(super) fn looks_for_a_place(&mut self) {
        if self.own.is_none() {
            self.own = self.places.as_ref().and_then(|it| it.take());
        }
    }

    /// Whether to promise: help is at hand, and others wait already or it looks worth its price, which is a statement read twice. So short bodies are promised only on a chain
    /// that all wait for. While the rounds have saved no time, the walk goes on alone after each for twice as long.
    fn a_helper_may_come(&self) -> bool {
        let (Some(places), Some(began)) = (&self.places, self.began) else {
            return false;
        };
        let alone_for = match self.in_vain {
            0 if self.has_promised => Duration::ZERO,
            n => places.alone_for() * (1 << n.min(6)),
        };
        match self.waiting.is_empty() {
            false => self.is_helped,
            true => {
                began.elapsed() >= alone_for
                    && self.lately >= places.alone_for() / if self.presses() { 30 } else { 1 }
                    && self.help_is_at_hand()
            }
        }
    }

    fn help_is_at_hand(&self) -> bool {
        let at_hand =
            |it: &Arc<dyn Places>| it.one_is_idle() || it.lend_to_bodies() && self.goes_first();
        self.places.as_ref().is_some_and(at_hand)
    }

    /// Whether its bodies may go before other modules' jobs. (A walk on the calling thread has no chain: beside it all the pool's threads would be one too many.)
    fn goes_first(&self) -> bool {
        let heaviest = |it: &Arc<Workers>| it.is_among_the_heaviest(self.chain);
        self.chain > 0 && self.presses() && self.workers.iter().all(heaviest)
    }

    /// Whether all wait for this walk's chain.
    fn presses(&self) -> bool {
        let both = self.places.as_ref().zip(self.workers.as_ref());
        both.is_some_and(|(places, workers)| workers.all_wait_for(self.chain, places.jobs()))
    }

    /// An abstract definition was elaborated in place, in this time.
    pub(super) fn one_took(&mut self, time: Duration) {
        self.lately = (self.lately * 3 + time) / 4;
    }

    /// Whether `name` is that of a promised definition, of its symbol, or one under its name.
    fn holds(&self, name: &str) -> bool {
        let above = name.match_indices('.').map(|(at, _)| &name[..at]);
        above.chain([name]).any(|name| self.names.contains(name))
    }
}

impl Drop for Ahead {
    fn drop(&mut self) {
        if let (Some(places), Some(own)) = (&self.places, self.own) {
            places.give_back(own);
        }
    }
}

/// How many bodies wait at most.
const A_ROUND: usize = 512;

/// More stack, in bytes, than one level of a text's nesting takes.
const A_LEVEL: usize = 24 << 10;

/// An abstract definition with no hole: what cites it needs its statement alone. Not an axiom, a pattern or an instance (which later groups take up without citing it), nor one with a clause that did not scope.
fn may_be_promised(group: &Scoped) -> bool {
    use crate::elab::scan::{a_header_holds_a_hole, holds_a_hole};
    let ScopedKind::Function { ty, clauses, .. } = &group.kind else {
        return false;
    };
    let refused =
        |c: &crate::scope::Clause| matches!(group.ast.get(c.body), crate::ast::Tm::Refused(_));
    group.sealing.opaque
        && !group.sealing.axiom
        && !group.sealing.bundle
        && !group.sealing.pattern
        && !group.sealing.instance
        && !holds_a_hole(&group.ast, *ty, clauses)
        && !a_header_holds_a_hole(&group.ast, &group.modules)
        && !clauses.iter().any(refused)
}

/// The globals that the signature names, and the telescopes of the blocks around it.
fn named_by_the_statement(group: &Scoped) -> Vec<GlobalId> {
    use crate::ast::{Head, Tm};
    let ScopedKind::Function { ty, .. } = &group.kind else {
        unreachable!("a function's group");
    };
    let binders = group.modules.iter().flat_map(|block| &block.1);
    let mut todo: Vec<_> = binders.map(|b| b.ty).chain([*ty]).collect();
    let (mut parts, mut named) = (Vec::new(), Vec::new());
    while let Some(node) = todo.pop() {
        if let Tm::Head(head) | Tm::OpApp { op: head, .. } = group.ast.get(node)
            && let Head::Global(g, _) | Head::FromOutside(g) = head
        {
            named.push(*g);
            named.extend(head.passes().iter().flat_map(|it| it.rows().map(GlobalId)));
        }
        group.ast.children(node, &mut parts);
        todo.append(&mut parts);
    }
    named
}

impl Elaborating {
    fn runs_ahead(&self) -> bool {
        self.units.is_empty()
            && !(self.note_types || self.for_a_print || self.gather != Gather::Nothing)
            && self.whole_types.is_none()
            && self.block_uses.is_none()
            && self.table.numbers_by_place()
            && !self.ahead.verdict_is_wanted
            && self.ahead.a_helper_may_come()
    }

    fn will_promise(&self, group: &Scoped, declared: &Declared) -> bool {
        let stack = self.globals.limits().stack;
        !declared.ahead
            && self.ahead.resumed.is_none()
            && self.runs_ahead()
            && may_be_promised(group)
            // (a text that could nest as deep as the stack goes is to meet its end where one thread does)
            && (!stack.is_limited() || group.ast.len() < stack.bytes() / A_LEVEL)
    }

    /// Before a top-level group is looked at: the promises that it cannot go past are settled.
    pub(super) fn settle_what_it_needs(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        keyed: Option<&Keyed>,
    ) {
        self.ahead.looks_for_a_place();
        if self.ahead.waiting.is_empty() || !self.units.is_empty() {
            return;
        }
        self.ahead.is_helped = self.ahead.help_is_at_hand();
        let walked = keyed.is_none().then(|| self.key_of(tk, (group, None), &[]));
        let waits = |g: &GlobalId| self.ahead.of_row.contains_key(g);
        let needs = match (keyed.or(walked.as_ref()), &group.kind) {
            (Some(Ok((.., extent))), _) if self.will_promise(group, declared) => {
                (extent.unfolds.iter().chain(&named_by_the_statement(group))).any(waits)
            }
            (Some(Ok((_, cited, _))), ScopedKind::Function { .. } | ScopedKind::Open { .. }) => {
                cited.iter().any(waits)
            }
            // (every other kind settles first. Data types and records go into the kernel in several units, so a run of one cannot be undone)
            _ => true,
        };
        // (the note on a pattern goes by the row of the definition that it is spelled like)
        let mut spelled_like = declared.patterns_read.iter().flat_map(|p| &p.of_a_constant);
        let needs = needs || spelled_like.any(waits);
        // (a host can declare a name again, or one that a promised body will give to a helper)
        let kernel_name = |name| self.cx().kernel_name(tk.text(name));
        let mut names = group.declared_names().into_iter().map(kernel_name);
        let needs = needs || names.any(|name| self.ahead.holds(&name));
        let needs = needs || self.ahead.waiting.len() >= A_ROUND;
        self.table.promised_looks();
        if needs {
            self.settle(tk, scope);
        }
    }

    /// Where the group has a record that reads something promised, that is settled. Says whether it was.
    pub(super) fn settle_what_its_record_reads(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        key: crate::records::RecordKey,
    ) -> bool {
        let Some(record) = (self.pack.as_ref()).and_then(|pf| pf.pack.peek(&key)) else {
            return false;
        };
        let mut names = (record.reads.iter()).flat_map(|read| read.name.split(' '));
        let waits = self.ahead.resumed.is_none() && names.any(|name| self.ahead.holds(name));
        if waits {
            self.settle(tk, scope);
        }
        waits
    }

    /// Publishes the group by its statement, if it is one that may be. `None`: it is to be admitted in place, and what it cites is settled.
    #[expect(
        clippy::disallowed_methods,
        reason = "the rows that it hashes are the group's recorded reads; the name that it asks for is the group's own"
    )]
    pub(super) fn promise(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        keyed: &Option<Keyed>,
        record_use: Option<&RecordUse>,
    ) -> Option<Vec<(TokIx, GlobalId)>> {
        if matches!(keyed, Some(Err(_)))
            || matches!(record_use, Some(RecordUse::Installed { .. }))
            || !self.will_promise(group, declared)
        {
            return None;
        }
        let keyed = keyed.as_ref().and_then(|it| it.as_ref().ok());
        let began = Instant::now();
        let stand = self.table.stand();
        let place = self.table.place();
        let at = self.globals.terms().final_lengths()[0] as u32;
        let recorder = match keyed {
            Some(_) => crate::incr::Recorder::keeping_a_refusal(self.pack.is_some()),
            None => crate::incr::Recorder::default(),
        };
        let limits_alone = self.recorder.keeps_limits_alone();
        let recorder = recorder.of_limits_alone(limits_alone);
        let walked = (keyed.is_none()).then(|| self.key_of(tk, (group, None), &[]).ok());
        for &g in keyed.iter().filter(|_| !limits_alone).flat_map(|it| &it.1) {
            recorder.scope(
                self.table.stable_name(&self.globals, g),
                self.table.rhash(&self.globals, g),
            );
        }
        // (not recorded: a read of a name that the group itself gives is left out of records)
        let whole = self.cx().kernel_name(&group_name(tk, group));
        let holder = MadeSegment::Unfolding.below(&whole);
        let taken = self.table.name_taken(&self.globals, &holder);
        let mut looked = self.table.promised_looks();
        looked.extend(walked.flatten().into_iter().flat_map(|it| it.1));
        let outer = std::mem::replace(&mut self.recorder, crate::incr::Recorder::enabled());
        if self.loader.is_some() {
            self.table.begin_a_run();
        }
        self.table.watch_rows();
        let caught = self.caught.borrow().len();
        let entered = (!taken).then(|| {
            self.ahead.turn = Turn::Promising(None);
            *self.table.supposed() = Default::default();
            self.admit_group(tk, scope, group, declared)
        });
        let watched = [self.table.rows_watched(), self.table.rows_watched_aside()];
        (self.ahead.caught).extend(self.caught.borrow_mut().drain(caught..));
        self.table.end_the_run();
        self.recorder = outer;
        looked.extend(self.table.promised_looks());
        let Turn::Promising(Some(promised)) = std::mem::take(&mut self.ahead.turn) else {
            self.settle(tk, scope);
            return None;
        };
        let (promised, promise) = *promised;
        let entered = entered?.expect("a function's group");
        let row = entered[0].1;
        let items = [promised.symbol, promised.held, promised.constant];
        // (so that the promise is found by its name too)
        self.table.stable_name(&self.globals, row);
        self.table.promise(row, &items);
        let name = group_name(tk, group);
        let slots = [self.decls.len(), self.group_reads.len(), self.groups.len()];
        let ScopedKind::Function { name: tok, .. } = &group.kind else {
            unreachable!("a function's group");
        };
        let mut figs = Figures::default();
        figs.pending.kind = crate::report::DeclKind::Definition;
        (self.decls).push(figs.report(name.clone(), tk.span(*tok), Status::Admitted));
        self.group_reads
            .extend(keyed.map(|keyed| crate::incr::GroupRecord {
                name,
                key: keyed.0,
                admitted: true,
                felt_the_limit: false,
                installed: false,
                reads: Default::default(),
            }));
        self.groups.push(Vec::new());
        let ahead = &mut self.ahead;
        let cites = looked
            .iter()
            .filter_map(|g| ahead.of_row.get(g).copied())
            .collect();
        ahead.of_row.insert(row, ahead.bodies.len());
        (ahead.names).extend([whole, promised.symbols_name.clone()]);
        (ahead.promising, ahead.has_promised) = (ahead.promising + began.elapsed(), true);
        ahead.bodies.push(Body {
            group: group.clone(),
            stand,
            place,
            rebinds: declared.rebinds.clone(),
            promised,
            cites,
            refused: AtomicBool::new(false),
            clear_at: AtomicUsize::new(0),
            is_built: self.group_is_built,
            work: Mutex::new(Work::Owed(promise, Box::new(recorder))),
        });
        ahead.waiting.push(Waiting {
            declared: Declared {
                rebinds: declared.rebinds.clone(),
                binds: declared.binds.clone(),
                blocks_bind: declared.blocks_bind.clone(),
                patterns_read: declared.patterns_read.clone(),
                question_met: declared.question_met.clone(),
                ..Declared::default()
            },
            keyed: keyed.cloned(),
            record_use: record_use.cloned().unwrap_or(RecordUse::NotAsked),
            sealed_as: self.sealed_as.clone(),
            row,
            is_built: self.group_is_built,
            without_the_flag: (self.pack.as_ref()).and_then(|pf| pf.key_without_the_flag),
            at,
            slots,
            looked,
            watched,
        });
        Some(entered)
    }

    /// The symbol, the holder and the constant of `row`, each with its name and what its check took, stand in the one open group.
    #[expect(
        clippy::disallowed_methods,
        reason = "it reads what has just been admitted"
    )]
    pub(super) fn close_the_promise(
        &mut self,
        row: GlobalId,
        three: [(DefId, String, antt_terms::globals::TaskCost); 3],
    ) {
        let [
            (symbol, symbols_name, first),
            (held, holder, _),
            (constant, constants_name, last),
        ] = three;
        let took = [first, last];
        // (worked out now and kept, since the kernel hides a closed promise from the walk)
        self.table.stable_name(&self.globals, row);
        self.table.rhash(&self.globals, row);
        let number = self.globals.def(symbol).expect("just admitted").unfold_rank;
        let promise = (self.globals.promise()).expect("no other walk gives these names");
        let promised = Promised {
            symbol,
            symbols_name,
            holder,
            held,
            constant,
            constants_name,
            number,
            took,
        };
        self.ahead.turn = Turn::Promising(Some(Box::new((promised, promise))));
    }

    /// What a group that runs in place past a promise is run again from.
    pub(super) fn may_run_again(
        &self,
        declared: &Declared,
        keyed: &Option<Keyed>,
    ) -> Option<Again> {
        (!self.ahead.waiting.is_empty()).then(|| Again {
            keyed: (keyed.as_ref()).and_then(|it| it.as_ref().ok().cloned()),
            names: declared.names(),
            free_names: self.free_names.clone(),
            asked: self.table.asked_of_the_unopened.get(),
            asked_around: self.table.asked_around.borrow().clone(),
            found: (self.pack.as_ref()).and_then(|pf| pf.found_without_the_flag),
        })
    }

    /// After a run in place: whether it went by something promised, or took what is given out in the order of the text.
    pub(super) fn ran_past_a_promise(&mut self, reports: usize) -> bool {
        let took_a_name = |d: &DeclReport| {
            (d.unfolding_help.as_ref()).is_some_and(|help| help.with_use_lines.is_some())
        };
        self.ahead.again = !self.ahead.waiting.is_empty()
            && (!self.table.promised_looks().is_empty()
                || self.table.has_missed()
                || self.decls[reports..].iter().any(took_a_name));
        self.ahead.again
    }

    /// That run is undone, and every promise settled.
    pub(super) fn undo_and_settle(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        declared: &Declared,
        (again, caught): (Again, usize),
    ) -> Option<Keyed> {
        let &(rows, reports, _) = self.units.last().expect("a unit is open");
        for d in self.decls.drain(reports..) {
            let whole = format!("{}{}", self.kernel_prefix, d.name);
            self.table.refused_bodies_mut().remove(&whole);
        }
        for ((tok, g), cell) in again.names.into_iter().zip(self.table.roll_back(rows)) {
            assert_eq!(g, cell.id(), "filled in the order declared");
            declared.push(tok, cell);
        }
        self.close_unit(false);
        (self.ahead.caught).extend(self.caught.borrow_mut().drain(caught..));
        self.table.end_the_run();
        self.table.asked_of_the_unopened.set(again.asked);
        self.table.asked_around.replace(again.asked_around);
        self.free_names = again.free_names;
        self.settle(tk, scope);
        if let Some(pf) = self.pack.as_mut() {
            pf.found_without_the_flag = again.found;
        }
        again.keyed.map(Ok)
    }

    pub(super) fn nothing_is_promised(&self) -> bool {
        self.ahead.waiting.is_empty()
    }

    pub(super) fn is_promised(&self, g: GlobalId) -> bool {
        self.ahead.of_row.contains_key(&g)
    }

    /// Whether the last report stands for one that is to come.
    pub(super) fn has_just_promised(&self) -> bool {
        (self.ahead.waiting.last()).is_some_and(|it| it.slots[0] + 1 == self.decls.len())
    }

    /// Lists a panic of `antt_values::hold`, which does not change the verdict. (A body on another thread is checked again in its turn.)
    pub(super) fn lists_a_harmless_panic(&mut self, declaration: String, what: String) {
        let during = crate::report::CaughtDuring::HoldingWhatWasFilledIn;
        match self.ahead.turn {
            Turn::OnAHand(..) => self.cx().caught(during, &what),
            // (a panic that is listed for a built-in module ends the session)
            _ if self.kernel_prefix.starts_with(PRIM_PREFIX) => {}
            _ => (self.ahead.caught).push(crate::report::Caught {
                declaration,
                during,
                what,
            }),
        }
    }

    /// A panic that did not come again is listed all the same.
    pub(super) fn lists_all_that_was_caught(&mut self) {
        let all = self.caught.get_mut();
        for it in self.ahead.caught.drain(..) {
            all.extend((!all.contains(&it)).then_some(it));
        }
    }

    /// Every promise is kept or withdrawn, and its group reported.
    pub(super) fn settle(&mut self, tk: Toks<'_>, scope: &mut GlobalTable) {
        if self.ahead.waiting.is_empty() {
            return;
        }
        let (waiting, bodies) = (
            std::mem::take(&mut self.ahead.waiting),
            std::mem::take(&mut self.ahead.bodies),
        );
        #[cfg(test)]
        ROUNDS.set(ROUNDS.get() + 1);
        self.ahead.of_row.clear();
        self.ahead.names.clear();
        let began = Instant::now();
        let places = self.ahead.places.clone().expect("something was promised");
        let mut own = Elaborating::over(
            self.file,
            self.globals.hand(),
            self.table.hand(&self.globals),
        );
        let round = Arc::new(Round {
            file: self.file,
            kernel_prefix: self.kernel_prefix.clone(),
            prim: self.prim,
            allow_holes: self.allow_holes,
            no_advice: self.no_advice,
            by_need: self.loader.is_some(),
            presses: self.ahead.goes_first(),
            fault: self.fault.clone(),
            places,
            workers: self.ahead.workers.clone().expect("the walk has begun"),
            text: OnceLock::new(),
            help: Default::default(),
            unwound: Default::default(),
            bodies,
            next: AtomicUsize::new(0),
            refusals: AtomicUsize::new(0),
            micros: AtomicUsize::new(0),
        });
        let over = Over(&round.help);
        round.is_worked_off(tk, &mut own, [false; 2]);
        drop((own, over));
        let round = Arc::into_inner(round).expect("no helper is left");
        let bodies = round.bodies;
        let one_by_one = Duration::from_micros(round.micros.load(Relaxed) as u64);
        let ahead = &mut self.ahead;
        ahead.rounds[0] += began.elapsed() + std::mem::take(&mut ahead.promising);
        ahead.rounds[1] += one_by_one;
        ahead.in_vain = (ahead.in_vain + 1) * u32::from(ahead.rounds[0] >= ahead.rounds[1]);
        ahead.lately = one_by_one / bodies.len() as u32;
        self.ahead.began = Some(Instant::now());
        let unwound = round
            .unwound
            .into_inner()
            .expect("no panic under this lock");
        if let Some((_, first)) = unwound.into_iter().min_by_key(|it| it.0) {
            std::panic::resume_unwind(first);
        }
        let mut broken = Set::new();
        for (waiting, body) in waiting.into_iter().zip(bodies) {
            self.take_in(tk, scope, waiting, body, &mut broken);
        }
        self.table.no_stand_is_held();
    }

    fn take_in(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        waiting: Waiting,
        body: Body,
        broken: &mut Set<GlobalId>,
    ) {
        let Waiting {
            declared,
            keyed,
            record_use,
            sealed_as,
            row,
            is_built,
            without_the_flag,
            at,
            slots,
            looked,
            mut watched,
        } = waiting;
        let holds = |looked: &[GlobalId]| !looked.iter().any(|g| broken.contains(g));
        let mut resumed = Resumed {
            row,
            record_use,
            recorder: None,
            items: Vec::new(),
            watched: Default::default(),
            missed: Vec::new(),
            supposed: Default::default(),
        };
        let mut outcome = None;
        match body.work.into_inner().expect("no panic under this lock") {
            Work::Taken => unreachable!("whoever takes a body puts it back"),
            Work::Owed(promise, _) => drop(promise),
            Work::Done(done) => {
                // (A limit on steps goes by the text, and so does the stack but for a few frames, so that refusal stands, if one thread makes that check too. Another may fall otherwise in place: an owing body may have come.)
                let stopped = (done.outcome.report.errors.iter().map(|e| e.limit))
                    .chain([
                        done.recorder.felt_the_limit(),
                        done.recorder.was_stopped_at(),
                    ])
                    .any(|at| {
                        !matches!(at, None | Some(Limit::Steps | Limit::Toil | Limit::Stack))
                    });
                // (a run in which a check of antt's own failed is made again in place, where it fails again or is only listed)
                let sound = !stopped && done.type_is_as_promised && done.caught.is_empty();
                let is_good = holds(&looked) && holds(&done.looked) && sound;
                let admitted = done.outcome.kernel != KernelRef::Unadmitted;
                let installed = match done.kept {
                    Ok(kept) if is_good && admitted => kept.install(),
                    Ok(kept) => Err(kept.into_promise()),
                    Err(promise) => Err(promise),
                };
                let is_good = is_good && admitted == installed.is_ok();
                #[cfg(test)]
                TAKEN.set([0, 1].map(|k| TAKEN.get()[k] + u32::from(is_good == (k == 0))));
                match installed {
                    Ok(items) => {
                        let definition = |it| match it {
                            antt_terms::globals::ItemRef::Def(d) => d,
                            _ => unreachable!("a body brings definitions alone"),
                        };
                        resumed.items = items.into_iter().map(definition).collect()
                    }
                    Err(promise) => drop(promise),
                }
                if is_good {
                    // (a refusal goes by the run that met it, which may have stopped before the looks with which the statement ended)
                    watched
                        .iter_mut()
                        .filter(|_| !admitted)
                        .for_each(|it| it.clear());
                    (watched.iter_mut().zip(done.watched)).for_each(|(all, more)| all.extend(more));
                    (resumed.recorder, resumed.watched, resumed.missed) =
                        (Some(done.recorder), watched, done.missed);
                    resumed.supposed = done.supposed;
                    if self.table.asked_of_the_unopened.get().is_none() {
                        self.table.asked_of_the_unopened.set(done.asked);
                    }
                    (self.table.asked_around.get_mut()).extend(done.asked_around);
                    outcome = Some((done.outcome, done.caught));
                } else {
                    let declaration = super::group_name(tk, &body.group);
                    let named = |it| crate::report::Caught {
                        declaration: declaration.clone(),
                        ..it
                    };
                    self.ahead.caught.extend(done.caught.into_iter().map(named));
                }
            }
        }
        let promised = [
            body.promised.symbol,
            body.promised.held,
            body.promised.constant,
        ];
        if !resumed.items.is_empty() {
            resumed.items.retain(|d| !promised.contains(d));
            self.table
                .installed(&self.globals, &resumed.items, &promised);
            resumed.items.extend(promised);
            // (the equations mention the function, so they go after it)
            #[expect(clippy::disallowed_methods, reason = "the group's own items")]
            let its_clauses = |d: &DefId| {
                let name = &self.globals.def(*d).expect("installed").name;
                MadeSegment::Clauses.above(name) == Some(&body.promised.holder)
            };
            resumed.items.sort_by_key(its_clauses);
        }
        let stood = self.table.stand_at(body.stand);
        let place = self.table.place();
        self.table.go_to_place(&self.globals, body.place);
        let built = std::mem::replace(&mut self.group_is_built, is_built);
        let sealed_as = std::mem::replace(&mut self.sealed_as, sealed_as);
        let is_recorded = keyed.is_some();
        let flag = (self.pack.as_mut())
            .map(|pf| std::mem::replace(&mut pf.key_without_the_flag, without_the_flag));
        let (from, reports, groups) = (
            self.table.items_so_far(&self.globals),
            self.decls.len(),
            self.groups.len(),
        );
        let items = resumed.items.clone();
        #[expect(clippy::disallowed_methods, reason = "the group's own row")]
        let kernel = |table: &Table| table.whatever_the_stand(row).kernel;
        let was = kernel(&self.table);
        self.ahead.resumed = Some(resumed);
        self.ahead.turn = match outcome {
            Some(outcome) => Turn::TakingIn(Some(outcome)),
            None => Turn::InPlace,
        };
        let entered = self.admit_entered(tk, scope, &body.group, &declared, keyed.map(Ok));
        entered.expect("a function's group");
        (self.ahead.resumed, self.ahead.turn) = (None, Turn::InPlace);
        assert_eq!(self.decls.len(), reports + 1, "a function has one report");
        self.decls.swap_remove(slots[0]);
        if is_recorded {
            self.group_reads.swap_remove(slots[1]);
        }
        self.groups.truncate(groups);
        let came = self.table.came_since(&self.globals, from);
        let items = items.into_iter().map(antt_terms::globals::ItemRef::Def);
        self.groups[slots[2]] = items.chain(came).collect();
        for item in &self.groups[slots[2]] {
            if let antt_terms::globals::ItemRef::Def(d) = item {
                self.table.came_out_of_turn(*d, at);
            }
        }
        if let (Some(pf), Some(flag)) = (self.pack.as_mut(), flag) {
            pf.key_without_the_flag = flag;
        }
        self.sealed_as = sealed_as;
        self.group_is_built = built;
        self.table.go_to_place(&self.globals, place);
        self.table.stand_at(stood);
        if kernel(&self.table) != was {
            broken.insert(row);
        }
        self.table.promised_looks();
    }
}

/// A hand for a helper, with the place that was taken for it. One that is lent takes its place as it begins, if one is free.
struct Helper {
    it: Option<Elaborating>,
    place: Option<usize>,
    is_lent: bool,
    round: Arc<Round>,
}

impl Drop for Helper {
    fn drop(&mut self) {
        self.it = None;
        self.place.inspect(|it| self.round.places.give_back(*it));
        if self.is_lent {
            self.round.workers.one_is_back();
        }
    }
}

#[derive(Default)]
struct Helpers {
    /// those that wait for a thread
    waiting: Vec<Helper>,
    at_work: usize,
    is_over: bool,
}

type Help = Arc<(Mutex<Helpers>, Condvar)>;

fn helpers(help: &Help) -> std::sync::MutexGuard<'_, Helpers> {
    help.0.lock().expect("no panic under this lock")
}

/// When this is dropped no helper of the round is left.
struct Over<'r>(&'r Help);

impl Drop for Over<'_> {
    fn drop(&mut self) {
        let mut all = helpers(self.0);
        all.is_over = true;
        all.waiting.clear();
        drop(self.0.1.wait_while(all, |all| all.at_work > 0));
    }
}

/// Puts `helper` among those that wait, and a job for it in the queue.
fn offer(helper: Helper) {
    let (help, workers) = (helper.round.help.clone(), helper.round.workers.clone());
    let of = Of::Bodies(helper.is_lent && helper.round.goes_first());
    let mut all = helpers(&help);
    if all.is_over {
        return;
    }
    all.waiting.push(helper);
    let its = Arc::clone(&help);
    if workers
        .run(of, Box::new(move |stack| helps(&its, stack)))
        .is_err()
    {
        all.waiting.pop();
    }
}

/// The job. Unless it is lent and its round goes first, it ends between two bodies if a module's job waits for a thread, and comes again behind that.
fn helps(help: &Help, stack: antt_terms::StackBudget) {
    let mut all = helpers(help);
    let Some(mut helper) = all.waiting.pop() else {
        return;
    };
    all.at_work += 1;
    drop(all);
    helper.place = helper.place.or_else(|| helper.round.places.take());
    let how = [true, helper.is_lent];
    let (round, it) = (&helper.round, helper.it.as_mut().expect("its hand"));
    it.globals.set_limits(it.globals.limits().with_stack(stack));
    let (src, toks) = round.text.get().expect("copied for the first helper");
    let run = || round.is_worked_off(Toks::new(src, toks), it, how);
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
        Ok(true) => offer(helper),
        Ok(false) => drop(helper),
        Err(unwound) => {
            round.unwinds(usize::MAX, unwound);
            drop(helper);
        }
    }
    helpers(help).at_work -= 1;
    help.1.notify_all();
}

/// What the threads of a round share.
struct Round {
    file: FileId,
    kernel_prefix: String,
    prim: Option<Prim>,
    allow_holes: bool,
    no_advice: bool,
    by_need: bool,
    /// [`Ahead::goes_first`]
    presses: bool,
    fault: TestFault,
    places: Arc<dyn Places>,
    workers: Arc<Workers>,
    /// the helpers' copy of the text and its tokens
    text: OnceLock<(String, Tokens)>,
    help: Help,
    /// what unwound out of a body, with the body's number
    unwound: Mutex<Vec<(usize, Box<dyn std::any::Any + Send>)>>,
    bodies: Vec<Body>,
    next: AtomicUsize,
    refusals: AtomicUsize,
    /// what the bodies took, summed
    micros: AtomicUsize,
}

impl Round {
    /// Whether the body cites, at any remove, one that is known to be refused. Then it will be skipped.
    fn rests_on_a_refusal(&self, n: usize) -> bool {
        let now = self.refusals.load(Relaxed);
        let (mut todo, mut met) = (vec![n], std::collections::BTreeSet::new());
        while let Some(at) = todo.pop() {
            let body = &self.bodies[at];
            if body.refused.load(Relaxed) {
                self.bodies[n].refused.store(true, Relaxed);
                return true;
            }
            if body.clear_at.load(Relaxed) != now && met.insert(at) {
                todo.extend(&body.cites);
            }
        }
        (met.iter()).for_each(|&at| self.bodies[at].clear_at.store(now, Relaxed));
        false
    }

    fn unwinds(&self, n: usize, unwound: Box<dyn std::any::Any + Send>) {
        self.next.store(self.bodies.len(), Relaxed);
        let mut all = self.unwound.lock().expect("no panic under this lock");
        all.push((n, unwound));
    }

    /// If there is work for one more, and a place is idle or the round may take a thread from the modules. All rounds together take a quarter of them at most.
    fn calls_for_help(self: &Arc<Self>, tk: Toks<'_>, it: &mut Elaborating) {
        let left = self.bodies.len().saturating_sub(self.next.load(Relaxed));
        let idle = left > 1 && self.places.one_is_idle();
        let place = idle.then(|| self.places.take()).flatten();
        let lent = || {
            let wanted = helpers(&self.help).waiting.len() < left.saturating_sub(1).min(2);
            wanted && self.goes_first() && self.workers.lend_one_of(self.places.jobs() / 4)
        };
        if place.is_some() || lent() {
            (self.text).get_or_init(|| (tk.src().to_string(), tk.tokens().clone()));
            let (table, globals) = (it.table.hand(&it.globals), it.globals.hand());
            let its = Elaborating::over(self.file, globals, table);
            offer(Helper {
                it: Some(its),
                place,
                is_lent: place.is_none(),
                round: Arc::clone(self),
            });
        }
    }

    fn goes_first(&self) -> bool {
        self.presses && self.places.lend_to_bodies()
    }

    /// Takes bodies off the round on this thread until none is left, or, for a helper, until a walk wants its place. It answers whether the helper only makes way for a module's job.
    fn is_worked_off(
        self: &Arc<Self>,
        tk: Toks<'_>,
        it: &mut Elaborating,
        [helps, is_lent]: [bool; 2],
    ) -> bool {
        it.kernel_prefix.clone_from(&self.kernel_prefix);
        (it.prim, it.allow_holes) = (self.prim, self.allow_holes);
        it.no_advice = self.no_advice;
        it.fault = self.fault.clone();
        let (mut no_scope, mut has_begun) = (GlobalTable::default(), false);
        let yields = || helps && !(is_lent && self.goes_first());
        while !(yields() && self.places.one_is_wanted()) {
            if yields() && has_begun && self.workers.a_module_waits() {
                return true;
            }
            has_begun = true;
            self.calls_for_help(tk, it);
            let n = self.next.fetch_add(1, Relaxed);
            let Some(body) = self.bodies.get(n) else {
                break;
            };
            if self.rests_on_a_refusal(n) {
                continue;
            }
            let mut work = body.work.lock().expect("no panic under this lock");
            let Work::Owed(promise, recorder) = std::mem::replace(&mut *work, Work::Taken) else {
                unreachable!("each is taken once");
            };
            let began = Instant::now();
            it.table.stand_at(body.stand.clone());
            it.globals.begin(promise);
            let as_stored = |g: &Globals| g.iface_hash(body.promised.held).expect("promised");
            let promised = as_stored(&it.globals);
            it.table
                .number_on_a_hand(&mut it.globals, body.promised.number, false);
            (it.recorder, it.group_is_built) = (*recorder, body.is_built);
            it.ahead.turn = Turn::OnAHand(Box::new(body.promised.clone()), None);
            if self.by_need {
                it.table.begin_a_run();
            }
            it.table.watch_rows();
            let declared = Declared {
                rebinds: body.rebinds.clone(),
                ..Declared::default()
            };
            let run = || it.admit_group(tk, &mut no_scope, &body.group, &declared);
            if let Err(unwound) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
                self.unwinds(n, unwound);
                break;
            }
            let Turn::OnAHand(_, Some(outcome)) = std::mem::take(&mut it.ahead.turn) else {
                unreachable!("a function's run ends in an outcome");
            };
            (self.micros).fetch_add(began.elapsed().as_micros() as usize, Relaxed);
            if outcome.kernel == KernelRef::Unadmitted {
                body.refused.store(true, Relaxed);
                self.refusals.fetch_add(1, Relaxed);
            }
            #[cfg(test)]
            (STOPPED_ONCE.get()).inspect(|at| it.recorder.a_run_stopped_at(*at));
            let taken = !std::mem::take(&mut it.ahead.type_was_not_taken);
            let type_is_as_promised = taken && promised == as_stored(&it.globals);
            *work = Work::Done(Box::new(Done {
                type_is_as_promised,
                outcome,
                kept: it.globals.done(),
                recorder: std::mem::take(&mut it.recorder),
                caught: it.caught.take(),
                looked: it.table.promised_looks(),
                watched: [it.table.rows_watched(), it.table.rows_watched_aside()],
                missed: it.table.end_the_run(),
                asked: it.table.asked_of_the_unopened.take(),
                asked_around: it.table.asked_around.take(),
                supposed: std::mem::take(&mut *it.table.supposed()),
            }));
        }
        false
    }
}
