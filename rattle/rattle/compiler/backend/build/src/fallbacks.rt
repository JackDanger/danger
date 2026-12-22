// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions that a build left less optimized than the rest.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use fallback::{Cause, Fallback, Loss};
use limits::CompilationConfig;
use mir::{Function, FunctionRef, PackedFunction, Preorder, Statement};
use mir_library::{Bodies, LeftAlone};
use mir_optimizer::Outgrown;
use pool::Pool;
use rewrite::{Missed, Rewrite};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use x64_backend::generic_callees;

const MIR_PASSES: &str = "the MIR optimizer";

/// Its callers were written for a copy that has no result.
const MIR_PASSES_AGAIN: &str = "the MIR optimizer, which started over";

/// How many locals a function may gain on top of twice its own, if each gets a place in the frame.
const SPARE_LOCALS: usize = 64;

/// How many values O3 may keep in the frame on top of that.
pub(crate) const SPARE_PLACES: usize = 512;

const CROWDED: Cause = Cause {
    pass: "register allocation",
    reason: "too many values have to lie in its frame",
};

const NOT_INLINED: Cause = Cause {
    pass: MIR_PASSES,
    reason: "it recurses, or is too large for this call",
};

const NOT_DECLARED: Cause = Cause {
    pass: "the link",
    reason: "its types are too many or too deep, so pointers and tables lead to its shared code",
};

/// What the generator reports of a function, which it knows only by its id.
#[derive(Drop)]
pub(crate) struct Reported {
    pub id: ItemId,
    pub loss: Loss,
    pub cause: Cause,
}

/// A function that O3 compiled, with this many values in its frame.
#[derive(Clone, Copy)]
pub(crate) struct Crowded {
    pub id: ItemId,
    pub spilled: usize,
}

/// Where the generic functions are that the parts may call.
#[derive(Clone, Copy)]
pub(crate) enum Crates<'a> {
    Units(&'a [Unit]),
    Bodies(&'a [Bodies]),
}

/// The callers of each generic function that stays shared.
type Callers = HashMap<u64, Vec<Name>>;

/// What the runs did, by the functions' ids.
#[derive(Drop)]
struct Runs {
    changed: HashSet<u64>,
    /// The first reason for each.
    missed: HashMap<u64, Missed>,
}

/// `parts` is what was compiled, after these runs of the MIR optimizer. With no run, nothing is
/// reported of MIR.
pub(crate) fn of(
    parts: &[Arc<Unit>],
    rewrites: &[Rewrite],
    crates: Crates<'_>,
    hints: &[Bodies],
    reported: Vec<Reported>,
    crowded: &[Crowded],
    pool: &Pool,
) -> Vec<Fallback> {
    let places = places_of(crowded);
    let (runs, mut by_backend) = (Runs::of(rewrites), by_id(reported));
    let (mut all, mut callers) = (Vec::new(), HashMap::new());
    let mut shared = pool.map(parts, |part: &Arc<Unit>| shared_in(part, &runs.changed));
    shared.reverse();
    'parts: for part in parts {
        note_callers(shared.pop().unwrap_or(Vec::new()), &mut callers);
        'functions: for named in part.functions() {
            if let Some(it) = by_backend.remove(&named.id().to_bits()) {
                let Reported { id, loss, cause } = it;
                let locals = named.item().get().variables.len();
                if matches!(loss, Loss::OnePass)
                    && runs.changed.contains(&id.to_bits())
                    && has_outgrown(named, locals.saturating_sub(SPARE_LOCALS), rewrites)
                {
                    add(named.name(), Loss::Outgrown { id }, cause, &mut all);
                }
                add(named.name(), loss, cause, &mut all);
            }
            if let Some(spilled) = places.get(&named.id().to_bits())
                && has_outgrown(named, spilled.saturating_sub(SPARE_PLACES), rewrites)
            {
                let id = named.id();
                add(named.name(), Loss::Outgrown { id }, CROWDED, &mut all);
            }
            if !rewrites.is_empty() {
                add_mir(named, &runs, &mut all);
            }
        }
    }
    if !callers.is_empty() {
        add_shared(crates, &runs, &mut callers, &mut all);
    }
    if !rewrites.is_empty() {
        add_called(parts, &forced(parts, hints), &mut all);
    }
    all
}

/// The copies that no descriptor will lead to.
pub(crate) fn add_undeclared(
    rewrites: &[Rewrite],
    limits: CompilationConfig,
    out: &mut Vec<Fallback>,
) {
    let mut room = codegen::Room::new(limits);
    'runs: for run in rewrites {
        'copies: for copy in run.exposed() {
            if !room.takes(copy) {
                add(copy.name(), Loss::Unspecialized, NOT_DECLARED, out);
            }
        }
    }
}

/// Takes the notes on growth out, and gives those of functions that `known` lacked. With any, the
/// build has to be tried again.
pub fn take_outgrown(fallbacks: &mut Vec<Fallback>, known: &mut Outgrown) -> Vec<Fallback> {
    let (mut new, mut ids) = (Vec::new(), Vec::new());
    for it in std::mem::take(fallbacks) {
        match it.loss {
            Loss::Outgrown { id } if known.contains(id) => {}
            Loss::Outgrown { id } => {
                ids.push(id);
                new.push(it);
            }
            _ => fallbacks.push(it),
        }
    }
    known.add(&ids);
    new
}

fn places_of(crowded: &[Crowded]) -> HashMap<u64, usize> {
    let mut places = HashMap::new();
    for it in crowded {
        places.insert(it.id.to_bits(), it.spilled);
    }
    places
}

fn has_outgrown(named: &Named<PackedFunction>, places: usize, rewrites: &[Rewrite]) -> bool {
    places > 0 && places > written_locals(named.name(), rewrites).saturating_mul(2)
}

/// An instance's name is its source's, and then a hash.
fn written_locals(name: &Name, rewrites: &[Rewrite]) -> usize {
    let generic = name.as_str().rsplit_once('#').map(|it| it.0);
    'runs: for run in rewrites {
        'sources: for source in run.sources() {
            let own = source.name().as_str();
            if own == name.as_str() || Some(own) == generic {
                return source.item().get().variables.len();
            }
        }
    }
    usize::MAX
}

fn by_id(reported: Vec<Reported>) -> HashMap<u64, Reported> {
    let mut all = HashMap::new();
    for it in reported {
        all.insert(it.id.to_bits(), it);
    }
    all
}

impl Runs {
    fn of(rewrites: &[Rewrite]) -> Runs {
        let (mut changed, mut missed) = (HashSet::new(), HashMap::new());
        'runs: for run in rewrites {
            'changed: for named in run.changed() {
                changed.insert(named.id().to_bits());
            }
            'missed: for it in run.missed() {
                missed.entry(it.0.to_bits()).or_insert(it.1);
            }
        }
        Runs { changed, missed }
    }

    fn missed(&self, id: ItemId) -> Option<Missed> {
        self.missed.get(&id.to_bits()).copied()
    }
}

fn of_function(missed: Option<Missed>) -> &'static str {
    match missed {
        Some(Missed::Refused) => "a pass refused it",
        Some(Missed::NoBody) => "its crate doesn't export its body",
        Some(Missed::Coroutine) => "it is a coroutine that has no plain form",
        Some(Missed::UnknownConstant) => "it reads a constant whose value isn't known",
        Some(Missed::LargeType) => "one of its types is too large or too deep",
        Some(Missed::Undeclared) => "it names a type or an impl that isn't declared",
        Some(Missed::SameHash) => "two generic arguments have the same hash",
        Some(Missed::LocalsGrew) => "its locals grew past their limit",
        Some(Missed::FrameGrew) => "its frame grew past its limit",
        None => "the plan doesn't reach it",
    }
}

fn of_copy(missed: Missed) -> &'static str {
    match missed {
        Missed::Refused => "a pass refused a copy of it",
        Missed::NoBody => "its crate doesn't export its body",
        Missed::Coroutine => "it is a coroutine that has no plain form",
        Missed::UnknownConstant => "a copy of it reads a constant whose value isn't known",
        Missed::LargeType => "a copy of it has a type that is too large or too deep",
        Missed::Undeclared => "a copy of it names a type or an impl that isn't declared",
        Missed::SameHash => "two generic arguments have the same hash",
        Missed::LocalsGrew => "the locals of a copy of it grew past their limit",
        Missed::FrameGrew => "the frame of a copy of it grew past its limit",
    }
}

fn add_mir(named: &Named<PackedFunction>, runs: &Runs, out: &mut Vec<Fallback>) {
    let function = named.item().get();
    if function.generics.parameter_count == 0 && !runs.changed.contains(&named.id().to_bits()) {
        let cause = left_alone(&function, of_function(runs.missed(named.id())));
        add(named.name(), Loss::Unspecialized, cause, out);
    }
}

/// Shared generic code is reported where other code calls it. Each pair is a callee and its caller.
fn shared_in(part: &Unit, changed: &HashSet<u64>) -> Vec<(ItemId, Name)> {
    let mut calls = Vec::new();
    'functions: for named in part.functions() {
        let function = named.item().get();
        if function.generics.parameter_count == 0 && changed.contains(&named.id().to_bits()) {
            'callees: for id in generic_callees(&function) {
                calls.push((id, named.name().clone()));
            }
        }
    }
    calls
}

fn note_callers(calls: Vec<(ItemId, Name)>, callers: &mut Callers) {
    for (id, caller) in calls {
        callers
            .entry(id.to_bits())
            .or_insert_with(Vec::new)
            .push(caller);
    }
}

fn add_shared(crates: Crates<'_>, runs: &Runs, callers: &mut Callers, out: &mut Vec<Fallback>) {
    match crates {
        Crates::Units(units) => {
            'units: for unit in units {
                'functions: for it in unit.functions() {
                    add_callers(it.id(), it.name(), Some(it.item()), runs, callers, out);
                }
            }
        }
        Crates::Bodies(all) => {
            'crates: for bodies in all {
                'bodies: for it in bodies.functions() {
                    let body = it.source.as_ref().map(|it| &it.function);
                    add_callers(it.id, &it.name, body, runs, callers, out);
                }
            }
        }
    }
}

fn add_callers(
    id: ItemId,
    name: &Name,
    body: Option<&PackedFunction>,
    runs: &Runs,
    callers: &mut Callers,
    out: &mut Vec<Fallback>,
) {
    let Some(own) = callers.remove(&id.to_bits()) else {
        return;
    };
    let cause = not_copied(body, runs.missed(id));
    for caller in own {
        add(name, Loss::Shared { caller }, cause, out);
    }
}

/// The functions that ask always to be inlined, and their instances. A user can't change the library's.
fn forced<'a>(parts: &'a [Arc<Unit>], hints: &'a [Bodies]) -> HashMap<u64, &'a Name> {
    let (mut all, mut names) = (HashMap::new(), HashSet::new());
    'crates: for bodies in hints {
        'marked: for it in bodies.functions() {
            if matches!(&it.source, Some(source) if source.summary.hint.is_always())
                && !is_in_library(&it.name)
            {
                all.insert(it.id.to_bits(), &it.name);
                names.insert(it.name.as_str());
            }
        }
    }
    'parts: for part in parts {
        'instances: for named in part.functions() {
            if let Some((generic, _)) = named.name().as_str().rsplit_once('#')
                && names.contains(generic)
            {
                all.insert(named.id().to_bits(), named.name());
            }
        }
    }
    all
}

fn is_in_library(name: &Name) -> bool {
    let krate = name.as_str().split("::").next();
    matches!(krate, Some("access" | "alloc" | "core" | "global" | "heap" | "os" | "std"))
}

fn add_called(parts: &[Arc<Unit>], forced: &HashMap<u64, &Name>, out: &mut Vec<Fallback>) {
    'parts: for part in parts {
        'callers: for named in part.functions() {
            add_calls(named, forced, out);
        }
    }
}

/// Only those in loops, and not in shared generic code, which is left as it is written.
fn add_calls(named: &Named<PackedFunction>, forced: &HashMap<u64, &Name>, out: &mut Vec<Fallback>) {
    let function = named.item().get();
    if function.generics.parameter_count > 0 {
        return;
    }
    let (mut walk, mut seen) = (Preorder::new(function.body.clone(), false), HashSet::new());
    while let Some((statement, is_in_loop)) = walk.next() {
        if is_in_loop
            && let Statement::Call(_, FunctionRef::Function(id, _), _) = &statement
            && let Some(callee) = forced.get(&id.to_bits())
            && seen.insert(id.to_bits())
        {
            let caller = named.name().clone();
            add(callee, Loss::Called { caller }, NOT_INLINED, out);
        }
        walk.enter(
            &statement,
            is_in_loop || matches!(statement, Statement::Loop(_)),
        );
    }
}

fn not_copied(body: Option<&PackedFunction>, missed: Option<Missed>) -> Cause {
    match (body, missed) {
        (None, _) => Cause {
            pass: MIR_PASSES,
            reason: "its crate doesn't export its body",
        },
        (Some(body), None) => left_alone(&body.get(), "the plan has no copy for these arguments"),
        (Some(_), Some(missed)) => Cause {
            pass: MIR_PASSES_AGAIN,
            reason: of_copy(missed),
        },
    }
}

fn left_alone(function: &Function<'_>, otherwise: &'static str) -> Cause {
    let reason = match LeftAlone::of(function) {
        Some(LeftAlone::TooLarge) => "it has too many statements for how deeply they nest",
        Some(LeftAlone::ReadConstant) => "it reads a trait's constant",
        Some(LeftAlone::WithWitness) => "it opens or upcasts a `dyn`",
        None => otherwise,
    };
    Cause {
        pass: MIR_PASSES,
        reason,
    }
}

fn add(function: &Name, loss: Loss, cause: Cause, out: &mut Vec<Fallback>) {
    out.push(Fallback {
        function: function.clone(),
        loss,
        cause,
    });
}
