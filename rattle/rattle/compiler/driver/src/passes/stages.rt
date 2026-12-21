// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes several items through the passes together, a stage at a time. All the passes have more code
//! than a processor's caches hold, and those of one stage fit better.
//!
//! All that depends on the order of the items is in the last stage. The others read only the scope.

mod early;

use super::arguments::{Arguments, Progress};
use super::bodies::{Code, Solved};
use super::borrows::real_of;
use super::demands::{self, Task};
use super::{Claim, check_unless_waiting, code_of, derive, lower_built_ins, made_up};
use crate::batch::{Batch, Member};
use crate::checked::{self, Gathering, Output};
use crate::error::{Error, Failure};
use crate::evaluate::{Loaded, evaluated_key, evaluation_key, unnoted_key};
use crate::known::Known;
use crate::macros::{ExpandedBody, expand_body, seems_to_call};
use crate::scope::Scope;
use crate::scratch::{LazyTested, Scratch};
use base::ItemId;
pub(super) use early::Early;
use early::begin_all;
use elaborate::Elaborated;
use limits::BYTES_PER_STAGED_ITEM;
use lower::Lowered;
use std::mem::replace;
use std::sync::Arc;
use traits::Pretense;
use types::{Item, ItemKind, Tested};

type Reads = Option<Vec<ItemId>>;

/// An item's typed bodies, a value that it needs first, or its failure.
type Outcome = Result<Progress<Option<Box<Elaborated>>>, Failure>;

/// An item whose text is ready to be checked.
#[derive(Drop)]
struct Opened {
    /// As it was expanded, if it was.
    member: Member,
    expansion: Option<Arc<ExpandedBody>>,
}

/// What checking an item's types leaves to do.
#[derive(Drop)]
enum Left<'a> {
    Elaborate(Solved<'a>, &'a Member),
    Derive(Known<'a>),
    Nothing(Outcome),
}

/// What the stages that read an item's text give.
#[derive(Drop)]
struct Checked {
    arguments: Arguments,
    progress: Outcome,
    claims: Vec<Claim>,
}

/// An item that is ready for the last stage.
#[derive(Drop)]
pub struct Typed {
    pub(super) member: Member,
    pub(super) expansion: Option<Arc<ExpandedBody>>,
    pub(super) arguments: Arguments,
    pub(super) progress: Outcome,
    pub(super) claims: Vec<Claim>,
    pub(super) early: Option<Box<Early>>,
}

impl Typed {
    fn new(opened: Opened, checked: Checked, early: Option<Box<Early>>) -> Self {
        let (
            Opened { member, expansion },
            Checked {
                arguments,
                progress,
                claims,
            },
        ) = (opened, checked);
        Typed {
            member,
            expansion,
            arguments,
            progress,
            claims,
            early,
        }
    }

    /// For a member that needs no expansion and no number.
    pub(crate) fn checked(member: Member, bodies: Box<Elaborated>, claims: Vec<Claim>) -> Self {
        Typed {
            member,
            expansion: None,
            arguments: Arguments::new(),
            progress: Ok(Progress::Checked(Some(bodies))),
            claims,
            early: None,
        }
    }

    pub(super) fn id(&self) -> ItemId {
        self.member.id
    }
}

/// How far the batches that are lowered together have got.
#[derive(Drop)]
struct Group {
    records_reads: bool,
    /// One for each batch that has ended.
    ended: Vec<Arc<checked::Checked>>,
    /// For the first that hasn't.
    loaded: Loaded,
}

/// Gives what each batch gives alone. A stage may have items of several, so only one may record reads.
/// `revealed` is for the scope's second copy of the items. `kept` has what `find_real` gave for some
/// of the members, with the first last.
pub fn lower_batches(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    revealed: &mut LazyTested<'_>,
    batches: &[Arc<Batch>],
    mut kept: Vec<Typed>,
    items_per_stage: usize,
    records_reads: bool,
) -> Vec<Arc<checked::Checked>>
    ensures { length batches.now ≤ length result }
{
    let mut group = Group {
        records_reads,
        ended: Vec::with_capacity(batches.len()),
        loaded: Loaded::new(scope),
    };
    let mut out = group.next_output(batches);
    let bytes_per_stage = items_per_stage.saturating_mul(BYTES_PER_STAGED_ITEM);
    let (mut opened, mut headers, mut bytes) = (Vec::new(), Vec::new(), 0usize);
    'batches: for position in 0..batches.len() {
        'members: for member in &batches[position].members {
            if matches!(kept.last(), Some(it) if it.id() == member.id)
                && let Some(typed) = kept.pop()
            {
                out = group.lower(
                    scope, scratch, tested, revealed, batches, opened, headers, out,
                );
                (opened, headers, bytes) = (Vec::new(), Vec::new(), 0);
                out = group.end_before(scope, scratch, tested, batches, position, out);
                let (task, loaded) = (Task::Typed(typed, out), &mut group.loaded);
                out = demands::run_with(scope, scratch, tested, revealed, loaded, task);
                continue;
            }
            let (it, header) = open(scope, scratch, member.clone(), &mut out.reads);
            bytes = bytes.saturating_add(it.source_len());
            opened.push((position, it));
            headers.push(header);
            if opened.len() >= items_per_stage || bytes >= bytes_per_stage {
                out = group.lower(
                    scope, scratch, tested, revealed, batches, opened, headers, out,
                );
                (opened, headers, bytes) = (Vec::new(), Vec::new(), 0);
            }
        }
    }
    out = group.lower(
        scope, scratch, tested, revealed, batches, opened, headers, out,
    );
    group.end_before(scope, scratch, tested, batches, batches.len(), out);
    let Group { ended, .. } = group;
    ended
}

impl Group {
    fn next_output(&self, batches: &[Arc<Batch>]) -> Output {
        let next = batches.get(self.ended.len());
        Gathering::new(next.map_or(0, |it| it.members.len()), self.records_reads)
    }

    /// Each item comes with its batch's position.
    fn lower(
        &mut self,
        scope: &Scope,
        scratch: &mut Scratch,
        tested: &mut Tested<'_>,
        revealed: &mut LazyTested<'_>,
        batches: &[Arc<Batch>],
        opened: Vec<(usize, Opened)>,
        headers: Vec<Result<Known<'_>, Failure>>,
        mut out: Output,
    ) -> Output {
        let checked = check_all(scratch, tested, &opened, headers, &mut out.reads);
        let begun = begin_all(scope, scratch, tested, &opened, &checked);
        let typed = checked.into_iter().zip(begun.into_iter());
        for ((position, it), (outcome, early)) in opened.into_iter().zip(typed) {
            out = self.end_before(scope, scratch, tested, batches, position, out);
            let task = Task::Typed(Typed::new(it, outcome, early), out);
            out = demands::run_with(scope, scratch, tested, revealed, &mut self.loaded, task);
        }
        out
    }

    /// Gives the output of the batch at this position.
    fn end_before(
        &mut self,
        scope: &Scope,
        scratch: &mut Scratch,
        tested: &mut Tested<'_>,
        batches: &[Arc<Batch>],
        position: usize,
        mut out: Output,
    ) -> Output
        ensures { position ≤ length batches.now → position ≤ length self.new.ended }
    {
        while self.ended.len() < position
            && let Some(batch) = batches.get(self.ended.len())
        {
            let checked = end_batch(scope, scratch, tested, batch.id, out);
            self.ended.push(Arc::new(checked));
            self.loaded = Loaded::new(scope);
            out = self.next_output(batches);
        }
        out
    }
}

/// The next batch may be on any thread, so it finds nothing of this one.
fn end_batch(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    id: ItemId,
    mut out: Output,
) -> checked::Checked {
    // An ill-formed item may be one that the batch only leads to.
    let is_internal = out.failures.iter().any(|it| it.is_internal());
    if let Some(reads) = &mut out.reads {
        if is_internal {
            reads.push(unnoted_key());
        }
        if !scratch.evaluation_reads.is_empty() {
            reads.push(evaluation_key());
            reads.extend(scratch.evaluation_reads.iter().map(|id| evaluated_key(*id)));
        }
    }
    if scope.built_ins() == Some(id) {
        lower_built_ins(scratch, tested, id, &mut out);
    }
    if scope.own_batch() == Some(id) {
        add_files(scope, scratch, id, &mut out);
    }
    let printed = replace(&mut scratch.printed, Vec::new());
    let checked = out.finish(scratch.claims.clone(), printed);
    scope.definitions.note_reads(&checked.reads);
    scratch.forget();
    checked
}

fn add_files(scope: &Scope, scratch: &mut Scratch, id: ItemId, out: &mut Output) {
    let mut ids = Vec::new();
    for file in scope.lines.files() {
        ids.push(file.id());
        out.add_static(file.clone());
    }
    let items = scope.definitions.items();
    if let Err(failure) = made_up::claim(items, id, ids, &mut out.reads, &mut scratch.claims) {
        out.failures.push(failure);
    }
}

fn check_all<'a>(
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    opened: &'a [(usize, Opened)],
    headers: Vec<Result<Known<'a>, Failure>>,
    reads: &mut Reads,
) -> Vec<Checked> {
    let mut solved = Vec::with_capacity(opened.len());
    for ((_, it), header) in opened.iter().zip(headers.into_iter()) {
        solved.push(solve(scratch, &it.member, header, reads));
    }
    // Each stage starts where the one before it ended, as that is in the caches still.
    let mut checked = Vec::with_capacity(opened.len());
    while let Some((arguments, left)) = solved.pop() {
        checked.push(finish(scratch, tested, arguments, left, reads));
        scratch.free_large_types();
    }
    checked.reverse();
    checked
}

/// Adds what a function's returned types stand for to `out`. If that took one try and computed nothing,
/// it also gives what lowering the function would start by making again.
pub fn find_real(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    loaded: &mut Loaded,
    member: &Member,
    mut out: Output,
) -> (Output, Option<Typed>) {
    let mut typed = check_types(scope, scratch, tested, member.clone(), &mut out.reads);
    if let Ok(Progress::Checked(Some(elaborated))) = &typed.progress
        && let Ok(real) = real_of(scope, scratch, tested, member.id, elaborated)
        && let Some(reals) = &mut out.reals
    {
        reals.push(real);
        // The last stage only checks such bodies before it reveals them, and these have passed.
        if elaborated.hides(scope.definitions.items()) {
            let (lowered, begun) = (Lowered::new(), Ok(None));
            typed.early = Some(Box::new(Early { lowered, begun }));
        }
        return (out, Some(typed));
    }
    let task = Task::Typed(typed, out);
    (demands::run(scope, scratch, tested, loaded, task), None)
}

/// The stages up to elaboration, for an item that another needs.
pub(super) fn check_types(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    member: Member,
    reads: &mut Reads,
) -> Typed {
    let (opened, header) = open(scope, scratch, member, reads);
    let (arguments, left) = solve(scratch, &opened.member, header, reads);
    let checked = finish(scratch, tested, arguments, left, reads);
    Typed::new(opened, checked, None)
}

impl Opened {
    fn source_len(&self) -> usize {
        self.member.span.len() as usize
    }
}

fn open<'a>(
    scope: &'a Scope,
    scratch: &mut Scratch,
    member: Member,
    reads: &mut Reads,
) -> (Opened, Result<Known<'a>, Failure>) {
    if let Some(reads) = reads {
        reads.push(member.id);
    }
    let header = with_header(scope, scratch, member.id);
    // Checking would parse the body only to find that it has a call.
    if header.is_ok()
        && seems_to_call(&member)
        && let Ok((member, origins)) = expand_body(scope, &member, &mut scratch.syntax, reads)
    {
        let expansion = Some(ExpandedBody::new(&member, origins));
        return (Opened { member, expansion }, header);
    }
    let expansion = None;
    (Opened { member, expansion }, header)
}

/// With `finish`, this is `check_item`.
fn solve<'a>(
    scratch: &mut Scratch,
    member: &'a Member,
    header: Result<Known<'a>, Failure>,
    reads: &mut Reads,
) -> (Arguments, Left<'a>) {
    let mut arguments = Arguments::new();
    let known = match header {
        Ok(known) => known,
        Err(failure) => return (arguments, Left::Nothing(Err(failure))),
    };
    let text = match code_of(known, member) {
        Code::None => return (arguments, Left::Nothing(Ok(Progress::Checked(None)))),
        Code::Derived => return (arguments, Left::Derive(known)),
        Code::Written(text) => text,
    };
    let (scope, file) = (known.scope(), member.file());
    let left = match check_unless_waiting(
        scope,
        scratch,
        file,
        member.id,
        text,
        &mut arguments,
        reads,
    ) {
        Ok(Progress::Checked(solved)) => Left::Elaborate(solved, member),
        Ok(Progress::Needs(needed)) => Left::Nothing(Ok(Progress::Needs(needed))),
        Err(failure) => Left::Nothing(Err(failure)),
    };
    (arguments, left)
}

fn finish(
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    arguments: Arguments,
    left: Left<'_>,
    reads: &mut Reads,
) -> Checked {
    let earlier = replace(&mut scratch.claims, Vec::new());
    let progress = match left {
        Left::Elaborate(solved, member) => with_bodies(solved.elaborate(
            scratch,
            tested,
            Some(member),
            reads,
        )),
        Left::Derive(known) => with_bodies(derive(known.scope(), scratch, known.item().id())),
        Left::Nothing(outcome) => outcome,
    };
    Checked {
        arguments,
        progress,
        claims: replace(&mut scratch.claims, earlier),
    }
}

fn with_bodies(elaborated: Result<Box<Elaborated>, Failure>) -> Outcome {
    Ok(Progress::Checked(Some(elaborated?)))
}

fn with_header<'a>(
    scope: &'a Scope,
    scratch: &mut Scratch,
    id: ItemId,
) -> Result<Known<'a>, Failure> {
    let known = Known::find(scope, id)?;
    check_header(scope, scratch, known.item())?;
    Ok(known)
}

pub(super) fn check_header(
    scope: &Scope,
    scratch: &mut Scratch,
    item: &Item,
) -> Result<(), Failure> {
    made_up::check_reserved(scope.definitions.items(), item)?;
    if let Err(error) = check_bounds(scope, scratch, item) {
        return Err(Failure::at_item(
            item.id(),
            Error::of_traits(scope.definitions.items(), error),
        ));
    }
    Ok(())
}

fn check_bounds(scope: &Scope, scratch: &mut Scratch, item: &Item) -> Result<(), traits::Error> {
    let items = scope.definitions.items();
    traits::check_binders(items, item)?;
    traits::check_families(items, &scope.impls, &mut scratch.inference, item)?;
    traits::check_shadowing(items, &scope.impls, &mut scratch.inference, item)?;
    let pretense = pretense_in(scope, item);
    traits::check_type_bounds(items, &scope.impls, &mut scratch.inference, item, pretense)
}

/// In the dialect, a function or an impl has witnesses of `Drop`. A type has to pretend that it does.
fn pretense_in(scope: &Scope, item: &Item) -> Pretense {
    if matches!(item.kind(), ItemKind::Type(_)) && scope.definitions.has_implicit_drop(item.id()) {
        Pretense::ImplicitDrops
    } else {
        Pretense::Nothing
    }
}
