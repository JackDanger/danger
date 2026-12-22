// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generic parameters that a body gains by opening a `dyn`.
//!
//! Type checking numbers them across the whole function. Each table here has only some: a closure's
//! items have those that it mentions from outside, and a body also has those that it opens itself.

ghost { from Rattle.elaborate.specs.Internal.Drafting use IsWhole };
ghost {
  from Rattle.elaborate.specs.Internal.Typing use Extends, Fits, HasCaptures, HasDrafted, HasTys
};

use crate::Error;
use crate::closures::captures::Captures;
use crate::closures::shapes::numbered;
use crate::context::Context;
use crate::context::known::{Drafted, Known};
use crate::draft::Draft;
use crate::writer::Writer;
use base::checked::to_u32;
use base::{Name, SmallVec, Span};
use typeck::Opening;
use types::{Head, Interner, Item, Lifetime, Parameter, Ty};
use walk::Seen;

#[derive(Drop)]
pub(crate) struct Openings {
    /// Each is here once, though several calls may share it.
    all: Vec<Opening>,
    /// Each closure, with the first parameter of each opening that it takes from outside.
    taken: Vec<(u32, u32)>,
}

impl Openings {
    pub fn new() -> Self {
        Openings {
            all: Vec::new(),
            taken: Vec::new(),
        }
    }

    /// It gives where their parameters end.
    fn fill(&mut self, of_calls: &[Opening]) -> u32 {
        let mut end = 0;
        for &opening in of_calls {
            if opening.end > end {
                self.all.push(opening);
                end = opening.end;
            }
        }
        end
    }

    pub fn is_empty(&self) -> bool {
        self.all.is_empty()
    }

    pub fn of_parameter(&self, index: u32) -> Option<Opening> {
        for &opening in &self.all {
            if opening.has(index) {
                return Some(opening);
            }
        }
        None
    }

    /// Whether a type can exist only where this `dyn` is open.
    fn is_needed(&self, types: &Known<'_>, opening: Opening, ty: Ty) -> bool {
        let (mut pending, mut seen) = (vec![ty], Seen::new());
        while let Some(part) = pending.pop() {
            if !types.has(part) {
                return true;
            } else if !seen.is_new(part) {
                continue;
            }
            match types.head(part) {
                Head::Parameter(index) if opening.has(index) => return true,
                Head::Parameter(index) => {
                    if let Some(other) = self.of_parameter(index) {
                        pending.push(other.object);
                    }
                }
                Head::Closure(index) if self.taken.contains(&(index, opening.start)) => {
                    return true;
                }
                _ => pending.extend_from_slice(types.children(part)),
            }
        }
        false
    }

    /// For each of a draft's places, whether its type needs the opening.
    fn places_needing(&self, types: &Known<'_>, opening: Opening, draft: &Draft) -> Vec<bool> {
        let (places, mut needs) = (draft.places(), Vec::new());
        for index in 0..places.len() {
            needs.push(self.is_needed(types, opening, places.ty(places.at(index))));
        }
        needs
    }

    fn next_taken(&self, types: &Known<'_>, closures: &[Drafted]) -> Option<(u32, u32)>
        requires { HasDrafted types.now closures.now }
    {
        for (captures, _, draft) in closures {
            if let Some(more) = self.next_taken_by(types, captures, draft) {
                return Some(more);
            }
        }
        None
    }

    fn next_taken_by(&self, types: &Known<'_>, it: &Captures, draft: &Draft) -> Option<(u32, u32)>
        requires { HasCaptures types.now it.now }
    {
        let Head::Closure(index) = types.head(it.closure) else {
            return None;
        };
        for &opening in &self.all {
            if !self.taken.contains(&(index, opening.start))
                && !draft.mentions_type(opening.object)
                && (self.is_needed(types, opening, it.closure)
                    || self.places_needing(types, opening, draft).contains(&true))
            {
                return Some((index, opening.start));
            }
        }
        None
    }

    pub fn taken_by(&self, closure: Head) -> Vec<Opening> {
        let mut taken = Vec::new();
        for &opening in &self.all {
            if let Head::Closure(index) = closure
                && self.taken.contains(&(index, opening.start))
            {
                taken.push(opening);
            }
        }
        taken
    }
}

/// Drafting asks about any type, so its table has every parameter.
pub(crate) fn start_drafting(cx: &mut Context<'_>, openings: &[Opening])
    ensures typed { Extends cx.old.types cx.new.types }
{
    if !openings.is_empty() {
        let end = cx.openings.fill(openings);
        cx.memory.writer.start(end as usize);
        cx.memory.writer.start_shapes();
    }
}

/// Finds what each closure takes. One can mention another, so this repeats until none takes more.
pub(crate) fn finish_drafting(cx: &mut Context<'_>, closures: &[Drafted])
    requires known { HasDrafted cx.old.types closures.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let Some(&first) = cx.openings.all.first() else {
        return;
    };
    take_all(&mut cx.openings, &cx.types, closures);
    cx.memory.writer.start(first.start as usize);
    cx.memory.writer.opened.first = first.start;
}

fn take_all(openings: &mut Openings, types: &Known<'_>, closures: &[Drafted])
    requires { HasDrafted types.now closures.now }
{
    while let Some(more) = openings.next_taken(types, closures) {
        openings.taken.push(more);
    }
}

/// A closure's signature or a returned `impl Trait` may have needed a type that its table lacks.
pub(crate) fn report_escape(cx: &mut Context<'_>)
    ensures typed { Extends cx.old.types cx.new.types }
{
    if let Some(index) = cx.memory.writer.opened.escaped
        && let Some(opening) = cx.openings.of_parameter(index)
    {
        report_once(cx, opening.call);
    }
}

/// One escape shows in each body and table that it passes through.
fn report_once(cx: &mut Context<'_>, span: Span)
    ensures typed { Extends cx.old.types cx.new.types }
{
    if cx.errors.is_empty() {
        cx.report(span, Error::HiddenTypeEscapes);
    }
}

/// The shape of each of a `dyn`'s bounds, in which each free lifetime is the next parameter.
fn numbered_bounds(cx: &mut Context<'_>, opening: Opening, next: &mut u32) -> Vec<Ty>
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (mut shapes, interrupted) = (Vec::new(), cx.memory.writer.number_from(*next));
    for &bound in bounds_of(cx, opening).as_slice() {
        shapes.push(cx.ask(numbered(opening.call, bound)).written());
    }
    *next = cx.memory.writer.number_from(interrupted);
    shapes
}

pub(crate) fn bounds_of(cx: &mut Context<'_>, opening: Opening) -> SmallVec<Ty>
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    if !cx.types.has(opening.object) {
        cx.wrong_shape();
        return SmallVec::new();
    }
    SmallVec::from_slice(cx.types.children(opening.object))
}

/// Starts a table with an item's parameters, then these openings', and then `more`. `entries` has those
/// of the item's that are already an opening's.
pub(crate) fn start_table(
    cx: &mut Context<'_>,
    item: &Item,
    mut entries: Vec<(u32, Ty)>,
    openings: &[Opening],
    more: usize,
)
    ensures typed { Extends cx.old.types cx.new.types }
{
    let count = add_entries(item, openings, &mut entries);
    cx.memory
        .writer
        .start(count as usize + to_u32(more) as usize);
    cx.memory.writer.opened.entries = entries;

    let mut next = item.generics().lifetime_count();
    for &opening in openings {
        let bounds = numbered_bounds(cx, opening, &mut next);
        add_parameters(&mut cx.memory.writer, opening, &bounds);
    }
    cx.memory.writer.opened.lifetime_count = next as usize;
}

/// It gives how many parameters there then are.
fn add_entries(item: &Item, openings: &[Opening], entries: &mut Vec<(u32, Ty)>) -> u32 {
    let mut count = to_u32(item.generics().parameters().len());
    for opening in openings {
        for parameter in opening.start..opening.end {
            entries.push((parameter, Ty::from_index(count)));
            count = to_u32(count as usize + 1);
        }
    }
    count
}

/// The bounds and the opening's own `dyn` name the same lifetimes.
fn add_parameters(writer: &mut Writer, opening: Opening, bounds: &[Ty]) {
    let name = format!("Hidden{}", opening.start);
    writer
        .opened
        .parameters
        .push(Parameter::Type(Name::new(&name)));

    for &bound in bounds {
        let root = writer.shape_root(bound);
        let mut parts = SmallVec::from_slice(&[Ty::from_index(opening.start)]);
        parts.extend_from_slice(root.parts.as_slice());
        let with_self = writer.make_shape(
            root.head.with_self(true),
            root.lifetimes.as_slice(),
            parts.as_slice(),
        );
        let entry = writer.copy_shape(with_self);
        writer.opened.parameters.push(Parameter::Witness(entry));
    }

    let object = writer.make_shape(Head::Dyn, &[Lifetime::Inferred], bounds);
    let entry = writer.copy_shape(object);
    writer.write_as(opening.object, entry);
}

/// Gives each of a draft's openings its scope, and starts the body's table again with their parameters.
/// It says whether it could.
pub(crate) fn prepare_body(cx: &mut Context<'_>, draft: &mut Draft, item: &Item) -> bool
    requires known { Fits cx.old.types draft.old }
    requires whole { IsWhole draft.old }
    ensures same { draft.new.opened ≡ draft.old.opened }
    ensures typed { Extends cx.old.types cx.new.types × Fits cx.new.types draft.new }
{
    let (own, mut needs) = not_taken(cx, draft);
    draft.remove_empty_scopes();
    let count = draft.places().len();
    draft.open_early(&needs);
    if draft.places().len() > count {
        needs = not_taken(cx, draft).1;
    }
    if let Err(span) = draft.enclose_openings(&needs) {
        report_once(cx, span);
        return false;
    }

    let taken = cx.memory.writer.opened.entries.clone();
    start_table(cx, item, taken, &own, 0);
    true
}

/// Of the openings that the table lacks: those that the draft makes, and the places that need each.
fn not_taken(cx: &Context<'_>, draft: &Draft) -> (Vec<Opening>, Vec<(Opening, Vec<bool>)>) {
    let (mut own, mut needs) = (Vec::new(), Vec::new());
    for &opening in &cx.openings.all {
        if cx.memory.writer.opened.find(opening.start).is_none() {
            needs.push((
                opening,
                cx.openings.places_needing(&cx.types, opening, draft),
            ));
            if draft.mentions_type(opening.object) {
                own.push(opening);
            }
        }
    }
    (own, needs)
}

/// What openings add to the table that is being written.
#[derive(Drop)]
pub(crate) struct Opened {
    /// A parameter before this one is its own entry.
    first: u32,
    /// Each other that the table has, with its entry.
    entries: Vec<(u32, Ty)>,
    pub(crate) parameters: Vec<Parameter>,
    pub(crate) lifetime_count: usize,
    /// A parameter that some table needed and lacked.
    escaped: Option<u32>,
}

impl Opened {
    pub fn none() -> Self {
        Opened {
            first: u32::MAX,
            entries: Vec::new(),
            parameters: Vec::new(),
            lifetime_count: 0,
            escaped: None,
        }
    }

    /// For the same function's next table.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.parameters.clear();
        self.lifetime_count = 0;
    }

    #[inline(always)]
    pub fn entry(&mut self, parameter: u32, table: &mut Interner) -> Ty {
        if parameter < self.first {
            Ty::from_index(parameter)
        } else {
            self.other_entry(parameter, table)
        }
    }

    #[inline(never)]
    fn other_entry(&mut self, parameter: u32, table: &mut Interner) -> Ty {
        let Some(entry) = self.find(parameter) else {
            self.escaped = Some(parameter);
            return table.add(Head::Never, &[], &[]);
        };
        entry
    }

    fn find(&self, parameter: u32) -> Option<Ty> {
        for &(index, entry) in &self.entries {
            if index == parameter {
                return Some(entry);
            }
        }
        None
    }
}
