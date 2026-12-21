// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk that turns a body into steps, flows and loans. This file has its statements,
//! variables and places, `flow.rt` has its control flow, and `values.rt` has the rest.

mod flow;
pub mod opened;
pub mod summary;
pub mod values;

ghost { use Rattle.body.specs.Ranges as body };
ghost {
  from Rattle.body.specs.Ranges use
    CanEnter, CanStart, HasPoint, HasType, HasVariable, NoteIn, StatementIn, targets_needed
};
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.body.types use statement-Statement as Statement };
ghost { from Rattle.borrowck.specs.Faults use KeepsFault };
ghost { from Rattle.borrowck.specs.Ids.Body use IsByPoint, body_of };
ghost { from Rattle.borrowck.specs.Ids.Facts use HasLocal, HasPlace, HasStep, IsControl };
ghost { from Rattle.borrowck.specs.Ids.Flow use Enters };
ghost { from Rattle.borrowck.specs.Ids.Walk use Advances, GoesOn, IsWalk, IsWalkOf };
ghost { from Rattle.borrowck.specs.Internal.Known.Typed use Follows, IsTyped, Reaches };
ghost { from Rattle.types.specs.Arity use HasChild };
ghost { from Rattle.types.specs.Ranges use count };
ghost { from RattleLemmas.Options use IfSome };

use crate::LoanKind;
use crate::context::Context;
use crate::facts::graph::{Action, Control};
use crate::facts::places::{Place, Projection};
use crate::facts::{Facts, Trace};
use crate::ids::{LocalId, PlaceId, StepId};
use crate::moves::is_plain_temporary;
use crate::range::IdRange;
use crate::regions::compounds::needs_machine;
use crate::regions::shapes::{fresh, require_well_formed};
use crate::regions::{Instance, Regions, Relations, Shortcuts};
use crate::rules::{project, refit};
use crate::signature::unmet_bounds;
use crate::walk::flow::{Frame, Waiting};
use crate::walk::summary::Summary;
use crate::witnesses::headers::assume_impl_header;
use crate::witnesses::kept::Reuse;
use base::Id;
use body::{Body, Home, Note, Point, Statement, Variable};
use stack::Stack;
use types::{Head, Ty};

#[derive(Drop)]
pub struct Walk {
    pub facts: Facts,
    pub relations: Relations,
    pub summary: Summary,
    pub result: Regions,

    point: Point,
    is_reachable: bool,

    /// By point, whether a flagged drop may run.
    may_drop: Vec<bool>,
    openings: Vec<opened::Opening>,
    /// The variable that has the result of the last call that related types.
    chained: Option<Variable>,
    /// The memory of the last walk's frames.
    spare: body::Walk<Frame>,
}

impl Walk {
    pub fn new() -> Self {
        Walk {
            facts: Facts::new(),
            relations: Relations::new(),
            summary: Summary::new(),
            result: IdRange::empty(),
            point: Point::from_index(0),
            is_reachable: true,
            may_drop: Vec::new(),
            openings: Vec::new(),
            chained: None,
            spare: body::Walk::new(),
        }
    }

    /// Code that control can't reach is left out.
    pub fn run(
        &mut self,
        context: &Context<'_>,
        may_drop: &[bool],
        is_traced: bool,
        may_reuse: bool,
    )
        requires start { CanStart (body_of context.now) }
        requires drops { IsByPoint (body_of context.now) (length may_drop.now) }
        ensures walk { IsWalkOf context.now self.new }
        ensures fault { KeepsFault self.old.relations.tables self.new.relations.tables }
    {
        // A solution needs every flow, and an opened `dyn` changes what is unmet after the walk.
        let shortcuts = if is_traced || context.chosen.has_openings {
            Shortcuts::Forbidden
        } else {
            Shortcuts::Allowed
        };
        let reuse = self.reuse(context, shortcuts, may_reuse);
        self.run_with(context, may_drop, is_traced, shortcuts, reuse);
        if self.doubts_reuse(context) {
            self.run_with(context, may_drop, is_traced, shortcuts, Reuse::Nothing);
        }
        if self.missed_flows(context) {
            self.run_with(
                context,
                may_drop,
                is_traced,
                Shortcuts::Forbidden,
                Reuse::Nothing,
            );
        }
        self.relations.shortcuts = Shortcuts::Forbidden;
    }

    /// Nothing in the second check of a body, or while lifetimes are chosen.
    fn reuse(&self, context: &Context<'_>, shortcuts: Shortcuts, may_reuse: bool) -> Reuse {
        if !may_reuse
            || matches!(shortcuts, Shortcuts::Forbidden)
            || self.relations.unheld.is_tracked
            || self.relations.open_count > 0
        {
            Reuse::Nothing
        } else if context.is_local {
            Reuse::Large
        } else {
            Reuse::All
        }
    }

    /// Whether reused evidence may have changed what is found. An unmet bound may be one that it added.
    fn doubts_reuse(&mut self, context: &Context<'_>) -> bool
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        self.relations.kept.differs
            && (self.relations.kept.is_in_doubt
                || may_open_later(context)
                || !unmet_bounds(&mut self.relations, &context.scope).is_empty())
    }

    /// Whether it left out flows that may matter. The rules for placeholders look at flows one by one, and
    /// an unmet bound is reported at the first flow that shows it. This may decide the projections.
    fn missed_flows(&mut self, context: &Context<'_>) -> bool
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        matches!(self.relations.shortcuts, Shortcuts::Taken)
            && (self.relations.tables.has_placeholder()
                || may_open_later(context)
                || !unmet_bounds(&mut self.relations, &context.scope).is_empty())
    }

    fn run_with(
        &mut self,
        context: &Context<'_>,
        may_drop: &[bool],
        is_traced: bool,
        shortcuts: Shortcuts,
        reuse: Reuse,
    )
        requires start { CanStart (body_of context.now) }
        requires drops { IsByPoint (body_of context.now) (length may_drop.now) }
        ensures walk { IsWalkOf context.now self.new }
        ensures fault { KeepsFault self.old.relations.tables self.new.relations.tables }
    {
        self.may_drop.clear();
        self.may_drop.extend_from_slice(may_drop);
        self.openings.clear();

        self.facts.start(context.function);
        self.relations
            .start_body(&context.scope, context.chosen.parameters);
        self.relations.shortcuts = shortcuts;
        self.relations.kept.reuse = reuse;
        self.relations.lasting.has_openings = context.chosen.has_openings;
        self.chained = None;
        assume_impl_header(&mut self.relations, &context.scope, context.impl_around);
        let unreached = Trace {
            before: Id::new(0),
            during: Id::new(0),
            after: Id::new(0),
            callee: Instance::none(),
        };
        let traced = if is_traced {
            context.function.on_cancel().end().index()
        } else {
            0
        };
        self.relations.tables.start_traces(traced, unreached);
        self.result = IdRange::empty();
        self.summary.fill(&context.scope);
        self.point = Point::from_index(0);
        self.is_reachable = true;

        self.enter(context);
        self.may_cancel(context, context.function.on_cancel());
        self.body(context, context.function.body());
        self.stop();
        self.finish(context);
    }

    /// The first step writes the parameters.
    fn enter(&mut self, context: &Context<'_>)
        requires { IsWalkOf context.now self.old }
        ensures goes_on { GoesOn self.old self.new }
        ensures begun { 0 < self.new.facts.steps }
    {
        let function = context.function;
        self.result = self.result_type(context);
        for index in 0..function.parameter_count() {
            let variable = Variable::from_index(index);
            let regions = self.signature_type(context, function.declaration(variable).ty);
            if !regions.is_empty() || needs_local(context, &self.summary, variable) {
                let local = self.add_local(context, variable, regions);
                let root = self.facts.local(local).root;
                self.facts.add_access(Action::Write, root);
            }
        }
        self.step(Control::Next);
    }

    /// The caller of an `async fn` sees only its future, and so doesn't show that its output is well formed.
    fn result_type(&mut self, context: &Context<'_>) -> Regions
        requires { IsWalkOf context.now self.old }
        ensures grows { GoesOn self.old self.new }
        ensures valid { result.end ≤ self.new.relations.tables.regions }
    {
        let ty = context.function.result();
        if !context.is_async || self.summary.asks_nothing(ty) {
            return self.signature_type(context, ty);
        }

        let (shape, own) = (
            self.relations.shape(&context.scope, ty),
            self.relations.tables.own(),
        );
        let first_flow = self.relations.tables.next_flow();
        let regions = self
            .relations
            .regions_of(&context.scope, context.scope.home(), ty, &own);
        self.relations.tables.hold_everywhere(first_flow);
        require_well_formed(&mut self.relations, shape, regions);
        if self.summary.has_lifetime(ty) {
            regions
        } else {
            IdRange::empty()
        }
    }

    fn signature_type(&mut self, context: &Context<'_>, ty: Ty) -> Regions
        requires ready { IsWalkOf context.now self.old }
        requires ty { HasType (body_of context.now) ty }
        ensures grows { GoesOn self.old self.new }
        ensures valid { result.end ≤ self.new.relations.tables.regions }
    {
        if self.summary.has_lifetime(ty) {
            return self.relations.signature_type(&context.scope, ty);
        }
        // It may still imply a bound on a type parameter.
        if !self.summary.is_shallow(ty) {
            self.relations.signature_type(&context.scope, ty);
        }
        IdRange::empty()
    }

    fn finish(&mut self, context: &Context<'_>)
        requires { IsWalkOf context.now self.old }
        ensures { GoesOn self.old self.new }
    {
        self.facts.set_innermost(None);
        for index in 0..context.function.parameter_count() {
            self.end_scope(Variable::from_index(index));
        }
    }

    // Statements

    fn trace(&mut self, context: &Context<'_>, point: Point, before: StepId)
        requires ready { IsWalkOf context.now self.old }
        requires point { point.field-0 < self.old.relations.tables.traces }
        requires body { HasPoint (body_of context.now) point }
        requires before { (0 < before) × HasStep self.old.facts before }
        ensures { GoesOn self.old self.new }
    {
        let is_call = matches!(*context.function.statement(point), Statement::Call(..));
        let callee = if is_call {
            self.relations.tables.last_callee()
        } else {
            Instance::none()
        };

        let next = self.facts.next_step();
        let mut after = next;
        if before.index() < next.index() {
            let last = Id::new(next.index() - 1);
            if matches!(self.facts.step(last).control, Control::Label(_)) {
                after = last;
            }
        }
        self.relations.tables.set_trace(
            point,
            Trace {
                before,
                during: Id::new(after.index() - 1),
                after,
                callee,
            },
        );
    }

    /// Gives the first body inside it, if there is one to walk.
    #[inline(always)]
    fn statement(&mut self, context: &Context<'_>, statement: &Statement) -> Option<(Body, Waiting)>
        requires ready { IsWalkOf context.now self.old }
        requires has { StatementIn (body_of context.now) statement.now }
        requires typed { IsTyped context.now statement.now }
        requires enters { CanEnter (body_of context.now) self.old.facts.targets statement.now }
        ensures advances { Advances self.old self.new }
        ensures enters { Enters context.now self.old.facts.targets self.new.facts result }
    {
        match *statement {
            Statement::Assign(variable, value) => self.assign(context, variable, value),
            Statement::Call(variable, callee, operands) => {
                self.call(context, variable, callee, operands)
            }
            Statement::Write(place, value) => self.write(context, place, value, None),
            Statement::Replace(place, value, witness) => {
                self.write(context, place, value, Some(witness))
            }
            Statement::Unpack(place, _) => self.single(context, Action::Mention, place),
            Statement::Drop(place, witness) => {
                let may_run = context.function.places().flag(place).is_none()
                    || self.may_drop[self.point.index() as usize];
                self.drop_place(context, place, witness, may_run);
            }

            Statement::Scope(variables, body) => {
                return Some((body, self.open_scope(context, variables)));
            }
            Statement::Branch(condition, on_true, on_false) => {
                self.operand(condition);
                let (end, skipped) = (self.facts.new_label(), self.fork());
                let waiting = Waiting::OnTrue {
                    on_false,
                    skipped,
                    end,
                };
                return Some((on_true, waiting));
            }
            Statement::Switch(place, arms, otherwise) => {
                self.single(context, Action::ReadTag, place);
                let end = self.facts.new_label();
                return Some(self.arm(context, arms, 0, otherwise, end));
            }
            Statement::Block(body) => {
                let end = self.open_block();
                return Some((body, Waiting::Block { end }));
            }
            Statement::Loop(body) => {
                let head = self.open_loop();
                return Some((body, Waiting::Loop { head }));
            }
            Statement::Await(it, on_cancel) => return self.suspend(context, it, on_cancel),

            Statement::Exit(depth) => self.exit(depth),
            Statement::Return(value) => {
                self.give_back(context, value);
                self.stop();
            }
            Statement::Unreachable => self.jump(Control::Stop),

            Statement::Note(note) => self.note(context, note),
        }
        None
    }

    fn note(&mut self, context: &Context<'_>, note: Note)
        requires ready { IsWalkOf context.now self.old }
        requires has { NoteIn (body_of context.now) note }
        requires typed { IsTyped context.now (Statement.Note note) }
        requires exit { targets_needed (Statement.Note note) ≤ self.old.facts.targets }
        ensures { GoesOn self.old self.new }
    {
        match note {
            Note::Prove(_) | Note::Find(_) => {}
            Note::Mention(place) => self.single(context, Action::Mention, place),
            Note::Ascribe(place, variance, ty) => self.ascribe(context, place, variance, ty),
            Note::Requires(place, witness) => self.require(context, place, witness),
            Note::Ends(variable) => self.single(
                context,
                Action::EndStorage,
                context.function.places().of(variable),
            ),
            Note::Freeze(variable, place) => {
                self.freeze(context, LoanKind::Matched, variable, place)
            }
            Note::Reserve(variable, place) => {
                self.freeze(context, LoanKind::Reserved, variable, place)
            }
        }
    }

    // Steps

    #[inline(always)]
    pub fn step(&mut self, control: Control)
        requires ready { IsWalk self.old }
        requires control { IsControl self.old.facts control }
        ensures goes_on { GoesOn self.old self.new }
        ensures begun { 0 < self.new.facts.steps }
    {
        let point = self.point;
        self.facts.add_step(point, control);
        self.relations.tables.reach(self.facts.next_step());
        if self.relations.is_step_in_use {
            self.relations.is_step_in_use = false;
            self.relations.tables.clear_tied();
        }
    }

    /// A step with one access.
    fn single(&mut self, context: &Context<'_>, action: Action, source: body::Place)
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        ensures { GoesOn self.old self.new }
    {
        if let Some(place) = self.place(context, source) {
            self.facts.add_access(action, place);
            self.step(Control::Next);
        }
    }

    /// Ends a step that sets a variable.
    #[inline(always)]
    pub fn define(&mut self, variable: Variable)
        requires ready { IsWalk self.old }
        requires variable { variable.field-0 < self.old.facts.variables }
        ensures { GoesOn self.old self.new }
    {
        if let Some(local) = self.facts.local_of(variable) {
            let root = self.facts.local(local).root;
            self.facts.add_access(Action::Write, root);
            self.step(Control::Define(local));
        } else if self.is_step_needed() {
            self.step(Control::Next);
        }
    }

    /// Arithmetic on temporaries leaves nothing to check.
    #[inline]
    fn is_step_needed(&self) -> bool
        requires { IsWalk self.now }
    {
        self.facts.has_pending_access()
            || self.relations.is_step_in_use
            || self.relations.tables.is_traced()
    }

    // Variables and places

    #[inline]
    fn declare(&mut self, context: &Context<'_>, variable: Variable)
        requires ready { IsWalkOf context.now self.old }
        requires variable { HasVariable (body_of context.now) variable }
        ensures { GoesOn self.old self.new }
    {
        let ty = context.function.declaration(variable).ty;
        if self.summary.has_lifetime(ty) {
            self.add_holder(context, variable, ty);
        } else if needs_local(context, &self.summary, variable) {
            self.add_local(context, variable, IdRange::empty());
        }
    }

    /// Adds a local with a new origin for each lifetime in its type.
    #[inline]
    fn add_holder(&mut self, context: &Context<'_>, variable: Variable, ty: Ty)
        requires ready { IsWalkOf context.now self.old }
        requires variable { HasVariable (body_of context.now) variable }
        requires ty { HasType (body_of context.now) ty }
        ensures { GoesOn self.old self.new }
    {
        let local = self.add_local(context, variable, IdRange::empty());
        self.relations.tables.allow_locals(self.facts.next_local());

        let shape = self.relations.shape(&context.scope, ty);
        let regions = fresh(&mut self.relations, shape, Some(local));
        self.share_sizes();
        self.facts.set_regions(local, regions);
    }

    /// Lets the facts mention each region and origin so far.
    #[inline]
    pub fn share_sizes(&mut self)
        requires { IsWalk self.old }
        ensures grows { GoesOn self.old self.new }
        ensures regions { self.new.facts.regions ≡ self.new.relations.tables.regions }
        ensures origins { self.new.facts.origins ≡ self.new.relations.tables.origins }
    {
        let (regions, origins) = (
            self.relations.tables.next_region(),
            self.relations.tables.next_origin(),
        );
        self.facts.allow(regions.index(), origins.index());
    }

    #[inline]
    fn add_local(&mut self, context: &Context<'_>, variable: Variable, regions: Regions) -> LocalId
        requires ready { IsWalkOf context.now self.old }
        requires variable { HasVariable (body_of context.now) variable }
        requires regions { regions.end ≤ self.old.relations.tables.regions }
        ensures grows { GoesOn self.old self.new }
        ensures valid { HasLocal self.new.facts result }
    {
        let (source, declaration) = (
            context.function.places().of(variable),
            context.function.declaration(variable),
        );

        self.share_sizes();
        let local = self.facts.add_local(source, regions, declaration);
        self.facts.bind(variable, local);
        let root = self.facts.local(local).root;
        self.facts.remember(source, root);
        // A guard's loan may be on a temporary, or be held by one.
        if context.function.has_freezes() || !is_plain_temporary(context, variable) {
            self.facts.set_innermost(Some(local));
        }
        local
    }

    #[inline]
    fn end_scope(&mut self, variable: Variable)
        requires ready { IsWalk self.old }
        requires variable { variable.field-0 < self.old.facts.variables }
        ensures { GoesOn self.old self.new }
    {
        let Some(local) = self.facts.local_of(variable) else {
            return;
        };
        self.facts.end_scope(local);
    }

    /// There is none for a variable that has no local.
    pub fn place(&mut self, context: &Context<'_>, source: body::Place) -> Option<PlaceId>
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        ensures grows { GoesOn self.old self.new }
        ensures valid { IfSome result (HasPlace self.new.facts) }
    {
        match self.facts.known_place(source) {
            Some(known) => Some(known),
            None => self.new_place(context, source),
        }
    }

    fn new_place(&mut self, context: &Context<'_>, source: body::Place) -> Option<PlaceId>
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        ensures grows { GoesOn self.old self.new }
        ensures valid { IfSome result (HasPlace self.new.facts) }
    {
        let above = context.function.places().split(source)?.0;
        let parent = match self.facts.known_place(above) {
            Some(known) => known,
            None => self.new_places(context, above)?,
        };
        let place = self.part_of(context, parent, source)?;
        self.facts.remember(source, place);
        Some(place)
    }

    /// Goes up to the nearest place that is known, and adds those on the way back down.
    #[inline(never)]
    fn new_places(&mut self, context: &Context<'_>, source: body::Place) -> Option<PlaceId>
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        ensures grows { GoesOn self.old self.new }
        ensures valid { IfSome result (HasPlace self.new.facts) }
    {
        let places = context.function.places();
        let mut above = places.split(source)?.0;
        let mut unknown = Stack::new();
        unknown.push(source);
        while self.facts.known_place(above).is_none() {
            unknown.push(above);
            above = places.split(above)?.0;
        }

        let mut place = self.facts.known_place(above)?;
        while let Some(part) = unknown.pop() {
            place = self.part_of(context, place, part)?;
            self.facts.remember(part, place);
        }
        Some(place)
    }

    /// `parent` is for the place above `source`.
    #[inline(always)]
    fn part_of(
        &mut self,
        context: &Context<'_>,
        parent: PlaceId,
        source: body::Place,
    ) -> Option<PlaceId>
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        requires parent { HasPlace self.old.facts parent }
        ensures grows { GoesOn self.old self.new }
        ensures valid { IfSome result (HasPlace self.new.facts) }
    {
        let (above, step) = context.function.places().split(source)?;
        let ty = context.type_of(above);
        let (head, whole) = (
            context.table().head_at(ty),
            self.facts.place(parent).regions,
        );
        let projection = projection_of(step, head);

        if projection == Projection::Element && head != Head::Array {
            let slice = self.behind_wide_pointer(context, parent, ty);
            return Some(self.child(context, slice, projection, source, ty, whole));
        }
        Some(self.child(context, parent, projection, source, ty, whole))
    }

    /// `ty` and `whole` are of the place above `source`.
    #[inline]
    fn child(
        &mut self,
        context: &Context<'_>,
        parent: PlaceId,
        projection: Projection,
        source: body::Place,
        ty: Ty,
        whole: Regions,
    ) -> PlaceId
        requires ready { IsWalkOf context.now self.old }
        requires source { body.HasPlace (body_of context.now) source }
        requires ty { HasType (body_of context.now) ty }
        requires typed { Reaches context.now projection ty }
        requires parent { HasPlace self.old.facts parent }
        requires whole { whole.end ≤ self.old.relations.tables.regions }
        ensures grows { GoesOn self.old self.new }
        ensures valid { HasPlace self.new.facts result }
    {
        let own = context.type_of(source);
        if let Some(known) = self.facts.find_child(parent, projection) {
            if self.summary.has_lifetime(own) {
                let regions = self.facts.place(known).regions;
                refit(&mut self.relations, &context.scope, own, regions);
            }
            return known;
        } else if !self.summary.has_lifetime(own) {
            return self
                .facts
                .add_child(parent, projection, source, IdRange::empty());
        }

        let regions = project(&mut self.relations, context, ty, whole, projection);
        self.share_sizes();
        self.facts.add_child(parent, projection, source, regions)
    }

    /// What a slice or a `dyn` of type `ty` points to. The body has no name for it.
    pub fn behind_wide_pointer(
        &mut self,
        context: &Context<'_>,
        pointer: PlaceId,
        ty: Ty,
    ) -> PlaceId
        requires ready { IsWalkOf context.now self.old }
        requires pointer { HasPlace self.old.facts pointer }
        requires ty { HasType (body_of context.now) ty × HasChild (body_of context.now).table ty }
        ensures grows { GoesOn self.old self.new }
        ensures valid { HasPlace self.new.facts result }
    {
        let Place {
            source,
            regions,
            ..
        } = self.facts.place(pointer);
        let projection = match context.access_of_wide_pointer(ty) {
            Some(access) => Projection::Deref(access),
            None => Projection::Element,
        };
        if let Some(known) = self.facts.find_child(pointer, projection) {
            return known;
        }

        let pointee = self.relations.part_regions(&context.scope, ty, regions, 0);
        self.share_sizes();
        self.facts.add_child(pointer, projection, source, pointee)
    }
}

/// A variable whose type has no lifetime is left out, unless a loan may start from it or one of its
/// parts matters.
#[inline]
fn needs_local(context: &Context<'_>, summary: &Summary, variable: Variable) -> bool
    requires variable { HasVariable (body_of context.now) variable }
    requires summary { summary.now ≡ count (body_of context.now).table }
{
    let places = context.function.places();
    context.function.declaration(variable).home != Home::InLocal
        || context.function.has_freezes()
        || context.chosen.has_openings
        || (places.last_child(places.of(variable)).is_some()
            && has_checked_part(places, summary, places.of(variable)))
}

/// Whether the body goes through a pointer in the place, or names a field with a lifetime of its own.
fn has_checked_part(places: body::RangedPlaces<'_>, summary: &Summary, place: body::Place) -> bool
    requires place { body.HasPlace (read places.of) place }
    requires summary { summary.now ≡ count (read places.of).table }
{
    let mut next = places.last_child(place);
    while let Some(part) = next {
        if matches!(places.split(part), Some((_, body::Step::Deref)))
            || summary.has_lifetime(places.ty(part))
        {
            return true;
        }
        next = places.next_in(place, part);
    }
    false
}

#[inline]
fn projection_of(step: body::Step, parent: Head) -> Projection
    ensures { Follows step result }
{
    match (step, parent) {
        (body::Step::Deref, Head::Reference(access)) => Projection::Deref(access),
        (body::Step::Deref, head) => Projection::RawDeref {
            is_mutable: matches!(head, Head::Pointer { is_mutable: true }),
        },
        (body::Step::Field(index), _) => Projection::Field(index),
        (body::Step::Payload { variant, index }, _) => Projection::Payload { variant, index },
        (body::Step::Element(_), _) => Projection::Element,
    }
}

/// Whether reading the first parameter's type may make placeholders. It has a closure's own type,
/// which `ClosureBounds::new` reads after the walk.
fn may_open_later(context: &Context<'_>) -> bool {
    let (function, table) = (context.function, context.table());
    if function.parameter_count() == 0 || function.variable_count() == 0 {
        return false;
    }
    let receiver = function.declaration(Variable::from_index(0)).ty;
    !table.has(receiver) || needs_machine(table, receiver)
}
