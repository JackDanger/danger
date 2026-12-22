// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements that compute, store or drop a value.

ghost {
  from Rattle.body.specs.Ranges use CalleeIn, HasPlace, HasPoint, HasVariable, OperandIn, RvalueIn
};
ghost { from Rattle.derivation.specs.Handles.Chooser use Grows, IsFor };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from Rattle.derivation.specs.Handles.Lookups use Lends, ValueFits };
ghost { from Rattle.derivation.specs.Handles.Steps use HasRule };
ghost { from Rattle.derivation.specs.Handles.Tables use HasPath, HasRoute, IsOperandOf };
ghost { from RattleLemmas.Quantifiers use All };

use crate::chooser::lifetimes::lifetimes_of;
use crate::chooser::pins::{needs_pin, unpin};
use crate::chooser::places::Use;
use crate::chooser::{Chooser, Input};
use crate::context::State;
use crate::lifetime::Atoms;
use crate::operators::{result_of, uses_of};
use crate::path::{Path, Projection, Route};
use crate::source::is_owning;
use crate::step::{Reason, Rule};
use body::{Callee, Operand, Place, Point, Rvalue, Variable};
use borrowck::LocalLifetime;
use types::{Access, Head, ProofView};
use walk::Preorder;

impl Chooser {
    #[inline]
    pub(crate) fn assign(
        &mut self,
        input: &Input<'_>,
        point: Point,
        variable: Variable,
        value: Rvalue,
    )
        requires value { RvalueIn (body_of input.now) value }
        requires fits { ValueFits (body_of input.now) input.now.lookups.now variable value }
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires variable { HasVariable (body_of input.now) variable }
        ensures { Grows self.old self.new }
    {
        let (lifetimes, slots) = lifetimes_of(
            self,
            input,
            point,
            input.solved.origins_of(variable),
        );
        let rule = match value {
            Rvalue::Read(place) => {
                self.read_place(input, place);
                Rule::Read(lifetimes)
            }
            Rvalue::Take(place) => {
                self.take(input, place);
                Rule::Take(lifetimes)
            }
            Rvalue::Borrow(access, place) => {
                if is_owning(access) {
                    self.set_flags(input, place, false);
                }
                self.borrow(input, point, self.out.paths.route(place), access, lifetimes)
            }
            Rvalue::Reborrow(pointer) => self.reborrow(input, point, variable, pointer, lifetimes),
            _ => {
                self.compute(input, variable, value);
                Rule::Compute(lifetimes)
            }
        };
        self.define(input, point, variable, &slots);
        self.emit(rule);
    }

    /// A slice's length can be read while its elements are lent.
    fn read_place(&mut self, input: &Input<'_>, place: body::Place)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        if let Some((slice, body::Step::Field(_))) = input.ranged().places().split(place)
            && input.source().access_of(slice).is_some()
        {
            self.reach(self.out.paths.route(slice));
        } else {
            self.inspect(place);
        }
    }

    pub(crate) fn inspect(&mut self, place: Place)
        requires { place.field-0 < self.old.out.paths.places }
        ensures { Grows self.old self.new }
    {
        if let Some(path) = self.reach(self.out.paths.route(place)) {
            self.permit(Use::Reading, path);
        }
    }

    pub(crate) fn take(&mut self, input: &Input<'_>, place: Place)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        if let Some(path) = self.reach(self.out.paths.route(place)) {
            self.move_out(path);
        }
        self.set_flags(input, place, false);
    }

    #[inline]
    fn compute(&mut self, input: &Input<'_>, variable: Variable, value: Rvalue)
        requires input { IsFor input.now self.old }
        requires variable { HasVariable (body_of input.now) variable }
        requires value { RvalueIn (body_of input.now) value }
        ensures { Grows self.old self.new }
    {
        match value {
            Rvalue::Operand(operand) | Rvalue::Unary(_, operand) | Rvalue::Cast(operand) => {
                self.consume(operand)
            }
            Rvalue::Repeat(operand, _) | Rvalue::ToSlice(operand, _) => self.consume(operand),
            Rvalue::Binary(_, left, right) => {
                self.consume(left);
                self.consume(right);
            }
            Rvalue::Construct(_, fields) => {
                self.require(
                    input.source().meaning_of(input.source().whole(variable)) != ProofView::Custom,
                    Reason::CustomOwnership,
                );
                self.consume_all(input.ranged().operands(fields));
            }
            Rvalue::VariantOf(place) => self.inspect(place),
            Rvalue::Address(place) => {
                if let Some(reference) = input.source().shared_local_before(place) {
                    return self.consume(Operand::Copy(reference));
                }
                self.give_up(Reason::RawPointer);
                let is_mutable = input.source().head_of(input.source().whole(variable))
                    == Head::Pointer { is_mutable: true };
                if is_mutable
                    && let Some(path) = self.out.paths.of(place)
                {
                    self.record_change(path);
                }
            }
            _ => {}
        }
    }

    fn consume_all(&mut self, operands: &[Operand])
        requires { All (IsOperandOf self.old.out.paths) operands.now }
        ensures { Grows self.old self.new }
    {
        for operand in operands {
            self.consume(*operand);
        }
    }

    pub(crate) fn call(
        &mut self,
        input: &Input<'_>,
        point: Point,
        variable: Variable,
        callee: Callee,
        operands: &[Operand],
    )
        requires callee { CalleeIn (body_of input.now) callee }
        requires operands { All (OperandIn (body_of input.now)) operands.now }
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires variable { HasVariable (body_of input.now) variable }
        ensures { Grows self.old self.new }
    {
        let (arguments, _) = lifetimes_of(self, input, point, input.solved.origins_of_call(point));
        let (lifetimes, slots) = lifetimes_of(
            self,
            input,
            point,
            input.solved.origins_of(variable),
        );

        if let Callee::Indirect(pointer) = callee {
            self.consume(Operand::Copy(pointer));
        }
        self.consume_all(operands);
        self.define(input, point, variable, &slots);
        self.emit(Rule::Call(arguments, lifetimes));
    }

    /// Its `own` variables never enter the context.
    pub(crate) fn checked_operator(&mut self, input: &Input<'_>, point: Point, own: &[Variable])
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        ensures { Grows self.old self.new }
    {
        let Some(variable) = result_of(input.ranged(), point) else {
            return self.give_up(Reason::IllFormed);
        };
        let (lifetimes, slots) = lifetimes_of(
            self,
            input,
            point,
            input.solved.origins_of(variable),
        );

        let uses = uses_of(input.ranged(), point, own);
        self.consume_all(uses.as_slice());
        self.define(input, point, variable, &slots);
        self.emit(Rule::Call(Vec::new(), lifetimes));
    }

    // Borrows

    fn reborrow(
        &mut self,
        input: &Input<'_>,
        point: Point,
        variable: Variable,
        pointer: Place,
        lifetimes: Vec<Atoms>,
    ) -> Rule
        requires variable { HasVariable (body_of input.now) variable }
        requires pointer { HasPlace (body_of input.now) pointer }
        requires lends { Lends (body_of input.now) input.now.lookups.now variable }
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        ensures grows { Grows self.old self.new }
        ensures rule { HasRule self.new.point_count self.new.out.paths result }
    {
        let route = self.out.paths.behind(&input.source(), pointer);
        self.borrow(input, point, route, input.lent_by(variable), lifetimes)
    }

    fn borrow(
        &mut self,
        input: &Input<'_>,
        point: Point,
        route: Route,
        access: Access,
        lifetimes: Vec<Atoms>,
    ) -> Rule
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires route { HasRoute self.old.out.paths route }
        ensures grows { Grows self.old self.new }
        ensures rule { HasRule self.new.point_count self.new.out.paths result }
    {
        let (local, mut is_like_move) = (input.solved.loan_at(point), false);
        if let Some(path) = self.reach(route) {
            is_like_move = self.is_last_use_of_reference(input, point, path, access);
            if matches!(access, Access::Pinned | Access::OwningPinned)
                && needs_pin(self, input, path)
            {
                self.lend_pinned(path, access, local);
            } else {
                self.lend(path, access, local);
            }
        }
        Rule::Borrow {
            local,
            lifetimes,
            is_like_move,
        }
    }

    fn is_last_use_of_reference(
        &self,
        input: &Input<'_>,
        point: Point,
        referent: Path,
        access: Access,
    ) -> bool
        requires input { IsFor input.now self.now }
        requires point { HasPoint (body_of input.now) point }
        requires referent { HasPath self.now.out.paths referent }
    {
        let reference = self.out.paths.at(referent).root;
        for (path, _) in self.context.may_be() {
            if self.out.paths.at(*path).root == reference {
                return false;
            }
        }
        matches!(access, Access::Unique | Access::Pinned)
            && !self.last_uses.may_be_saved(reference, point)
            && matches!(self.out.paths.at(referent).from, Some((parent, Projection::Behind(own))) if parent == self.out.paths.whole(reference) && own == access)
            && !input
                .solved
                .is_used_later(reference, input.solved.after(point))
    }

    fn lend(&mut self, path: Path, access: Access, local: Option<LocalLifetime>)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        match access {
            Access::Shared => self.permit(Use::Reading, path),
            Access::Unique | Access::Pinned => self.modify(path),
            Access::Owning | Access::OwningPinned => self.move_out(path),
        }
        if !self.out.paths.at(path).is_read_only {
            self.add_state(path, State::Lent(access, local));
        }
    }

    fn lend_pinned(&mut self, whole: Path, access: Access, local: Option<LocalLifetime>)
        requires { HasPath self.old.out.paths whole }
        ensures { Grows self.old self.new }
    {
        let is_pinned = self.pin(whole);
        self.require(is_pinned, Reason::Pinned);

        unpin(self, whole);
        self.lend(whole, access, local);
        if !is_owning(access) {
            self.add_state(whole, State::Pinned);
        }
    }

    // Writes

    pub(crate) fn write(&mut self, input: &Input<'_>, point: Point, place: Place, value: Operand)
        requires value { OperandIn (body_of input.now) value }
        requires input { IsFor input.now self.old }
        requires point { HasPoint (body_of input.now) point }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        let lifetimes = if input.ranged().places().split(place).is_none() {
            let variable = input.ranged().places().root(place);
            let (lifetimes, slots) = lifetimes_of(
                self,
                input,
                point,
                input.solved.origins_of(variable),
            );
            self.consume(value);
            self.define(input, point, variable, &slots);
            lifetimes
        } else {
            let target = self.reach(self.out.paths.route(place));
            self.consume(value);
            if let Some(path) = target {
                self.permit(Use::Overwriting, path);
                self.discard_part(input, path);
                self.overwrite(path);
                self.record_change(path);
            }
            Vec::new()
        };
        self.set_flags(input, place, true);
        self.emit(Rule::Write(lifetimes));
    }

    pub(crate) fn replace(&mut self, place: Place, value: Operand)
        requires place { place.field-0 < self.old.out.paths.places }
        requires value { IsOperandOf self.old.out.paths value }
        ensures { Grows self.old self.new }
    {
        let target = self.reach(self.out.paths.route(place));
        self.consume(value);
        if let Some(path) = target {
            self.modify(path);
        }
        self.emit(Rule::Replace);
    }

    // Drops

    pub(crate) fn unpack(&mut self, input: &Input<'_>, place: Place, variant: u32)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        let fields = self.out.paths.fields_of(&input.source(), place, variant);
        self.reach(fields);
        if let Route::Inside(whole) = fields {
            self.move_out(whole);
        }

        let places = input.ranged().places();
        self.set_flag(input, place, false);
        let mut next = places.last_child(place);
        while let Some(child) = next {
            if matches!(places.split(child), Some((_, body::Step::Payload { variant: own, .. })) if own == variant)
            {
                self.set_flags(input, child, true);
            }
            next = places.earlier_sibling(child);
        }
        self.emit(Rule::Unpack);
    }

    pub(crate) fn drop_place(&mut self, input: &Input<'_>, place: Place)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        let Some(path) = self.out.paths.of(place) else {
            self.reach(self.out.paths.route(place));
            return;
        };
        let is_flagged = input.ranged().places().flag(place).is_some();
        if is_flagged
            && !self
                .context
                .has_state(&self.out.paths, path, State::NeedsDrop)
        {
            return self.emit(Rule::SkipDrop);
        }

        let variable = self.out.paths.at(path).root;
        if self.context.has_state(
            &self.out.paths,
            self.out.paths.whole(variable),
            State::Expired,
        ) && !self.kept.contains(&variable)
        {
            self.kept.push(variable);
        }
        unpin(self, path);
        let used = self.positions_used_by_drop(input, variable);
        if is_flagged {
            self.drop_if_full(path);
        } else {
            self.move_out(path);
        }
        self.emit(Rule::Drop(used));
    }

    fn drop_if_full(&mut self, path: Path)
        requires { HasPath self.old.out.paths path }
        ensures { Grows self.old self.new }
    {
        self.change(Use::Dropping, path);
        self.context
            .remove_state(&self.out.paths, path, State::NeedsDrop);
        self.add_state(path, State::Moved);
    }

    fn positions_used_by_drop(&mut self, input: &Input<'_>, variable: Variable) -> Vec<usize>
        requires { HasVariable (body_of input.now) variable }
        ensures { Grows self.old self.new }
    {
        self.require(self.context.has(variable), Reason::MayBeMissing);
        let (origins, mut used) = (input.solved.origins_of(variable), Vec::new());
        for (position, origin) in origins.iter().enumerate() {
            if input.solution.is_used_by_drop(*origin) {
                self.require(
                    self.context.lifetime(variable, position).is_some(),
                    Reason::MayBeMissing,
                );
                used.push(position);
            }
        }
        used
    }

    /// Only an owning parameter has any. It starts as if it had just been written.
    pub(crate) fn set_parameter_flags(&mut self, input: &Input<'_>)
        requires { IsFor input.now self.old }
        ensures { Grows self.old self.new }
    {
        for index in 0..input.ranged().parameter_count() {
            let whole = input.source().whole(Variable::from_index(index));
            self.set_flags(input, whole, true);
        }
    }

    /// Of a place and its parts. The fields of a packed value are empty until it is unpacked.
    fn set_flags(&mut self, input: &Input<'_>, place: Place, is_full: bool)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        if input.ranged().flagged().is_empty() {
            return;
        }

        let places = input.ranged().places();
        let mut walk = Preorder::new(place);
        while let Some(part) = walk.next() {
            if part != place
                && let Some(sibling) = places.earlier_sibling(part)
            {
                walk.push(sibling);
            }
            if part == place
                || matches!(
                    places.split(part),
                    Some((_, body::Step::Field(_) | body::Step::Deref))
                )
            {
                self.set_flag(input, part, is_full);
                if let Some(child) = places.last_child(part) {
                    walk.push(child);
                }
            }
        }
    }

    fn set_flag(&mut self, input: &Input<'_>, place: Place, is_full: bool)
        requires input { IsFor input.now self.old }
        requires place { HasPlace (body_of input.now) place }
        ensures { Grows self.old self.new }
    {
        if input.ranged().places().flag(place).is_some()
            && let Some(path) = self.out.paths.of(place)
        {
            if is_full {
                self.add_state(path, State::NeedsDrop);
            } else {
                self.context
                    .remove_state(&self.out.paths, path, State::NeedsDrop);
            }
        }
    }
}
