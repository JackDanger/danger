// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walk's calls.

ghost {
  from Rattle.body.specs.Ranges use
    CalleeIn, HasArguments, HasType, HasVariable, OperandIn, StatementIn
};
ghost { from Rattle.body.specs.Typing use Accepts };
ghost { from Rattle.body.types use statement-Statement as Statement };
ghost { from Rattle.borrowck.specs.Ids.Body use body_of };
ghost { from Rattle.borrowck.specs.Ids.Walk use GoesOn, IsWalkOf };
ghost {
  from Rattle.borrowck.specs.Internal.Known.Typed use
    Calls, IsCalled, IsTyped, receiver_type, seen_in
};
ghost { from Rattle.known.specs.Calls use SeesCallee };
ghost { from Rattle.known.specs.Scopes use reach };
ghost { from Rattle.known.specs.World use IsItem };
ghost { from Rattle.types.specs.Closure.Closed use HasItsTypes };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::closures::require_returned_bounds;
use crate::context::Context;
use crate::regions::shapes::{Entry, binder_count, require_well_formed, subtype};
use crate::regions::{Regions, Relations};
use crate::rules::{or_any_value, signature_of};
use crate::walk::Walk;
use crate::walk::summary::{has_plain_header, takes_any_lifetimes};
use crate::witnesses::evidence::forget_kept;
use crate::witnesses::unconditional::are_inferred;
use body::{Callee, CalleeId, Operand, Operands, Variable};
use types::{Head, Item, ItemKind, Parameter, Ty};
use walk::Preorder;

impl Walk {
    pub fn call(&mut self, context: &Context<'_>, variable: Variable, id: CalleeId, list: Operands)
        requires ready { IsWalkOf context.now self.old }
        requires has { StatementIn (body_of context.now) (Statement.Call variable id list) }
        requires typed { IsTyped context.now (Statement.Call variable id list) }
        ensures { GoesOn self.old self.new }
    {
        let (callee, operands) = (context.function.callee(id), context.function.operands(list));
        let is_traced = self.relations.tables.is_traced();
        if is_traced
            || !self.relates_nothing(
                context,
                callee,
                operands,
                context.function.declaration(variable).ty,
            )
        {
            return self.relate_call(context, variable, callee, operands);
        }

        for operand in operands {
            self.operand(*operand);
        }
        self.define(variable);
    }

    /// Whether the call can't keep a borrow, which is so of most calls.
    #[inline]
    fn relates_nothing(
        &self,
        context: &Context<'_>,
        callee: Callee,
        operands: &[Operand],
        output: Ty,
    ) -> bool
        requires ready { IsWalkOf context.now self.now }
        requires callee { CalleeIn (body_of context.now) callee }
        requires operands { All (OperandIn (body_of context.now)) operands.now }
        requires output { HasType (body_of context.now) output }
        requires seen { SeesCallee (reach context.now.scope) callee }
        requires typed { Accepts (seen_in context.now) (body_of context.now) callee operands.now }
    {
        let mut passes_a_borrow = false;
        for operand in operands {
            let ty = context.function.operand_type(*operand);
            if !self.summary.is_shallow(ty) {
                return false;
            }
            passes_a_borrow |= self.summary.has_lifetime(ty);
        }

        if let Callee::Method { witness, .. } = callee
            && !self.is_plain_witness(context, witness)
        {
            return false;
        }
        let Some((id, arguments)) = named_callee(context, callee) else {
            return false;
        };
        let terms = context.function.terms(arguments);
        if !self.summary.asks_nothing(output)
            || !self.summary.are_plain(terms)
            || !are_inferred(context.function.lifetimes(arguments))
        {
            return false;
        } else if !passes_a_borrow && matches!(callee, Callee::Function(..)) && terms.is_empty() {
            return true;
        }

        let item = context.scope.items.item(id);
        matches!(item.kind(), ItemKind::Function(signature) if takes_any_lifetimes(item, signature.ty()))
    }

    /// Whether neither the witness nor what it shows has a lifetime.
    fn is_plain_witness(&self, context: &Context<'_>, witness: Ty) -> bool
        requires ready { IsWalkOf context.now self.now }
        requires witness { HasType (body_of context.now) witness }
    {
        match context.scope.head(context.scope.home(), witness) {
            Head::Parameter(index) => match context.scope.parameters()[index as usize] {
                Parameter::Witness(bound) => !self.summary.has_lifetime(bound),
                _ => false,
            },
            Head::Impl(id) => {
                self.summary.are_plain(&[witness]) && has_plain_header(context.scope.items.item(id))
            }
            _ => false,
        }
    }

    fn relate_call(
        &mut self,
        context: &Context<'_>,
        variable: Variable,
        callee: Callee,
        operands: &[Operand],
    )
        requires ready { IsWalkOf context.now self.old }
        requires variable { HasVariable (body_of context.now) variable }
        requires callee { CalleeIn (body_of context.now) callee }
        requires operands { All (OperandIn (body_of context.now)) operands.now }
        requires few { length operands.now ≤ 4294967295 }
        requires seen { SeesCallee (reach context.now.scope) callee }
        requires typed { Accepts (seen_in context.now) (body_of context.now) callee operands.now }
        ensures { GoesOn self.old self.new }
    {
        let receiver = self.receiver(context, callee, operands);
        self.start_link(context, callee, operands);
        let signature = signature_of(&mut self.relations, context, callee, receiver);
        self.relations.kept.leave_call();
        self.chained = Some(variable);

        let mut index: u32 = 0;
        for operand in operands {
            index += 1;
            let given = self.operand(*operand);
            let wanted = self.relations.argument_regions(signature.at(index));
            let shape = self
                .relations
                .shape(&context.scope, context.function.operand_type(*operand));
            subtype(&mut self.relations, shape, given, wanted);
            require_well_formed(&mut self.relations, shape, wanted);
        }

        let ty = context.function.declaration(variable).ty;
        let (shape, regions) = (
            self.relations.shape(&context.scope, ty),
            self.relations.argument_regions(signature.at(0)),
        );
        require_well_formed(&mut self.relations, shape, regions);
        require_returned_bounds(&mut self.relations, context, callee, ty, regions);
        self.note_call(context, callee);
        self.set(context, variable, regions);
    }

    /// What was kept serves only a call on the last one's result, and not one that opens a `for<..>`.
    fn start_link(&mut self, context: &Context<'_>, callee: Callee, operands: &[Operand])
        requires ready { IsWalkOf context.now self.old }
        requires callee { CalleeIn (body_of context.now) callee }
        requires typed { IsCalled context.now callee }
        requires seen { SeesCallee (reach context.now.scope) callee }
        ensures { GoesOn self.old self.new }
    {
        if !self.relations.kept.types.is_empty()
            && (!matches!(operands.first(), Some(Operand::Move(it)) if Some(*it) == self.chained)
                || may_open(&self.relations, context, callee))
        {
            forget_kept(&mut self.relations, 0);
        }
        let first = self.relations.tables.next_evidence();
        self.relations.kept.enter_call(first);
    }

    /// The pointer that the call goes through, if there is one.
    fn receiver(
        &mut self,
        context: &Context<'_>,
        callee: Callee,
        operands: &[Operand],
    ) -> Option<(Ty, Regions)>
        requires ready { IsWalkOf context.now self.old }
        requires callee { CalleeIn (body_of context.now) callee }
        requires operands { All (OperandIn (body_of context.now)) operands.now }
        requires typed { Accepts (seen_in context.now) (body_of context.now) callee operands.now }
        ensures grows { GoesOn self.old self.new }
        ensures valid {
            IfSome result λ it.
              HasType (body_of context.now) it.0 × (it.1.end ≤ self.new.relations.tables.regions)
        }
        ensures typed { Calls context.now callee (receiver_type result) (length operands.now) }
    {
        match (callee, operands.first()) {
            (Callee::Indirect(pointer), _) => {
                let (ty, regions) = (
                    context.function.declaration(pointer).ty,
                    self.operand(Operand::Copy(pointer)),
                );
                Some((
                    ty,
                    or_any_value(&mut self.relations, &context.scope, ty, regions),
                ))
            }
            (Callee::DynMethod { .. }, Some(Operand::Copy(first) | Operand::Move(first))) => {
                Some((
                    context.function.declaration(*first).ty,
                    self.regions_of(*first),
                ))
            }
            _ => None,
        }
    }
}

/// The function or the trait's method, unless the call is through a pointer.
#[inline]
fn named_callee(context: &Context<'_>, callee: Callee) -> Option<(base::ItemId, body::Arguments)>
    requires callee { CalleeIn (body_of context.now) callee }
    requires typed { IsCalled context.now callee }
    requires seen { SeesCallee (reach context.now.scope) callee }
    ensures item { IfSome result λ it. IsItem (reach context.now.scope) it.0 }
    ensures arguments { IfSome result λ it. HasArguments (body_of context.now) it.1 }
{
    match callee {
        Callee::Function(id, arguments) => Some((id, arguments)),
        Callee::Method {
            trait_id,
            index,
            arguments,
            ..
        } => {
            let (_, declared) = context.scope.items.trait_item(trait_id);
            Some((declared.methods()[index as usize], arguments))
        }
        _ => None,
    }
}

/// Whether reading the callee's bounds and witnesses is seen to make placeholders.
fn may_open(relations: &Relations, context: &Context<'_>, callee: Callee) -> bool
    requires callee { CalleeIn (body_of context.now) callee }
    requires typed { IsCalled context.now callee }
    requires seen { SeesCallee (reach context.now.scope) callee }
{
    let scope = &context.scope;
    let Some((id, arguments)) = named_callee(context, callee) else {
        return true;
    };
    if asks_for_all(scope.items.item(id)) {
        return true;
    }
    let mut walk = Preorder::empty();
    walk.enter(context.function.terms(arguments));
    if let Callee::Method { witness, .. } = callee {
        walk.push(witness);
    }
    while let Some(term) = walk.next() {
        match scope.head(scope.home(), term) {
            Head::Impl(_)
                if matches!(
                    relations.tables.entry(term),
                    Entry::Witness(_) | Entry::Recent(..)
                ) => {}
            Head::Impl(id) if asks_for_all(scope.items.item(id)) => return true,
            Head::Impl(_) | Head::BuiltIn(_) | Head::Part(_) => {
                walk.enter(scope.table.children_at(term))
            }
            _ => {}
        }
    }
    false
}

/// Whether one of its bounds has a `for<..>`.
fn asks_for_all(item: &Item) -> bool
    requires { HasItsTypes item.now }
{
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter
            && binder_count(item.table().head_at(*bound)) > 0
        {
            return true;
        }
    }
    false
}
