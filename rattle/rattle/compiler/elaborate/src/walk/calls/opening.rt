// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening the `dyn` that a call takes as `self`, after its other arguments.

ghost { from Rattle.elaborate.specs.Internal.Typing use HasId };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasCallee, HasOperands, HasTy, HasValue, IsReady, Keeps
};
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::op::{Callee, List, Op, Value};
use crate::place::Place;
use crate::walk::{Need, Walk};
use base::{ItemId, Span};
use types::{Head, Item, LangItem, Ty};

impl Walk<'_> {
    /// If this call's `dyn` is still to be opened, its operands with a pointer to the hidden type first.
    #[inline(never)]
    pub(super) fn open_receiver(&mut self, span: Span, callee: Callee, values: List) -> Option<List>
        requires callee { HasCallee self.old callee }
        requires values { HasOperands self.old values }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasOperands self.new) }
    {
        let Callee::Item(id, types) = callee else {
            return None;
        };
        let arguments = self.open.draft.types(types);
        if arguments.is_empty() {
            return None;
        }
        let hidden = arguments[0];
        let Head::Parameter(index) = self.cx.types.head(hidden) else {
            return None;
        };
        let opening = self.cx.openings.of_parameter(index)?;
        if opening.call != span || !self.cx.types.has(opening.object) {
            return None;
        }

        let first = self.open.draft.first_value(values)?;
        let pointer = self.open_value(span, id, hidden, opening.object, first)?;
        Some(self.open.draft.with_first(values, pointer))
    }

    fn open_value(
        &mut self,
        span: Span,
        callee: ItemId,
        hidden: Ty,
        of_dyn: Ty,
        object: Value,
    ) -> Option<Place>
        requires known {
            IsReady self.old
            × HasTy self.old hidden
            × HasTy self.old of_dyn
            × HasValue self.old object
        }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (Has self.new) }
    {
        let Some((words, module)) = self.as_a_box(span, object) else {
            return self.open_pointer(span, callee, hidden, of_dyn, object);
        };
        let opened = self.open_pointer(span, callee, hidden, of_dyn, Value::Move(words))?;
        self.call_by_path(span, (module, "from_opened"), hidden, Value::Move(opened))
    }

    fn open_pointer(
        &mut self,
        span: Span,
        callee: ItemId,
        hidden: Ty,
        of_dyn: Ty,
        object: Value,
    ) -> Option<Place>
        requires known {
            IsReady self.old
            × HasTy self.old hidden
            × HasTy self.old of_dyn
            × HasValue self.old object
        }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (Has self.new) }
    {
        let function = self.cx.required(span, self.opener_of(object)?)?;
        if function == callee {
            return None;
        }
        let signature = self.opener_type(function, hidden, of_dyn)?;
        let operands = self.opener_operands(span, signature, object);
        let ty = self.cx.types.child(signature, 0);
        Some(self.call_opener(span, function, hidden, of_dyn, operands, ty))
    }

    /// An `Rc` or an `Arc` of a `dyn` as a box that has no cleanup, with the module that turns it back.
    pub(crate) fn as_a_box(&mut self, span: Span, value: Value) -> Option<(Place, &'static str)>
        requires known { IsReady self.old × HasValue self.old value }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (λ it. Has self.new it.0) }
    {
        let Value::Move(place) = value else {
            return None;
        };
        let ty = self.ty_of(place);
        let Head::Named(id) = self.cx.types.head(ty) else {
            return None;
        };
        let module = self.cx.types.find(id)?.passes_as_box()?;
        let object = self.cx.types.child(ty, 0);
        let words = self.call_by_path(span, (module, "into_box"), object, value)?;
        Some((words, module))
    }

    /// Calls a function of one type and one value, in a module of `std::object::unproved`.
    pub(crate) fn call_by_path(
        &mut self,
        span: Span,
        path: (&str, &str),
        argument: Ty,
        value: Value,
    ) -> Option<Place>
        requires known { IsReady self.old × HasTy self.old argument × HasValue self.old value }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (Has self.new) }
    {
        let unproved = ItemId::root("std").child("object").child("unproved");
        let function = unproved.child(path.0).child(path.1);
        let item = match self.cx.types.find(function) {
            Some(item) if has_path(item, path) => item,
            _ => {
                self.cx.report(span, Error::MissingFromCore);
                return None;
            }
        };
        let signature = self.cx.instantiate_counting(item, item.ty()?, &[argument]);
        let result = self.temporary(span, self.cx.types.child(signature, 0));
        let callee = Callee::Item(function, self.type_list(&[argument]));
        self.push_call(span, result, callee, &[value]);
        Some(result)
    }

    /// A box that a call has opened has no storage to borrow, so even a `Copy` value is moved out of it.
    pub(crate) fn takes_content(&self, need: Need, content: Ty, span: Span) -> bool {
        if self.cx.types.has(content)
            && let Head::Parameter(index) = self.cx.types.head(content)
            && let Some(opening) = self.cx.openings.of_parameter(index)
            && opening.call == span
        {
            return true;
        }
        need == Need::Move
    }

    fn opener_of(&self, value: Value) -> Option<LangItem>
        requires { IsReady self.now × HasValue self.now value }
    {
        let (Value::Copy(place) | Value::Move(place)) = value else {
            return None;
        };
        match self.cx.lang_of(self.ty_of(place))? {
            LangItem::MutDyn => Some(LangItem::OpenMut),
            LangItem::BoxDyn => Some(LangItem::OpenBox),
            _ => None,
        }
    }

    fn opener_type(&mut self, opener: ItemId, hidden: Ty, of_dyn: Ty) -> Option<Ty>
        requires opener { HasId self.old.cx.types opener }
        requires known { IsReady self.old × HasTy self.old hidden × HasTy self.old of_dyn }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasTy self.new) }
    {
        let item = self.cx.types.item(opener);
        Some(
            self.cx
                .instantiate_counting(item, item.ty()?, &[hidden, of_dyn]),
        )
    }

    /// A box's opener also takes its allocator, which has no fields.
    fn opener_operands(&mut self, span: Span, signature: Ty, object: Value) -> List
        requires known { IsReady self.old × HasTy self.old signature × HasValue self.old object }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasOperands self.new result }
    {
        if self.cx.types.children(signature).len() < 3 {
            return self.open.draft.add_values(&[object]);
        }
        let allocator = self.temporary(span, self.cx.types.child(signature, 2));
        let value = self.construct(0, &[]);
        self.assign(span, allocator, value);
        self.open
            .draft
            .add_values(&[object, Value::Copy(allocator)])
    }

    fn call_opener(
        &mut self,
        span: Span,
        function: ItemId,
        hidden: Ty,
        of_dyn: Ty,
        operands: List,
        ty: Ty,
    ) -> Place
        requires operands { HasOperands self.old operands × HasTy self.old ty }
        requires known { IsReady self.old × HasTy self.old hidden × HasTy self.old of_dyn }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let pointer = self.temporary(span, ty);
        let callee = Callee::Item(function, self.type_list(&[hidden, of_dyn]));
        self.push(span, Op::Call(pointer, callee, operands));
        pointer
    }
}

/// Another item may have its id.
fn has_path(item: &Item, path: (&str, &str)) -> bool {
    item.path().as_str() == format!("std::object::unproved::{}::{}", path.0, path.1)
}
