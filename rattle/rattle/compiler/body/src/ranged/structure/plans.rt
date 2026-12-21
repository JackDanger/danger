// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that a coroutine's frame has what lowering needs.

ghost { from Rattle.body.specs.Internal.Slots use Finds };
ghost { from Rattle.body.specs.Internal.Structuring use AreHeld, HasPlanTypes, lang_of };
ghost { from Rattle.body.specs.Ranges use HasType };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.body.specs.Structure use HasField, IsErased, IsPlanned, IsStructured, Keeps };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::{Coroutine, Home, Ranged, Slots, Variable};
use types::{Head, In, Ty, View};

/// `of` reads the coroutine's function, whose structure has been tested.
pub fn is_planned(view: View<'_>, it: &Coroutine, of: Ranged<'_>) -> bool
    requires function { read of ≡ it.now.function }
    requires types { HasPlanTypes it.now }
    requires structured { IsStructured (seen view) (lang_of view) it.now.function true }
    ensures { IsTrue result ↔ IsPlanned (seen view) (lang_of view) it.now }
{
    matches!(of.table().head_at(it.frame()), Head::Named(_))
        && In::new(view, of.table(), of.generics()).has_term(it.poll())
        && are_erased(view, of, it.shared())
        && are_in_frame(view, it, of)
}

fn are_erased(view: View<'_>, of: Ranged<'_>, slots: &[(Ty, Vec<Variable>)]) -> bool
    requires { All (λ slot. HasType (read of) slot.0) slots.now }
    ensures {
        IsTrue result
        ↔ All
            (λ slot. IsErased (seen view) (lang_of view) (read of) slot.0)
            slots.now
    }
{
    let scope = In::new(view, of.table(), of.generics());
    for slot in slots {
        if !scope.has_term(slot.0) {
            return false;
        }
    }
    true
}

/// What an await keeps needs no test, since the plan made room for it.
fn are_in_frame(view: View<'_>, it: &Coroutine, of: Ranged<'_>) -> bool
    requires { read of ≡ it.now.function }
    ensures value { IsTrue result ↔ AreHeld (seen view) (lang_of view) it.now }
    ensures kept {
        All
          (λ node. Keeps (seen view) (lang_of view) it.now node.statement)
          it.now.function.tables.nodes
    }
{
    let slots = Slots::new(it.fields(), it.shared());
    are_held(view, it, &slots, of)
}

/// Whether each variable whose home is the frame has a field there.
fn are_held(view: View<'_>, it: &Coroutine, slots: &Slots, of: Ranged<'_>) -> bool
    requires slots { Finds slots.now it.now.fields it.now.shared }
    requires function { read of ≡ it.now.function }
    ensures { IsTrue result ↔ AreHeld (seen view) (lang_of view) it.now }
{
    for index in 0..of.variable_count() {
        let variable = Variable::from_index(index);
        if matches!(of.declaration(variable).home, Home::InFrame)
            && !has_field(view, it, slots, variable)
        {
            return false;
        }
    }
    true
}

fn has_field(_view: View<'_>, _it: &Coroutine, slots: &Slots, variable: Variable) -> bool
    requires slots { Finds slots.now _it.now.fields _it.now.shared }
    ensures { IsTrue result ↔ HasField (seen _view) (lang_of _view) _it.now variable.field-0 }
{
    slots.of(variable).is_some()
}
