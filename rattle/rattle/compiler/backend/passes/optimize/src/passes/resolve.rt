// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives the reader of a trait's constant the body that it has at a known impl.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.mir.types use item-Entry as Entry_variants_ };
ghost { from Rattle.mir_library.specs.Reader use IsReader };
ghost {
  from Rattle.mir_optimizer.specs.Steps.Resolving use
    AddsKnown, FetchesWith, IsWord, KnowsAmong, Resolves, held_of
};
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, IsInstance, KeepsItems, Knows, Learns, count_of, with_terms
};
ghost { from RattleDenotation.Context use concrete };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use ◌⨾◌ };
ghost { from RattleLanguage.Value use Callee };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::terms::{Environment, Held, TermId, Terms, Wanted, find_constant};
use base::ItemId;
use codegen::Named;
use mir::{
    BodyBuf, Declaration, Entry, Function, Generics, List, Operand, PackedDeclaration,
    PackedFunction, Place, Rvalue, Statement, TermIndex, Ty,
};
use mir_library::{Reader, has_terms_in_order};
use static_loads::{Scalar, is_same_scalar, scalar_in};
use std::collections::HashMap;

/// The statics by their ids, each with its value if that is a fixed scalar.
pub type Statics = HashMap<u64, Option<Scalar>>;

pub fn statics_in(declarations: &[Named<PackedDeclaration>]) -> Statics
    ensures { KnowsAmong result declarations.now }
{
    let mut found = HashMap::new();
    for named in declarations {
        add_static(&mut found, named.item());
    }
    found
}

fn add_static(found: &mut Statics, declaration: &PackedDeclaration)
    ensures { AddsKnown found.old declaration.now found.new }
{
    if let Declaration::Static(item) = declaration.get() {
        found.insert(item.id.to_bits(), scalar_in(&item));
    }
}

/// The result keeps the reader's generic parameters. `None` if a declaration is missing.
pub fn resolve(
    function: &Function<'_>,
    reader: Reader,
    instance: TermId,
    statics: &Statics,
    terms: &mut Terms<'_>,
) -> Option<PackedFunction>
    requires instance { instance < count_of terms.old }
    requires reader { IsReader function.now reader }
    ensures learns {
        Learns terms.old terms.new λ c. (callee : Callee)
          → IsInstance c instance callee
          → IfSome result λ it.
            Resolves statics.now c (function_of function.now) callee.generic_args (function_of it)
    }
    ensures items { KeepsItems terms.old terms.new }
{
    if !has_terms_in_order(&function.generics) {
        return None;
    }
    let environment = terms.instantiate(&function.generics, instance)?;
    let witness = term_at(&environment, reader.witness)?;
    let wanted = Wanted {
        witness,
        trait_id: reader.trait_id,
        index: reader.index,
    };
    let held = find_constant(terms, wanted)?;
    let body = fetch(held, reader.ty, &environment, statics, terms)?;
    Some(with_body(function, &body))
}

fn term_at(environment: &Environment, index: TermIndex) -> Option<TermId>
    ensures { IfSome result λ it. slice_get environment.now index ≡ Some it }
{
    if index < environment.len() {
        Some(environment.item(index))
    } else {
        None
    }
}

fn fetch(
    held: Held,
    ty: Ty,
    environment: &Environment,
    statics: &Statics,
    terms: &Terms<'_>,
) -> Option<BodyBuf>
    requires closed { AreBelow (count_of terms.now) environment.now }
    requires word { IsWord held }
    ensures {
        Knows terms.now λ c. IfSome result λ it.
          FetchesWith statics.now
            (with_terms c environment.now)
            (ty_of ty)
            (held_of held)
            (body_of it)
    }
{
    let id = match held {
        Held::Number(number) => return Some(returning(Operand::Constant(Ty::Usize, number))),
        Held::Static(id) => id,
    };
    let known = *statics.get(&id.to_bits())?;
    if let Some(scalar) = known
        && is_scalar(ty, scalar.ty, environment, terms)
    {
        return Some(returning(Operand::constant(scalar.ty, scalar.bits)));
    }
    Some(loading(id, ty))
}

/// Whether the reader's type is this scalar at these terms.
fn is_scalar(ty: Ty, scalar: Ty, environment: &Environment, terms: &Terms<'_>) -> bool
    requires { AreBelow (count_of terms.now) environment.now }
    ensures {
        Knows terms.now λ c.
          let own = with_terms c environment.now in
          IsTrue result → concrete own (ty_of ty) ≡ concrete own (ty_of scalar)
    }
{
    let Ty::Term(index) = ty else {
        return is_same_scalar(ty, scalar);
    };
    let Some(term) = term_at(environment, index) else {
        return false;
    };
    is_same_scalar(terms.to_ty(term), scalar)
}

fn returning(value: Operand) -> BodyBuf
    ensures { body_of result ≡ (Syntax.return (operand_of value) ⨾ Syntax.skip) }
{
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(value));
    body
}

fn loading(id: ItemId, ty: Ty) -> BodyBuf
    ensures {
        body_of result ≡ (
          Syntax.assign 1 (Syntax.static_pointer id)
          ⨾ Syntax.assign 0 (Syntax.load (Syntax.deref (Syntax.copy 1) (ty_of ty)))
          ⨾ Syntax.return (Syntax.copy 0)
          ⨾ Syntax.skip)
    }
{
    let place = Place {
        pointer: Operand::Copy(1),
        ty,
        projections: List::empty(),
    };
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::StaticPointer(id)));
    body.push(&Statement::Assign(0, Rvalue::Load(place)));
    body.push(&Statement::Return(Operand::Copy(0)));
    body
}

fn with_body<'b>(function: &Function<'b>, body: &'b BodyBuf) -> PackedFunction
    ensures { result ≡ record function.now { entry = Entry_variants_.Start; body = body.now } }
{
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: function.generics.parameter_count,
            terms: function.generics.terms.clone(),
        },
        parameters: function.parameters.clone(),
        result: function.result,
        variables: function.variables.clone(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
