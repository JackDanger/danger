// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that each use of a `dyn`'s table goes by its layout.

ghost { from Rattle.body.specs.Internal.Structuring use lang_of };
ghost { use Rattle.body.specs.Layouts as spec };
ghost { from Rattle.body.specs.Ranges use CalleeIn, HasType, HasVariable, OperandIn, StatementIn };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.types.specs.Internal.Viewing use seen };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from std.Option use map as option_map };

use super::bounds::{are_asked_after, meets_bounds};
use crate::{Callee, Operand, Ranged, Rvalue, Statement, Variable};
use base::ItemId;
use types::{Head, In, LangItem, Ty, View, trait_in};

#[inline(always)]
pub(super) fn is_laid_out(view: View<'_>, of: Ranged<'_>, statement: &Statement) -> bool
    requires { StatementIn (read of) statement.now }
    ensures {
        result ≡ spec.is_laid_out
          (seen view)
          (lang_of view)
          (read of)
          statement.now
    }
{
    match *statement {
        Statement::Assign(table, Rvalue::ToTable(witness, _)) => {
            if let Some(traits) = traits_at(view, of, 1, table)
                && !is_table_for(view, of, witness, &traits)
            {
                return false;
            }
            meets_bounds(view, of, witness, table)
        }
        Statement::Call(_, callee, operands) => {
            is_laid_out_call(view, of, of.callee(callee), of.operands(operands))
        }
        _ => true,
    }
}

#[inline]
fn is_laid_out_call(view: View<'_>, of: Ranged<'_>, callee: Callee, operands: &[Operand]) -> bool
    requires callee { CalleeIn (read of) callee }
    requires operands { All (OperandIn (read of)) operands.now }
    ensures {
        result ≡ spec.is_laid_out_call
          (seen view)
          (lang_of view)
          (read of)
          callee operands.now
    }
{
    match callee {
        Callee::Function(id, arguments) => {
            !opens(view, of, id) || has_witnesses(view, of, of.terms(arguments))
        }
        Callee::DynMethod {
            in_part,
            trait_id,
            ..
        } => {
            if let Some(receiver) = operands.first()
                && let Some(traits) = receiver_traits(view, of, *receiver)
            {
                return is_part_for(view, of, in_part, trait_id, &traits);
            }
            true
        }
        _ => true,
    }
}

#[inline]
pub(super) fn is_this(found: Option<ItemId>, wanted: ItemId) -> bool
    ensures { result ≡ spec.is_this found wanted }
{
    matches!(found, Some(it) if it == wanted)
}

#[inline]
fn opens(view: View<'_>, _of: Ranged<'_>, id: ItemId) -> bool
    ensures { result ≡ spec.opens (seen view) (lang_of view) (read _of) id }
{
    is_this(view.lang(LangItem::OpenRef), id)
        || is_this(view.lang(LangItem::OpenMut), id)
        || is_this(view.lang(LangItem::OpenBox), id)
}

fn table_traits(view: View<'_>, of: Ranged<'_>, bounds: &[Ty]) -> Vec<ItemId>
    ensures {
        result ≡ spec.table_traits
          (seen view)
          (lang_of view)
          (read of)
          bounds.now
    }
{
    let mut traits = Vec::new();
    for &bound in bounds {
        let shown = trait_in(of.table(), bound);
        if let Some(trait_id) = shown
            && !view.is_marker_trait(shown)
        {
            if is_this(view.lang(LangItem::Drop), trait_id) {
                traits.insert(0, trait_id);
            } else {
                traits.push(trait_id);
            }
        }
    }
    traits
}

fn traits_at(view: View<'_>, of: Ranged<'_>, index: usize, x: Variable) -> Option<Vec<ItemId>>
    requires { HasVariable (read of) x }
    ensures {
        option_map (λ it. it) result
        ≡ spec.traits_at (seen view) (lang_of view) (read of) index x
    }
{
    let table = of.table();
    let object = *table.children_at(of.declaration(x).ty).get(index)?;
    Some(table_traits(view, of, table.children_at(object)))
}

fn receiver_traits(view: View<'_>, of: Ranged<'_>, receiver: Operand) -> Option<Vec<ItemId>>
    requires { OperandIn (read of) receiver }
    ensures {
        option_map (λ it. it) result
        ≡ spec.receiver_traits (seen view) (lang_of view) (read of) receiver
    }
{
    match receiver {
        Operand::Copy(x) | Operand::Move(x) => traits_at(view, of, 0, x),
        Operand::Constant(..) => None,
    }
}

fn lone(view: View<'_>, _of: Ranged<'_>, traits: &[ItemId]) -> Option<ItemId>
    ensures {
        result ≡ spec.lone (seen view) (lang_of view) (read _of) traits.now
    }
{
    match *traits {
        [only] if !is_this(view.lang(LangItem::Drop), only) => Some(only),
        _ => None,
    }
}

fn is_table_for(view: View<'_>, of: Ranged<'_>, witness: Ty, traits: &[ItemId]) -> bool
    requires { HasType (read of) witness }
    ensures {
        result ≡ spec.is_table_for
          (seen view)
          (lang_of view)
          (read of)
          witness traits.now
    }
{
    let table = of.table();
    let scope = In::new(view, table, of.generics());
    if let Some(only) = lone(view, of, traits) {
        return is_this(scope.shows(witness), only);
    }
    if !matches!(table.head_at(witness), Head::DynTable) {
        return false;
    }
    match table.children_at(witness).split_first() {
        Some((&own, tables)) => scope.has_term(own) && show_in_order(view, of, tables, traits),
        None => false,
    }
}

fn show_in_order(view: View<'_>, of: Ranged<'_>, witnesses: &[Ty], traits: &[ItemId]) -> bool
    requires { All (HasType (read of)) witnesses.now }
    ensures {
        result ≡ spec.show_in_order
          (seen view)
          (lang_of view)
          (read of)
          witnesses.now traits.now
    }
{
    if witnesses.len() != traits.len() {
        return false;
    }
    let scope = In::new(view, of.table(), of.generics());
    for index in 0..witnesses.len() {
        if !is_this(scope.shows(witnesses[index]), traits[index]) {
            return false;
        }
    }
    true
}

fn is_part_for(
    view: View<'_>,
    of: Ranged<'_>,
    part: Option<u32>,
    wanted: ItemId,
    traits: &[ItemId],
) -> bool
    ensures {
        result ≡ spec.is_part_for
          (seen view)
          (lang_of view)
          (read of)
          part wanted traits.now
    }
{
    let only = lone(view, of, traits);
    let Some(index) = part else {
        return is_this(only, wanted);
    };
    match only {
        Some(trait_id) => is_this(view.part_shows(trait_id, index), wanted),
        None => 0 < index && is_this(traits.get(index as usize - 1).copied(), wanted),
    }
}

#[cold]
fn has_witnesses(view: View<'_>, of: Ranged<'_>, arguments: &[Ty]) -> bool
    requires { All (HasType (read of)) arguments.now }
    ensures {
        result ≡ spec.has_witnesses
          (seen view)
          (lang_of view)
          (read of)
          arguments.now
    }
{
    if let [hidden, object] = *arguments
        && let Head::Parameter(index) = of.table().head_at(hidden)
    {
        return are_asked_after(view, of, hidden, index, of.table().children_at(object));
    }
    true
}
