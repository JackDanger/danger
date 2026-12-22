// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores, and what the last store left.

ghost {
  from Rattle.specializer.specs.Internal.Building use
    AddsNoLeaf, AddsRow, CanAppend, DoesIf, ExistsIn, HasStored, IsAccess, IsWhole, KeepsKnowledge,
    StaysWhole, listed_in, state_of
};
ghost { from Rattle.specializer.specs.Internal.Scoping use AppendsRow };
ghost { from Rattle.specializer.specs.Internal.Simplifying use Seeks, SeeksFor, ShowsVariant };
ghost { from Rattle.specializer.specs.Internal.Tables use HasFlags, instruction_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_rules.specs.Moves use Assigned, IsVariantOf, Stored as IsStored };
ghost { from RattleSpecializer.Code use reached };

use super::{Stored, UNKNOWN};
use crate::builder::Builder;
use crate::code::{FOLDS, Instruction, Op, REACHED, Value, instruction};
use crate::table::NONE;
use crate::terms::{TermId, fields};
use stack::Stack;

/// For a `Load`, a `VariantAt` or a `Store`.
#[inline]
#[never_panics]
pub(crate) fn access<level l>(b: &mut Builder<'_>, new: Instruction) -> Value
where
    l >= 1,
    logic l
    requires { IsWhole b.old × CanAppend b.old new × IsAccess new }
    ensures whole { StaysWhole b.old b.new [] × (¬ (new.op ≡ Kind.Store) → ExistsIn b.new result) }
    ensures does {
        DoesIf (HasFlags new × IsAccess new) b.old b.new (2 ^ 32) λ scene old now.
          (new.op ≡ Kind.Store → IsStored scene old now (instruction_of new))
          × (¬ (new.op ≡ Kind.Store) → Assigned scene old now (instruction_of new) result)
    }
    ensures adds { IsAccess new → AddsRow b.old b.new new result }
    ensures appends { AppendsRow b.old b.new new result }
    ensures no_leaf { IsAccess new → AddsNoLeaf b.old b.new }
    ensures keeps { KeepsKnowledge b.old b.new }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    if let Op::Store = new.op {
        let target = b.source(new.a);
        let is_whole = matches!(target.op, Op::Storage) && target.c == new.c;
        b.stored = if is_whole {
            Stored {
                storage: new.a,
                value: new.b,
                variant: NONE,
            }
        } else {
            UNKNOWN
        };
    } else if b.stored.storage != NONE
        && let Some(value) = reload(b, new)
    {
        return value;
    }
    b.out.push(new)
}

#[never_panics]
fn reload<level l>(b: &mut Builder<'_>, new: Instruction) -> Option<Value>
where
    l >= 1,
    logic l
    requires { IsWhole b.old × HasStored b.old × ExistsIn b.old new.a }
    ensures seeks { SeeksFor b.old b.new new result }
    ensures whole { StaysWhole b.old b.new (listed_in result) }
{
    if let Op::Load = new.op {
        return held_at(b, new.a, new.c, new.ty);
    }
    let whole = held_at(b, new.a, new.c, new.c)?;
    Some(b.emit(instruction(Op::VariantOf, new.ty, whole, 0, 0)))
}

/// The place has the type `own`, and the value is to have `ty`. This follows the fields down to
/// the storage, and then takes them out of the stored value.
#[never_panics]
fn held_at<level l>(
    b: &mut Builder<'_>,
    mut address: Value,
    mut own: TermId,
    mut ty: TermId,
) -> Option<Value>
where
    l >= 1,
    logic l
    requires { IsWhole b.old × HasStored b.old × ExistsIn b.old address }
    ensures seeks { Seeks b.old b.new address own ty result }
    ensures whole { StaysWhole b.old b.new (listed_in result) }
{
    let mut steps = Stack::new();
    'down: while address != b.stored.storage {
        let step = b.source(address);
        if !matches!(step.op, Op::Field) || step.ty != own || ty == REACHED {
            return None;
        }
        if own == REACHED && !step.has(FOLDS) {
            return None;
        }
        steps.push((step, ty));
        address = step.a;
        own = step.c;
        ty = step.c;
    }
    if b.source(address).c != own {
        return None;
    }

    let mut whole = b.stored.value;
    'up: while let Some((step, part)) = steps.pop() {
        if !has_variant(b, whole, step) {
            return None;
        }
        whole = b.emit(instruction(Op::Extract, part, whole, step.b, 0));
    }
    Some(whole)
}

/// The value is known to have the variant that the step names a field of.
#[inline]
#[never_panics]
fn has_variant(b: &mut Builder<'_>, whole: Value, step: Instruction) -> bool
    requires whole { ExistsIn b.old whole }
    requires base { ¬ (step.c ≡ reached) → step.c < length b.old.terms.nodes }
    ensures shows { ShowsVariant b.old b.new.terms whole step result }
    ensures rest { b.new ≡ record b.old { terms = b.new.terms } }
{
    variant_of(b, whole) == step.b >> 16
        || (step.c != REACHED && fields::variant_count(&mut b.terms, step.c) == 1)
}

/// The storage of the last store, if the variant that it holds is known.
#[inline(always)]
#[never_panics]
pub(crate) fn storage_with_variant(b: &Builder<'_>) -> Option<Value> {
    if b.stored.storage == NONE {
        return None;
    }
    let is_made = matches!(b.out.find(b.stored.value), Some(it) if it.op == Op::Construct);
    (is_made || b.stored.variant != NONE).then_some(b.stored.storage)
}

#[inline]
#[never_panics]
pub(crate) fn variant_of(b: &Builder<'_>, value: Value) -> u32
    requires { ExistsIn b.now value }
    ensures { IsVariantOf (state_of b.now) value result }
{
    let whole = b.source(value);
    match whole.op {
        Op::Construct => whole.c,
        _ if value == b.stored.value && b.stored.storage != NONE => b.stored.variant,
        _ => NONE,
    }
}
