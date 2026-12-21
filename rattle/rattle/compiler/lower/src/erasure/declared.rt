// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts that a family declares, in its own header.

ghost { from Rattle.lower.specs.Internal.Erasures.Erasable use GetsTerm, IsOn, IsTerm, StaysOn };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost { from Rattle.lower.specs.Internal.Erasures.Following use Follows, IsPassed };
ghost { from Rattle.lower.specs.Making use Made };
ghost { from Rattle.lower.specs.Terms use child, children, head };
ghost { from Rattle.lower.specs.Traits use part_of, seat_below };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.specs.Types.ItemHeader use Header };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Option use map as option_map };

use crate::Context;
use crate::checked::{put, to_u32};
use crate::erasure::Erasure;
use crate::erasure::forms::is_marker;
use types::{Head, Table, Ty};

/// The family's witness is this parameter, and term 0. Its declared parts follow the hidden ones.
pub(super) fn add_declared_parts(
    it: &mut Erasure,
    cx: &Context<'_>,
    table: &Table,
    witness: u32,
    hidden: u32,
)
    requires { IsOn cx.now table.now it.old × IsTerm it.old 0 }
    ensures stays { StaysOn cx.now table.now it.old it.new }
    ensures seats {
        let known = known_by cx.now in
        (item : Header) (own : List ℕ) (made : Made)
        → item.table ≡ table.now
        → IsPassed known item witness
        → hidden ≡ length own + 1
        → made.seen ≡ []
        → Follows known item made it.old
        → Follows known item
            (seat_below known item own witness (length table.now.entries) made).1
            it.new
    }
{
    for index in 0..table.len() {
        let ty = Ty::from_index(index);
        if let Some(part) = declared_part(it, cx, table, witness, ty) {
            let erased = it.part(0, to_u32(part as usize + hidden as usize));
            put(&mut it.entries, index as usize, erased);
        }
    }
}

fn declared_part(it: &Erasure, cx: &Context<'_>, table: &Table, witness: u32, ty: Ty) -> Option<u32>
    requires { IsOn cx.now table.now it.now × Has table.now ty }
    ensures form {
        IfSome result λ part.
          (head table.now ty ≡ Head.Part part)
          × (children table.now ty ≡ [ child table.now ty 0 ])
          × (head table.now (child table.now ty 0) ≡ Head.Parameter witness)
          × GetsTerm cx.now table.now it.now ty
    }
    ensures value {
        let known = known_by cx.now in
        (item : Header) (made : Made)
        → item.table ≡ table.now
        → IsPassed known item witness
        → Follows known item made it.now
        → part_of known item witness ty ≡ option_map (λ part. (ty, part)) result
    }
{
    let (Head::Part(part), &[whole]) = (table.head_at(ty), table.children_at(ty)) else {
        return None;
    };
    if table.head_at(whole) != Head::Parameter(witness) {
        return None;
    }
    if is_marker(cx, it.trait_shown(cx, table, ty)) {
        None
    } else {
        Some(part)
    }
}
