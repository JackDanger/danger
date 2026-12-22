// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clamp that a pack of lanes does by itself.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.vector.specs.Lanes.Clamps use Narrower, Packs, PacksSigned, Ranged };
ghost { from Rattle.vector.specs.Groups use Held as Owned, Ready as IsReady, Wrote, group_of };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleIntegers.Integer use neg_ℤ };
ghost { from RattleLemmas.Integers use leb_by_signs as le_z };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from RattleLemmas.Widths use bits, sign_place as hbits };

use crate::groups::{Emitter, Group, is_wider, vector};
use crate::rows::clamps::{least, most, signed};
use machine::Width;
use mid::{LaneSet, VectorOp};
use mid_func::lanes;

/// The least signed number of the width.
fn least_signed(w: Width) -> i64
    ensures { result ≡ neg_ℤ (pos (2 ^ hbits (width w))) }
{
    match w {
        Width::W8 => -128,
        Width::W16 => -32768,
        Width::W32 => -2147483648,
        Width::W64 => i64::MIN,
    }
}

/// The greatest signed number of the width.
fn most_signed(w: Width) -> i64
    ensures { result ≡ pos (2 ^ hbits (width w) - 1) }
{
    match w {
        Width::W8 => 127,
        Width::W16 => 32767,
        Width::W32 => 2147483647,
        Width::W64 => i64::MAX,
    }
}

/// The greatest number of the width that an `i64` holds.
fn most_unsigned(w: Width) -> i64
    ensures { T (le_z result (pos (2 ^ bits (width w) - 1))) }
{
    match w {
        Width::W8 => 255,
        Width::W16 => 65535,
        Width::W32 => 4294967295,
        Width::W64 => i64::MAX,
    }
}

/// Whether `low ..= high` lies in `least ..= most`.
fn lies_in(low: i64, high: i64, least: i64, most: i64) -> bool
    ensures { result ≡ true → T (le_z least low) × T (le_z high most) }
{
    least <= low && high <= most
}

/// Whether signed numbers from `low` to `high` pass whole to lanes of `half`.
fn packs_signed(set: &LaneSet, half: Width, low: i64, high: i64) -> bool
    ensures { result ≡ true → PacksSigned half low high }
{
    let op = vector(VectorOp::PackSigned);
    lanes::has(set, op, half) && lies_in(low, high, least_signed(half), most_signed(half))
}

/// Whether numbers from `low` to `high`, none of them negative, pass whole to lanes of `half`.
fn packs(set: &LaneSet, half: Width, low: i64, high: i64) -> bool
    ensures { result ≡ true → Packs half low high }
{
    lanes::has(set, vector(VectorOp::Pack), half) && lies_in(low, high, 0, most_unsigned(half))
}

/// The narrowest lanes, no narrower than `need`, to which packing brings the range whole.
pub fn packed_width(set: &LaneSet, w: Width, low: u64, high: u64, need: Width) -> Width {
    let (least, most) = (signed(w, low), signed(w, high));
    let mut now = w;
    while is_wider(now, need) && packs_signed(set, lanes::half(now), least, most) {
        now = lanes::half(now);
    }
    if is_wider(now, need) && lanes::half(now) == need && packs(set, need, least, most) {
        return need;
    }
    now
}

/// Lanes from `low` to `high`, as signed numbers, packed as far as `to`.
pub fn packed(e: &mut Emitter, a: Group, low: i64, high: i64, to: Width) -> Group
    requires { IsReady e.old × Owned e.old a }
    ensures {
        Owned e.new result
        × Narrower result.w a.w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Ranged e.old.turns a.w low high f
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ' (group_of result) f)
    }
{
    let mut now = a;
    while is_wider(now.w, to) && packs_signed(e.set, lanes::half(now.w), low, high) {
        now = e.packed(VectorOp::PackSigned, now);
    }
    if is_wider(now.w, to) && lanes::half(now.w) == to && packs(e.set, to, low, high) {
        return e.packed(VectorOp::Pack, now);
    }
    now
}
