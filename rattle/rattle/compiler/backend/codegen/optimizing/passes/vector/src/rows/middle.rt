// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A shift to the right of which only low bits are read. They come from the middle of the number,
//! so lanes that reach that far will do, and the sign plays no part.

ghost { from Rattle.machine.specs.Sizes use size };
ghost { from Rattle.mid.specs.Ops use bin };
ghost { from Rattle.vector.specs.Groups use Held, Ready as IsReady, Shaped, Wrote, group_of };
ghost { from Rattle.vector.specs.Lanes.Middle use Reaches, bits_from };
ghost { from Rattle.vector.specs.Turns.Bounds use Filled, Shapely };
ghost { from Rattle.vector.specs.Turns.Moment use Pure, Set, Stays, turns, value_of };
ghost { from Rattle.vector.specs.View use Found };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Words use truncate as cut };

use crate::body::Body;
use crate::bounds::Bounds;
use crate::groups::{Emitter, Group, is_wider};
use crate::turn::Turn;
use crate::widths::signed::{sar_width, signed_fit};
use crate::widths::{fit, narrower, scaled, wider};
use machine::{Size, Width};
use mid::{BinOp, Func, LaneSet, Operand, VectorOp};
use support::word;

/// The narrowest lanes that have the `w` bits from `count` on.
fn reaching(op: BinOp, s: Size, count: u64, w: Width) -> Option<Width>
    ensures { IfSome result (Reaches op s count w) }
{
    let (part, whole) = (word::bits(w) as u64, word::bits(word::width_of(s)) as u64);
    if op == BinOp::Shr || op == BinOp::Sar {
        if part < whole && count <= whole - part {
            let at = if part + count <= 16 {
                Width::W16
            } else if part + count <= 32 {
                Width::W32
            } else {
                Width::W64
            };
            return Some(at);
        }
    }
    None
}

/// The lanes in which the shift has its operand whole.
fn holding(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    set: &LaneSet,
    op: BinOp,
    s: Size,
    lhs: Operand,
    count: u64,
    w: Width,
) -> Width
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
{
    let whole = word::width_of(s);
    if op == BinOp::Sar {
        let holds = wider(w, signed_fit(f, t, b, whole, lhs, lhs));
        return sar_width(set, whole, holds, count);
    }
    if scaled(f, t, b, lhs, count).is_some() {
        return w;
    }
    narrower(whole, wider(w, fit(b.of(f, t, lhs))))
}

/// The lanes for the operand, if they are narrower than those that hold it, or spare a shift of
/// signed words, which takes four lines.
pub fn find(
    f: &Func,
    t: &Turn,
    b: &Bounds,
    set: &LaneSet,
    op: BinOp,
    s: Size,
    lhs: Operand,
    count: u64,
    w: Width,
) -> Option<Width>
    requires { Found f.now t.now × Shapely b.now × Filled b.now f.now t.now }
    ensures { IfSome result (Reaches op s count w) }
{
    let at = reaching(op, s, count, w)?;
    let held = holding(f, t, b, set, op, s, lhs, count, w);
    let is_long = op == BinOp::Sar && held == Width::W64;
    if is_wider(held, w) && (is_wider(held, at) || is_long) {
        return Some(at);
    }
    None
}

fn lines(e: &mut Emitter, a: Group, count: u64, w: Width) -> Group
    requires { IsReady e.old × Held e.old a }
    ensures {
        Shaped e.new result w
        × Wrote e.old e.new (λ φ ρ ρ'. (f : ℕ → ℕ)
            → Carries e.old.turns ρ (group_of a) f
            → Carries e.old.turns ρ' (group_of result) (λ j. bits_from a.w (f j) count))
    }
{
    let moved = e.shift(VectorOp::Shr, a, count);
    e.resized(moved, w, word::mask(a.w))
}

pub fn emit(
    b: &mut Body,
    op: BinOp,
    s: Size,
    lhs: Operand,
    count: u64,
    w: Width,
    at: Width,
) -> Group
    requires { Set b.old × Reaches op s count w at }
    ensures {
        Held b.new.e result
        × Pure b.old b.new (λ σ μ ρ ρ'.
          Stays σ μ ρ lhs
          → Carries
              (turns σ)
              ρ'
              (group_of result)
              (λ j. bin op (size s) (cut (size s) (value_of σ μ lhs j)) (cut (size s) count)))
    }
{
    let a = b.value(lhs, at);
    lines(&mut b.e, a, count, w)
}
