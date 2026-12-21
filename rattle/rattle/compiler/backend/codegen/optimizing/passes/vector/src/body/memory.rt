// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads and stores of a row, and the items that stores fill together.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost { from Rattle.vector.specs.Groups use Held as Owned, Shaped, Wrote, group_of, regs_of };
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Awaits, Did, Joins, Keeps, Knows, Roomy, Set, Stands, Stored, Storing, Thirded, WholeItem,
    item_width, scene_of, turns, value_of
};
ghost { from Rattle.vector.specs.Turns.Ranged use Addressed, range_of, stride_of };
ghost { from Rattle.vector.specs.View use len_of, row_at };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from RattleLemmas.Widths use bytes };

use crate::body::{Body, lowered};
use crate::groups::Group;
use crate::ranges::parts::{Waiting, is_free, is_item, is_whole, lanes_at, place_of, with_part};
use crate::rows::{fields, reversed, spaced, thirds};
use machine::Width;
use mid::{Addr, BinOp, Inst, Operand, Reg, VectorOp};
use mid_func::operand::{imm, reg};
use support::word;

pub fn load(body: &mut Body, row: usize, w: Width, addr: Addr) -> Group
    requires {
        Set body.old
        × (row < len_of body.old.f.now body.old.t.now)
        × ((d : Reg) × (row_at body.old.f.now body.old.t.now row ≡ Inst.Load w d addr))
    }
    ensures {
        Owned body.new.e result
        × Keeps body.old body.new
        × Did body.old body.new
            (λ σ μ ρ m. Knows σ μ body.old.groups ρ × Stored σ μ body.old.waiting row ρ m)
            (λ σ μ m ρ' m'.
              (m' ≡ m)
              × ((d : Reg)
                  → row_at σ.f σ.t row ≡ Inst.Load w d addr
                  → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
    }
{
    if body.p.ranges.is_against(row) {
        return reversed::against(body, row, w, addr);
    }
    if body.p.ranges.is_third(row, w) {
        return third(body, row, w, addr);
    }
    if body.p.ranges.is_spaced(row) {
        return spaced::load_field(body, row, w, addr);
    }
    let at = body.address(row, addr, body.done, body.trip.way);
    let stride = body.p.ranges.stride(row);
    if stride == 0 {
        let dst = body.e.spare();
        body.e.put(Inst::Load { w, dst, addr: at });
        return body.e.splat(reg(dst), w);
    }
    if stride == word::bytes(w) as u64 {
        return body.e.load(w, at);
    }
    field(body, row, w, addr, at)
}

/// A field of items that the turns read whole: each item is a lane, which is cut to the field.
pub fn field(body: &mut Body, row: usize, w: Width, addr: Addr, at: Addr) -> Group
    requires {
        Set body.old
        × (row < len_of body.old.f.now body.old.t.now)
        × Roomy at
        × ((d : Reg) × (row_at body.old.f.now body.old.t.now row ≡ Inst.Load w d addr))
        × ((range_of body.old.p.now.ranges row).against ≡ false)
        × (body.old.e.ok ≡ true
            → Addressed body.old.p.now.ranges body.old.trip.turns body.old.trip.way body.old.done
                row addr.disp at)
    }
    ensures {
        Shaped body.new.e result w
        × Keeps body.old body.new
        × Did body.old body.new
            (λ σ μ ρ m. Knows σ μ body.old.groups ρ × Stored σ μ body.old.waiting row ρ m)
            (λ σ μ m ρ' m'.
              (m' ≡ m)
              × ((d : Reg)
                  → row_at σ.f σ.t row ≡ Inst.Load w d addr
                  → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
    }
{
    let Some(item) = body.p.ranges.item(body.f, body.t, row) else {
        body.e.need(false);
        return body.e.load(w, at);
    };
    let whole = body.e.load(item.w, lowered(at, item.before));
    let low = body.e.shift(VectorOp::Shr, whole, 8 * item.before as u64);
    body.e.resized(low, w, u64::MAX)
}

/// The address of a row whose items are three lanes long, which takes three times the count.
fn address_of_third(body: &mut Body, row: usize, addr: Addr) -> Addr
    requires { Set body.old × (row < 512) × (stride_of body.old.p.now.ranges row % 3 ≡ 0) }
    ensures {
        Roomy result × Keeps body.old body.new × Thirded body.old body.new row addr.disp result
    }
{
    let thrice = body.e.scalar(BinOp::Mul, body.done, imm(3));
    let turns = body.trip.turns;
    let way = body.trip.way;
    let found = body
        .p
        .ranges
        .address_of_third(row, addr.disp, thrice, turns, way);
    body.near(found, addr)
}

/// A field of items of three lanes that the turns read whole.
fn third(body: &mut Body, row: usize, w: Width, addr: Addr) -> Group
    requires {
        Set body.old
        × (row < len_of body.old.f.now body.old.t.now)
        × ((d : Reg) × (row_at body.old.f.now body.old.t.now row ≡ Inst.Load w d addr))
        × ((range_of body.old.p.now.ranges row).against ≡ false)
        × (stride_of body.old.p.now.ranges row ≡ 3 * bytes (width w))
        × (bytes (width w) ≤ 2)
    }
    ensures {
        Shaped body.new.e result w
        × Keeps body.old body.new
        × Did body.old body.new
            (λ σ μ ρ m. Knows σ μ body.old.groups ρ × Stored σ μ body.old.waiting row ρ m)
            (λ σ μ m ρ' m'.
              (m' ≡ m)
              × ((d : Reg)
                  → row_at σ.f σ.t row ≡ Inst.Load w d addr
                  → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
    }
{
    let at = address_of_third(body, row, addr);
    let Some(nth) = body.p.ranges.third(body.f, body.t, row, w) else {
        body.e.need(false);
        return body.e.load(w, at);
    };
    thirds::load(&mut body.e, w, lowered(at, nth * word::bytes(w)), nth)
}

/// The address of a row that stores.
fn store_at(body: &mut Body, row: usize, w: Width, addr: Addr) -> Addr
    requires { Set body.old × (row < 512) }
    ensures {
        Roomy result
        × Keeps body.old body.new
        × Wrote body.old.e body.new.e (λ φ ρ ρ'.
          body.new.e.ok ≡ true
          → Stands (scene_of body.old) (regs_of body.new.e) w row addr.disp result ρ')
    }
{
    if body.p.ranges.is_third(row, w) {
        address_of_third(body, row, addr)
    } else {
        body.address(row, addr, body.done, body.trip.way)
    }
}

/// A store that leaves gaps waits for the others of its item.
pub fn store(body: &mut Body, row: usize, w: Width, addr: Addr, src: Operand)
    requires {
        Set body.old
        × (row < len_of body.old.f.now body.old.t.now)
        × (row_at body.old.f.now body.old.t.now row ≡ Inst.Store w addr src)
    }
    ensures {
        Set body.new
        × (scene_of body.new ≡ scene_of body.old)
        × (body.new.groups ≡ body.old.groups)
        × (body.new.tips ≡ body.old.tips)
        × (body.new.sums ≡ body.old.sums)
        × Did body.old body.new
            (λ σ μ ρ m. Knows σ μ body.old.groups ρ × Stored σ μ body.old.waiting row ρ m)
            (λ σ μ m ρ' m'. Stored σ μ body.new.waiting (row + 1) ρ' m')
    }
{
    let lanes = body.value(src, w);
    if body.p.ranges.is_spaced(row) {
        return fields::store(body, row, addr, lanes);
    }
    let at = store_at(body, row, w, addr);
    let Some(x) = body.waiting else {
        if body.p.ranges.is_against(row) {
            return reversed::store_against(body, row, addr, lanes);
        }
        let stride = body.p.ranges.stride(row);
        if stride == word::bytes(w) as u64 {
            return body.e.store(at, lanes);
        }
        let low = body.p.ranges.first_store(body.f, body.t, row, addr.disp);
        let all = (stride / word::bytes(w) as u64) as usize;
        let x = Waiting {
            row,
            w,
            all,
            low,
            parts: [None; 4],
        };
        return fill(body, row, addr, at, lanes, x);
    };
    body.waiting = None;
    fill(body, row, addr, at, lanes, x);
}

/// Places the store in its item, and stores the item if that was the last of it.
pub fn fill(body: &mut Body, row: usize, addr: Addr, at: Addr, lanes: Group, x: Waiting)
    requires {
        Set body.old
        × (row < len_of body.old.f.now body.old.t.now)
        × Roomy at
        × Owned body.old.e lanes
        × Awaits body.old (Option.some x)
        × (body.old.waiting ≡ Option.none)
    }
    ensures {
        Set body.new
        × (scene_of body.new ≡ scene_of body.old)
        × (body.new.groups ≡ body.old.groups)
        × (body.new.tips ≡ body.old.tips)
        × (body.new.sums ≡ body.old.sums)
        × Did body.old body.new
            (λ σ μ ρ m.
              Knows σ μ body.old.groups ρ
              × Stored σ μ (Option.some x) row ρ m
              × Storing σ μ (regs_of body.old.e) row addr at lanes ρ)
            (λ σ μ m ρ' m'. Stored σ μ body.new.waiting (row + 1) ρ' m')
    }
{
    let place = place_of(addr, x);
    if lanes.w != x.w
        || !is_item(x)
        || place >= x.all
        || place >= 4
        || !body.p.ranges.is_along(row, x.row)
        || body.p.ranges.is_against(row)
        || !is_free(x, place)
    {
        return body.e.need(false);
    }
    let now = with_part(x, place, row, lanes);
    if !is_whole(now) {
        body.waiting = Some(now);
        return;
    }
    body.e.need(body.p.ranges.stride(row) == x.all as u64 * word::bytes(x.w) as u64);
    let items = lowered(at, place as u32 * word::bytes(x.w));
    if x.all == 3 {
        let fields = thirds::Three {
            a: lanes_at(now, 0),
            b: lanes_at(now, 1),
            c: lanes_at(now, 2),
        };
        return thirds::store(&mut body.e, items, fields);
    }
    let whole = joined(body, now);
    body.e.store(items, whole);
}

/// The lanes of the item, in turn.
pub fn joined(body: &mut Body, x: Waiting) -> Group
    requires { Set body.old × WholeItem body.old x }
    ensures {
        Shaped body.new.e result (item_width x.w x.all)
        × Keeps body.old body.new
        × Joins body.old body.new x result
    }
{
    let a = lanes_at(x, 0);
    let b = lanes_at(x, 1);
    if x.all == 2 {
        return body.e.zipped(a, b);
    }
    let c = lanes_at(x, 2);
    let d = lanes_at(x, 3);
    body.e.four_in_turn(a, b, c, d)
}
