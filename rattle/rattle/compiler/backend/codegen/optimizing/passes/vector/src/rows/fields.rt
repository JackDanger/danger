// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stores of the words of long items wait for the last of them, so that the loads between come
//! first.

ghost { from Rattle.vector.specs.Groups use Held };
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Awaits, Did, Gets, Keeps, Knows, Placed, Set, Stored, scene_of
};
ghost { from Rattle.vector.specs.Parts use part_of };
ghost { from Rattle.vector.specs.Turns.Ranged use Spaced, stride_of };
ghost { from Rattle.vector.specs.View use len_of };
ghost { from Rattle.vector.types use ranges-parts-Part as Part };
ghost { from RattleLemmas.Options use IfSome };

use crate::body::Body;
use crate::groups::Group;
use crate::ranges::parts::{Waiting, is_free, is_whole, place_of, with_part};
use crate::rows::spaced::store_field;
use machine::Width;
use mid::{Addr, Inst};

/// The stores from the row on that fill the first words of its item, if no other store lies among
/// them and a load does.
fn item_of(b: &Body, row: usize, addr: Addr) -> Option<Waiting>
    requires { Set b.now × (row < len_of b.now.f.now b.now.t.now) }
    ensures {
        IfSome result
          λ x. (x.row ≡ row) × (length x.parts ≡ 4) × ((i : ℕ) → part_of x i ≡ Option.none)
    }
{
    let mut x = Waiting {
        row,
        w: Width::W64,
        all: 0,
        low: b.p.ranges.first_store(b.f, b.t, row, addr.disp),
        parts: [None; 4],
    };
    let (mut places, mut loads, mut waits) = (0u32, false, false);
    for later in row..b.t.len() {
        match b.t.row(b.f, later) {
            Inst::Load { .. } => loads = true,
            Inst::Store { addr: at, .. } => {
                let place = place_of(at, x);
                if place >= 4 || !b.p.ranges.is_along(later, row) {
                    break;
                }
                places |= 1 << place;
                waits |= loads;
            }
            _ => {}
        }
    }
    x.all = places.count_ones() as usize;
    if waits && places & places.wrapping_add(1) == 0 {
        Some(x)
    } else {
        None
    }
}

/// The lanes that the row stores.
fn lanes_of(x: Waiting, row: usize) -> Option<Group>
    requires { length x.parts ≡ 4 }
    ensures {
        IfSome result
          λ g. (i : ℕ) × (p : Part) × (part_of x i ≡ Option.some p) × (p.row ≡ row) × (g ≡ p.lanes)
    }
{
    for i in 0..4 {
        if let Some(part) = x.parts[i] {
            if part.row == row {
                return Some(part.lanes);
            }
        }
    }
    None
}

/// Makes the store of the row, if it is one.
fn put(b: &mut Body, x: Waiting, row: usize, end: usize)
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × Awaits b.old (Option.some x)
        × (b.old.waiting ≡ Option.none)
    }
    ensures {
        Keeps b.old b.new
        × Did b.old b.new
            (λ σ μ ρ m.
              Knows σ μ b.old.groups ρ
              × Stored σ μ Option.none row ρ m
              × ((i : ℕ) (p : Part) → part_of x i ≡ Option.some p → Placed σ μ x i p end ρ))
            (λ σ μ m ρ' m'. Stored σ μ Option.none (row + 1) ρ' m')
    }
{
    let Inst::Store { addr, .. } = b.t.row(b.f, row) else {
        return;
    };
    let Some(lanes) = lanes_of(x, row) else {
        return b.e.need(false);
    };
    if !b.p.ranges.is_spaced(row) {
        return b.e.need(false);
    }
    store_field(b, row, addr, lanes);
}

/// Makes the stores that wait, in the order of their rows.
fn flush(b: &mut Body, x: Waiting, end: usize)
    requires {
        Set b.old
        × (end ≤ len_of b.old.f.now b.old.t.now)
        × (x.row ≤ end)
        × Awaits b.old (Option.some x)
        × (b.old.waiting ≡ Option.none)
    }
    ensures {
        Keeps b.old b.new
        × Did b.old b.new
            (λ σ μ ρ m. Knows σ μ b.old.groups ρ × Stored σ μ (Option.some x) end ρ m)
            (λ σ μ m ρ' m'. Stored σ μ Option.none end ρ' m')
    }
{
    for row in x.row..end {
        put(b, x, row, end);
    }
}

/// Places the store in its item, and stores the item if that was the last of it.
fn park(b: &mut Body, row: usize, addr: Addr, lanes: Group, x: Waiting)
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × Held b.old.e lanes
        × Awaits b.old (Option.some x)
        × (b.old.waiting ≡ Option.none)
    }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.groups ≡ b.old.groups)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × Did b.old b.new
            (λ σ μ ρ m.
              Knows σ μ b.old.groups ρ
              × Stored σ μ (Option.some x) row ρ m
              × Gets σ μ row addr lanes ρ)
            (λ σ μ m ρ' m'. Stored σ μ b.new.waiting (row + 1) ρ' m')
    }
{
    let place = place_of(addr, x);
    if lanes.w != x.w
        || x.row > row
        || place >= x.all
        || place >= 4
        || !b.p.ranges.is_along(row, x.row)
        || !is_free(x, place)
    {
        return b.e.need(false);
    }
    let now = with_part(x, place, row, lanes);
    if !is_whole(now) {
        b.waiting = Some(now);
        return;
    }
    flush(b, now, row + 1);
}

pub fn store(b: &mut Body, row: usize, addr: Addr, lanes: Group)
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × Held b.old.e lanes
        × Spaced (stride_of b.old.p.now.ranges row)
    }
    ensures {
        Set b.new
        × (scene_of b.new ≡ scene_of b.old)
        × (b.new.groups ≡ b.old.groups)
        × (b.new.tips ≡ b.old.tips)
        × (b.new.sums ≡ b.old.sums)
        × Did b.old b.new
            (λ σ μ ρ m.
              Knows σ μ b.old.groups ρ
              × Stored σ μ b.old.waiting row ρ m
              × Gets σ μ row addr lanes ρ)
            (λ σ μ m ρ' m'. Stored σ μ b.new.waiting (row + 1) ρ' m')
    }
{
    let Some(x) = b.waiting else {
        let Some(first) = item_of(b, row, addr) else {
            return store_field(b, row, addr, lanes);
        };
        return park(b, row, addr, lanes, first);
    };
    b.waiting = None;
    park(b, row, addr, lanes, x);
}
