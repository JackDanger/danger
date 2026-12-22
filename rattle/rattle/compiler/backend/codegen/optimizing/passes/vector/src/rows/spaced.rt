// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word of each item, where items are several words long. `simplify` brings the words of one item
//! together again.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.types use Inst, Operand, Reg-Type as Reg };
ghost {
  from Rattle.vector.specs.Groups use
    Added, Held, New, Reachable, Ready as IsReady, Shaped, Sound, group_of, word_in
};
ghost {
  from Rattle.vector.specs.Turns.Moment use
    Counted, Did, Gets, Keeps, Knows, Roomy, Set, Stored, turns, value_of
};
ghost { from Rattle.vector.specs.Turns.Ranged use Spaced, item_at, range_of, stride_of };
ghost { from Rattle.vector.specs.View use len_of, row_at };
ghost { from Rattle.vector_theory.specs.Carries use Carries };
ghost { from Rattle.vector_theory.specs.Lemmas.Across use up_to };

use crate::body::Body;
use crate::groups::{Emitter, Group};
use machine::Width;
use mid::{Addr, BinOp, Inst, Reg};
use mid_func::operand::imm;

/// With more turns at once, the last item may lie out of reach.
const MAX_TURNS: u32 = 64;

/// The address of the row's lowest access, which takes the count in words.
fn address(b: &mut Body, row: usize, addr: Addr) -> Addr
    requires { Set b.old × (row < 512) × Spaced (stride_of b.old.p.now.ranges row) }
    ensures {
        Roomy result
        × Keeps b.old b.new
        × Counted (stride_of b.old.p.now.ranges row / 8) b.old b.new row addr.disp result
    }
{
    let words = b.p.ranges.stride(row) / 8;
    let count = b.e.scalar(BinOp::Mul, b.done, imm(words));
    let (turns, way) = (b.trip.turns, b.trip.way);
    let found = b
        .p
        .ranges
        .address_by_words(row, addr.disp, count, turns, way);
    b.near(found, addr)
}

/// The same place in item `q`.
fn place(at: Addr, stride: u64, q: u32) -> Addr
    requires { Reachable at × (stride ≤ 64) × (q < 64) }
    ensures { result ≡ item_at at stride q }
{
    Addr {
        base: at.base,
        index: at.index,
        disp: at.disp + (q as u64 * stride) as i32,
    }
}

fn load_words(e: &mut Emitter, w: Width, at: Addr, stride: u64) -> Group
    requires { IsReady e.old × Reachable at × (stride ≤ 64) × (e.old.turns ≤ 64) }
    ensures {
        Shaped e.new result Width.W64
        × (result.step ≡ 1)
        × New e.old e.new result
        × Added e.old e.new (
            up_to e.old.turns (λ q.
              plain (Inst.Load w (record { id = result.first.id + q }) (item_at at stride q))))
    }
{
    let made = e.fresh(Width::W64, 1);
    for q in 0..e.turns {
        e.put(Inst::Load {
            w,
            dst: Reg {
                id: made.first.id + q,
            },
            addr: place(at, stride, q),
        });
    }
    made
}

fn store_words(e: &mut Emitter, at: Addr, stride: u64, lanes: Group)
    requires { IsReady e.old × Sound lanes × Reachable at × (stride ≤ 64) × (e.old.turns ≤ 64) }
    ensures {
        Added e.old e.new (
          up_to e.old.turns
            (λ q. plain (Inst.Store Width.W64 (item_at at stride q) (word_in lanes q))))
    }
{
    for q in 0..e.turns {
        e.put(Inst::Store {
            w: Width::W64,
            addr: place(at, stride, q),
            src: lanes.word(q),
        });
    }
}

pub fn load_field(b: &mut Body, row: usize, w: Width, addr: Addr) -> Group
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × ((d : Reg) × (row_at b.old.f.now b.old.t.now row ≡ Inst.Load w d addr))
        × ((range_of b.old.p.now.ranges row).against ≡ false)
        × Spaced (stride_of b.old.p.now.ranges row)
    }
    ensures {
        Held b.new.e result
        × Keeps b.old b.new
        × Did b.old b.new
            (λ σ μ ρ m. Knows σ μ b.old.groups ρ × Stored σ μ b.old.waiting row ρ m)
            (λ σ μ m ρ' m'.
              (m' ≡ m)
              × ((d : Reg)
                  → row_at σ.f σ.t row ≡ Inst.Load w d addr
                  → Carries (turns σ) ρ' (group_of result) (value_of σ μ (Operand.Reg d))))
    }
{
    if b.e.turns > MAX_TURNS {
        b.e.need(false);
        return b.e.fresh(w, 1);
    }
    let stride = b.p.ranges.stride(row);
    let at = address(b, row, addr);
    load_words(&mut b.e, w, at, stride)
}

/// Whether the store may be made now: it has words, and no other waits for the rest of its item.
fn may_store(b: &Body, row: usize, lanes: Group) -> bool
    requires { Set b.now × (row < 512) }
    ensures {
        result ≡ true
        → (lanes.w ≡ Width.W64)
          × (b.now.e.turns ≤ 64)
          × (b.now.waiting ≡ Option.none)
          × ((range_of b.now.p.now.ranges row).against ≡ false)
    }
{
    if lanes.w != Width::W64 || b.e.turns > MAX_TURNS || b.p.ranges.is_against(row) {
        return false;
    }
    if b.waiting.is_none() {
        return true;
    }
    false
}

pub fn store_field(b: &mut Body, row: usize, addr: Addr, lanes: Group)
    requires {
        Set b.old
        × (row < len_of b.old.f.now b.old.t.now)
        × Held b.old.e lanes
        × Spaced (stride_of b.old.p.now.ranges row)
    }
    ensures {
        Keeps b.old b.new
        × Did b.old b.new
            (λ σ μ ρ m.
              Knows σ μ b.old.groups ρ
              × Stored σ μ b.old.waiting row ρ m
              × Gets σ μ row addr lanes ρ)
            (λ σ μ m ρ' m'. Stored σ μ b.new.waiting (row + 1) ρ' m')
    }
{
    if !may_store(b, row, lanes) {
        return b.e.need(false);
    }
    let stride = b.p.ranges.stride(row);
    let at = address(b, row, addr);
    store_words(&mut b.e, at, stride, lanes);
}
