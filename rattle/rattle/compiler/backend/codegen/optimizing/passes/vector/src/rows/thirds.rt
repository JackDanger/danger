// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items of three lanes, as the pixels of a picture. Each 48 bytes of items are three tables of 16,
//! and so are the fields of those items: look-ups take the one form to the other.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Graph use plain };
ghost { from Rattle.mid.types use Inst };
ghost {
  from Rattle.vector.specs.Groups use
    Added, Held, New, Older, Reachable, Ready as IsReady, Shaped, Wrote, words_of
};
ghost {
  from Rattle.vector.specs.Lanes.Thirds use
    Draws, LoadsField, LooksUp, Mixes, Pairs, Places, Size, Sweeps, high_at, nth_of, place_of,
    places_at, source_of, table_at, third_at
};
ghost { from Rattle.vector_theory.specs.Lemmas.Across use up_to };
ghost { from RattleLemmas.Widths use bytes };

use crate::groups::{Emitter, Group, each};
use machine::Width;
use mid::{Addr, BinOp, Inst, LaneOp, Operand, Reg};
use mid_func::operand::imm;
use support::word;

/// What the look-ups make, 16 bytes at a time.
#[derive(Clone, Copy)]
enum Made {
    /// A field of each item, from the items.
    Field { nth: u32 },
    /// A third of the items, from the fields.
    Third { nth: u32 },
}

/// Three groups of one width, whose words go by pairs.
#[derive(Clone, Copy)]
pub struct Three {
    pub a: Group,
    pub b: Group,
    pub c: Group,
}

/// A place that names no byte of a table, for either kind of look-up.
const NOWHERE: u64 = 0xff;

/// Which of the three tables' 48 bytes becomes byte `k`, with lanes of `n` bytes.
fn source(made: Made, n: u32, k: u32) -> u32
    requires { Size n × (nth_of made < 3) × (k < 16) }
    ensures { result ≡ source_of made n k }
{
    match made {
        Made::Field { nth } => (3 * (k / n) + nth) * n + k % n,
        Made::Third { nth } => {
            let lane = (16 * nth + k) / n;
            16 * (lane % 3) + lane / 3 * n + k % n
        }
    }
}

/// The place of the byte at `at` of the 48 in one table.
fn place_in(at: u32, table: u32) -> u64
    ensures { result ≡ place_of at table }
{
    if at / 16 == table {
        (at % 16) as u64
    } else {
        NOWHERE
    }
}

/// The places in one table of the eight bytes from `first` on.
fn places(made: Made, n: u32, table: u32, first: u32) -> u64
    requires { Size n × (nth_of made < 3) × (first ≤ 8) }
    ensures { Places result made n table first }
{
    let mut bits = 0;
    for k in 0..8u32 {
        let at = source(made, n, first + 7 - k);
        bits = bits * 256 + place_in(at, table);
    }
    bits
}

/// Whether word `q` looks in the high word of its pair.
pub fn in_high(q: u32, other: bool) -> bool
    ensures { result ≡ high_at other q }
{
    (q % 2 == 1) != other
}

/// The word of its own pair that word `q` looks in.
fn table_of(q: u32, other: bool) -> u32
    requires { q < 1024 }
    ensures { result ≡ table_at other q }
{
    let low = q - q % 2;
    if in_high(q, other) { low + 1 } else { low }
}

fn place_for(q: u32, low: Operand, high: Operand) -> Operand
    ensures { result ≡ places_at q low high }
{
    if q % 2 == 0 { low } else { high }
}

/// One look-up for each word, in a word of its own pair: in itself, or with `other` in its mate.
fn looked_up(e: &mut Emitter, a: Group, low: Operand, high: Operand, other: bool) -> Group
    requires { IsReady e.old × Held e.old a × Pairs e.old a.w × Older e.old low × Older e.old high }
    ensures {
        Shaped e.new result a.w
        × (result.step ≡ 1)
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (LooksUp (words_of e.old.turns a.w) low high other result a)
    }
{
    let n = e.words(a.w);
    let made = e.fresh(a.w, 1);
    let mut q = 0;
    while q < n {
        let op = LaneOp::Lookup {
            high: in_high(q, other),
        };
        let at = place_for(q, low, high);
        e.line(op, Width::W8, made.word(q), a.word(table_of(q, other)), at);
        q += 1;
    }
    made
}

/// The bytes that each pair of words gives as this table, and 0 for the others.
fn drawn(e: &mut Emitter, made: Made, a: Group, table: u32) -> Group
    requires {
        IsReady e.old × Held e.old a × Size (bytes (width a.w)) × (nth_of made < 3) × Pairs e.old a.w
    }
    ensures {
        Shaped e.new result a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ ρ ρ'.
          Draws (words_of e.old.turns a.w) made (bytes (width a.w)) table ρ ρ' result a)
    }
{
    let n = word::bytes(a.w);
    let low = e.splat(imm(places(made, n, table, 0)), Width::W64).word(0);
    let high = e.splat(imm(places(made, n, table, 8)), Width::W64).word(0);
    let own = looked_up(e, a, low, high, false);
    let other = looked_up(e, a, low, high, true);
    e.wordwise(each(BinOp::Or), own, other)
}

fn mixed(e: &mut Emitter, made: Made, from: Three) -> Group
    requires {
        IsReady e.old
        × Held e.old from.a
        × Held e.old from.b
        × Held e.old from.c
        × (from.b.w ≡ from.a.w)
        × (from.c.w ≡ from.a.w)
        × Size (bytes (width from.a.w))
        × (nth_of made < 3)
        × Pairs e.old from.a.w
    }
    ensures {
        Shaped e.new result from.a.w
        × (e.new.turns ≡ e.old.turns)
        × Wrote e.old e.new (λ φ ρ ρ'.
          Mixes (words_of e.old.turns from.a.w) made (bytes (width from.a.w)) ρ ρ' result from)
    }
{
    let a = drawn(e, made, from.a, 0);
    let b = drawn(e, made, from.b, 1);
    let both = e.wordwise(each(BinOp::Or), a, b);
    let c = drawn(e, made, from.c, 2);
    e.wordwise(each(BinOp::Or), both, c)
}

/// The address of word `q` of the `nth` third: a pair of words in each 48 bytes.
fn place(items: Addr, nth: u32, q: u32) -> Addr
    requires { Reachable items × (nth < 3) × (q < 256) }
    ensures { result ≡ third_at items nth q }
{
    Addr {
        base: items.base,
        index: items.index,
        disp: items.disp + (48 * (q / 2) + 16 * nth + 8 * (q % 2)) as i32,
    }
}

fn load_third(e: &mut Emitter, w: Width, items: Addr, nth: u32) -> Group
    requires { IsReady e.old × Reachable items × (nth < 3) × (bytes (width w) ≤ 2) }
    ensures {
        Shaped e.new result w
        × (result.step ≡ 1)
        × New e.old e.new result
        × Added e.old e.new (
            up_to (words_of e.old.turns w) (λ q.
              plain (
                Inst.Load Width.W64
                  (record { id = result.first.id + q })
                  (third_at items nth q))))
    }
{
    let made = e.fresh(w, 1);
    let q_end = e.words(w);
    for q in 0..q_end {
        e.put(Inst::Load {
            w: Width::W64,
            dst: Reg {
                id: made.first.id + q,
            },
            addr: place(items, nth, q),
        });
    }
    let _kept = q_end; // The loop's invariant reads this.
    made
}

/// `ok` falls unless the lanes fill pairs of words.
fn must_pair(e: &mut Emitter, w: Width)
    requires { IsReady e.old }
    ensures { Added e.old e.new [] × Pairs e.new w }
{
    e.need(e.turns * word::bytes(w) % 16 == 0);
}

/// The `nth` field of the items from this address on.
pub fn load(e: &mut Emitter, w: Width, items: Addr, nth: u32) -> Group
    requires { IsReady e.old × Reachable items × Size (bytes (width w)) × (nth < 3) }
    ensures {
        Shaped e.new result w
        × (e.new.turns ≡ e.old.turns)
        × LoadsField e.old e.new items w nth result
    }
{
    must_pair(e, w);
    let from = Three {
        a: load_third(e, w, items, 0),
        b: load_third(e, w, items, 1),
        c: load_third(e, w, items, 2),
    };
    mixed(e, Made::Field { nth }, from)
}

fn store_third(e: &mut Emitter, items: Addr, fields: Three, nth: u32)
    requires {
        IsReady e.old
        × Reachable items
        × Held e.old fields.a
        × Held e.old fields.b
        × Held e.old fields.c
        × (fields.b.w ≡ fields.a.w)
        × (fields.c.w ≡ fields.a.w)
        × Size (bytes (width fields.a.w))
        × (nth < 3)
        × Pairs e.old fields.a.w
    }
    ensures { (e.new.turns ≡ e.old.turns) × Sweeps e.old e.new items fields nth (nth + 1) }
{
    let third = mixed(e, Made::Third { nth }, fields);
    let q_end = e.words(third.w);
    for q in 0..q_end {
        e.put(Inst::Store {
            w: Width::W64,
            addr: place(items, nth, q),
            src: third.word(q),
        });
    }
    let _kept = q_end; // The loop's invariant reads this.
}

/// Stores the items that the fields make, from this address on.
pub fn store(e: &mut Emitter, items: Addr, fields: Three)
    requires {
        IsReady e.old
        × Reachable items
        × Held e.old fields.a
        × Held e.old fields.b
        × Held e.old fields.c
        × (fields.b.w ≡ fields.a.w)
        × (fields.c.w ≡ fields.a.w)
        × Size (bytes (width fields.a.w))
    }
    ensures { Sweeps e.old e.new items fields 0 3 }
{
    must_pair(e, fields.a.w);
    for nth in 0..3 {
        store_third(e, items, fields, nth);
    }
}
