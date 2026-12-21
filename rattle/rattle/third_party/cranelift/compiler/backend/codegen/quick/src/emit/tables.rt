// Modified by Anthropic, 2026-12-14

//! Tests of a value against keys that count up, as one jump into a table of jumps.

ghost { from Rattle.flat.specs.Internal.Writing.Calculated use IsWord };
ghost { from Rattle.flat.specs.Internal.Writing.Effects use Writes };
ghost {
  from Rattle.flat.specs.Internal.Writing.Emitting use
    IsGiven, IsNext, SameButCode, Tabled, setup_of
};
ghost { from Rattle.flat.specs.Internal.Writing.Forms use IsSize };
ghost { from Rattle.flat.specs.Internal.Writing.Ranges use CanWrite, HasOperands };
ghost {
  from Rattle.flat.specs.Internal.Writing.Tables use
    CanScan, Clamps, HasEntries, HasKey, Indexes, IsWhole, Lowers, has_entry
};
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from RattleLemmas.Options use IfSome };

use crate::builder::Builder;
use crate::emit::places::{life, place};
use crate::emit::words::low_part;
use crate::emit::{Emitter, Place, is_silent};
use crate::encode::{ENTRY, Encoder, Rm, control, direct, words};
use flat_ir::*;

/// The tests, and the jump or the label that follows them.
#[derive(Clone, Copy)]
pub struct Run {
    key: u64,
    count: u32,
    last: u32,
}

pub fn run_from(e: &Emitter<'_>, first: Op, start: u32) -> Option<Run>
    requires { CanScan e.now start × HasOperands e.now.b.now first }
    ensures { IfSome result (IsWhole e.now first start) }
{
    let key = key_of(e.b, first, first)?;
    let mut count = 0;
    for position in start..e.count {
        let op = e.b.op(position);
        if matches!(op.kind, Kind::Frame | Kind::Set) {
            return None;
        } else if is_silent(op, life(e, position).end) {
            continue;
        } else if matches!(op.kind, Kind::Jump | Kind::Label) {
            let last = position;
            return Some(Run { key, count, last });
        } else if key_of(e.b, first, op) != Some(key + count as u64) {
            return None;
        }
        count += 1;
    }
    None
}

/// The small constant that this tests the first test's value against.
fn key_of(b: &Builder, first: Op, op: Op) -> Option<u64>
    requires { HasOperands b.now op }
    ensures { IfSome result (HasKey b.now first op) }
{
    if op.kind != Kind::Branch || op.x != EQUAL || op.a != first.a || op.width != first.width {
        return None;
    }
    let (value, key) = (b.op(op.a), b.op(op.b));
    if op.b == ANY || key.kind != Kind::Constant || key.class > 8 || value.class > 8 {
        return None;
    }
    let bits = (key.c as u64 + 0x1_0000_0000 * key.d as u64) & mask(op.width);
    if bits < 1 << 31 { Some(bits) } else { None }
}

pub fn write<level l>(e: &mut Emitter<'_>, first: Op, start: u32, run: Run)
where
    l >= 1,
    logic l
    requires {
        CanScan e.old start
        × CanWrite e.old start first
        × ((first.kind ≡ Kinds.Branch) × (first.width ≤ 8))
        × IsWhole e.old first start run
    }
    ensures same { SameButCode e.old e.new × (e.new.moves.old ≡ e.old.moves.old) }
    ensures tabled {
        (given : IsGiven e.old) (call : ℕ)
        → IsNext e.old given start first call
        → Tabled (setup_of given) start e.old.out.old e.new.out.old
    }
{
    let value = place(e, first.a);
    pick(e.out, value, first.width, run.key, run.count);
    control::enter_table(e.out);
    entries(e, start, run.last);
}

fn entries<level l>(e: &mut Emitter<'_>, start: u32, last: u32)
where
    l >= 1,
    logic l
    requires { CanScan e.old start × (start ≤ last) × (last < e.old.count) }
    ensures { HasEntries e.old e.new start (last + 1) }
{
    for position in start..last + 1 {
        let op = e.b.op(position);
        if has_entry(op.kind) & !is_silent(op, life(e, position).end) {
            e.out.jump(ENTRY, op.c);
        }
    }
}

fn has_entry(kind: Kind) -> bool
    ensures { result ≡ has_entry kind }
{
    matches!(kind, Kind::Branch | Kind::Jump | Kind::Label)
}

/// Leaves in `rax` how far into the table the value's entry is.
fn pick<level l>(out: &mut Encoder, value: Place, width: u8, key: u64, count: u32)
where
    l >= 1,
    logic l
    requires { width ≤ 8 }
    ensures {
        IsWord value × ((width ≡ 1) ⊎ IsSize width) × (key < 2 ^ 31)
        → Writes out.old out.new (Indexes value width key count)
    }
{
    low_part(out, RAX, value, width, 0);
    lower(out, key);
    clamp(out, count);
}

fn lower<level l>(out: &mut Encoder, key: u64)
where
    l >= 1,
    logic l
    ensures { key < 2 ^ 31 → Writes out.old out.new (Lowers key) }
{
    if key != 0 {
        words::immediate(out, SUB, 8, direct(RAX), key);
    }
}

/// Each entry has five bytes.
fn clamp<level l>(out: &mut Encoder, count: u32)
where
    l >= 1,
    logic l
    ensures { Writes out.old out.new (Clamps count) }
{
    let five_times = Rm {
        base: RAX,
        index: RAX,
        scale: 2,
        offset: 0,
    };
    words::constant(out, R11, count as u64);
    words::alu(out, CMP, 8, RAX, direct(R11));
    words::move_unless_below(out, RAX, direct(R11));
    words::lea(out, 8, RAX, five_times);
}
