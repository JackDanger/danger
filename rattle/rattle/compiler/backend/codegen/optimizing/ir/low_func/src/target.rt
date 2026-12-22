// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the passes over Low ask of a processor.

ghost { from Rattle.low_func.specs.Named use Grew, Names4, ScribblesIf, SetsIf, TouchesIf };
ghost { from Rattle.wide_low.specs.Target use Target };
ghost { from Rattle.wide_low.types use Loc };
ghost { from RattleLemmas.Tests use is_one_of as has_key };

use crate::regs::Locs;
use crate::rename::Renaming;
use machine::Reg;
use wide_low::{Func, Loc};

/// `dst` takes `value`, and nothing else changes.
#[derive(Clone, Copy)]
pub struct Constant {
    pub dst: Reg,
    pub value: u64,
}

/// The register operand that an operation also accepts as memory.
#[derive(Clone, Copy)]
pub enum Fold {
    None,
    Read { loc: Loc },
    Written { loc: Loc },
}

/// A processor: its operations, its conditions and its registers. An operation names at most
/// `rename::MAX_NAMES` registers. In a set of registers, general register `n` is bit `n` and vector
/// register `n` is bit `32 + n`.
pub trait Machine {
    type Op: Copy;

    /// What a branch tests, which names no register.
    type Cond: Copy;

    ghost target: { Target Self-Op Self-Cond };

    ghost op_reads: { Self-Op → List Loc };

    ghost op_writes: { Self-Op → List Loc };

    /// From this number up a register of either class is virtual.
    fn first_virtual() -> u32
        ensures { (result ≡ target.first) × (result ≤ 32) };

    fn stack_pointer() -> Reg
        ensures { result.n ≡ target.isa.sp };

    /// The callee-saved general registers: at most 16, the room that `regs::MAX_LOCS` leaves.
    fn kept() -> &'static [u32]
        ensures { (result.now ≡ target.saved) × (length result.now ≤ 16) };

    /// Whether `n` is in `kept`.
    fn is_kept(n: u32) -> bool
        ensures { result ≡ has_key target.saved n };

    /// The set of registers that allocation gives to no value. It holds the stack pointer.
    fn reserved() -> u64;

    fn reads(op: Self::Op, out: &mut Locs)
        requires { out.old.len + 4 ≤ 272 }
        ensures len_bound { out.new.len ≤ out.old.len + 4 }
        ensures grew { Grew out.old out.new (op_reads op) };

    fn writes(op: Self::Op, out: &mut Locs)
        requires { out.old.len + 3 ≤ 272 }
        ensures len_bound { out.new.len ≤ out.old.len + 3 }
        ensures grew { Grew out.old out.new (op_writes op) };

    fn renamed(op: Self::Op, names: &Renaming) -> Self::Op
        requires { Names4 names.now };

    /// The constant that the operation sets, if that is all it does.
    fn constant(op: Self::Op) -> Option<Constant>
        ensures { SetsIf target op result };

    /// The register that takes an address in the frame, if that is all the operation does.
    fn frame_address(op: Self::Op) -> Option<Reg>
        ensures { ScribblesIf target op result };

    /// The register that takes a test's answer, if that is all the operation does.
    fn answer(op: Self::Op) -> Option<Reg>
        ensures { TouchesIf target op result };

    /// The operation that sets the constant, where it costs little more than a load.
    fn setting(constant: Constant) -> Option<Self::Op>;

    /// The operand that may stay in its spill slot. Layout must take the same ones.
    fn fold(op: Self::Op) -> Fold;

    /// Where a branch on `cond` compares a word with 0, whether it is taken if they differ. `last`
    /// is the last line of its block, if that is an operation.
    fn asks_nonzero(last: Option<Self::Op>, cond: Self::Cond) -> Option<bool>;

    /// Where it compares what lies in memory with 1, as a test of a tag does, whether it is taken
    /// if they are equal.
    fn asks_one(last: Option<Self::Op>, cond: Self::Cond) -> Option<bool>;
}

/// What a branch just after a comparison tests for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Asks {
    Equal,
    Unequal,
    /// Two whole words, such as a length and a capacity, are equal.
    Same,
    Different,
    /// What holds of most values: a number is below a limit, or a float is no NaN.
    Usual,
    /// The opposite.
    Unusual,
    Other,
}

/// What the order of blocks needs of a processor.
pub trait Odds: Machine {
    /// What a branch on `cond` asks, where `last` is the last operation of its block.
    fn asks(last: Self::Op, cond: Self::Cond) -> Asks;

    /// Whether the operation moves what `last` compares by a number, as the test of a range does.
    fn offsets(_op: Self::Op, _last: Self::Op) -> bool {
        false
    }

    /// Whether the operation sets its register to 0 in a form that `constant` does not read.
    fn clears(_op: Self::Op) -> bool {
        false
    }
}

/// A function of Low for the processor.
pub type FuncOf<M: Machine> = Func<M::Op, M::Cond>;
