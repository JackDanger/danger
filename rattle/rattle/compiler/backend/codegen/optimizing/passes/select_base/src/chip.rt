// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the walk asks of a processor.

ghost { from Rattle.abi_theory.specs.Signed use Apart, wheres };
ghost { from Rattle.ids.specs.Rows use rows };
ghost { use Rattle.mid.specs.Graph as Mid };
ghost { from Rattle.mid.types use Inst as MidInst, Term as MidTerm };
ghost { from Rattle.select_base.specs.Joints use BothOk, PickingOk, SidesOk, mid_store };
ghost { from Rattle.select_base.specs.Made use Nothing };
ghost {
  from Rattle.select_base.specs.Steps use
    AtsOk, EachAt, Emitting, EndSelected, EndsHere, MayGo, PutsWord, RowHere, TakesWord, Travels,
    ValueLine
};
ghost {
  from Rattle.select_base.specs.Views use
    AddrOk, Fine, LineSelected, OperandOk, ReadOk, Ready as Ready_, RegOk, TestOk
};
ghost {
  from Rattle.select_base.specs.Words use
    Beside, Blocked, CarriesBoth, LoadsBoth, Lowered, MultipliesBoth, One, Picked, StoresBoth,
    Together, Two, Virtual
};
ghost { use Rattle.selected.specs.Chip as Theory };
ghost { from Rattle.selected.specs.Steps use word_of };
ghost { from Rattle.wide_low.specs.Target use Target };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx::CxOf;
use crate::joints::{Picking, Sides};
use ids::{At, Label, Run, Signatures};
use machine::{Size, Vreg, Width};
use mid::{Addr, BlockOp, Both, DivOp, Inst, LaneOp, Operand, Reg, Test};
use wide_low::Term;

/// The types of a processor's operations and conditions.
pub trait Forms {
    type Op: Copy;

    type Cond: Copy;
}

/// What a processor's operations mean, and its registers.
pub trait Chip: Forms {
    ghost target: { Target Self-Op Self-Cond };

    ghost chip: { Theory.Chip target };

    /// The number of the first virtual register is small, so that adding to it stays within `u32`.
    ghost few: { target.first ≤ 32 };

    fn first_virtual() -> u32
        ensures { result ≡ target.first };

    /// The general registers that a callee saves.
    fn kept() -> &'static [u32]
        ensures { (result.now ≡ target.saved) × (length result.now ≤ 16) };

    /// Whether the places are distinct, and each is a register other than the stack pointer that a
    /// callee need not keep, or one of the first `words` on the stack, in rising order.
    fn are_distinct(sigs: &Signatures, ats: Run, words: u32) -> bool
        requires { AtsOk sigs.now ats × (words ≤ 65536) }
        ensures {
            T result
            → Apart (wheres sigs.now ats) × EachAt (MayGo chip words) (rows sigs.now.ats ats)
        };
}

/// How a processor brings words to the halves of a new vector register.
pub trait Halves: Chip {
    /// The operand, which is a number or in a general register, in the low half.
    fn moved_in(cx: &mut CxOf<Self>, word: Operand) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × OperandOk cx.old word }
        ensures { One Self-Chip.chip cx.old cx.new result (λ u. word_of u word) };

    fn moved_in_twice(cx: &mut CxOf<Self>, word: Operand) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × OperandOk cx.old word }
        ensures made {
            Two Self-Chip.chip cx.old cx.new result (λ u. word_of u word) (λ u. word_of u word)
        }
        ensures is_virtual { Virtual Self-Chip.chip cx.new result };

    /// The high word of `src`, in the low half.
    fn high_word(cx: &mut CxOf<Self>, src: Vreg) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old }
        ensures { Lowered Self-Chip.chip cx.old cx.new result src };

    fn low_twice(cx: &mut CxOf<Self>, src: Vreg) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old }
        ensures made { Beside Self-Chip.chip cx.old cx.new result src src }
        ensures is_virtual { Virtual Self-Chip.chip cx.new result };

    /// The low words of both.
    fn side_by_side(cx: &mut CxOf<Self>, low: Vreg, high: Vreg) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old }
        ensures made { Beside Self-Chip.chip cx.old cx.new result low high }
        ensures is_virtual { Virtual Self-Chip.chip cx.new result };
}

/// A processor's code for two lines on mates.
pub trait Joins: Halves {
    /// Whether the processor has code for the operation.
    fn has_way(op: LaneOp, w: Width) -> bool;

    /// Puts the halves of the product in `low` and `high`. A processor with no such instruction
    /// refuses.
    fn product(cx: &mut CxOf<Self>, signed: bool, low: Reg, high: Reg, of: Sides)
        requires {
            Ready_ Self-Chip.chip cx.old × RegOk cx.old low × RegOk cx.old high × SidesOk cx.old of
        }
        ensures { MultipliesBoth Self-Chip.chip cx.old cx.new signed low high of };

    /// The word and the carry of one step of a carry chain. A processor with no such instruction
    /// refuses.
    fn carried(cx: &mut CxOf<Self>, less: bool, sum: Reg, carry: Reg, a: Reg, b: Reg, c: Reg)
        requires {
            Ready_ Self-Chip.chip cx.old
            × RegOk cx.old sum
            × RegOk cx.old carry
            × ReadOk cx.old a
            × ReadOk cx.old b
            × ReadOk cx.old c
        }
        ensures { CarriesBoth Self-Chip.chip cx.old cx.new less sum carry a b c };

    /// Loads `low` from `addr`, and `high` from the 8 bytes above.
    fn load_both(cx: &mut CxOf<Self>, low: Reg, high: Reg, addr: Addr)
        requires {
            Ready_ Self-Chip.chip cx.old × RegOk cx.old low × RegOk cx.old high × AddrOk cx.old addr
        }
        ensures { LoadsBoth Self-Chip.chip cx.old cx.new low high addr };

    fn store_both(cx: &mut CxOf<Self>, addr: Addr, low: Reg, high: Reg)
        requires {
            Ready_ Self-Chip.chip cx.old × AddrOk cx.old addr × ReadOk cx.old low × ReadOk cx.old high
        }
        ensures { StoresBoth Self-Chip.chip cx.old cx.new addr low high };

    /// A register whose low word is `op` of `low`, and whose high word is `op` of `high`. A
    /// shift has one count. For `ZipLow` the high word is `ZipHigh` of the same operands. An
    /// operation that the processor lacks comes here too, and is refused.
    fn together(cx: &mut CxOf<Self>, op: LaneOp, w: Width, low: Sides, high: Sides) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × SidesOk cx.old low × SidesOk cx.old high }
        ensures { Together Self-Chip.chip cx.old cx.new result op w low high };

    /// A register that holds the two words, for two moves that fill one register.
    fn moved(cx: &mut CxOf<Self>, low: Operand, high: Operand) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × OperandOk cx.old low × OperandOk cx.old high }
        ensures { Two Self-Chip.chip cx.old cx.new result (λ u. word_of u low) (λ u. word_of u high) };

    /// A register whose words are the two choices.
    fn picked(cx: &mut CxOf<Self>, low: Picking, high: Picking) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × PickingOk cx.old low × PickingOk cx.old high }
        ensures { Picked Self-Chip.chip cx.old cx.new result low high };

    /// A register with both words of what `op` gives. A processor that lacks it refuses.
    fn block(cx: &mut CxOf<Self>, op: BlockOp, a: Both, b: Both, c: Both) -> Vreg
        requires { Ready_ Self-Chip.chip cx.old × BothOk cx.old a × BothOk cx.old b × BothOk cx.old c }
        ensures { Blocked Self-Chip.chip cx.old cx.new result op a b c };
}

/// A processor's rules: the code for each line and branch of Mid, and for the words of a call.
pub trait Selects: Joins {
    /// An instruction whose only effect is to write one register.
    fn value(cx: &mut CxOf<Self>, inst: &Inst)
        requires { Ready_ Self-Chip.chip cx.old × ValueLine inst.now × RowHere cx.old inst.now }
        ensures { LineSelected Self-Chip.chip cx.old cx.new inst.now };

    fn store(cx: &mut CxOf<Self>, w: Width, addr: Addr, from: Operand)
        requires { Ready_ Self-Chip.chip cx.old × AddrOk cx.old addr × OperandOk cx.old from }
        ensures { LineSelected Self-Chip.chip cx.old cx.new (mid_store w addr from) };

    /// Asks for the bytes at the address.
    fn prefetch(cx: &mut CxOf<Self>, addr: Addr)
        requires { Ready_ Self-Chip.chip cx.old × AddrOk cx.old addr }
        ensures { Nothing Self-Chip.chip cx.old cx.new };

    fn copy(cx: &mut CxOf<Self>, dst: Addr, src: Addr, len: u32, apart: bool)
        requires { Ready_ Self-Chip.chip cx.old × AddrOk cx.old dst × AddrOk cx.old src }
        ensures { LineSelected Self-Chip.chip cx.old cx.new (MidInst.Copy dst src len apart) };

    fn div(cx: &mut CxOf<Self>, op: DivOp, s: Size, to: Reg, lhs: Operand, rhs: Operand)
        requires {
            Ready_ Self-Chip.chip cx.old × RegOk cx.old to × OperandOk cx.old lhs × OperandOk cx.old rhs
        }
        ensures { LineSelected Self-Chip.chip cx.old cx.new (MidInst.Div op s to lhs rhs) };

    fn branch(cx: &mut CxOf<Self>, test: Test, yes: Label, no: Label) -> Term<Self::Cond>
        requires {
            Ready_ Self-Chip.chip cx.old
            × TestOk cx.old test
            × EndsHere cx.old (MidTerm.Branch test yes no)
        }
        ensures { EndSelected Self-Chip.chip cx.old cx.new (Mid.branch test yes.id no.id) result };

    fn send(cx: &mut CxOf<Self>, at: At, word: Operand)
        requires {
            Ready_ Self-Chip.chip cx.old × OperandOk cx.old word × (Fine cx.old → Travels Self-Chip.chip at)
        }
        ensures {
            Emitting Self-Chip.chip cx.old cx.new (λ c c' code. PutsWord Self-Chip.chip c c' code at word)
        };

    fn receive(cx: &mut CxOf<Self>, at: At, to: Reg)
        requires { Ready_ Self-Chip.chip cx.old × RegOk cx.old to × (Fine cx.old → Travels Self-Chip.chip at) }
        ensures {
            Emitting Self-Chip.chip cx.old cx.new (λ c c' code. TakesWord Self-Chip.chip c c' code at to)
        };
}
