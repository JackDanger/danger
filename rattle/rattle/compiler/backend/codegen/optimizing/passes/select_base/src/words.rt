// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Mid's words in vector registers: one in the low half, or two side by side.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below, operand_regs };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.select_base.specs.Views use OperandOk, Ready as Ready_ };
ghost { from Rattle.select_base.specs.Words use One, Two, Virtual };
ghost { from Rattle.selected.specs.Steps use word_of };

use crate::chip::Halves;
use crate::cx::{CxOf, are_mates, class};
use ids::Class;
use machine::Vreg;
use mid::Operand;
use mid_func::operand;

/// Whether the operand is in no vector register.
pub fn is_outside(f: &mid::Func, word: Operand) -> bool
    requires { Sized f.now × Below REGS (operand_regs word) }
{
    match word {
        Operand::Reg { reg } => class(f, reg) == Class::Int,
        Operand::Imm { .. } => true,
    }
}

/// Whether the operand shares its vector register with a mate.
pub fn is_half(f: &mid::Func, word: Operand) -> bool
    requires { Sized f.now × Below REGS (operand_regs word) }
{
    let Operand::Reg { reg } = word else {
        return false;
    };
    class(f, reg) == Class::Low || class(f, reg) == Class::High
}

/// Whether the operand is the high word of a shared register.
pub fn is_high(f: &mid::Func, word: Operand) -> bool
    requires { Sized f.now × Below REGS (operand_regs word) }
{
    match word {
        Operand::Reg { reg } => class(f, reg) == Class::High,
        Operand::Imm { .. } => false,
    }
}

/// A register whose low word is the operand, as a source.
pub fn one<S: Halves>(cx: &mut CxOf<S>, word: Operand) -> Vreg
    requires ready_operand { Ready_ S-Chip.chip cx.old × OperandOk cx.old word }
    ensures { One S-Chip.chip cx.old cx.new result (λ u. word_of u word) }
{
    if let Operand::Reg { reg } = word {
        match class(cx.f, reg) {
            Class::Int => {}
            Class::Float => return cx.use_xmm(reg),
            Class::Low => return cx.use_low(reg),
            Class::High => {
                let both = cx.use_high(reg);
                return S::high_word(cx, both);
            }
        }
    }
    S::moved_in(cx, word)
}

/// Whether `moved_in_twice` takes the operand: with `floats`, also one alone in a vector register.
fn comes_twice(f: &mid::Func, word: Operand, floats: bool) -> bool
    requires { Sized f.now × Below REGS (operand_regs word) }
{
    is_outside(f, word) || (floats && !is_half(f, word))
}

/// A register that holds the two operands, as a source.
pub fn two<S: Halves>(cx: &mut CxOf<S>, low: Operand, high: Operand) -> Vreg
    requires ready_operands { Ready_ S-Chip.chip cx.old × OperandOk cx.old low × OperandOk cx.old high }
    ensures made { Two S-Chip.chip cx.old cx.new result (λ u. word_of u low) (λ u. word_of u high) }
    ensures is_virtual { Virtual S-Chip.chip cx.new result }
{
    if let Operand::Reg { reg: a } = low {
        if let Operand::Reg { reg: b } = high {
            if are_mates(cx.f, a, b) {
                return cx.use_pair(a, b);
            }
        }
    }
    let same = operand::same(low, high);
    if same && comes_twice(cx.f, low, cx.s.spreads_floats & (cx.depth > 0)) {
        return S::moved_in_twice(cx, low);
    }
    let first = one(cx, low);
    if same {
        return S::low_twice(cx, first);
    }
    let second = one(cx, high);
    S::side_by_side(cx, first, second)
}
