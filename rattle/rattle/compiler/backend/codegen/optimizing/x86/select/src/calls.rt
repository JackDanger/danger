// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of a call, and the test of a signature's places.

ghost { from Rattle.abi_theory.specs.Signed use Apart, wheres };
ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.select_base.specs.Steps use AtsOk, EachAt };
ghost { from Rattle.select_base.specs.Views use Fine, OperandOk, RegOk };
ghost { from Rattle.selected.specs.Lemmas.Registers use Lone };
ghost { from Rattle.x64_select.specs.At use Emitting, MayGo, Ready as Ready_, Travels, frame_of };
ghost { from Rattle.x64_select.specs.Steps use PutsCode, TakesCode };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::cx;
use crate::cx::Cx;
use ids::{At, Run, Signatures};
use machine::{Reg, Vreg};
use mid::Operand;
use wide_low::Loc;
use x64::RSP;
use x64_convention::is_kept;

pub fn send(cx: &mut Cx, at: At, word: Operand)
    requires { Ready_ cx.old × OperandOk cx.old word × (Fine cx.old → Travels at) }
    ensures { Emitting cx.old cx.new (λ c c' code. PutsCode c c' code at word) }
{
    match at {
        At::Gpr { n } => cx::materialize(cx, Reg { n: n as u32 }, word),
        At::Xmm { n } => cx::materialize_xmm(cx, Vreg { n: n as u32 }, word),
        At::Stack { nth } => {
            let reg = cx::in_gpr(cx, word);
            cx.move_loc(Loc::Out { nth }, Loc::Gpr { reg });
        }
    }
}

pub fn receive(cx: &mut Cx, at: At, dst: mid::Reg)
    requires { Ready_ cx.old × RegOk cx.old dst × (Fine cx.old → Travels at) }
    ensures {
        Emitting cx.old cx.new
          (λ c c' code. TakesCode c c' code at dst × Lone ((frame_of c).class dst.id))
    }
{
    match at {
        At::Gpr { n } => cx::move_result(cx, dst, Reg { n: n as u32 }),
        At::Xmm { n } => cx::move_result_xmm(cx, dst, Vreg { n: n as u32 }),
        At::Stack { nth } => {
            let reg = cx.fresh();
            cx.move_loc(Loc::Gpr { reg }, Loc::In { nth });
            cx::move_result(cx, dst, reg);
        }
    }
}

/// Whether the places are distinct, and each is a physical register that is not callee-saved,
/// or one of the first `words` on the stack, in rising order.
pub fn are_distinct(sigs: &Signatures, ats: Run, words: u32) -> bool
    requires { AtsOk sigs.now ats × (words ≤ 65536) }
    ensures {
        T result → Apart (wheres sigs.now ats) × EachAt (MayGo words) (rows sigs.now.ats ats)
    }
{
    // General registers are bits 0 to 15, and vector registers follow.
    let mut taken = 1u32 << RSP.n;
    let mut next = 0;
    for k in 0..ats.len {
        match sigs.ats[(ats.first + k) as usize] {
            At::Gpr { n } => {
                if n >= 16 || is_kept(n as u32) || (taken >> n) & 1 == 1 {
                    return false;
                }
                taken |= 1 << n;
            }
            At::Xmm { n } => {
                if n >= 16 || (taken >> (16 + n)) & 1 == 1 {
                    return false;
                }
                taken |= 1 << (16 + n);
            }
            At::Stack { nth } => {
                if nth < next || nth >= words {
                    return false;
                }
                next = nth + 1;
            }
        }
    }
    true
}
