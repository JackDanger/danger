// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `Or` of the look-ups in the two halves of a table, which one instruction does.

ghost { from Rattle.select_base.specs.Joints use SidesOk };
ghost {
  from Rattle.select_base.specs.Lookups use Exact, Found as Finds, Halved, LineFor, MadeBy, Standing
};
ghost { from Rattle.select_base.specs.Views use OperandOk, Ready as Ready_, point_of };

use crate::chip::Chip;
use crate::cx::CxOf;
use crate::defs;
use crate::defs::Found;
use crate::joints::Sides;
use machine::Width;
use mid::{BinOp, Inst, LaneOp, Operand};
use mid_func::{lanes, operand};

/// The bytes that `at` names in the table of these two words.
#[derive(Clone, Copy)]
pub struct Lookup {
    pub low: Operand,
    pub high: Operand,
    pub at: Operand,
}

/// A line on lanes at the row `at`.
#[derive(Clone, Copy)]
pub struct Line {
    pub w: Width,
    pub lhs: Operand,
    pub rhs: Operand,
    pub at: u32,
}

/// The line that made the word, if it is an `op` that only the line at `reader` reads and its
/// operands still hold what they held then.
pub fn line_for<S: Chip>(cx: &mut CxOf<S>, op: LaneOp, word: Operand, reader: u32) -> Option<Line>
    requires ready_word {
        Ready_ S-Chip.chip cx.old × Standing (point_of cx.old) word reader × Exact op
    }
    ensures { LineFor S-Chip.chip cx.old cx.new op word result }
{
    let Operand::Reg { reg } = word else {
        return None;
    };
    let Found::Def {
        inst: Inst::Lanes {
            op: found,
            w,
            lhs,
            rhs,
            ..
        },
        at,
    } = defs::sole_def_for(cx, reg, reader, reader)
    else {
        return None;
    };
    if lanes::same(op, found)
        && defs::operand_unchanged_since(cx, lhs, at)
        && defs::operand_unchanged_since(cx, rhs, at)
    {
        Some(Line { w, lhs, rhs, at })
    } else {
        None
    }
}

/// The same, whoever else reads the word.
pub fn line_before<S: Chip>(cx: &mut CxOf<S>, op: LaneOp, word: Operand) -> Option<Line>
    requires ready_word { Ready_ S-Chip.chip cx.old × OperandOk cx.old word × Exact op }
    ensures { LineFor S-Chip.chip cx.old cx.new op word result }
{
    let Operand::Reg { reg } = word else {
        return None;
    };
    let point = cx.at;
    let Found::Def {
        inst: Inst::Lanes {
            op: found,
            w,
            lhs,
            rhs,
            ..
        },
        at,
    } = defs::writer(cx, reg, point)
    else {
        return None;
    };
    if lanes::same(op, found)
        && defs::operand_unchanged_since(cx, lhs, at)
        && defs::operand_unchanged_since(cx, rhs, at)
    {
        Some(Line { w, lhs, rhs, at })
    } else {
        None
    }
}

/// The operands of the line that made the word, if it is an `op` that nothing else reads and they
/// still hold what they held then.
pub fn made_by<S: Chip>(cx: &mut CxOf<S>, op: LaneOp, word: Operand) -> Option<Sides>
    requires ready_word { Ready_ S-Chip.chip cx.old × OperandOk cx.old word × Exact op }
    ensures { MadeBy S-Chip.chip cx.old cx.new op word result }
{
    let reader = cx.at;
    let Some(Line { lhs, rhs, .. }) = line_for(cx, op, word, reader) else {
        return None;
    };
    Some(Sides { lhs, rhs })
}

fn of_halves<S: Chip>(cx: &mut CxOf<S>, low: Operand, high: Operand) -> Option<Lookup>
    requires ready_halves {
        Ready_ S-Chip.chip cx.old × OperandOk cx.old low × OperandOk cx.old high
    }
    ensures { Halved S-Chip.chip cx.old cx.new low high result }
{
    let Some(first) = made_by(cx, LaneOp::Lookup { high: false }, low) else {
        return None;
    };
    let Some(second) = made_by(cx, LaneOp::Lookup { high: true }, high) else {
        return None;
    };
    if !operand::same(first.rhs, second.rhs) {
        return None;
    }
    Some(Lookup {
        low: first.lhs,
        high: second.lhs,
        at: first.rhs,
    })
}

/// The look-up that `op` of these operands is, if it is one.
pub fn lookup_of<S: Chip>(cx: &mut CxOf<S>, op: LaneOp, of: Sides) -> Option<Lookup>
    requires ready_sides { Ready_ S-Chip.chip cx.old × SidesOk cx.old of }
    ensures { Finds S-Chip.chip cx.old cx.new op of result }
{
    if !lanes::same(op, LaneOp::Each { op: BinOp::Or }) {
        return None;
    }
    if let Some(found) = of_halves(cx, of.lhs, of.rhs) {
        return Some(found);
    }
    of_halves(cx, of.rhs, of.lhs)
}
