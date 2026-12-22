// Modified by Anthropic, 2026-12-14

//! The users of a comparison: `setcc`, `cmov` and conditional branches.

ghost { from Rattle.machine.types use Reg, Width };
ghost { use Rattle.mid.specs.Graph as Mid };
ghost { from Rattle.mid.specs.Shape use operand_regs };
ghost { from Rattle.mid.types use Inst as MidInst, Term as MidTerm };
ghost { from Rattle.select_base.specs.Steps use EndsHere };
ghost {
  from Rattle.select_base.specs.Views use Emitted, Fine, OperandOk, RegOk, SameFrame, TestOk, out
};
ghost { from Rattle.wide_low.types use Inst as LowInst, Term };
ghost { from Rattle.wide_x64_low.specs.Low use LowInst as X64Inst };
ghost { from Rattle.x64.types use Cond, Op-Type as Op, Rm };
ghost {
  from Rattle.x64_select.specs.At use Did, EndSelected, LineSelected, Ready as Ready_, choice_now
};
ghost { from Rattle.x64_select.specs.Steps use flag_code, pick_code };
ghost { from Rattle.x64_select.specs.Views use Held, IsWord, Noted };
ghost { from Rattle.x64_select_theory.specs.Lemmas.Operands use set_code };

use crate::compare::{Holds, compare, compare_known, on_one_flag};
use crate::cx;
use crate::cx::Cx;
use crate::ints::{keys, overflow};
use ids::Label;
use machine::{Reg, Size, Width};
use mid::{BLOCKS, Func, INSTS, Inst, Operand, Test};
use mid_func::operand::imm;
use wide_x64_low::Term;
use x64::{AluOp, Cond, Op};
use x64_support::negated;

pub fn setcc(cx: &mut Cx, cond: Cond, reg: Reg)
    requires { Ready_ cx.old }
    ensures { Did cx.old cx.new (flag_code cx.old cond reg) }
{
    cx::materialize(cx, reg, imm(0));
    let dst = cx::rm(reg);
    cx.op(Op::Set { cond, dst });
}

fn setcc_pair(cx: &mut Cx, first: Cond, second: Cond, op: AluOp, dst: Reg)
    requires { Ready_ cx.old }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (g : Reg) × (g.n ≡ (out cx.old).nregs)
              × Emitted cx.old cx.new (
                  flag_code cx.old first dst
                  ++ (flag_code cx.old second g
                      ++ (LowInst.Op (Op.Alu op Width.W32 dst (Rm.Reg g)) ∷ []))))
    }
{
    let other = cx.fresh();
    setcc(cx, first, dst);
    setcc(cx, second, other);
    let w = Width::W32;
    let src = cx::rm(other);
    cx.op(Op::Alu { op, w, dst, src });
}

pub fn set(cx: &mut Cx, test: Test, to: mid::Reg)
    requires { Ready_ cx.old × TestOk cx.old test × RegOk cx.old to }
    ensures { LineSelected cx.old cx.new (MidInst.Set test to) }
{
    let dst = cx.def_gpr(to);
    match compare(cx, on_one_flag(test)) {
        Holds::When { cond } => setcc(cx, cond, dst),
        Holds::OrderedEq => setcc_pair(cx, Cond::E, Cond::Np, AluOp::And, dst),
        Holds::UnorderedOrNe => setcc_pair(cx, Cond::Ne, Cond::P, AluOp::Or, dst),
    }
}

/// A new register that starts as `start` and becomes `other` if either condition holds.
fn pick(cx: &mut Cx, first: Cond, second: Cond, start: Operand, other: Operand) -> Reg
    requires { Ready_ cx.old × OperandOk cx.old start × OperandOk cx.old other }
    ensures {
        Ready_ cx.new
        × SameFrame cx.old cx.new
        × (Fine cx.new
            → Fine cx.old
              × (pre : List X64Inst) × (g : Reg) × (result.n ≡ (out cx.old).nregs)
              × (result.n ≢ g.n)
              × Emitted cx.old cx.new (
                  pre
                  ++ (set_code (choice_now cx.old) result start ++ pick_code first second result g))
              × Held cx.old cx.new pre g other
              × Noted cx.new (operand_regs start)
              × IsWord cx.old start)
    }
{
    let s = Size::S64;
    let dst = cx.fresh();
    let src = cx::rm(cx::in_gpr(cx, other));
    cx::materialize(cx, dst, start);
    let mut cond = first;
    cx.op(Op::Cmov { cond, s, dst, src });
    if second != first {
        cond = second;
        cx.op(Op::Cmov { cond, s, dst, src });
    }
    dst
}

/// How many rows the look for a carried word reads.
const NEAR: u32 = 16;

/// The register to which one of the rows from `first` moves `src`.
fn moved_to(f: &Func, first: u32, end: u32, src: mid::Reg) -> Option<mid::Reg> {
    for at in first..end.min(first.saturating_add(NEAR)) {
        if let Inst::Move { dst, src: from } = f.insts[at as usize % INSTS] {
            if cx::is_reg(from, src) {
                return Some(dst);
            }
        }
    }
    None
}

/// Whether the block starts by moving `carried` to the operand.
fn opens_with(f: &Func, block: Label, carried: mid::Reg, operand: Operand) -> bool {
    let rows = f.blocks[block.id as usize % BLOCKS].insts;
    match moved_to(f, rows.first, rows.first.wrapping_add(rows.len), carried) {
        Some(dst) => cx::is_reg(operand, dst),
        None => false,
    }
}

/// Whether the result is what the operand holds in the next turn of a loop.
fn comes_back(cx: &Cx, to: mid::Reg, operand: Operand) -> bool {
    let block = cx.f.blocks[cx.block.id as usize % BLOCKS];
    let end = block.insts.first.wrapping_add(block.insts.len);
    let Some(carried) = moved_to(cx.f, cx.at, end, to) else {
        return false;
    };
    cx::is_reg(operand, carried)
        || match block.term {
            mid::Term::Jump { to } => opens_with(cx.f, to, carried, operand),
            mid::Term::Branch { yes, no, .. } => {
                opens_with(cx.f, yes, carried, operand) || opens_with(cx.f, no, carried, operand)
            }
            _ => false,
        }
}

/// Either arm is right. Starting from one that ends here lets allocation drop the move, and so
/// does starting from the one that a loop carries.
fn starts_from_yes(cx: &Cx, to: mid::Reg, yes: Operand, no: Operand) -> bool
    requires { Ready_ cx.now × OperandOk cx.now yes × OperandOk cx.now no }
{
    if cx::is_reg(yes, to) {
        return true;
    }
    !cx::outlives(cx, to, yes)
        && (cx::outlives(cx, to, no) || (cx.depth != 0 && comes_back(cx, to, yes)))
}

/// Chooses by the flags of the comparison.
fn select_by_flags(cx: &mut Cx, test: Test, to: mid::Reg, yes: Operand, no: Operand)
    requires {
        Ready_ cx.old
        × TestOk cx.old test
        × RegOk cx.old to
        × OperandOk cx.old yes
        × OperandOk cx.old no
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select test to yes no) }
{
    let from_yes = starts_from_yes(cx, to, yes, no);
    let picked = match compare(cx, on_one_flag(test)) {
        Holds::When { cond } => {
            if from_yes {
                pick(cx, negated(cond), negated(cond), yes, no)
            } else {
                pick(cx, cond, cond, no, yes)
            }
        }
        Holds::OrderedEq => pick(cx, Cond::Ne, Cond::P, yes, no),
        Holds::UnorderedOrNe => pick(cx, Cond::Ne, Cond::P, no, yes),
    };
    cx::move_result(cx, to, picked);
}

pub fn select(cx: &mut Cx, test: Test, to: mid::Reg, yes: Operand, no: Operand)
    requires {
        Ready_ cx.old
        × TestOk cx.old test
        × RegOk cx.old to
        × OperandOk cx.old yes
        × OperandOk cx.old no
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select test to yes no) }
{
    let at = cx.at;
    if let Some(k) = keys::of_select(cx, test, yes, no, at) {
        let dst = cx.def_gpr(to);
        let cond = keys::compare(cx, k);
        return setcc(cx, cond, dst);
    }
    select_words(cx, test, to, yes, no)
}

/// Where one side is the word of an operation whose flags say the test, that operation comes here.
fn select_words(cx: &mut Cx, test: Test, to: mid::Reg, yes: Operand, no: Operand)
    requires {
        Ready_ cx.old
        × TestOk cx.old test
        × RegOk cx.old to
        × OperandOk cx.old yes
        × OperandOk cx.old no
    }
    ensures { LineSelected cx.old cx.new (MidInst.Select test to yes no) }
{
    if let Some(o) = overflow::negation(cx, test, yes) {
        return overflow::magnitude(cx, test, o, to, yes, no);
    }
    if let Some(o) = overflow::of_test(cx, test) {
        if cx::is_reg(yes, o.to) {
            return overflow::select_yes(cx, test, o, to, no);
        }
        if cx::is_reg(no, o.to) {
            return overflow::select_no(cx, test, o, to, yes);
        }
    }
    select_by_flags(cx, test, to, yes, no)
}

/// Goes to `yes` if the compared floats are unordered or not equal.
fn apart(yes: Label, no: Label) -> Term
    ensures { result ≡ Term.JccEither Cond.Ne Cond.P yes no }
{
    Term::JccEither {
        first: Cond::Ne,
        second: Cond::P,
        yes,
        no,
    }
}

pub fn branch(cx: &mut Cx, test: Test, yes: Label, no: Label) -> Term
    requires { Ready_ cx.old × TestOk cx.old test × EndsHere cx.old (MidTerm.Branch test yes no) }
    ensures { EndSelected cx.old cx.new (Mid.branch test yes.id no.id) result }
{
    let found = overflow::of_test(cx, test);
    if let Some(o) = found {
        if !o.stays {
            overflow::renew(cx, o);
            let cond = overflow::when(o);
            return Term::Jcc { cond, yes, no };
        }
    }
    match compare_known(cx, test, found.is_some()) {
        Holds::When { cond } => Term::Jcc { cond, yes, no },
        Holds::OrderedEq => apart(no, yes),
        Holds::UnorderedOrNe => apart(yes, no),
    }
}
