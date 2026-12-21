// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Loops that change the fields of items in place, with the machine's lanes.
use crate::report;
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, LaneOp, Operand, Reg, Term, Test, VectorOp};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::word;

const AT: Reg = Reg { id: 0 };

const LEFT: Reg = Reg { id: 1 };

pub fn field(disp: u32) -> Addr {
    let (base, index) = (Base::Reg { reg: AT }, Index::None);
    let disp = disp as i32;
    Addr { base, index, disp }
}

pub fn apply(f: &mut Func, op: BinOp, s: Size, dst: Reg, rhs: Operand) {
    let lhs = reg(dst);
    let line = Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    };
    build::push(f, line);
}

/// Starts the turn of a loop over items, and returns the head, the turn and the block after.
pub fn open(f: &mut Func) -> [Label; 3] {
    build::clear(f);
    for _ in 0..4 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 4);
    let (entry, head) = (build::label(f), build::label(f));
    let (turn, after) = (build::label(f), build::label(f));
    build::start(f, entry);
    build::end(f, entry, Term::Jump { to: head });

    build::start(f, head);
    let (cond, lhs, rhs) = (Cond::Ne, reg(LEFT), imm(0));
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs,
        rhs,
    };
    let (yes, no) = (turn, after);
    build::end(f, head, Term::Branch { test, yes, no });

    build::start(f, turn);
    [head, turn, after]
}

/// Ends the turn, and starts the block after.
pub fn close(f: &mut Func, blocks: [Label; 3], step: u64) {
    apply(f, BinOp::Add, Size::S64, AT, imm(step));
    apply(f, BinOp::Sub, Size::S64, LEFT, imm(1));
    build::end(f, blocks[1], Term::Jump { to: blocks[0] });
    build::start(f, blocks[2]);
}

pub fn done(f: &mut Func, last: Label) {
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, last, Term::Return { values });
}

/// Each field of each item becomes its operation of itself and a number.
fn changes(f: &mut Func, w: Width, fields: &[BinOp]) {
    let blocks = open(f);
    let first = f.nregs as u32;
    for (k, &op) in fields.iter().enumerate() {
        let (dst, addr) = (
            build::fresh(f, Class::Int),
            field(k as u32 * word::bytes(w)),
        );
        build::push(f, Inst::Load { w, dst, addr });
        let (s, number) = match w {
            Width::W64 => (Size::S64, 0x1_0000_0003),
            _ => (Size::S32, 3),
        };
        apply(f, op, s, dst, imm(number));
    }
    for k in 0..fields.len() as u32 {
        let (addr, src) = (field(k * word::bytes(w)), reg(Reg { id: first + k }));
        build::push(f, Inst::Store { w, addr, src });
    }
    let step = fields.len() as u64 * word::bytes(w) as u64;
    close(f, blocks, step);
    done(f, blocks[2]);
}

pub fn widened(t: &mut Tables) -> bool {
    let effort = Effort {
        unrolls: true,
        vectorizes: true,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        x64_select::lane_set(),
    );
    matches!(outcome, Outcome::Ok)
}

/// Whether some block adds on lanes and moves none.
pub fn adds_in_place(f: &Func) -> bool {
    let mut found = false;
    for b in 0..f.nblocks {
        let (mut adds, mut moves) = (false, false);
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if let Inst::Lanes { op, .. } = f.insts[row as usize] {
                adds |= lanes::same(op, LaneOp::Each { op: BinOp::Add });
                moves |= !matches!(op, LaneOp::Each { .. });
            }
        }
        found |= adds && !moves;
    }
    found
}

pub fn has(f: &Func, wanted: LaneOp) -> bool {
    let rows = f.insts.iter().take(f.ninsts);
    rows.filter(|line| matches!(**line, Inst::Lanes { op, .. } if lanes::same(op, wanted)))
        .count()
        > 0
}

pub fn run(t: &mut Tables) {
    let (add, xor) = (BinOp::Add, BinOp::Xor);
    changes(t.function, Width::W16, &[add, add, add, add]);
    let stay = widened(t) && adds_in_place(t.function);
    report("like fields stay in their items", stay);
    changes(t.function, Width::W16, &[add, add, add, xor]);
    let part = widened(t) && !adds_in_place(t.function);
    report("others are parted", part);

    changes(t.function, Width::W64, &[BinOp::Mul]);
    let halves = LaneOp::Vector {
        op: VectorOp::MulWide,
    };
    let spelled = widened(t) && has(t.function, halves);
    let whole = LaneOp::Each { op: BinOp::Mul };
    report(
        "products of words are spelled",
        spelled && !has(t.function, whole),
    );
}
