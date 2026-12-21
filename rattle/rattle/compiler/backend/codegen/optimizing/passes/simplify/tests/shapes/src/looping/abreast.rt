// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Two counters that start and step alike become one. Those that only seem to stay two.
use crate::Run;
use crate::lines::{at, bin, branch, give, jump, load, local, open, set, words};
use ids::FnId;
use machine::{Scale, Size, Width};
use mid::{Addr, BinOp, Cond, Func, Index, Inst, Reg};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::run;

const ONE: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

/// How the second counter differs from the first.
#[derive(Clone, Copy, PartialEq)]
enum Second {
    Alike,
    Later,
    Faster,
    Narrow,
    /// A call writes it.
    Written,
}

fn byte_at(f: &mut Func, base: Reg, index: Reg) -> Reg {
    let dst = local(f);
    let scale = Scale::X1;
    let index = Index::Scaled { reg: index, scale };
    let start = at(base, 0);
    load(f, Width::W8, dst, Addr { index, ..start });
    dst
}

/// Counts how far two rows of bytes agree, each read by a counter of its own.
fn agreed(f: &mut Func, second: Second) {
    let entry = open(f, 2);
    let (x, y) = (local(f), local(f));
    let (head, step, exit) = (build::label(f), build::label(f), build::label(f));
    set(f, x, imm(0));
    set(f, y, imm((second == Second::Later) as u64));
    jump(f, entry, head);
    build::start(f, head);
    let (a, b) = (byte_at(f, ONE, x), byte_at(f, OTHER, y));
    branch(f, head, words(Cond::Eq, a, reg(b)), step, exit);
    build::start(f, step);
    if second == Second::Written {
        let first = f.nresults;
        build::push_result(f, y);
        let call = Inst::Call {
            callee: FnId { id: 1 },
            args: run::EMPTY,
            results: run::from(first, first + 1),
        };
        build::push(f, call);
    }
    bin(f, BinOp::Add, x, reg(x), imm(1));
    let sum = Inst::Bin {
        op: BinOp::Add,
        s: if second == Second::Narrow {
            Size::S32
        } else {
            Size::S64
        },
        dst: y,
        lhs: reg(y),
        rhs: imm(1 + (second == Second::Faster) as u64),
    };
    build::push(f, sum);
    jump(f, step, head);
    build::start(f, exit);
    give(f, exit, reg(x));
}

/// Whether two loads of one block go by one index.
fn shares_index(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let rows = f.blocks[b].insts;
        let mut last = None;
        for row in rows.first..rows.first + rows.len {
            if let Inst::Load { addr, .. } = f.insts[row as usize] {
                if let Index::Scaled { reg, .. } = addr.index {
                    if last == Some(reg.id) {
                        return true;
                    }
                    last = Some(reg.id);
                }
            }
        }
    }
    false
}

pub fn cases(r: &mut Run) {
    let seconds = [
        Second::Alike,
        Second::Later,
        Second::Faster,
        Second::Narrow,
        Second::Written,
    ];
    for second in seconds {
        agreed(&mut r.f, second);
        assert!(shares_index(r.simplified(false)) == (second == Second::Alike));
    }
}
