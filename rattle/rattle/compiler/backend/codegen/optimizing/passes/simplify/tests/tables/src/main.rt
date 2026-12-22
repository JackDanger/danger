// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Counts of keys whose address lies in memory, in Mid written by hand.

use ids::Class;
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::{imm, reg};
use mid_func::{build, lanes};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

const LISTS: Reg = Reg { id: 0 };

const TURNS: Reg = Reg { id: 1 };

const TABLE: Reg = Reg { id: 2 };

fn at(base: Reg, index: Index, disp: i32) -> Addr {
    let base = Base::Reg { reg: base };
    Addr { base, index, disp }
}

fn load(f: &mut Func, w: Width, addr: Addr) -> Reg {
    let dst = build::fresh(f, Class::Int);
    build::push(f, Inst::Load { w, dst, addr });
    dst
}

fn add(f: &mut Func, dst: Reg, lhs: Reg, rhs: Operand) {
    let (op, s, lhs) = (BinOp::Add, Size::S64, reg(lhs));
    build::push(
        f,
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        },
    );
}

/// Counts how often each key of this width comes. With `cuts`, small keys lose their upper bits.
fn counts(f: &mut Func, key: Width, cuts: bool) {
    build::clear(f);
    for _ in 0..3 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = support::run::from(0, 3);
    let (entry, turn, after) = (build::label(f), build::label(f), build::label(f));
    let (nth, more) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    build::start(f, entry);
    let (dst, src) = (nth, imm(0));
    build::push(f, Inst::Move { dst, src });
    let head = build::label(f);
    build::end(f, entry, Term::Jump { to: head });
    build::start(f, head);
    let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(nth), reg(TURNS));
    let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, turn, after);
    build::end(f, head, Term::Branch { test, yes, no });

    let (first, trap) = (turn, build::label(f));
    build::start(f, trap);
    build::end(f, trap, Term::Stuck);
    build::start(f, first);
    let (len, turn) = (load(f, w, at(LISTS, Index::None, 8)), build::label(f));
    let (rhs, yes, no) = (reg(len), turn, trap);
    let test = Test::Int { cond, w, lhs, rhs };
    build::end(f, first, Term::Branch { test, yes, no });
    build::start(f, turn);
    let keys = load(f, Width::W64, at(LISTS, Index::None, 0));
    let scale = Scale::X8;
    let found = load(f, key, at(keys, Index::Scaled { reg: nth, scale }, 0));
    let mut last = turn;
    if cuts {
        let (arm, join) = (build::label(f), build::label(f));
        let (cond, w, lhs, rhs) = (Cond::Ult, Width::W64, reg(found), reg(TURNS));
        let (test, yes, no) = (Test::Int { cond, w, lhs, rhs }, arm, join);
        build::end(f, turn, Term::Branch { test, yes, no });
        build::start(f, arm);
        let (op, s, dst, rhs) = (BinOp::And, Size::S64, found, imm(0xff));
        build::push(
            f,
            Inst::Bin {
                op,
                s,
                dst,
                lhs,
                rhs,
            },
        );
        build::end(f, arm, Term::Jump { to: join });
        build::start(f, join);
        last = join;
    }
    let addr = at(TABLE, Index::Scaled { reg: found, scale }, 0);
    let was = load(f, Width::W64, addr);
    add(f, more, was, imm(1));
    let (w, src) = (Width::W64, reg(more));
    build::push(f, Inst::Store { w, addr, src });
    add(f, nth, nth, imm(1));
    build::end(f, last, Term::Jump { to: head });

    build::start(f, after);
    let values = support::run::from(f.noperands, f.noperands);
    build::end(f, after, Term::Return { values });
}

fn simplifies(t: &mut Tables) -> bool {
    let effort = Effort {
        unrolls: true,
        vectorizes: false,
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
        lanes::NONE,
    );
    matches!(outcome, Outcome::Ok)
}

/// Whether a block loads a key and a count, stores, and loads no field: no test lies between.
fn counts_alone(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        let (mut loads, mut stores, mut fields) = (0, false, false);
        for row in insts.first..insts.first + insts.len {
            match f.insts[row as usize] {
                Inst::Load { addr, .. } => {
                    loads += 1;
                    fields |= matches!(addr.base, Base::Reg { reg } if is_param(f, reg));
                }
                Inst::Store { .. } => stores = true,
                _ => {}
            }
        }
        if loads >= 2 && stores && !fields {
            return true;
        }
    }
    false
}

fn is_param(f: &Func, r: Reg) -> bool {
    f.results[f.params.first as usize].id == r.id
}

fn case(t: &mut Tables, name: &str, key: Width, cuts: bool, wanted: bool) {
    counts(t.function, key, cuts);
    let holds = simplifies(t) && counts_alone(t.function) == wanted;
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(t, "a table of bytes is tested once", Width::W8, false, true);
        case(t, "one of 16 bits too", Width::W16, false, true);
        case(t, "one of words is not", Width::W64, false, false);
        case(t, "nor one cut on one way", Width::W64, true, false);
    }
}
