// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that are copied through a join, in Mid written by hand.

use ids::{Class, FnId, Label};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Cond, Func, Index, Inst, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const PLACE: Reg = Reg { id: 0 };

/// How a way into the join comes by its words.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    Loads,
    Numbers,
    Computes,
    LoadsAfterCall,
}

fn at(disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg: PLACE }, Index::None);
    Addr { base, index, disp }
}

fn call(f: &mut Func, id: u32) {
    let call = Inst::Call {
        callee: FnId { id },
        args: run::EMPTY,
        results: run::EMPTY,
    };
    build::push(f, call);
}

fn line(way: Way, dst: Reg, disp: i32) -> Inst {
    match way {
        Way::Loads | Way::LoadsAfterCall => Inst::Load {
            w: Width::W64,
            dst,
            addr: at(disp),
        },
        Way::Numbers => Inst::Move { dst, src: imm(0) },
        Way::Computes => Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            dst,
            lhs: reg(PLACE),
            rhs: imm(disp as u64),
        },
    }
}

fn write_way(f: &mut Func, block: Label, way: Way, words: [Reg; 2], from: i32, to: Label) {
    build::start(f, block);
    if way == Way::LoadsAfterCall {
        call(f, from as u32);
    } else {
        let (w, addr, src) = (Width::W64, at(from + 64), imm(from as u64));
        build::push(f, Inst::Store { w, addr, src });
    }
    build::push(f, line(way, words[0], from));
    build::push(f, line(way, words[1], from + 8));
    call(f, from as u32);
    build::end(f, block, Term::Jump { to });
}

/// One way loads the words. After the join they are stored, and the first may be returned.
fn copies(f: &mut Func, other: Way, returns: bool) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    let words = [build::fresh(f, Class::Int), build::fresh(f, Class::Int)];
    let (entry, after) = (build::label(f), build::label(f));
    let (yes, no) = (build::label(f), build::label(f));
    build::start(f, entry);
    let test = Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: reg(PLACE),
        rhs: imm(4096),
    };
    build::end(f, entry, Term::Branch { test, yes, no });
    write_way(f, yes, Way::Loads, words, 16, after);
    write_way(f, no, other, words, 32, after);
    build::start(f, after);
    call(f, 1);
    for k in 0..2 {
        let (w, addr, src) = (Width::W64, at(8 * k as i32), reg(words[k]));
        build::push(f, Inst::Store { w, addr, src });
    }
    build::push_operand(f, reg(words[0]));
    let values = run::from(0, returns as usize);
    build::end(f, after, Term::Return { values });
}

/// How many lines will load two words at once, if every step passed its check.
fn wide_loads(t: &mut Tables) -> Option<u32> {
    let effort = Effort {
        unrolls: false,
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
    let f = &*t.function;
    let mut count = 0;
    for row in 0..f.ninsts {
        if let Inst::Load { dst, .. } = f.insts[row] {
            count += (f.classes[dst.id as usize] == Class::Low) as u32;
        }
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, other: Way, returns: bool, wanted: u32) {
    copies(t.function, other, returns);
    let holds = wide_loads(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(
            t,
            "words loaded on both ways go as one",
            Way::Loads,
            false,
            2,
        );
        case(t, "a way may bring numbers", Way::Numbers, false, 1);
        case(
            t,
            "a way that computes keeps them apart",
            Way::Computes,
            false,
            0,
        );
        case(
            t,
            "a word that is returned keeps them apart",
            Way::Loads,
            true,
            0,
        );
        case(
            t,
            "words loaded just after a call stay apart",
            Way::LoadsAfterCall,
            false,
            0,
        );
    }
}
