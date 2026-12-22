// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A join that tests what each way picked among numbers, in Mid written by hand.

use ids::{Class, FnId, Label};
use machine::Width;
use mid::{Addr, Base, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const PLACE: Reg = Reg { id: 0 };

fn call(f: &mut Func, id: u32) {
    let call = Inst::Call {
        callee: FnId { id },
        args: run::EMPTY,
        results: run::EMPTY,
    };
    build::push(f, call);
}

fn load(f: &mut Func, disp: i32) -> Operand {
    let (base, index) = (Base::Reg { reg: PLACE }, Index::None);
    let (w, dst) = (Width::W64, build::fresh(f, Class::Int));
    let addr = Addr { base, index, disp };
    build::push(f, Inst::Load { w, dst, addr });
    reg(dst)
}

fn asks(cond: Cond, lhs: Operand, number: u64) -> Test {
    let (w, rhs) = (Width::W64, imm(number));
    Test::Int { cond, w, lhs, rhs }
}

/// The way calls, so that it stays a way of its own.
fn write_way(f: &mut Func, block: Label, has_numbers: bool, dst: Reg, to: Label) {
    build::start(f, block);
    call(f, block.id);
    let test = asks(Cond::Ult, load(f, 0), 10);
    let yes = if has_numbers { imm(1) } else { load(f, 8) };
    let no = imm(2);
    build::push(f, Inst::Select { test, dst, yes, no });
    build::end(f, block, Term::Jump { to });
}

fn write_end(f: &mut Func, block: Label) {
    build::start(f, block);
    call(f, block.id);
    let values = run::EMPTY;
    build::end(f, block, Term::Return { values });
}

fn picks(f: &mut Func, has_numbers: bool) {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = run::from(0, 1);
    let picked = build::fresh(f, Class::Int);
    let (entry, join) = (build::label(f), build::label(f));
    let (yes, no) = (build::label(f), build::label(f));
    build::start(f, entry);
    let test = asks(Cond::Ult, reg(PLACE), 4096);
    build::end(f, entry, Term::Branch { test, yes, no });
    write_way(f, yes, has_numbers, picked, join);
    write_way(f, no, has_numbers, picked, join);
    let (yes, no) = (build::label(f), build::label(f));
    build::start(f, join);
    let test = asks(Cond::Eq, reg(picked), 2);
    build::end(f, join, Term::Branch { test, yes, no });
    write_end(f, yes);
    write_end(f, no);
}

fn show(t: &mut Tables, name: &str, has_numbers: bool) {
    picks(t.function, has_numbers);
    let effort = Effort {
        unrolls: false,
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
        x64_select::lane_set(),
    );
    let f = &*t.function;
    let is_select = |inst: &&Inst| matches!(inst, Inst::Select { .. });
    let selects = f.insts[..f.ninsts].iter().filter(is_select).count();
    if let Outcome::Ok = outcome {
        println!("{}: {} selects", name, selects);
    }
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        show(&mut tables.passes, "among numbers", true);
        show(&mut tables.passes, "among words", false);
    }
}
