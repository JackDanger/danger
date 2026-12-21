// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Stores of words that may hold anything, in Mid written by hand.

use ids::{Class, FnId};
use machine::Width;
use mid::{Addr, Base, Func, Index, Inst, Reg, Term};
use mid_func::build;
use mid_func::operand::reg;
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};
use support::run;

const TO: Reg = Reg { id: 0 };

const OTHER: Reg = Reg { id: 1 };

#[derive(Clone, Copy, PartialEq, Eq)]
enum Between {
    StoreBeside,
    StoreOver,
    Call,
    /// Nothing, and the word is its own address.
    OwnAddress,
}

fn at(reg: Reg, disp: i32) -> Addr {
    let (base, index) = (Base::Reg { reg }, Index::None);
    Addr { base, index, disp }
}

fn store(f: &mut Func, addr: Addr, word: Reg) {
    let (w, src) = (Width::W64, reg(word));
    build::push(f, Inst::Store { w, addr, src });
}

/// Returns a word that it loads just before the last store, so that no earlier store can go.
fn stores_blank(f: &mut Func, between: Between) {
    build::clear(f);
    for _parameter in 0..2 {
        let param = build::fresh(f, Class::Int);
        build::push_result(f, param);
    }
    f.params = run::from(0, 2);
    let entry = build::label(f);
    build::start(f, entry);
    let (blank, seen) = (build::fresh(f, Class::Int), build::fresh(f, Class::Int));
    build::push(f, Inst::Havoc { dst: blank });
    let mut to = at(TO, 8);
    match between {
        Between::StoreBeside => store(f, at(TO, 0), OTHER),
        Between::StoreOver => store(f, to, OTHER),
        Between::Call => {
            let (args, results) = (run::EMPTY, run::EMPTY);
            let callee = FnId { id: 1 };
            let call = Inst::Call {
                callee,
                args,
                results,
            };
            build::push(f, call);
        }
        Between::OwnAddress => to = at(blank, 0),
    }
    let (w, dst, addr) = (Width::W64, seen, at(OTHER, 0));
    build::push(f, Inst::Load { w, dst, addr });
    store(f, to, blank);
    build::push_operand(f, reg(seen));
    let values = run::from(0, 1);
    build::end(f, entry, Term::Return { values });
}

/// How many stores are left, if every step passed its check.
fn stores(t: &mut Tables) -> Option<u32> {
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
        count += matches!(f.insts[row], Inst::Store { .. }) as u32;
    }
    matches!(outcome, Outcome::Ok).then_some(count)
}

fn case(t: &mut Tables, name: &str, between: Between, wanted: u32) {
    stores_blank(t.function, between);
    let holds = stores(t) == Some(wanted);
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        case(
            t,
            "it goes after a store beside it",
            Between::StoreBeside,
            1,
        );
        case(
            t,
            "it stays after a store to its bytes",
            Between::StoreOver,
            2,
        );
        case(t, "it stays after a call", Between::Call, 1);
        case(t, "it stays at its own address", Between::OwnAddress, 1);
    }
}
