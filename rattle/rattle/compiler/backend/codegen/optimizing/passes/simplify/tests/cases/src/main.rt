// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small cases in Mid written by hand, a module for each rule.

mod bases;
mod blanked;
mod capped;
mod arguments;
mod couples;
mod either;
mod extremes;
mod factors;
mod forks;
mod growing;
mod infinite;
mod items;
mod joined;
mod keys;
mod leaps;
mod nests;
mod steady;
mod paces;
mod parts;
mod passing;
mod products;
mod rooms;
mod rows;
mod shifted;
mod short;
mod small;
mod spread;
mod strides;
mod tops;
mod turns;

use mid_func::lanes;
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

/// Whether the pass took the function in the tables.
fn simplified(t: &mut Tables, unrolls: bool) -> bool {
    let effort = Effort {
        unrolls,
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

fn report(name: &str, holds: bool) {
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        extremes::run(&mut tables.passes);
        bases::run(&mut tables.passes);
        tops::run(&mut tables.passes);
        small::run(&mut tables.passes);
        rows::run(&mut tables.passes);
        couples::run(&mut tables.passes);
        products::run(&mut tables.passes);
        factors::run(&mut tables.passes);
        paces::run(&mut tables.passes);
        spread::run(&mut tables.passes);
        rooms::run(&mut tables.passes);
        forks::run(&mut tables.passes);
        growing::run(&mut tables.passes);
        strides::run(&mut tables.passes);
        nests::run(&mut tables.passes);
        items::run(&mut tables.passes);
        turns::run(&mut tables.passes);
        capped::run(&mut tables.passes);
        short::run(&mut tables.passes);
        arguments::run(&mut tables.passes);
        shifted::run(&mut tables.passes);
        parts::run(&mut tables.passes);
        blanked::run(&mut tables.passes);
        keys::run(&mut tables.passes);
        leaps::run(&mut tables.passes);
        steady::run(&mut tables.passes);
        joined::run(&mut tables.passes);
        either::run(&mut tables.passes);
        infinite::run(&mut tables.passes);
        passing::run(&mut tables.passes);
    }
}
