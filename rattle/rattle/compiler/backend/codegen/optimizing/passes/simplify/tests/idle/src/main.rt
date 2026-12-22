// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The whole pass drops a loop that does nothing and ends, and keeps one that may not end.

use machine::{Size, Width};
use mid::{Cond, Func, Term};
use refusal::Outcome;
use simplify::{Effort, Scratch, drop_idle_loops, simplify};
use write::{
    BOUND, Block, COPY, COUNTER, DOWN, FLAG, NEXT, add, block, branch, copy, imm, jump, on_flag,
    reg, step, write,
};

#[derive(Drop)]
struct Passes {
    function: &'static mut Func,
    spare: &'static mut Func,
    scratch: &'static mut Scratch,
}

impl Passes {
    /// After each pass the function goes straight to its return, or after neither.
    fn expect(&mut self, claim: &str, blocks: &[Block], is_dropped: bool) {
        write(self.function, blocks, FLAG);
        let step = drop_idle_loops(self.function, self.spare, self.scratch);
        let after_step = only_returns(self.function);

        write(self.function, blocks, FLAG);
        let effort = Effort {
            unrolls: true,
            vectorizes: true,
            parts_exits: true,
            unroll_growth: 16000,
        };
        let whole = simplify(
            self.function,
            self.spare,
            zeroed(),
            self.scratch,
            zeroed(),
            effort,
            *zeroed(),
        );
        let after_whole = only_returns(self.function);

        let holds = matches!(step, Outcome::Ok)
            && matches!(whole, Outcome::Ok)
            && after_step == is_dropped
            && after_whole == is_dropped;
        println!("{}: {}", if holds { "ok" } else { "FAILED" }, claim);
        assert!(holds);
    }
}

/// Whether the entry comes to a return by jumps alone.
fn only_returns(f: &Func) -> bool {
    let mut at = 0;
    for _ in 0..f.nblocks {
        match f.blocks[at].term {
            Term::Return { .. } => return true,
            Term::Jump { to } => at = to.id as usize,
            _ => return false,
        }
    }
    false
}

fn main() {
    let mut passes = Passes {
        function: zeroed(),
        spare: zeroed(),
        scratch: zeroed(),
    };
    let test = |cond, w, bound, yes, no| branch(cond, w, reg(COUNTER), bound, yes, no);
    let up = step(COUNTER, 1);

    let counts_up = [block(&[up], test(Cond::Ult, Width::W64, reg(BOUND), 1, 2))];
    passes.expect("a counter goes up", &counts_up, true);
    let down = [block(
        &[step(COUNTER, DOWN)],
        test(Cond::Ugt, Width::W64, imm(0), 1, 2),
    )];
    passes.expect("a counter goes down", &down, true);
    let meets = [block(&[up], test(Cond::Ne, Width::W64, reg(BOUND), 1, 2))];
    passes.expect("a counter meets its bound", &meets, true);
    let narrow = [block(&[up], test(Cond::Ne, Width::W8, reg(BOUND), 1, 2))];
    passes.expect("a narrow counter", &narrow, true);
    let diamond = [
        block(&[copy(COPY, COUNTER)], on_flag(2, 3)),
        block(&[add(Size::S64, NEXT, COPY, 1)], jump(4)),
        block(&[add(Size::S64, NEXT, COUNTER, 1)], jump(4)),
        block(
            &[copy(COUNTER, NEXT)],
            test(Cond::Ult, Width::W64, reg(BOUND), 1, 5),
        ),
    ];
    passes.expect("a counter spans blocks", &diamond, true);

    passes.expect("`loop {}` stays", &[block(&[], jump(1))], false);
    let by_two = [block(
        &[step(COUNTER, 2)],
        test(Cond::Ne, Width::W64, reg(BOUND), 1, 2),
    )];
    passes.expect("a step of 2 with `!=` stays", &by_two, false);
    let to_most = [block(&[up], test(Cond::Ule, Width::W64, imm(u64::MAX), 1, 2))];
    passes.expect("`<= MAX` stays", &to_most, false);
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}
