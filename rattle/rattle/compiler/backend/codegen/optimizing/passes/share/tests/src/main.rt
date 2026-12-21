// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions on which sharing has to fire, with no plainer try to fall back on.

mod shapes;
mod told;
mod write;

use equation_func::Tables;
use ids::{At, Run, Signature, Signatures};
use machine::Reg;
use refusal::Outcome;
use shapes::{Dropped, End};
use share::{Options, share_and_check};
use tails::Scratch;
use wide_low::Term;
use wide_x64_low::Func;
use x64::{AluOp, Cond};
use x64_machine::X64;

const RAX: u32 = 0;

const RCX: u32 = 1;

const VIRTUAL: u32 = 40;

#[derive(Drop)]
struct Bench {
    sigs: &'static Signatures,
    before: &'static mut Func,
    after: &'static mut Func,
    whole: &'static mut Func,
    tails: &'static mut Scratch<Cond>,
    equations: &'static mut Tables,
}

impl Bench {
    /// Whether `after` passes, with its tails shared.
    fn shares(&mut self) -> bool {
        self.shares_with(None)
    }

    fn shares_with(&mut self, base: Option<Reg>) -> bool {
        let options = Options {
            shares: true,
            falls_back: false,
            base,
        };
        let outcome = share_and_check::<X64>(
            options,
            self.sigs,
            self.before,
            self.after,
            self.whole,
            self.tails,
            self.equations,
        );
        matches!(outcome, Outcome::Ok)
    }

    fn jumps_to(&self, block: usize) -> Option<u32> {
        match self.after.blocks[block].term {
            Term::Jmp { to } => Some(to.id),
            _ => None,
        }
    }

    fn rows(&self, block: usize) -> u32 {
        self.after.blocks[block].insts.len
    }
}

fn main() {
    let mut b = Bench {
        sigs: signatures(),
        before: zeroed(),
        after: zeroed(),
        whole: zeroed(),
        tails: zeroed(),
        equations: zeroed(),
    };
    shares_tails(&mut b);
    passes_empty_blocks(&mut b);
    refuses(&mut b);
    writes_one_side(&mut b);
    told::ways_must_land(b.after, b.whole);
    told::ways_may_go_on(b.after, b.whole);
    told::a_loop_must_stay(b.after, b.whole);
}

fn shares_tails(b: &mut Bench) {
    for (last, depth, blocks, rows) in [
        (AluOp::Sub, 1, 6, 1),
        (AluOp::And, 1, 5, 4),
        (AluOp::Sub, 3, 5, 4),
    ] {
        shapes::arms(b.before, last, depth);
        shapes::arms(b.after, last, depth);
        let passes = b.shares();
        expect(
            "arms",
            passes && b.after.nblocks == blocks && b.rows(2) == rows,
        );
    }
    for end in [End::Return, End::Branch] {
        shapes::fan(b.before, end);
        shapes::fan(b.after, end);
        let passes = b.shares();
        expect("fan", passes && b.rows(1) == 2 && b.rows(3) == 0);
        expect("rows in order", rows_lie_in_order(b.after));
    }

    shapes::equal_arms(b.before);
    shapes::equal_arms(b.after);
    let passes = b.shares();
    expect("equal arms", passes && b.rows(1) + b.rows(2) == 1);

    shapes::bare_branches(b.before);
    shapes::bare_branches(b.after);
    let passes = b.shares();
    expect("bare branches", passes && b.jumps_to(2).is_none());

    shapes::meets_later(b.before);
    shapes::meets_later(b.after);
    let passes = b.shares();
    expect(
        "meets later",
        passes && b.after.nblocks == 6 && b.rows(2) == 1,
    );

    shapes::like_entry(b.before);
    shapes::like_entry(b.after);
    let passes = b.shares();
    expect(
        "like entry",
        passes && b.after.nblocks == 4 && b.rows(0) == 0,
    );

    shapes::call_or_move(b.before);
    shapes::call_or_move(b.after);
    let passes = b.shares();
    expect("call or move", passes && b.after.nblocks == 3);
}

fn passes_empty_blocks(b: &mut Bench) {
    for (before, around) in [(0, 1), (1, 1), (1, 2), (2, 3), (40, 5)] {
        shapes::into_a_loop(b.before, before, around);
        shapes::into_a_loop(b.after, before, around);
        expect("into a loop", b.shares());
    }
    shapes::into_a_loop(b.before, 1, 1);
    shapes::into_a_loop(b.after, 1, 1);
    let passes = b.shares();
    expect("the loop stays", passes && b.jumps_to(3) == Some(3));

    for count in [1, 15, 40] {
        shapes::past_empty_blocks(b.before, count);
        shapes::past_empty_blocks(b.after, count);
        let passes = b.shares();
        expect("past empty blocks", passes && b.jumps_to(0) != Some(1));
    }
}

fn refuses(b: &mut Bench) {
    shapes::arms(b.before, AluOp::Sub, 1);
    shapes::arms(b.after, AluOp::And, 1);
    expect("another operation is refused", !b.shares());

    shapes::into_a_loop(b.before, 0, 1);
    shapes::past_empty_blocks(b.after, 1);
    expect("another function is refused", !b.shares());

    for (callee, holder, is_kept) in [(1, RCX, false), (2, RCX, true), (2, RAX, false)] {
        shapes::across_a_call(b.before, callee, VIRTUAL);
        shapes::across_a_call(b.after, callee, holder);
        expect("across a call", b.shares() == is_kept);
    }
}

fn writes_one_side(b: &mut Bench) {
    let base = Some(x64::RBP);
    shapes::around_a_call(b.before, Some(VIRTUAL), false);
    for (holder, named, passes) in [
        (Some(VIRTUAL), base, true),
        (Some(VIRTUAL), None, false),
        (None, base, false),
    ] {
        shapes::around_a_call(b.after, holder, true);
        expect("a base", b.shares_with(named) == passes);
    }

    for (is_read, op, passes) in [
        (false, Dropped::Answer, true),
        (true, Dropped::Answer, false),
        (false, Dropped::Sum, false),
    ] {
        shapes::may_be_unused(b.before, Some(op), VIRTUAL, is_read);
        shapes::may_be_unused(b.after, None, RCX, is_read);
        expect("unused", b.shares() == passes);
    }
}

/// Whether each block's rows start where those of the blocks before it have ended, as `shorter`
/// asks.
fn rows_lie_in_order(f: &Func) -> bool {
    let mut end = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        if insts.first < end {
            return false;
        }
        end = insts.first + insts.len;
    }
    true
}

/// Function 0 takes rdi, rsi and a word on the stack, and the others rdi and rsi. All return in
/// rax. Function 2 is written in line.
fn signatures() -> &'static Signatures {
    let sigs: &mut Signatures = zeroed();
    for k in 0..3 {
        sigs.of[k] = Signature {
            params: Run { first: 0, len: 2 },
            results: Run { first: 3, len: 1 },
            in_line: k == 2,
            step: ids::Atomic::None,
        };
    }
    sigs.nats = 4;
    sigs.ats[0] = At::Gpr { n: 7 };
    sigs.ats[1] = At::Gpr { n: 6 };
    sigs.ats[2] = At::Stack { nth: 0 };
    sigs.of[0].params.len = 3;
    sigs
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    assert!(holds);
    println!("ok: {}", claim);
}
