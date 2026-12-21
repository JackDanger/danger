// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has to stay in a register, where some value can't.

mod shapes;
mod write;

use register_alloc::{Choices, Scratch, allocate};
use equation_func::Tables;
use ids::{At, Run, Signature, Signatures};
use low_func::target::{Fold, Machine};
use refusal::Outcome;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64_machine::X64;

#[derive(Drop)]
struct Bench {
    sigs: &'static Signatures,
    before: &'static mut Func,
    spare: &'static mut Func,
    after: &'static mut Func,
    scratch: &'static mut Scratch,
    equations: &'static mut Tables,
}

impl Bench {
    fn allocates(&mut self) -> bool {
        let choices = Choices {
            splits: true,
            spared: 1 << x64::R14.n | 1 << x64::R15.n,
            base: 0,
        };
        let outcome = allocate::<X64>(
            self.before,
            self.sigs,
            choices,
            &[],
            self.spare,
            self.after,
            self.scratch,
        );
        matches!(outcome, Outcome::Ok)
    }

    fn passes_check(&mut self) -> bool {
        check_alloc::holds::<X64>(self.before, self.after, self.sigs, None, self.equations)
    }

    fn moves(&self, block: u32) -> usize {
        let insts = self.after.blocks[block as usize].insts;
        let mut count = 0;
        for k in insts.first..insts.first + insts.len {
            if let Inst::Move { dst, src } = self.after.insts[k as usize] {
                count += !is_same(dst, src) as usize;
            }
        }
        count
    }

    /// How many lines of the block read or write a spill slot.
    fn spills(&self, block: u32) -> usize {
        let insts = self.after.blocks[block as usize].insts;
        let mut count = 0;
        for k in insts.first..insts.first + insts.len {
            count += names_slot(self.after.insts[k as usize]) as usize;
        }
        count
    }
}

fn is_same(dst: Loc, src: Loc) -> bool {
    matches!((dst, src), (Loc::Gpr { reg: a }, Loc::Gpr { reg: b }) if a.n == b.n)
}

fn is_slot(loc: Loc) -> bool {
    matches!(loc, Loc::Gpr { reg } if reg.n >= FIRST_VIRTUAL)
}

fn names_slot(inst: Inst) -> bool {
    match inst {
        Inst::Move { dst, src } => is_slot(dst) || is_slot(src),
        Inst::Op { op } => match X64::fold(op) {
            Fold::Read { loc } | Fold::Written { loc } => is_slot(loc),
            Fold::None => false,
        },
        _ => false,
    }
}

fn main() {
    let mut b = Bench {
        sigs: signatures(),
        before: zeroed(),
        spare: zeroed(),
        after: zeroed(),
        scratch: zeroed(),
        equations: zeroed(),
    };
    shapes::many_arms(b.before);
    expect("a loop with many arms is allocated", b.allocates());
    expect("its head spills nothing", b.spills(shapes::HEAD) == 0);

    shapes::call_in_one_arm(b.before);
    expect("a call in one arm is allocated", b.allocates());
    expect("its arguments stay where they came", b.moves(0) == 0);

    shapes::slow_way(b.before);
    expect("a slow way with two doors is allocated", b.allocates());
    let before: usize = (0..shapes::SLOW).map(|block| b.spills(block)).sum();
    expect("only it spills", before == 0);

    shapes::call_then_loop(b.before);
    expect("an arm that calls and loops is allocated", b.allocates());
    expect("it is not rare", b.after.blocks[1].depth == 1);

    for (claim, tag, calls_first, work, depth) in [
        ("a call for a tag of 1 is not rare", 1, false, 1, 3),
        ("one for another tag is", 2, false, 1, 2),
        ("and so is one after a call", 1, true, 1, 2),
        ("and one beside a way that works", 1, false, 3, 2),
    ] {
        shapes::call_for_tag(b.before, tag, calls_first, work);
        expect(claim, b.allocates() && b.after.blocks[2].depth == depth);
    }

    shapes::set_on_one_way(b.before);
    expect(
        "a value that one way leaves unset is allocated",
        b.allocates(),
    );
    expect("the check accepts it", b.passes_check());
}

/// Both functions take rdi and rsi, and return in rax.
fn signatures() -> &'static Signatures {
    let sigs: &mut Signatures = zeroed();
    for k in 0..2 {
        sigs.of[k] = Signature {
            params: Run { first: 0, len: 2 },
            results: Run { first: 2, len: 1 },
            in_line: false,
            step: ids::Atomic::None,
        };
    }
    sigs.nats = 3;
    sigs.ats[0] = At::Gpr { n: 7 };
    sigs.ats[1] = At::Gpr { n: 6 };
    sigs.ats[2] = At::Gpr { n: 0 };
    sigs
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
