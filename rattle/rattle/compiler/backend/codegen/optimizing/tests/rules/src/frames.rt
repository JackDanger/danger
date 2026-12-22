// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of layout.

use crate::Rule;
use crate::code::Code;
use x64::{Inst, Mem, Op, RBP, RSP, Rm};
use x64_asm::Item;

pub const RULES: [Rule; 3] = [
    (
        "spread",
        "no word is loaded 1024 bytes above one that is stored",
        has_no_clash,
    ),
    (
        "base",
        "a second base reaches the table",
        |it| it.assembled_ops(loads_from_base) > 0,
    ),
    (
        "aimed",
        "the load makes its own address",
        |it| it.pairs(makes_address, syncs) == 0,
    ),
];

fn in_frame(mem: Mem) -> Option<i32> {
    match mem {
        Mem::Base { base, disp } if base.n == RSP.n => Some(disp),
        _ => None,
    }
}

fn has_no_clash(code: &Code) -> bool {
    let (mut loaded, mut stored) = (Vec::new(), Vec::new());
    for item in &code.assembled {
        match *item {
            Item::Inst {
                inst: Inst::Op {
                    op: Op::Mov {
                        src: Rm::Mem { mem },
                        ..
                    },
                    ..
                },
            } => loaded.extend(in_frame(mem)),
            Item::Inst {
                inst: Inst::Op {
                    op: Op::Store { dst, .. },
                    ..
                },
            } => stored.extend(in_frame(dst)),
            _ => {}
        }
    }
    loaded.iter().any(|at| *at >= 1024) && !loaded.iter().any(|at| stored.contains(&(at - 1024)))
}

fn loads_from_base(op: Op) -> bool {
    let (Op::Mov {
        src: Rm::Mem { mem },
        ..
    }
    | Op::Rorx {
        src: Rm::Mem { mem },
        ..
    }) = op
    else {
        return false;
    };
    matches!(mem, Mem::Base { base, .. } if base.n == RBP.n)
}

fn makes_address(inst: Inst) -> bool {
    matches!(inst, Inst::Op { op: Op::Lea { .. }, .. })
}

fn syncs(inst: Inst) -> bool {
    matches!(inst, Inst::Sync { .. })
}
