// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A walk down a tree, whose two arms load from one node.

use crate::lines::{at, branch, give, jump, load, local, open, set, words};
use machine::Width;
use mid::{Cond, Func, Reg, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};

const ROOT: Reg = Reg { id: 0 };

const KEY: Reg = Reg { id: 1 };

/// Goes left or right until a node has no child. With `by_flag`, a flag of the node says which way.
pub fn walk(f: &mut Func, by_flag: bool) {
    let entry = open(f, 2);
    let (node, seen) = (local(f), local(f));
    let (head, left, right, join, exit) = (
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
        build::label(f),
    );
    set(f, node, reg(ROOT));
    jump(f, entry, head);
    build::start(f, head);
    let test = if by_flag {
        load(f, Width::W8, seen, at(node, 0));
        let (cond, w, lhs, rhs) = (Cond::Ne, Width::W8, reg(seen), imm(0));
        Test::Int { cond, w, lhs, rhs }
    } else {
        load(f, Width::W64, seen, at(node, 0));
        words(Cond::Ult, KEY, reg(seen))
    };
    branch(f, head, test, left, right);
    build::start(f, left);
    load(f, Width::W64, node, at(node, 8));
    jump(f, left, join);
    build::start(f, right);
    load(f, Width::W64, node, at(node, 16));
    jump(f, right, join);
    build::start(f, join);
    branch(f, join, words(Cond::Ne, node, imm(0)), head, exit);
    build::start(f, exit);
    give(f, exit, reg(node));
}
