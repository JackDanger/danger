// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules of `expand`.

use crate::Rule;
use crate::code::Block;
use x64::Op;

pub const RULES: [Rule; 6] = [
    (
        "stays_long",
        "small numbers take a way of their own",
        |it| it.blocks_that(Block::branches) == 1,
    ),
    (
        "filled",
        "the fill has no loop",
        |it| it.ops_in_loops(|_| true) == 0,
    ),
    (
        "is_remainder",
        "the loop gets no second copy",
        |it| it.blocks_that(Block::branches) <= 2,
    ),
    (
        "is_selected",
        "the arms go by the tests themselves",
        |it| it.ops(selects) == 0,
    ),
    (
        "takes_address",
        "no address is selected",
        |it| it.ops(selects) == 0,
    ),
    (
        "divided_number",
        "a number is divided in one way",
        |it| it.blocks_that(Block::branches) == 0,
    ),
];

fn selects(op: Op) -> bool {
    matches!(op, Op::Cmov { .. })
}
