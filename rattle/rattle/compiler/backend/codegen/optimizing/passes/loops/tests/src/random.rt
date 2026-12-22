// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random small functions. The check has to take each loop that the search finds.

use crate::{Pass, expect};
use machine::{Size, Width};
use mid::{Cond, Inst, Term};
use write::{
    BOUND, Block, COPY, COUNTER, DOWN, FLAG, NEXT, add, block, branch, copy, imm, jump, on_flag,
    reg, step, switch,
};

const FUNCTIONS: u32 = 300_000;

#[derive(Drop)]
struct Random {
    state: u64,
}

impl Random {
    fn below(&mut self, limit: u32) -> u32 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state % limit as u64) as u32
    }

    fn line(&mut self) -> Inst {
        match self.below(8) {
            0 => step(COUNTER, 1),
            1 => step(COUNTER, DOWN),
            2 => step(BOUND, DOWN),
            3 => copy(COPY, COUNTER),
            4 => add(Size::S64, NEXT, COPY, 1),
            5 => add(Size::S32, NEXT, COUNTER, 1),
            6 => copy(COUNTER, NEXT),
            _ => Inst::Nop,
        }
    }

    fn end(&mut self, blocks: u32) -> Term {
        let (yes, no) = (1 + self.below(blocks + 1), 1 + self.below(blocks + 1));
        let cond = [Cond::Ne, Cond::Eq, Cond::Ult, Cond::Sge, Cond::Ugt][self.below(5) as usize];
        let w = [Width::W8, Width::W32, Width::W64][self.below(3) as usize];
        match self.below(8) {
            0 | 1 => jump(yes),
            2 | 3 => on_flag(yes, no),
            4 => branch(cond, w, reg(COUNTER), imm(5), yes, no),
            _ => branch(cond, w, reg(COUNTER), reg(BOUND), yes, no),
        }
    }

    fn blocks(&mut self) -> Vec<Block> {
        let count = 2 + self.below(6);
        let mut blocks = Vec::new();
        for index in 0..count {
            let mut lines = Vec::new();
            for _ in 0..self.below(3) {
                lines.push(self.line());
            }
            let end = if index == 0 && self.below(8) == 0 {
                switch(1 + self.below(count + 1))
            } else {
                self.end(count)
            };
            blocks.push(block(&lines, end));
        }
        blocks
    }
}

pub fn run(pass: &mut Pass) {
    let mut random = Random { state: 1 };
    let mut found = 0;
    for _ in 0..FUNCTIONS {
        let blocks = random.blocks();
        if pass.run(&blocks, FLAG) {
            found += 1;
        }
    }
    println!("found {} of {}", found, FUNCTIONS);
    expect("the search finds loops in random functions", found > 1000);
}
