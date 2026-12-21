// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A long block with more words than registers.

use crate::Run;
use crate::lines::{at, bin, done, load, local, open, set, store};
use machine::Width;
use mid::{BinOp, Func, Inst, Reg};
use mid_func::operand::{imm, reg};

const FROM: Reg = Reg { id: 0 };

const TO: Reg = Reg { id: 1 };

const WORDS: usize = 30;

/// Mixes each word with the sum of all, or with the next word, and only then stores them.
fn mixes(f: &mut Func, takes_sum: bool) {
    let entry = open(f, 2);
    let (mut words, mut mixed, sum) = ([FROM; WORDS], [FROM; WORDS], local(f));
    set(f, sum, imm(1));
    for k in 0..WORDS {
        words[k] = local(f);
        load(f, Width::W64, words[k], at(FROM, 24 * k as i32));
    }
    for k in 0..WORDS {
        bin(f, BinOp::Mul, sum, reg(sum), reg(words[k]));
    }
    for k in 0..WORDS {
        let other = if takes_sum {
            sum
        } else {
            words[(k + 1) % WORDS]
        };
        mixed[k] = local(f);
        bin(f, BinOp::Xor, mixed[k], reg(words[k]), reg(other));
        bin(f, BinOp::Rol, mixed[k], reg(mixed[k]), imm(k as u64 + 1));
    }
    for k in 0..WORDS {
        bin(f, BinOp::Add, mixed[k], reg(mixed[k]), reg(sum));
        store(f, Width::W64, at(TO, 24 * k as i32), reg(mixed[k]));
    }
    done(f, entry);
}

/// Turns one word that many ways, stores the word, and only then what came of it.
fn turns(f: &mut Func, ways: usize) {
    let entry = open(f, 2);
    let mut turned = [FROM; WORDS];
    for k in 0..ways {
        turned[k] = local(f);
        bin(f, BinOp::Rol, turned[k], reg(FROM), imm(k as u64 + 1));
    }
    store(f, Width::W64, at(TO, -24), reg(FROM));
    for k in 0..ways {
        store(f, Width::W64, at(TO, 24 * k as i32), reg(turned[k]));
    }
    done(f, entry);
}

fn rotations_before_stores(f: &Func) -> usize {
    let mut count = 0;
    for row in 0..f.ninsts {
        match f.insts[row] {
            Inst::Bin { op: BinOp::Rol, .. } => count += 1,
            Inst::Store { .. } => break,
            _ => {}
        }
    }
    count
}

pub fn cases(r: &mut Run) {
    mixes(&mut r.f, true);
    assert!(rotations_before_stores(r.simplified(false)) < WORDS / 2);
    // A line doesn't hold on to a word that few others read.
    mixes(&mut r.f, false);
    assert!(rotations_before_stores(r.simplified(false)) == WORDS);
    // A line that ends no word waits in a shorter block too, where eight are live.
    turns(&mut r.f, 14);
    assert!(rotations_before_stores(r.simplified(false)) <= 8);
    turns(&mut r.f, 6);
    assert!(rotations_before_stores(r.simplified(false)) == 6);
}
