// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which reloaded lives are saved before calls, and not at each write.

ghost { from Rattle.flat.specs.Internal.Writing.Scan use AreSources, Frees, Keeps };
ghost { from Rattle.flat.specs.Placed use IsPlaced, IsScanned };
ghost { from RattleTables.Table use IsIn };

use crate::allocate::Allocator;
use crate::sweep::Sweeper;
use flat_ir::*;
use limits::MAX_COUNTED_SAVES;

pub fn choose(a: &mut Allocator, s: &mut Sweeper)
    requires { (b : _) × IsScanned b s.old a.old }
    ensures keeps { Keeps s.old s.new }
    ensures placed { (b : _) → IsScanned b s.old a.old → IsPlaced b s.new a.new }
{
    list_sources(a, s);
    free_slots(a, s);
}

fn list_sources(a: &mut Allocator, s: &Sweeper)
    requires { (it : ℕ × ℕ) → IsIn it a.old.reloaded → it.0 < length s.now.lives }
    ensures rest { a.new ≡ record a.old { sources = a.new.sources } }
    ensures lists { AreSources s.now a.old.reloaded a.new.sources (length a.old.reloaded) }
{
    a.sources.clear();
    for index in 0..a.reloaded.len() {
        let own = a.reloaded.item(index).0;
        a.sources.push(s.lives.item(own).slot);
    }
}

fn free_slots(a: &Allocator, s: &mut Sweeper)
    requires { (it : ℕ × ℕ) → IsIn it a.now.reloaded → it.0 < length s.old.lives }
    ensures { Frees s.old s.new }
{
    let mut left = a.calls.len();
    for index in 0..a.reloaded.len() {
        let (own, start) = a.reloaded.item(index);
        left = calls_after(a, left, start);
        let life = s.lives.item(own);
        if life.register < XMM0 && saves(a, left, life.end) < a.survey.weight(own, 0) {
            s.lives.item_mut(own).slot = NONE;
        }
    }
}

/// How many of the first `left` calls come after this position. The last call is first.
#[inline(always)]
fn calls_after(a: &Allocator, mut left: u32, position: u32) -> u32
    requires { left ≤ length a.now.calls }
    ensures { result ≤ length a.now.calls }
{
    while left > 0 && a.calls.item(left - 1).0 <= position {
        left -= 1;
    }
    left
}

/// How often a life that ends here would be saved. Any answer is right, so the sum may wrap.
fn saves(a: &Allocator, left: u32, end: u32) -> u32
    requires { left ≤ length a.now.calls }
{
    let mut sum: u32 = 0;
    for earlier in 0..left.min(MAX_COUNTED_SAVES) {
        let (position, often) = a.calls.item(left - 1 - earlier);
        if position >= end {
            break;
        }
        sum = sum.wrapping_add(a.survey.weight(position, often));
    }
    sum
}
