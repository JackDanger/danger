// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How often lives are written and calls are made. It only guides choices: any numbers are right.

ghost { from Rattle.flat.specs.Internal.Writing.Survey use CanWeigh };
ghost { from RattleLemmas.Quantifiers use All };

use crate::builder::Builder;
use crate::sweep::Sweeper;
use crate::table::Table;
use flat_ir::*;

/// A call that a jump passes over, without leaving its loop, is made once in two to this many turns.
const RARE: u32 = 3;

#[derive(Drop)]
pub struct Survey {
    /// For a life, how often it is written, and at a call's position, how often it is made. It is
    /// empty if there is no call.
    weights: Table<u32>,
    /// Where each label is bound.
    places: Table<u32>,
    /// The calls after this position that no jump passes over so far. The nearest is last.
    calls: Table<u32>,
    /// The loops around the one that is read.
    outer: Table<Inside>,
}

#[derive(Clone, Copy)]
struct Inside {
    end: u32,
    /// How many of the calls come after it.
    calls: u32,
}

impl Survey {
    pub fn new() -> Survey {
        Survey {
            weights: Table::new(),
            places: Table::new(),
            calls: Table::new(),
            outer: Table::new(),
        }
    }

    pub fn run(&mut self, b: &Builder, s: &Sweeper)
        requires { CanWeigh b.now (length s.now.lives) }
    {
        self.weights.clear();
        if !s.calls.is_empty() {
            self.weigh(b, s.lives.len());
        }
    }

    #[inline(always)]
    #[total]
    pub fn weight(&self, index: u32, otherwise: u32) -> u32 {
        self.weights.item_if_any(index, otherwise)
    }

    /// It reads backward, so a label's place is known at each jump ahead to it.
    fn weigh(&mut self, b: &Builder, lives: u32)
        requires { CanWeigh b.now lives }
    {
        self.weights.fill(lives, 0);
        self.places.fill(b.targets.len(), NONE);
        self.calls.clear();
        self.outer.clear();
        let (mut inside, mut weight) = (
            Inside {
                end: NONE,
                calls: 0,
            },
            1,
        );
        for position in (0..b.ops.len()).rev() {
            let op = b.ops.lend(position);
            self.set(position, weight);
            match op.kind {
                Kind::Set => self.add(op.c, weight),
                Kind::Call => {
                    self.set(position, weight >> (op.d % 4));
                    self.calls.push(position);
                }
                Kind::Label => self.places.put(op.c, position),
                Kind::Jump | Kind::Branch => self.pass(inside, self.places.item(op.c)),
                Kind::EndLoop => {
                    self.outer.push(inside);
                    let (end, calls) = (position, self.calls.len());
                    inside = Inside { end, calls };
                    weight = bit(self.outer.len().min(6) * 3);
                }
                Kind::Loop => {
                    self.calls.truncate(inside.calls);
                    inside = self.outer.pop().unwrap();
                    weight = bit(self.outer.len().min(6) * 3);
                }
                _ => {}
            }
        }
    }

    #[inline(always)]
    fn set(&mut self, index: u32, weight: u32)
        requires { index < length self.old.weights }
        ensures count { length self.new.weights ≡ length self.old.weights }
        ensures rest { self.new ≡ record self.old { weights = self.new.weights } }
    {
        self.weights.put(index, weight);
    }

    #[inline(always)]
    fn add(&mut self, life: u32, weight: u32)
        requires { life < length self.old.weights }
        ensures count { length self.new.weights ≡ length self.old.weights }
        ensures rest { self.new ≡ record self.old { weights = self.new.weights } }
    {
        let sum = self.weights.item(life).wrapping_add(weight);
        self.set(life, sum);
    }

    /// A jump that stays in its loop passes over the calls before where it goes.
    #[inline(always)]
    fn pass(&mut self, inside: Inside, to: u32)
        requires { All (λ call. call < length self.old.weights) self.old.calls }
        ensures count { length self.new.weights ≡ length self.old.weights }
        ensures calls { All (λ call. call < length self.old.weights) self.new.calls }
        ensures rest { (self.new.places ≡ self.old.places) × (self.new.outer ≡ self.old.outer) }
    {
        while to < inside.end
            && self.calls.len() > inside.calls
            && let Some(call) = self.calls.pop()
        {
            if call > to {
                self.calls.push(call);
                return;
            }
            let often = self.weights.item(call) >> RARE;
            self.set(call, often);
        }
    }
}
