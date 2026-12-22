// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proof, with what was taken for it. Notes go by that, since two entries may have one value.

use super::State;
use antt_values::{Cx, Name, Tm, Val};
use std::cell::Cell;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub struct Proof {
    pub val: Val,
    pub by: By,
}

#[derive(Clone, Copy)]
pub enum By {
    /// it is shown as it reads back
    Value,
    /// by its place among the givens
    Given(usize),
    /// a hypothesis, by its level
    Variable(u32),
    /// by its place in `State::makings`
    Made(usize),
}

impl Proof {
    pub fn plain(val: Val) -> Proof {
        Proof { val, by: By::Value }
    }
}

/// What takes a rule's arguments. Its term is of the context in which the rule was fitted; a [`Making`] has the depth of that beside it.
#[derive(Clone, Copy)]
pub enum Head {
    /// a function; the given that it is, if it is one
    Function(Tm, Option<usize>),
    /// a term under one variable for each argument
    Body(Tm),
}

/// How a proof was made.
pub enum Making {
    /// each argument with its type; the givens that serve besides
    Applied((Head, u32), Vec<(Proof, Val)>, Vec<usize>),
    /// the function whose body, of this type, stands in the context under its binder
    Under(Cx, Name, Proof, Val),
    Field(Proof, Vec<Name>),
    /// a listed constant that closes a premise, and its `Fact::fitted`
    Constant((Tm, u32), Rc<Cell<bool>>),
}

/// Of a given that the list does not have: a field, or a fact that was made forward.
pub struct Beside {
    pub by: By,
    /// the entry of the lemma that made it
    pub made_by: Option<usize>,
    /// one look at it took too long
    pub left_out: Cell<bool>,
}

impl State {
    /// Of a field or a made fact, how it was come by, which holds also once it is no longer at hand.
    pub(super) fn origin(&self, by: By) -> By {
        match by {
            By::Given(k) if k >= self.listed => self.beside[k - self.listed].by,
            _ => by,
        }
    }

    pub(super) fn keep(&mut self, val: Val, making: Making) -> Proof {
        self.makings.push(making);
        let by = By::Made(self.makings.len() - 1);
        Proof { val, by }
    }

    /// The listed terms that stand in the proof, or of which a field or a made fact does; each once. A listed constant in it is marked as having served.
    pub(super) fn used_by(&self, proof: By) -> Vec<usize> {
        let (mut left, mut seen, mut used) = (vec![proof], antt_values::Set::default(), Vec::new());
        while let Some(by) = left.pop() {
            match by {
                By::Given(k) if k >= self.listed => left.push(self.origin(by)),
                By::Given(k) if !used.contains(&k) => used.push(k),
                By::Made(k) if seen.insert(k) => match &self.makings[k] {
                    Making::Applied(head, args, besides) => {
                        if let (Head::Function(_, Some(given)), _) = head {
                            left.push(By::Given(*given));
                        }
                        left.extend(args.iter().map(|it| it.0.by));
                        left.extend(besides.iter().map(|&k| By::Given(k)));
                    }
                    Making::Under(_, _, it, _) | Making::Field(it, _) => left.push(it.by),
                    Making::Constant(_, served) => served.set(true),
                },
                _ => {}
            }
        }
        used
    }
}
