// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each kind of call, in a function whose spec limits what it does.

use std::sync::{Leveled, Mutex};

static ANSWER: u8 = 42;

/// Neither of these has the goal `-allowed`.
pub fn string_and_static<level l>() -> (&'static str, u8)
    logic l
    spec { λ run. partial (λ _. no_effects) (λ _. ⊤) run (λ _ _. ⊤) }
{
    ("answer", ANSWER)
}

pub fn by_pointer<level l>(step: fn(u8) -> u8, n: u8) -> u8
    logic l
    spec {
        λ run. partial (λ _ step n. the-fn.allows step n) (λ _ step n. the-fn.pre step n) run
            (λ _ _ _ _. ⊤)
    }
{
    step(n)
}

pub fn discard<level l, T: Drop<l>>(value: T)
    logic l
    spec {
        λ run. partial (λ call value. T-Drop.drop-allows call value) (λ _ _. ⊤) run
            (λ _ _ _. ⊤)
    }
{
}

pub trait Quiet<level l> logic l {
    fn get(&self) -> u8
        spec { λ run. partial (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) };
}

#[derive(Clone, Copy)]
pub struct Seven;

impl Quiet for Seven {
    fn get(&self) -> u8 {
        7
    }
}

pub fn by_dyn<level l>(source: &dyn Quiet<l>) -> u8
    logic l
    spec { λ run. partial (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) }
{
    source.get()
}

pub fn makes_dyn() -> u8 {
    by_dyn(&Seven)
}

/// The box is freed too, and that may do anything.
pub fn by_box<level l>(job: Box<dyn FnOnce<l>() + Drop<l> + Unconditional>)
    logic l
    spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) }
{
    job()
}

pub fn under_lock<level l>(count: &Mutex<u8, Leveled>)
    logic l
    spec {
        λ run. partial (λ _ _. panics_only_if (Lift ⊥)) (λ _ _. ⊤) run
            (λ _ _ _. ⊤)
    }
{
    count.lock().unlock();
}
