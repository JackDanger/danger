// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A triple's first argument limits what a call does, though the program may do any IO.

use std::io::{self, Write};

trait Source {
    fn get(&self) -> u8;
}

#[derive(Clone, Copy)]
struct Plain(u8);

impl Source for Plain {
    fn get(&self) -> u8
        spec { λ run. total (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Unit) }
    {
        self.0
    }
}

#[derive(Clone, Copy)]
struct Boxing(u8);

impl Source for Boxing {
    fn get(&self) -> u8
        spec { λ run. partial (λ _ self. any_effects) (λ _ _. Unit) run (λ _ _ _. Unit) }
    {
        *Box::new(self.0)
    }
}

/// With no spec, its drop may do anything.
pub struct Noisy;

impl Drop for Noisy {
    fn drop(&mut self);
}

fn larger(x: u8, y: u8) -> u8
    spec {
        λ run. total (λ _ _ _. no_effects) (λ _ _ _. ⊤) run
            (λ _ x _ result. x ≤ result)
    }
{
    if x < y { y } else { x }
}

/// These three do only what their bounds do.
fn best_of_two<S: Source>(source: &S) -> u8
    spec {
        λ run. total_if (λ this-call source. S-Source.get-total_if this-call source)
            (λ this-call source. S-Source.get-allows this-call source) (λ _ _. ⊤) run
            (λ _ _ _. ⊤)
    }
{
    larger(source.get(), source.get())
}

fn call<F: Fn()>(callback: &F)
    spec {
        λ run. partial (λ this-call callback. F-Fn.call-allows this-call callback tt)
            (λ _ callback. F-Fn.pre callback.now tt) run (λ _ _ _. ⊤)
    }
{
    callback()
}

fn discard<T: Drop>(value: T)
    spec {
        λ run. partial (λ this-call value. T-Drop.drop-allows this-call value) (λ _ _. ⊤) run
            (λ _ _ _. ⊤)
    }
{
}

/// It holds one byte without the heap.
#[derive(Drop)]
struct Small {
    is_full: bool,
    first: u8,
    rest: Vec<u8>,
}

/// It allocates only if it is full.
fn push(small: &mut Small, byte: u8)
    spec {
        λ run. partial (λ _ small _. only_if (Lift (small.old.is_full ≡ true)) any_effects)
            (λ _ _ _. ⊤) run (λ _ _ _ _. ⊤)
    }
{
    if small.is_full {
        small.rest.push(byte);
    } else {
        small.first = byte;
        small.is_full = true;
    }
}

fn quiet(small: &mut Small, least: u8) -> u8
    spec {
        λ run. partial (λ _ _ _. all_but (system_calls ∪ maps_pages))
            (λ _ small _. small.old.is_full ≡ false) run
            (λ _ _ least result. least ≤ result)
    }
{
    push(small, least);
    discard(Plain(1));
    let _name = "quiet";
    call(&|| -> ()
        spec { λ run. total (λ _. no_effects) (λ _. ⊤) run (λ _ _. ⊤) }
    {});
    larger(least, best_of_two(&Plain(7)))
}

#[unconfined]
fn greet(text: &[u8])
    spec { λ run. partial (λ _ text. any_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) }
{
    let _written = io::stdout().write_all(text);
}

#[unconfined]
fn main() -> u8 {
    call(&|| greet("hello\n".as_bytes()));

    let mut small = Small {
        is_full: false,
        first: 0,
        rest: Vec::new(),
    };
    quiet(&mut small, best_of_two(&Boxing(3)))
}
