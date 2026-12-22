// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Layout, comments, parentheses and the names of binders neither add a goal nor remove one.

pub trait Get {
    ghost gives: { Self → ℕ → Type 0 } = { λ it. (λ (n : ℕ). ⊤) };
    ghost shown: { Self → Option ℕ } = { λ it. None };

    fn get(&self) -> u8
        ensures { (gives self.now) (result + 1) };

    fn show(&self) -> u8
        ensures { elim (shown self.now) [ Some n ↦ result ≡ n | None ↦ ⊤ ] };
}

pub struct One;

impl Get for One {
    fn get(&self) -> u8 {
        1
    }

    fn show(&self) -> u8 {
        1
    }
}

fn ignore<F: Fn(u8) + Drop>(f: F)
    requires {
        -- at any number
        ((n : ℕ) → n < 256 → (F-Fn.pre f n)) × F-Fn.pre f 0
    }
{
}

pub fn with_closure() {
    ignore(|_: u8| {})
}

pub fn passes_on<F: Fn(u8) + Unconditional + Drop>(f: F) {
    ignore(f)
}

fn quiet()
    requires { (⊤) }
    total_if {
        -- always
        ⊤
    }
    panics_only_if { (⊥) }
{
}

#[total]
pub fn also_quiet() {
    quiet()
}

// The rest only start like `⊤`, so each has a goal.

pub trait Count {
    ghost counts: { Self → ℕ → Type 0 } = { λ _ _. Unit {0} × (Bool → ⊤) };

    fn count(&self) -> u8
        ensures { counts self.now result };
}

impl Count for One {
    fn count(&self) -> u8 {
        1
    }
}

pub fn same(n: u8) -> u8
    ensures {
        ⊤ -- and
          × (result ≡ n)
    }
{
    n
}
