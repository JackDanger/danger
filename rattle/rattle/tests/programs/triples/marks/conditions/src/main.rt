// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These specs say what no mark can, and each replaces its crate's.

#![total]

trait Size {
    fn size(&self) -> u8;
}

#[derive(Drop)]
struct One;

impl Size for One {
    fn size(&self) -> u8
        spec { λ run. total (λ _ _. no_effects) requires run ensures }
    {
        1
    }
}

fn size_of<T: Size>(it: &T, count: u8) -> u8
    spec {
        λ run. total_if (λ call _ count. bounds-end call × (0 < count))
            (λ call _ count. panics_only_if (bounds-panic call ⊎ (count ≡ 9)))
            requires run ensures
    }
{
    it.size()
}

#[track_caller]
fn positive(number: u8) -> u8
    ensures { result ≡ number }
    spec { λ run. total (λ _ number _. panics_only_if (Lift (number ≡ 0))) requires run ensures }
{
    assert!(number != 0);
    number
}

fn spin()
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
    loop {}
}

fn unless_zero(number: u8)
    ghost least: { ℕ }
    requires { least ≤ number }
    spec { λ run. total_if (λ _ _. Lift (0 < least)) (λ _ _. any_effects) requires run ensures }
{
    if number == 0 {
        spin();
    }
}

struct Countdown {
    left: u8,
}

impl Drop for Countdown {
    fn drop(&mut self)
        spec {
            λ run. total_if (λ _ self. Lift (0 < self.left)) (λ _ _. no_effects) requires run ensures
        }
    {}
}

fn count_down() {
    let _countdown = Countdown { left: 1 };
}

struct Endless;

impl Drop for Endless {
    fn drop(&mut self)
        spec { λ run. partial (λ _ _. any_effects) requires run ensures }
    {
        spin();
    }
}

fn with_io()
    always io { ⊤ }
    spec { λ run. total (λ _. no_effects) requires run ensures }
{}

fn main() -> u8
    ensures { result ≡ 7 }
{
    One.size();
    positive(7)
}
