// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each `spec` here names its function's other clauses. `marked` has seven of them again, with marks.

mod marked;

trait Weigh {
    fn weight(&self) -> u8;
}

#[derive(Drop)]
struct Stone(u8);

impl Weigh for Stone {
    fn weight(&self) -> u8
        spec {
            λ run. total_if (λ call _. bounds-end call) (λ call _. panics_only_if (bounds-panic call))
                requires run ensures
        }
    {
        self.0
    }
}

struct Sack<T: Drop>(T);

impl<T: Drop> Drop for Sack<T> {
    fn drop(&mut self)
        spec {
            λ run. total_if (λ call _. bounds-end call)
                (λ call _. panics_only_if (bounds-panic call)) requires run ensures
        }
    {
        let _inside = &self.0;
    }
}

/// Its drop doesn't assume `Weigh`.
struct Load<T: Drop + Weigh>(T);

impl<T: Drop + Weigh> Drop for Load<T> {
    fn drop(&mut self)
        spec {
            λ run. total_if (λ call _. bounds-end call)
                (λ call _. panics_only_if (bounds-panic call)) requires run ensures
        }
    {}
}

trait Measure {
    fn measure<W: Weigh>(&self, it: &W) -> u8;
}

struct Scale;

impl Measure for Scale {
    fn measure<W: Weigh>(&self, it: &W) -> u8
        spec {
            λ run. total_if (λ call _ _. bounds-end call)
                (λ call _ _. panics_only_if (bounds-panic call)) requires run ensures
        }
    {
        weigh(it)
    }
}

#[total]
fn measure_by<M: Measure>(by: &M) -> u8 {
    by.measure(&Sack(Stone(2)).0)
}

#[total]
fn measure(scale: &Scale) -> u8 {
    measure_by(scale)
}

fn half(number: u8) -> u8
    requires { 0 < number }
    ensures { result ≡ number / 2 }
    ensures is_less { result < number }
    spec {
        λ run. total_if (λ call _. bounds-end call) (λ call _. panics_only_if (bounds-panic call))
            requires run ensures
    }
{
    number / 2
}

fn weigh<W: Weigh>(it: &W) -> u8
    spec {
        λ run. total_if (λ call _. bounds-end call) (λ call _. panics_only_if (bounds-panic call))
            requires run ensures
    }
{
    it.weight()
}

fn wait_for<W: Weigh>(it: &W)
    spec { λ run. partial (λ call _. panics_only_if (bounds-panic call)) requires run ensures }
{
    while it.weight() == 0 {}
}

fn anything(number: u8) -> u8
    spec { λ run. partial (λ _ _. any_effects) requires run ensures }
{
    assert!(number != 0);
    number
}

fn keep(number: u8) -> u8
    ghost bound: { ℕ }
    requires { number < bound }
    ensures { result < bound }
    spec {
        λ run. total_if (λ call _. bounds-end call) (λ call _. panics_only_if (bounds-panic call))
            requires run ensures
    }
{
    number
}

fn quiet(number: u8) -> u8
    ensures { result ≡ number }
    spec { λ run. partial (λ _ _. no_effects) requires run ensures }
{
    number
}

fn unless_zero(number: u8) -> u8
    ensures { result ≡ number }
    spec {
        λ run. total_if (λ _ number. Lift (0 < number)) (λ _ _. any_effects) requires run ensures
    }
{
    if number == 0 {
        wait_for(&Stone(0));
    }
    number
}

fn ends() -> u8
    total_if { ⊤ }
{
    unless_zero(1)
}

#[total]
fn both() -> u8
    ensures { result ≡ 42 }
{
    weigh(&Stone(1));
    half(84)
}

fn main() -> u8
    ensures { result ≡ 42 }
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
    anything(1);
    unless_zero(quiet(both()))
}
