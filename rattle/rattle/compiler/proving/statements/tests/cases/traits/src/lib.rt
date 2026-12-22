// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits, impls and generic functions, on no other crate.

#![total]

pub trait Score {
    ghost value: { Self → ℕ };
    ghost is_good: { Self → Type 0 } = { λ it. 10 ≤ value it };
    ghost is_small: { (it : Self) → value it ≤ 255 };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

impl Score for bool {
    ghost value = { λ _. 0 };
    ghost is_small = { λ _. specs.zero_is_small };

    fn score(&self) -> u8 {
        0
    }
}

impl<'a, T: Score> Score for &'a T {
    ghost value = { λ it. T-Score.value it.now };
    ghost is_small = { λ it. T-Score.is_small it.now };

    fn score(&self) -> u8 {
        (**self).score()
    }
}

pub trait Step<Input>: Score {
    type Output: Score;

    ghost next: { Self → Input → Self-Output };

    fn step(&mut self, input: Input) -> Self::Output
        ghost limit: { ℕ }
        requires { Self-Score.value self.old < limit }
        ensures { result ≡ next self.old input };
}

impl Step<u8> for bool {
    type Output = bool;

    ghost next = { λ it _. it };

    #[partial]
    fn step(&mut self, input: u8) -> bool {
        *self
    }
}

pub fn best<S: Step<u8>>(state: &mut S, offset: usize) -> u8
    requires small { S-Score.value state.old < 9 }
    ensures { result ≡ S-Output-Score.value (S-Step.next state.old 1) }
    total_if { offset < this-call.lock_limit }
{
    state.step(1).score()
}

pub fn score_of<T: Score>(it: &T) -> u8
    total_if { T-Score.score-total_if this-call it }
    panics_only_if { T-Score.score-allows this-call it panic }
    spec defaults {
        record { ends = λ bounds. (bounds.0).0 it; panics = λ cause. inl (inl (it, cause)) }
    }
{
    it.score()
}

pub fn on_borrowed<'a, S: for<'b> Step<&'b &'a u8, Output = bool>>(state: &mut S) {}

pub fn starred<'a, T>(x: &'a mut T, count: usize) -> T
    ghost model: { specs.Model }
    requires* { specs.owning T-name lifetime-a model x-mir count }
    requires* { specs.owning T-name lifetime-a x-model count-mir 0 }
    ensures* { specs.owning T-name lifetime-a result-model result-mir count }
{
    loop {}
}

pub unsafe fn by_rows<T: Score + 'static>(x: T)
    spec rows { specs.rows_of T-Score-score }
{
}

pub trait Guard {
    ghost debt: { Self → specs.Debt };

    fn is_held(&self) -> bool;
}

#[partial]
pub fn lock<G: Guard>(guard: G) -> G
    spec { λ run. acquiring (λ _ _. futexes) G-Guard.debt (λ _ _. ⊥) run λ _ _ _. ⊤ }
{
    guard
}

#[partial]
pub fn unlock<G: Guard>(guard: &G)
    spec { λ run. releasing (λ _ _. futexes) (λ _ guard. G-Guard.debt guard.now) run }
{
}

pub fn echo(byte: &mut u8) -> bool
    requires { byte.old < 9 }
    requires io { io.old ≡ [] }
    always io { (io.log ≡ io.log) × (length io.old ≤ byte.old) }
    ensures io { result ≡ eqb (length io.new) byte.new }
{
    true
}

fn main() -> u8
    ensures { result ≡ 0 }
    always io { io.old ≡ [] }
    ensures io { (io.log ≡ io.log) × (result < 1) }
{
    0
}
