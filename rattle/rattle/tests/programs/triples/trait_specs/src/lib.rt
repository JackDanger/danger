// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's spec says when its methods end and panic, so generic code needn't ask.

pub trait Scale {
    ghost factor: { Self → ℕ };

    fn get(&self) -> u8
        spec { λ run. total (λ _ _. panics_only_if (Lift ⊥)) (λ _ _. ⊤) run (λ _ self result. result ≡ factor self.now) };

    fn shrink(&self, x: u8) -> u8
        spec {
            λ run. total (λ _ _ _. panics_only_if (Lift ⊥)) (λ _ self _. 0 < factor self.now) run (λ _ _ x result. result ≤ x)
                × partial (λ _ _ _. any_effects) (λ _ _ _. ⊤) run (λ _ self _ _. 0 < factor self.now)
        };

    fn zero(&self) -> u8
        spec { λ run. partial (λ _ _. panics_only_if (Lift ⊥)) (λ _ _. ⊤) run (λ _ _ result. result ≡ 0) }
    {
        0
    }
}

impl Scale for u8 {
    ghost factor = { λ it. it };

    fn get(&self) -> u8 {
        *self
    }

    fn shrink(&self, x: u8) -> u8 {
        if *self == 0 {
            core::process::abort();
        }
        x
    }

    fn zero(&self) -> u8 {
        0
    }
}

pub fn factor_of<S: Scale>(scale: &S) -> u8
    ensures { result ≡ S-Scale.factor scale.now }
    total_if { ⊤ }
    panics_only_if { ⊥ }
{
    scale.get()
}

pub fn checked<S: Scale>(scale: &S) -> u8
    ensures { 0 < S-Scale.factor scale.now }
{
    scale.shrink(1)
}

#[total]
pub fn three() -> u8
    ensures { result ≡ 3 }
{
    let scale: u8 = 3;
    let own = scale.get();
    factor_of(&scale)
}
