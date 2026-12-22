// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions with a level besides the logic's.

/// The caller picks a property, and its level.
#[total]
fn keep<level l, level m, T>(_about: &T, x: u8) -> u8
where
    l >= m + 1,
    logic l
    ghost holds: { T → ℕ → Type m }
    requires { holds _about.now x }
    ensures { holds _about.now result }
{
    x
}

/// The property is `step`'s precondition.
pub fn apply<level l, level m, F: Fn<m>(u8) -> u8>(step: &F, x: u8) -> u8
where
    l >= m + 1,
    logic l
    requires { F-Fn.pre step.now x }
    ensures { (y : ℕ) × F-Fn.pre step.now y × F-Fn.post step.now y result }
{
    step(keep::<l, m, _>(step, x))
}

pub fn apply_any<level l>(step: &dyn Fn<0>(u8) -> u8, x: u8) -> u8
where
    l >= 1,
    logic l
    requires { dyn-Fn.pre step.now x }
    ensures { (y : ℕ) × dyn-Fn.pre step.now y × dyn-Fn.post step.now y result }
{
    step(keep::<l, 0, _>(&step, x))
}
