// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total recursions through generic code that has the recursive impl only as a supertrait's.

pub trait Step {
    fn step(&self);
}

pub trait Stride: Step {}

pub trait March: Stride {
    fn pace(&self) -> u8;
}

// ---- Through a function

fn stride<S: Stride>(it: &S)
    total_if { S-Step.step-total_if this-call it }
    panics_only_if { S-Step.step-allows this-call it panic }
{
    it.step()
}

impl Step for u8 {
    #[total]
    fn step(&self) {
        if *self > 0 {
            stride(&(*self - 1))
        }
    }
}

impl Stride for u8 {}

// ---- Two traits down, past one that has a method

fn march<S: March>(it: &S)
    total_if { S-Step.step-total_if this-call it × S-March.pace-total_if this-call it }
    panics_only_if { S-Step.step-allows this-call it panic ⊎ S-March.pace-allows this-call it panic }
{
    it.pace();
    it.step()
}

impl Step for u16 {
    #[total]
    fn step(&self) {
        if *self > 0 {
            march(&(*self - 1))
        }
    }
}

impl Stride for u16 {}

impl March for u16 {
    #[total]
    fn pace(&self) -> u8 {
        1
    }
}

// ---- Through a subtrait's generic impl

#[derive(Clone, Copy)]
pub struct Wrapped<S> {
    pub inner: S,
}

impl<S: Step> Step for Wrapped<S> {
    fn step(&self)
        total_if { S-Step.step-total_if this-call (record { now = self.now.inner }) }
        panics_only_if { S-Step.step-allows this-call (record { now = self.now.inner }) panic }
    {
        self.inner.step()
    }
}

impl<S: Stride> Stride for Wrapped<S> {}

impl Step for u32 {
    #[total]
    fn step(&self) {
        if *self > 0 {
            stride(&Wrapped { inner: *self - 1 })
        }
    }
}

impl Stride for u32 {}
