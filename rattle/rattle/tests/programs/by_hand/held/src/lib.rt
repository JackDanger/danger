// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that owns raw memory.

#![total]

use std::alloc::{allocate_one, deallocate_one};
use std::marker::Owns;
use std::ptr::NonNull;

pub struct Held(NonNull<u64>);

unsafe impl Owns for Held {
    ghost Value = { ℕ };
    ghost decode = { λ _ model. specs.number_of model };
    ghost definition = { specs.definition Self-mir };
}

unsafe impl Send for Held {}

impl Held {
    pub fn new(value: u64) -> Held
        ensures { result ≡ value }
    {
        let place = allocate_one();
        unsafe { *place.as_ptr() = value };
        Held(place)
    }

    pub fn into_inner(self) -> u64
        ensures { result ≡ self }
    {
        let Held(place) = self;
        unsafe {
            let value = *place.as_ptr();
            deallocate_one(place);
            value
        }
    }
}
