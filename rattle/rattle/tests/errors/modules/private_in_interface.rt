// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Secret;

trait Inner {}

impl Inner for u8 {}

pub struct Holder {
    kept: Secret,
    pub shown: Secret,
}

impl Holder {
    pub fn peek(&self) -> &Secret {
        &self.kept
    }
}

pub type Renamed = Secret;

pub fn promises() -> impl Inner {
    0u8
}

mod passed_on {
    pub fn by_import(secret: &crate::Secret) {}

    pub struct ByResult(pub crate::Secret);
}

pub use passed_on::by_import;

pub fn result() -> Option<passed_on::ByResult> {
    None
}

// These are fine.

pub trait Sealed: Inner {}

impl Sealed for u8 {}

pub fn bounded<T: Inner>() -> impl Sealed {
    0u8
}

pub fn through_a_dyn(sealed: &dyn Sealed) {}

mod kept_in {
    pub fn out_of_reach(secret: &crate::Secret) {}
}

impl Secret {
    pub fn new() -> Secret {
        Secret
    }
}
