// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each item for tests would change the code that the tests run.

pub trait Limit {
    fn limit(&self) -> u8;
}

pub struct Meter;

impl Limit for Meter {
    fn limit(&self) -> u8 { 1 }
}

#[cfg(test)]
impl Meter {
    fn limit(&self) -> u8 { 2 }
}

pub fn by_method(meter: &Meter) -> u8 { meter.limit() }

mod real {
    pub type Count = u8;

    pub fn now() -> u8 { 1 }
}

use real::*;

#[cfg(test)]
fn now() -> u8 { 2 }

pub fn by_glob() -> u8 { now() }

#[cfg(test)]
type Count = u64;

pub struct ByLayout(Count);

#[cfg(test)]
fn abort() {}

pub fn by_prelude() { abort(); }
