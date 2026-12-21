// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Counters whose value is the sum of two threads' shares. This file is proved by hand.

use std::marker::{Owns, PhantomData};
use std::sync::atomic::{AtomicU32, Ordering};

/// How much one thread has added to a counter. It exists only in proofs.
pub struct Share {}

unsafe impl Owns for Share {
    ghost Value = { specs.Contribution };
    ghost decode = { λ _. specs.contribution_of };
    ghost definition = { specs.share_definition };
}

unsafe impl Send for Share {}

/// A contract sees the names of its two shares.
pub struct AtomicCounter(AtomicU32);

unsafe impl Owns for AtomicCounter {
    ghost Value = { specs.Names };
    ghost decode = { λ _. specs.names_of };
    ghost definition = { specs.atomic_definition Self-mir };
}

unsafe impl Sync for AtomicCounter {}

impl AtomicCounter {
    #[total]
    pub fn new() -> (AtomicCounter, Share, Share)
        ensures { specs.AreNewShares result.0 result.1 result.2 }
    {
        (AtomicCounter(AtomicU32::new(0)), Share {}, Share {})
    }

    #[total]
    pub fn add_one(&self, share: Share) -> Share
        requires { specs.IsShareOf self.now share × share.count < specs.max_share }
        ensures { result ≡ specs.adding 1 share }
    {
        self.0.fetch_add(1, Ordering::AcqRel);
        share
    }

    #[total]
    pub fn total(self, left: Share, right: Share) -> u32
        requires { self ≡ (left.name, right.name) }
        ensures { result ≡ left.count + right.count }
    {
        let Share {} = left;
        let Share {} = right;
        self.0.into_inner()
    }
}

/// A counter to keep behind a lock. A lock remembers only its content's type, so the names of the shares are
/// in the meaning of `Brand`.
pub struct Tally<Brand> {
    count: u32,
    brand: PhantomData<*mut Brand>,
}

unsafe impl<Brand> Owns for Tally<Brand> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.tally_definition Brand-name };
}

unsafe impl<Brand> Send for Tally<Brand> {}

/// One of the two shares of a `Tally`.
pub struct Part<Brand>(PhantomData<*mut Brand>);

unsafe impl<Brand> Owns for Part<Brand> {
    ghost Value = { specs.Contribution };
    ghost decode = { λ _. specs.contribution_of };
    ghost definition = { specs.part_definition Brand-name };
}

unsafe impl<Brand> Send for Part<Brand> {}

impl<Brand> Tally<Brand> {
    #[total]
    pub fn add_one(&mut self, share: Part<Brand>) -> Part<Brand>
        requires { share.count < specs.max_share }
        ensures { result ≡ specs.adding 1 share }
    {
        self.count += 1;
        share
    }

    #[total]
    pub fn total(self, left: Part<Brand>, right: Part<Brand>) -> u32
        requires { (left.name ≡ 0) × (right.name ≡ 1) }
        ensures { result ≡ left.count + right.count }
    {
        let Part(_) = left;
        let Part(_) = right;
        let Tally { count, brand: _ } = self;
        count
    }
}

/// Its proof makes two shares, and picks a meaning for `()` that has their names.
pub fn count_from_zero() -> u32
    ensures { result ≡ 200 }
    total_if { 2 < this-call.lock_limit }
    panics_only_if { ⊥ }
{
    crate::count_on_two_threads::<()>(Tally { count: 0, brand: PhantomData }, Part(PhantomData), Part(PhantomData))
}
