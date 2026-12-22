// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method that an impl derives or inherits is unconfined only if it has to be.

pub trait Speak {
    fn speak(&self);

    fn repeat(&self) {
        self.speak();
        self.speak();
    }
}

pub trait Shout: Speak {
    fn shout(&self) {
        self.repeat();
    }
}

pub trait Log {
    #[unconfined]
    fn log(&self) {}
}

pub struct Noisy;

impl Speak for Noisy {
    #[unconfined]
    fn speak(&self) {}
}

impl Shout for Noisy {}

impl Default for Noisy {
    #[unconfined]
    fn default() -> Noisy {
        Noisy
    }
}

impl Drop for Noisy {
    #[total]
    #[unconfined]
    fn drop(&mut self) {}
}

#[derive(Default, Drop)]
pub struct Inner(pub Noisy);

#[total]
#[derive(Drop)]
pub struct Ending(Noisy);

#[total]
#[unconfined]
pub fn keeps_other_marks(_ending: Ending) {}

#[derive(Clone, Drop)]
pub struct Quiet;

impl Speak for Quiet {
    fn speak(&self) {}
}

impl Shout for Quiet {}

impl Log for Quiet {}

pub fn shout<T: Shout>(it: &T) {
    it.shout();
}

pub fn confined() {
    let quiet = Quiet;
    shout(&quiet.clone());
}

#[unconfined]
pub fn unconfined() {
    let inner = Inner::default();
    shout(&inner.0);
    Quiet.log();
}
