// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method of a trait's impl can't always call itself.

trait Scale {
    fn stretch(self) -> Self;
    fn shrink(&self) -> u8;
    fn repeat<T>(&self, value: T) -> T;
}

impl Scale for f64 {
    fn stretch(self) -> f64 {
        f64::stretch(self)
    }

    fn shrink(&self) -> u8 {
        let rest = (*self).shrink();
        rest / 2
    }

    fn repeat<T>(&self, value: T) -> T {
        <f64 as Scale>::repeat::<T>(self, value)
    }
}

// The rest has no error.

impl Scale for u8 {
    fn stretch(self) -> u8 {
        if self == 0 { 1 } else { (self / 2).stretch() }
    }

    fn shrink(&self) -> u8 {
        1.0f64.shrink()
    }

    fn repeat<T>(&self, value: T) -> T {
        self.shrink();
        value
    }
}

struct Wrap<S>(S);

impl<S> Wrap<S> {
    fn stretch(self) -> Self {
        self
    }
}

impl<S: Scale> Scale for Wrap<S> {
    fn stretch(self) -> Self {
        Wrap::stretch(self)
    }

    fn shrink(&self) -> u8 {
        let _later = || self.shrink();
        self.0.shrink()
    }

    fn repeat<T>(&self, value: T) -> T {
        self.0.repeat(value)
    }
}

fn endless() -> u8 {
    endless()
}
