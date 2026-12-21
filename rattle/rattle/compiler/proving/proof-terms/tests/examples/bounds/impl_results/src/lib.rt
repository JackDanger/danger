// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits whose methods return `impl Trait` or are `async`.

#![dialect(Rust)]

pub trait Next {
    fn next(&mut self) -> Option<u8>;
}

impl Next for u8 {
    fn next(&mut self) -> Option<u8> {
        Some(*self)
    }
}

pub trait Counted {
    fn count(&self) -> u8;

    fn indexes(&self) -> impl Next {
        self.count()
    }

    async fn count_later(&self) -> u8 {
        self.count()
    }
}

impl Counted for u8 {
    fn count(&self) -> u8 {
        *self
    }
}

pub trait Digits {
    fn base(&self) -> u8;

    fn all(&self) -> impl Next;

    fn halves(&self) -> impl Next;

    fn again(&self) -> impl Next;

    fn nonzero(&self) -> impl Next {
        self.base()
    }
}

pub struct Tagged<T>(pub T, pub u8);

impl<T> Digits for Tagged<T> {
    fn base(&self) -> u8 {
        self.1
    }

    fn all(&self) -> impl Next {
        self.base()
    }

    fn halves(&self) -> impl Next {
        let half = |digit: u8| digit / 2;
        half(self.base())
    }

    fn again(&self) -> impl Next {
        self.all()
    }
}

pub fn first<D: Digits>(digits: &D) -> Option<u8> {
    digits.all().next()
}

pub trait Source {
    async fn get(&self) -> u8;

    async fn peek(&self) -> u8;

    fn ready(&self) -> impl Next;
}

impl Source for u8 {
    async fn get(&self) -> u8 {
        *self
    }

    async fn peek(&self) -> u8 {
        0
    }

    fn ready(&self) -> impl Next {
        1u8
    }
}

pub trait Shared {
    fn now(&self) -> u8;

    async fn soon(&self) -> u8;

    async fn later(&self) -> u8;
}

impl<T> Shared for Tagged<T> {
    fn now(&self) -> u8 {
        self.1
    }

    async fn soon(&self) -> u8 {
        self.now()
    }

    async fn later(&self) -> u8 {
        self.soon().await ^ self.now()
    }
}

/// Each of its futures is picked for whatever the inner impl's methods return.
pub struct Wrapper<S>(pub S);

impl<S: Source> Source for Wrapper<S> {
    async fn get(&self) -> u8 {
        self.0.get().await
    }

    async fn peek(&self) -> u8 {
        self.0.peek().await / 2
    }

    fn ready(&self) -> impl Next {
        self.0.ready()
    }
}

pub async fn through<S: Source>(wrapper: &Wrapper<S>) -> u8 {
    wrapper.get().await
}

pub struct Lent<T>(T);

impl<'a> Next for Lent<&'a u8> {
    fn next(&mut self) -> Option<u8> {
        Some(*self.0)
    }
}

pub trait Lends {
    fn lend(&self) -> impl Next;
}

impl Lends for u8 {
    fn lend(&self) -> impl Next {
        Lent(self)
    }
}

pub fn passed_on<L: Lends>(lends: &L) -> impl Next {
    lends.lend()
}

/// The real type borrows, and its impl is reached through the bound's.
pub fn from_a_borrow(byte: &u8) -> Option<u8> {
    passed_on(byte).next()
}
