// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of a pinned struct that isn't `Unpin`.

pub trait Touch {
    fn touch(&pin mut self, count: &mut u8);
    fn peek(&self) -> u8;
}

#[derive(Drop)]
pub struct Counted<F, T> {
    count: u8,
    pin inner: F,
    spare: Option<T>,
}

impl<F: Touch, T> Touch for Counted<F, T> {
    /// Two fields are lent at once.
    fn touch(&pin mut self, _: &mut u8) {
        self.inner.touch(&mut self.count)
    }

    fn peek(&self) -> u8 {
        self.count
    }
}

impl<F: Touch, T: Drop> Counted<F, T> {
    fn bump(&pin mut self) -> u8
        ensures { result ≡ self.new.count }
    {
        self.count = self.count.wrapping_add(1);
        self.count
    }

    fn project(&pin mut self) -> &pin mut F
        ensures { self.new.inner ≡ result.new }
    {
        &pin mut self.inner
    }

    fn shares(&pin mut self) -> bool {
        self.peek() == self.inner.peek()
    }

    fn loops(&pin mut self, new: T) -> Option<T> {
        while self.bump() != 0 {
            if let Some(_) = self.spare {
                return self.spare.take();
            }
            self.inner.touch(&mut self.count);
        }
        self.spare = Some(new);
        None
    }
}

fn nested<F: Touch>(outer: &pin mut Counted<Counted<F, u8>, u8>) {
    let middle = &pin mut outer.inner;
    middle.inner.touch(&mut outer.count);
}

fn of_a_local<F: Touch + Drop>(inner: F, spare: Option<&u8>) -> u8 {
    let mut it = Counted { count: 0, inner, spare };
    it.bump();
    it.count = it.peek();
    it.count
}

#[derive(Drop)]
pub struct Both<'a, F, G> {
    pin first: F,
    out: &'a mut u8,
    pin second: G,
}

impl<F: Touch, G: Touch> Both<'_, F, G> {
    fn touch_both(&pin mut self) {
        self.first.touch(self.out);
        *self.out = 0;
        self.second.touch(self.out);
    }
}

pub trait Finish {
    fn finish(pin self);
}

impl<F: Finish, T: Drop> Finish for Counted<F, T> {
    fn finish(pin self) {
        self.inner.finish()
    }
}

impl<F: Drop, G: Drop> Finish for Both<'_, F, G> {
    fn finish(pin self) {}
}

pub struct Noisy<F: Touch>(pin F, u8);

impl<F: Touch + Drop> Drop for Noisy<F> {
    fn drop(&pin mut self) {
        self.0.touch(&mut self.1)
    }
}
