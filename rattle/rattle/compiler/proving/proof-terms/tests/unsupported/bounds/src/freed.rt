// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each case reads freed memory. The borrow checker accepts it, so its error is all that stops it, and
//! it must never get a verdict.

pub trait Read {
    fn read(&self) -> u8;
}

impl Read for &u8 {
    fn read(&self) -> u8 {
        **self
    }
}

pub trait Makes {
    type Made;
}

impl<R, F: FnOnce() -> Option<R>> Makes for F {
    type Made = R;
}

/// It takes `M::Made` to outlive whatever `M` does.
pub fn keep<M: Makes + Drop + 'static>(_maker: M, made: M::Made) -> Box<dyn Read + Drop>
where
    M::Made: Read + Drop,
{
    Box::new(made)
}

// Limit: A closure, a function's name or an `impl Trait + 'a` that outlives a borrow in its result.
// Error: outlives a borrow in its type
// Wrong: it reads freed memory
pub mod returned {
    use super::{Makes, keep};

    fn maker<T>() -> impl Makes<Made = T> + Drop + 'static {
        || None
    }

    pub fn case() -> u8 {
        let byte = Box::new(7u8);
        let kept = keep(maker(), &*byte);
        drop(byte);
        kept.read()
    }
}

// Limit: A closure, a function's name or an `impl Trait + 'a` that outlives a borrow in its result.
// Error: outlives a borrow in its type
// Wrong: it reads freed memory
pub mod closure {
    use super::keep;

    pub fn case() -> u8 {
        let byte = Box::new(7u8);
        let kept = keep(|| None, &*byte);
        drop(byte);
        kept.read()
    }
}

// Limit: A closure, a function's name or an `impl Trait + 'a` that outlives a borrow in its result.
// Error: outlives a borrow in its type
// Wrong: it reads freed memory
pub mod name {
    use super::keep;

    fn nothing<T>() -> Option<T> {
        None
    }

    pub fn case() -> u8 {
        let byte = Box::new(7u8);
        let kept = keep(nothing, &*byte);
        drop(byte);
        kept.read()
    }
}
