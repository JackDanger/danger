// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Formatting by a function, and into any writer.

use crate::fmt::pieces::Takes;
use crate::fmt::{Debug, Display, Formatter, Result, Write};

/// Like `write_fmt`, it takes more than an `Arguments`.
#[partial]
pub fn write<'a, A: Drop>(mut out: &'a mut dyn Write, arguments: A) -> Result
where
    &'a mut dyn Write: Takes<A>,
{
    <&'a mut dyn Write as Takes<A>>::write_pieces(&arguments, &mut Formatter::plain(&mut out))
}

/// A value that a function shows.
#[derive(Clone, Copy, Drop)]
pub struct FromFn<F>(F);

pub fn from_fn<F: Fn(&mut Formatter<'_>) -> Result>(function: F) -> FromFn<F> {
    FromFn(function)
}

impl<F: Fn(&mut Formatter<'_>) -> Result + Unconditional> Display for FromFn<F> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        (self.0)(f)
    }
}

impl<F: Fn(&mut Formatter<'_>) -> Result + Unconditional> Debug for FromFn<F> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        (self.0)(f)
    }
}
