// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector equals any list of equal elements, which may have another type.

use crate::alloc::Allocator;
use crate::vec::Vec;
use core::lang::rust::LoosePartialEq;

impl<T: LoosePartialEq<U>, U, A: Allocator, B: Allocator> LoosePartialEq<Vec<U, B>> for Vec<T, A> {
    #[inline]
    fn eq(&self, other: &Vec<U, B>) -> bool {
        LoosePartialEq::eq(&self.as_slice(), &other.as_slice())
    }
}

impl<T: LoosePartialEq<U>, U, A: Allocator, const N: usize> LoosePartialEq<[U; N]> for Vec<T, A> {
    fn eq(&self, other: &[U; N]) -> bool {
        LoosePartialEq::eq(&self.as_slice(), &other.as_slice())
    }
}

impl<'b, T: LoosePartialEq<U>, U, A: Allocator, const N: usize> LoosePartialEq<&'b [U; N]> for Vec<T, A> {
    fn eq(&self, other: &&'b [U; N]) -> bool {
        LoosePartialEq::eq(&self.as_slice(), &other.as_slice())
    }
}

impl<'b, T: LoosePartialEq<U>, U, A: Allocator> LoosePartialEq<&'b [U]> for Vec<T, A> {
    fn eq(&self, other: &&'b [U]) -> bool {
        LoosePartialEq::eq(&self.as_slice(), other)
    }
}

impl<T: LoosePartialEq<U>, U, A: Allocator> LoosePartialEq<Vec<U, A>> for &[T] {
    fn eq(&self, other: &Vec<U, A>) -> bool {
        LoosePartialEq::eq(self, &other.as_slice())
    }
}
