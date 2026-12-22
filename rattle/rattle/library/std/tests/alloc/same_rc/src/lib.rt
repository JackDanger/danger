// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two `Rc`s at one address have one value.

use std::rc::Rc;

pub fn are_equal(left: &Rc<u8>, right: &Rc<u8>) -> bool
    ensures { result ≡ true → left.now ≡ right.now }
{
    Rc::ptr_eq(left, right) || **left == **right
}

pub fn is_same_text(left: &Rc<str>, right: &Rc<str>) -> bool
    ensures { result ≡ true → left.now ≡ right.now }
{
    Rc::ptr_eq(left, right)
}

pub fn is_same_list<T>(left: &Rc<[T]>, right: &Rc<[T]>) -> bool
    ensures { result ≡ true → left.now ≡ right.now }
{
    Rc::ptr_eq(left, right)
}
