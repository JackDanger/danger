// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lifetimes that vary behind raw pointers, and what safe code does with their addresses.

use core::ptr::NonNull;

fn shorten<'a>(pointer: *const &'static u8) -> *const &'a u8 {
    pointer
}

fn shorten_inside<'a>(pointer: Option<NonNull<&'static u8>>) -> Option<NonNull<&'a u8>> {
    pointer
}

struct Holder<'a>(*const &'a u8);

fn hold<'a>(pointer: *const &'static u8) -> Holder<'a> {
    Holder(pointer)
}

fn address(pointer: *const u8) -> usize {
    pointer as usize
}

fn erase<'a>(pointer: *const &'a u8) -> *mut u8 {
    pointer as *mut u8
}

fn restore<'a, T>(pointer: *const T) -> *const &'a u8 {
    pointer as *const &'a u8
}

fn are_same(one: &u8, other: &u8) -> bool {
    core::ptr::eq(one, other)
}

fn address_of<T>(it: &T) -> usize {
    it as *const T as usize
}

fn point_to<'a>(it: &&'a u8) -> *const &'a u8 {
    it
}

fn start(items: &[&u8]) -> usize {
    items.as_ptr() as usize
}

/// `Empty` has its item behind a raw pointer, so this lifetime can vary.
pub fn shortened<'a>(none: core::iter::Empty<&'static u8>) -> core::iter::Empty<&'a u8> {
    none
}

// ---- The logic has one name for every raw pointer, whatever lifetimes are behind it

fn look<T>(_it: &T) {}

fn with_and_without(one: *const &u8, other: *const u8) {
    look(&one);
    look(&other)
}

fn in_either_order(one: (*const &u8, *const u8), other: (*const u8, *const &u8)) {
    look(&one.0);
    look(&other.0);
    look(&other.1)
}

fn only_one_varies<'a>(fixed: *mut &'a u8, varying: *const &'static u8) -> *const &'a u8 {
    look(&fixed);
    varying
}
