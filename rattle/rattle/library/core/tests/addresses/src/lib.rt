// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller learns of a pointer that it moves.
#![total]

pub fn after_header(start: *const u8) -> usize
    requires { start.address < 1000 }
    ensures { result ≡ start.address + 8 }
{
    unsafe { start.byte_add(8) }.addr()
}

pub fn there_and_back(start: *mut u8) -> *mut u8
    requires { start.address < 1000 }
    ensures { result ≡ start }
{
    unsafe { start.byte_add(3).byte_sub(3) }
}

pub fn untagged(tagged: *mut u32) -> *mut u32
    ensures { result.provenance ≡ tagged.provenance }
{
    tagged.with_addr(tagged.addr() & !1)
}

pub fn null_is_null() -> bool
    ensures { result ≡ true }
{
    core::ptr::null::<u8>().is_null()
}

pub fn is_itself(it: *const u32) -> bool
    ensures { result ≡ true }
{
    core::ptr::eq(it, it)
}

pub fn is_not_next(it: *const u8) -> bool
    requires { it.address < 1000 }
    ensures { result ≡ false }
{
    core::ptr::eq(it, unsafe { it.byte_add(1) })
}

pub fn through_each_cast(it: *const u32) -> *const u16
    ensures { result ≡ it }
{
    it.cast::<u8>().cast_mut().cast::<u16>().cast_const()
}
