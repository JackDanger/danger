// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A constant is refused exactly if its name starts with `BAD`.

#[derive(Clone, Copy)]
struct Holder(Option<*const u8>);

const fn address(of: &u8) -> *const u8 { of }
const fn read(from: &u8) -> u8 { *from }

const PROMOTED: *const u8 = &7u8;
const BAD_RETURNED: Holder = Holder(Some(address(&[read(&7)][0])));
const BAD_HIDDEN: core::cell::UnsafeCell<*const u8> = core::cell::UnsafeCell::new(address(&[read(&7)][0]));
const BAD_BUILT_IN: core::ptr::NonNull<u8> = unsafe { core::ptr::NonNull::new_unchecked(address(&[read(&7)][0]) as *mut u8) };

const NULL: *const u8 = 0 as *const u8;
const COPIED: (u8, Option<bool>) = (read(&7), None);
