// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#![crate_name = "crate_attributes"]
#![crate_type = "lib"]

extern "C" {
    fn labs(value: i64) -> i64;
}

/// # Safety
///
/// `value` is not `i64::MIN`, whose absolute value `labs` can't return.
pub unsafe fn absolute(value: i64) -> i64 {
    unsafe { labs(value) }
}
