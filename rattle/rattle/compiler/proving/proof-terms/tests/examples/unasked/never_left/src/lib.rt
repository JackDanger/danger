// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An arm with a guard, after one that takes every value of its variant.

#![dialect(Rust)]

pub fn changes(it: &mut Option<u8>, is_wanted: bool) -> u8 {
    match it {
        None if is_wanted => 1,
        Some(value) | Some(value) => *value,
        Some(value @ ..255) if *value > 1 => {
            *value = 40;
            3
        }
        _ => 9,
    }
}

pub fn reads(it: Option<u8>, is_wanted: bool) -> u8 {
    match &it {
        None if is_wanted => 1,
        &(Some(value) | Some(value)) => value,
        Some(value @ ..255) if *value > 1 => *value,
        _ => 9,
    }
}
