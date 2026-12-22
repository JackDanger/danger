// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure may have a `for<'a>` bound's associated type, at one lifetime.

use crate::{Map, MapsAny, Same};

pub fn returned_and_taken<M: for<'a> Map<&'a u8>>(map: &M) -> Option<u8> {
    let local = 1u8;
    Some(&local).map(|it| map.map(it)).map(|_| 2)
}

pub fn captured<M: for<'a> Map<&'a u8>>(map: &M) -> Option<()> {
    let local = 1u8;
    let out = map.map(&local);
    Some(2u8).map(|_| drop(out))
}

pub fn by_a_supertrait<M: MapsAny>(map: &M) -> bool {
    let local = 1u8;
    Some(&local).map(|it| map.map(it)).is_some()
}

pub fn meets_each() {
    returned_and_taken(&Same);
    captured(&Same);
    by_a_supertrait(&Same);
}
