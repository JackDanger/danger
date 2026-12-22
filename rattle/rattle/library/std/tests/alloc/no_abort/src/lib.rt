// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that can't run out of heap. `specs/Allows.antt` rules that out for this whole crate.

use std::any::TypeId;
use std::cell::{Ref, RefMut};
use std::cmp::Ordering;
use std::sync::atomic::Ordering::SeqCst;
use std::sync::atomic::{compiler_fence, fence};
use std::time::Duration;

pub fn fences() {
    fence(SeqCst);
    compiler_fence(SeqCst);
}

pub fn float_seconds(time: Duration) -> f64 {
    time.mul_f32(0.5).as_secs_f64()
}

pub fn same_types() -> bool {
    TypeId::of::<u8>() == TypeId::of::<u16>()
}

pub fn maps_a_reader(guard: Ref<'_, (u8, u8)>) -> u8 {
    *Ref::map(guard, |it| &it.0)
}

pub fn maps_a_writer(guard: RefMut<'_, (u8, u8)>) {
    *RefMut::map(guard, |it| &mut it.0) = 1;
}

pub fn orders_boxes(a: &Box<u8>, b: &Box<u8>) -> Ordering {
    Ord::cmp(a, b)
}

pub fn orders_slices(a: &Box<[u8]>, b: &Box<[u8]>) -> bool {
    a < b
}

pub fn equal_texts(a: &Box<str>, b: &Box<str>) -> bool {
    a == b
}
