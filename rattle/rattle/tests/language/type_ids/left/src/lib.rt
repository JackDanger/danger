// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! This and its sibling are the same, but for the crate.

use core::any::{Any, TypeId};

#[derive(Clone, Copy)]
pub struct Twin(pub u8);

pub fn shared_id() -> TypeId {
    TypeId::of::<Option<usize>>()
}

#[inline(never)]
pub fn id_of_option<T: Any>() -> TypeId {
    TypeId::of::<Option<T>>()
}

pub fn read_twin(value: &dyn Any) -> Option<u8> {
    Some(value.downcast_ref::<Twin>()?.0)
}
