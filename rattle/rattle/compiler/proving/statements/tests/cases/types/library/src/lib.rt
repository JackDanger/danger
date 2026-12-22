// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! As much of a core library as the other crate needs.

#[lang = "prelude"]
pub mod prelude {}

#[lang = "owns"]
pub unsafe trait Owns {}

#[lang = "model"]
pub trait Model {}

#[lang = "sync"]
pub unsafe trait Sync {}

#[lang = "send"]
pub unsafe trait Send {}

#[lang = "maybe_nan"]
pub struct MaybeNan<T>;

#[lang = "non_null"]
pub struct NonNull<T>;

#[lang = "ref_slice"]
pub struct RefSlice<'a, T> {
    start: NonNull<T>,
    len: usize,
}

#[lang = "mut_slice"]
pub struct MutSlice<'a, T> {
    start: NonNull<T>,
    len: usize,
}

#[lang = "option"]
pub enum Option<T> {
    None,
    Some(T),
}

pub struct Pair<T> {
    pub left: T,
    pub right: T,
}

pub struct Box<T>(NonNull<T>);

unsafe impl<T> Owns for Box<T> {
    ghost Value = { T };
    ghost decode = { T-decode };
    ghost agrees = { true };
    ghost is_elastic = { true };
    ghost definition = { specs.anything Self-mir T-name };
}

pub struct Vec<T>(NonNull<T>);

unsafe impl<T> Owns for Vec<T> {
    ghost Value = { specs.List T };
    ghost decode = { specs.decode_list T-decode };
    ghost agrees = { true };
    ghost definition = { specs.anything Self-mir T-name };
}

unsafe impl<T: Sync> Sync for Vec<T> {}

#[lang = "copy"]
pub trait Copy {}

impl<T: Copy> Copy for Pair<T> {}

#[lang = "ref_dyn"]
pub struct RefDyn<'a, D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<'a, D> Owns for RefDyn<'a, D> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.anything Self-mir D-name };
}
