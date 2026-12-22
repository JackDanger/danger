// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derived drops and clones of fields that hold a `Copy` tuple or array.

#[derive(Clone, Copy)]
pub struct Id(u32);

#[derive(Drop)]
pub struct Keyed<T>(Option<((u64, u64), T)>);

#[derive(Drop)]
pub struct Hashed<T>(([u8; 32], T));

#[derive(Drop)]
pub struct Named<'a, T>(Result<(&'a str, Id, Option<(u8, bool)>), T>);

/// This inner tuple isn't `Copy`.
#[derive(Drop)]
pub struct Lent<'a, T>(Option<((u8, Option<&'a mut u8>), T)>);

#[derive(Drop)]
pub enum Either<T> {
    Left(((u8, u8), T)),
    Right((u8, u8)),
}

#[derive(Drop)]
pub struct ByBound<K: Copy, T>(Option<((K, u8), T)>);

pub trait Gives {
    type Out;
}

impl<T: Drop> Gives for Option<T> {
    type Out = u8;
}

#[derive(Drop)]
pub struct Given<T: Gives>(T::Out);

/// Its first field's type holds a tuple's witness, so all of it is dropped by parts.
#[derive(Drop)]
pub struct ByParts<T>(Given<Option<(u8, u8)>>, ((u8, u8), T));

#[derive(Clone, Drop)]
pub struct Repeat<T>(T);

impl<T: Clone> Gives for Repeat<T> {
    type Out = T;
}

#[derive(Clone, Drop)]
pub struct Giving<T: Gives>(T);

/// These hold an array's `Clone`, so they are cloned by parts, but not dropped so.
#[derive(Clone, Drop)]
pub struct Cloned(Giving<Repeat<[u8; 2]>>, [u8; 4]);

#[derive(Drop)]
pub struct Dropped<T>(Giving<Repeat<[u8; 2]>>, ((u8, u8), T));
