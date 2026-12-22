// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds an impl is the same in a header as in a body. The interpreter checks that.

trait Source {
    type Item;
}

#[derive(Drop)]
struct Once<T>(T);

impl<T: Drop> Source for Once<T> {
    type Item = T;
}

#[derive(Drop)]
struct Repeat<T>(T);

impl<T: Clone> Source for Repeat<T> {
    type Item = T;
}

#[derive(Drop)]
struct Started<S: Source>(S);

#[derive(Drop)]
struct Owned(u8);

#[derive(Drop)]
struct InField(Started<Once<u8>>);

fn scalar() -> Started<Once<u8>> {
    Started(Once(1))
}

fn unique(byte: &mut u8) -> Started<Once<&mut u8>> {
    Started(Once(byte))
}

fn tuple() -> Started<Once<(u8, Owned)>> {
    Started(Once((1, Owned(2))))
}

type Each = (
    (Owned,),
    (Owned, u8, u8),
    (Owned, u8, u8, u8),
    (Owned, u8, u8, u8, u8),
    [Owned; 1],
    u8,
);

fn each_aggregate() -> Started<Once<Each>> {
    Started(Once((
        (Owned(1),),
        (Owned(1), 2, 3),
        (Owned(1), 2, 3, 4),
        (Owned(1), 2, 3, 4, 5),
        [Owned(1)],
        6,
    )))
}

/// Writes a function for each name but the last. It calls the next one, whose tuple is a field longer.
macro_rules! longer {
    ([$($ty:ident)*] [$($value:literal)*] $last:ident) => {};
    ([$($ty:ident)*] [$($value:literal)*] $name:ident $next:ident $($later:ident)*) => {
        fn $name() -> Started<Once<(Owned, $($ty,)*)>> {
            $next();
            Started(Once((Owned(1), $($value,)*)))
        }

        longer!([$($ty)* u8] [$($value)* 0] $next $($later)*);
    };
}

longer!([u8 u8 u8 u8 u8 u8] [0 0 0 0 0 0] of_7 of_8 of_9 of_10 of_11 of_12 of_13 of_14 of_15 of_16 of_17 of_18 scalar);

fn generic_tuple<T: Drop>(value: T) -> Started<Once<(T, u8)>> {
    Started(Once((value, 1)))
}

fn cloned_array() -> Started<Repeat<[u8; 2]>> {
    Started(Repeat([1, 2]))
}

fn main() -> u8 {
    let mut byte = 0;
    InField(scalar());
    unique(&mut byte);
    tuple();
    each_aggregate();
    of_7();
    generic_tuple(1u8);
    cloned_array();
    0
}
