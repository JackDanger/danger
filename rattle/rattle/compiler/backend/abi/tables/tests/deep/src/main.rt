// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types and chains of associated types that are deeper than the runtime's rings, and a type with more
//! steps than it has registers.

struct Wrap<T>(u8, T);

struct Both<A, B>(A, B);

type Five<T> = Wrap<Wrap<Wrap<Wrap<Wrap<T>>>>>;

type Forty<T> = Five<Five<Five<Five<Five<Five<Five<Five<T>>>>>>>>;

fn size_of_deep<A, B>() -> usize {
    core::mem::size_of::<Forty<Both<Forty<A>, Forty<B>>>>()
}

trait Grow {
    type Grown;
}

impl Grow for u8 {
    type Grown = u8;
}

impl Grow for i8 {
    type Grown = [u8; 2];
}

impl<T: Grow> Grow for Wrap<T> {
    type Grown = Wrap<T::Grown>;
}

impl<A: Grow, B: Grow> Grow for Both<A, B> {
    type Grown = Both<A::Grown, B::Grown>;
}

fn size_of_grown<T: Grow>() -> usize {
    core::mem::size_of::<T::Grown>()
}

struct Wide<T>(
    [T; 1], [T; 2], [T; 3], [T; 4], [T; 5], [T; 6], [T; 7], [T; 8],
    [T; 9], [T; 10], [T; 11], [T; 12], [T; 13], [T; 14], [T; 15], [T; 16],
    [T; 17], [T; 18], [T; 19], [T; 20], [T; 21], [T; 22], [T; 23], [T; 24],
    [T; 25], [T; 26], [T; 27], [T; 28], [T; 29], [T; 30], [T; 31], [T; 32],
    [T; 33], [T; 34], [T; 35], [T; 36], [T; 37], [T; 38], [T; 39], [T; 40],
);

fn size_of_wide<T>() -> usize {
    core::mem::size_of::<Wide<T>>()
}

struct Hidden<T>(*const T);

type Four<T> = Hidden<Hidden<Hidden<Hidden<T>>>>;

/// Its last call names a callee whose argument is past the depth limit, but doesn't call it.
fn count_down<T>(steps: u8) -> u8 {
    if steps == 0 { 0 } else { count_down::<Four<T>>(steps - 1) }
}

fn main() -> u8 {
    if size_of_deep::<u8, i8>() != 122 {
        return 1;
    }
    if size_of_grown::<Forty<Both<Forty<u8>, Forty<i8>>>>() != 123 {
        return 2;
    }
    if size_of_wide::<u16>() != 1640 {
        return 3;
    }
    count_down::<u8>(64)
}
