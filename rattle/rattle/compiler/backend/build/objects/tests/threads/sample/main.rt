// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each level calls the next at four types, so `main` reaches over a thousand instances. Some are in
//! cycles, and some are behind a `dyn`.

#[derive(Clone, Copy)]
struct Pair<T, U>(T, U);

trait Measured {
    fn size(&self) -> u64;
}

impl<T: Copy, U: Copy> Measured for Pair<T, U> {
    fn size(&self) -> u64 {
        leaf(*self, 3)
    }
}

#[inline(never)]
fn through(it: &dyn Measured) -> u64 {
    it.size()
}

#[inline(never)]
fn leaf<T: Copy>(it: T, turns: u64) -> u64 {
    if turns == 0 {
        return core::mem::size_of::<T>() as u64;
    }
    again(it, turns - 1).wrapping_mul(3)
}

#[inline(never)]
fn again<T: Copy>(it: T, turns: u64) -> u64 {
    leaf(it, turns).wrapping_add(1)
}

macro_rules! level {
    ($name:ident calls $next:ident) => {
        #[inline(never)]
        fn $name<T: Copy>(it: T, turns: u64) -> u64 {
            $next(Pair(it, 1u8), turns)
                ^ $next(Pair(it, 2u16), turns)
                ^ $next(Pair(it, 3u32), turns)
                ^ $next(Pair(it, 4u64), turns)
        }
    };
}

level!(fourth calls leaf);
level!(third calls fourth);
level!(second calls third);

#[inline(never)]
fn first<T: Copy>(it: T, turns: u64) -> u64 {
    second(Pair(it, 1u8), turns) ^ second(Pair(it, 2u64), turns) ^ through(&Pair(it, it))
}

#[inline(never)]
fn start<T: Copy>(it: T) -> u64 {
    first(Pair(it, 1u8), 2) ^ first(Pair(it, 2u16), 2) ^ first(Pair(it, 3u32), 2)
}

macro_rules! ring {
    ($($name:ident calls $next:ident and $below:ident;)*) => {
        $(
            #[inline(never)]
            fn $name<T: Copy>(it: T, turns: u64) -> u64 {
                if turns == 0 {
                    return $below(it, 1);
                }
                $next(it, turns - 1) ^ $below(Pair(it, 5u8), turns)
            }
        )*
    };
}

ring! {
    north calls east and third;
    east calls south and fourth;
    south calls west and second;
    west calls north and leaf;
}

/// These enter one cycle at different places, and have different amounts of fuel.
#[inline(never)]
fn short(turns: u64) -> u64 {
    east(1u8, turns)
}

#[inline(never)]
fn long(turns: u64) -> u64 {
    north(1u8, turns) ^ south(2u16, turns) ^ west(3u32, turns) ^ east(4u64, turns) ^ start(5u16)
}

fn main() -> u8 {
    (start(7u8) ^ west(1u8, 4) ^ short(2) ^ long(3)) as u8
}
