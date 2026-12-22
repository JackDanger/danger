// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree of instances that doubles at each of 45 levels, beside a loop that takes most of the fuel.
//! The first levels are the largest, so many instances below them look cheap.

struct Left<T>(T);

struct Right<T>(T);

macro_rules! twice {
    ($($it:tt)*) => { $($it)* $($it)* };
}

macro_rules! work {
    ($count:ident) => {
        twice! { twice! { twice! { twice! { $count ^= $count & 8; } } } }
    };
}

macro_rules! levels {
    ($count:ident $work:block $($own:ident $next:ident,)*) => {$(
        fn $own<T>(mut $count: u32) -> usize {
            if $count == 0 {
                return 0;
            }
            $work
            $next::<Left<T>>($count - 1) + $next::<Right<T>>($count - 1)
        }
    )*};
}

levels! { count { twice! { twice! { work!(count); } } } level_0 level_1, }

levels! { count { twice! { work!(count); } } level_1 level_2, }

levels! { count { work!(count); } level_2 level_3, }

levels! {
    count {}
    level_3 level_4, level_4 level_5, level_5 level_6, level_6 level_7, level_7 level_8,
    level_8 level_9, level_9 level_10, level_10 level_11, level_11 level_12, level_12 level_13,
    level_13 level_14, level_14 level_15, level_15 level_16, level_16 level_17, level_17 level_18,
    level_18 level_19, level_19 level_20, level_20 level_21, level_21 level_22, level_22 level_23,
    level_23 level_24, level_24 level_25, level_25 level_26, level_26 level_27, level_27 level_28,
    level_28 level_29, level_29 level_30, level_30 level_31, level_31 level_32, level_32 level_33,
    level_33 level_34, level_34 level_35, level_35 level_36, level_36 level_37, level_37 level_38,
    level_38 level_39, level_39 level_40, level_40 level_41, level_41 level_42, level_42 level_43,
    level_43 level_44, level_44 level_45,
}

fn level_45<T>(count: u32) -> usize {
    leaf::<T>(count)
}

fn leaf<T>(count: u32) -> usize {
    size_of::<T>() + count as usize
}

fn hot<T>(count: u32) -> usize {
    leaf::<T>(count)
}

#[inline(never)]
fn run(count: u32) -> usize {
    let (mut sum, mut outer) = (level_0::<u8>(count), 0);
    while outer < count {
        let mut middle = 0;
        while middle < count {
            let mut inner = 0;
            while inner < count {
                sum += hot::<u8>(inner);
                inner += 1;
            }
            middle += 1;
        }
        outer += 1;
    }
    sum
}

fn main() -> u8 {
    run(core::hint::black_box(2)) as u8
}
