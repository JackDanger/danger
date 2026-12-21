// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Long tuples in an interface.

pub trait Size {
    fn size(&self) -> u8;
}

macro_rules! size {
    ($size:literal: $($ty:ident)*) => {
        impl<$($ty),*> Size for ($($ty,)*) {
            fn size(&self) -> u8 {
                $size
            }
        }
    };
}

size!(16: A B C D E F G H I J K L M N O P);
size!(17: A B C D E F G H I J K L M N O P Q);
size!(18: A B C D E F G H I J K L M N O P Q R);

pub type Eighteen = (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8);

pub type Pointer = fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8;

fn last(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, _a16: u8, last: u8) -> u8 {
    last
}

pub fn pointer_to_last() -> Pointer {
    last
}

pub fn call_pointer(f: Pointer) -> u8
where
    Pointer: Unconditional,
{
    f(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)
}

pub fn counting() -> Eighteen {
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)
}

pub fn call<F>(f: F) -> u8
where
    F: FnOnce(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) -> u8 + Unconditional,
{
    f(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17)
}
