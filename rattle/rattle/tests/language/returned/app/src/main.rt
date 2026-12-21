// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A result of each size comes back through a descriptor, whether or not each end knows its type,
//! and from a call that is its caller's last step. This exits with 0 if so.

use makers::{Held, Make, Wrapped, made_by, made_by_witness, picked_by, second};

#[derive(Clone, Copy)]
struct Known;

macro_rules! check {
    ($name:ident, $ty:ty, $first:expr, $second:expr) => {
        impl Make<$ty> for Known {
            fn make(&self) -> $ty {
                $second
            }
        }

        #[inline(never)]
        fn $name(known: &dyn Make<$ty>, held: &dyn Make<$ty>, pick: fn($ty, $ty) -> $ty) -> bool {
            let (first, second): ($ty, $ty) = ($first, $second);
            let wrapped: &dyn Make<Option<$ty>> = &Wrapped(first);
            known.make() == second
                && held.make() == first
                && wrapped.make() == Some(first)
                && pick(first, second) == second
                && made_by(known) == second
                && made_by(held) == first
                && made_by(wrapped) == Some(first)
                && made_by_witness::<$ty, Known>(&Known) == second
                && made_by_witness::<Option<$ty>, Wrapped<$ty>>(&Wrapped(first)) == Some(first)
                && picked_by(pick, first, second) == second
        }
    };
}

check!(unit, (), (), ());
check!(empty, [u8; 0], [], []);
check!(byte, u8, 1, 2);
check!(one, [u8; 1], [1], [2]);
check!(eight, [u8; 8], [1; 8], [2; 8]);
check!(nine, [u8; 9], [1; 9], [2; 9]);
check!(sixteen, [u8; 16], [1; 16], [2; 16]);
check!(seventeen, [u8; 17], [1; 17], [2; 17]);
check!(twenty_three, [u8; 23], [1; 23], [2; 23]);
check!(twenty_four, [u8; 24], [1; 24], [2; 24]);
check!(twenty_five, [u8; 25], [1; 25], [2; 25]);
check!(thirty_two, (u64, f64, u128), (1, 1.5, 2), (3, 2.5, 4 << 64));
check!(thirty_three, (u8, [u64; 4]), (1, [2; 4]), (3, [4; 4]));
check!(forty, [u64; 5], [1; 5], [2; 5]);
check!(forty_eight, [u16; 24], [1; 24], [2; 24]);
check!(fifty_five, [u8; 55], [1; 55], [2; 55]);
check!(fifty_six, [u8; 56], [1; 56], [2; 56]);
check!(fifty_seven, [u8; 57], [1; 57], [2; 57]);
check!(long, u128, 1 << 100, 3 << 64);
check!(single, f32, 1.5, 2.5);
check!(double, f64, 1.5, 2.5);
check!(pair, (u8, f64), (1, 1.5), (2, 2.5));

macro_rules! last {
    ($name:ident, $size:expr) => {
        mod $name {
            #[inline(never)]
            fn filled(byte: u8) -> [u8; $size] {
                let mut bytes = [byte; $size];
                bytes[$size - 1] = byte ^ 255;
                bytes
            }

            #[inline(never)]
            fn odd(turns: u32, byte: u8) -> [u8; $size] {
                even(turns - 1, byte.wrapping_add(3))
            }

            #[inline(never)]
            fn even(turns: u32, byte: u8) -> [u8; $size] {
                if turns == 0 { filled(byte) } else { odd(turns - 1, byte) }
            }

            pub fn holds() -> bool {
                let bytes = even(6, 1);
                bytes[0] == 10 && bytes[$size - 2] == 10 && bytes[$size - 1] == 245
            }
        }
    };
}

last!(last_sixteen, 16);
last!(last_twenty_three, 23);
last!(last_fifty_six, 56);
last!(last_fifty_seven, 57);

fn main() -> u8 {
    let passed = [
        unit(&Known, &Held(()), second),
        empty(&Known, &Held([]), second),
        byte(&Known, &Held(1), second),
        one(&Known, &Held([1]), second),
        eight(&Known, &Held([1; 8]), second),
        nine(&Known, &Held([1; 9]), second),
        sixteen(&Known, &Held([1; 16]), second),
        seventeen(&Known, &Held([1; 17]), second),
        twenty_three(&Known, &Held([1; 23]), second),
        twenty_four(&Known, &Held([1; 24]), second),
        twenty_five(&Known, &Held([1; 25]), second),
        thirty_two(&Known, &Held((1, 1.5, 2)), second),
        thirty_three(&Known, &Held((1, [2; 4])), second),
        forty(&Known, &Held([1; 5]), second),
        forty_eight(&Known, &Held([1; 24]), second),
        fifty_five(&Known, &Held([1; 55]), second),
        fifty_six(&Known, &Held([1; 56]), second),
        fifty_seven(&Known, &Held([1; 57]), second),
        long(&Known, &Held(1 << 100), second),
        single(&Known, &Held(1.5), second),
        double(&Known, &Held(1.5), second),
        pair(&Known, &Held((1, 1.5)), second),
        last_sixteen::holds(),
        last_twenty_three::holds(),
        last_fifty_six::holds(),
        last_fifty_seven::holds(),
    ];
    for index in 0..passed.len() {
        if !passed[index] {
            return 1 + index as u8;
        }
    }
    0
}
