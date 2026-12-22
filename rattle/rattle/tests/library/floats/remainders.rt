// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

macro_rules! check {
    ($T:ident $Bits:ident $name:ident) => {
        fn $name() {
            let least = $T::from_bits(1);
            let edges = [
                0.0, -0.0, least, -least, 3.0 * least, $T::MIN_POSITIVE - least, $T::MIN_POSITIVE, 0.1, 1.0, -1.0, 1.5,
                -7.0, 7.0, 1e10, $T::MAX / 3.0, $T::MAX.next_down(), $T::MAX, $T::MIN,
                $T::INFINITY, $T::NEG_INFINITY, $T::NAN, -$T::NAN,
            ];
            for x in edges {
                print!("{x:e} {:e} {:?} ", x.signum(), x.classify());
                print!("{:e} {:e} {:e}:", x.next_up(), x.next_down(), x.clamp(-1.0, 1.5));
                for y in edges {
                    print!(" {:e}|{:e}|{:e}|", x % y, x.rem_euclid(y), x.div_euclid(y));
                    print!("{:e}|{}", x.midpoint(y), x.total_cmp(&y) as i8);
                }
                println!();
            }

            // Any two patterns, and two whose exponents are near.
            let (mut state, mut sum) = (0x2545_f491_4f6c_dd1du64, 0u64);
            for turn in 0..600 {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let first = (state >> (64 - $Bits::BITS)) as $Bits;
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let other = (state >> (64 - $Bits::BITS)) as $Bits;
                let second = if turn % 2 == 0 { other } else { first ^ other >> 7 };
                let (x, y) = ($T::from_bits(first), $T::from_bits(second));
                for result in [x % y, x.rem_euclid(y), x.div_euclid(y), x.midpoint(y), x.next_up(), x.next_down()] {
                    let bits = if result.is_nan() { 1 } else { result.to_bits() as u64 };
                    sum = sum.rotate_left(5) ^ bits;
                }
                sum = sum.wrapping_add(x.total_cmp(&y) as i8 as u64);
            }
            println!("{sum:x}");
        }
    };
}

check!(f32 u32 singles);
check!(f64 u64 doubles);

fn main() {
    singles();
    doubles();
}
