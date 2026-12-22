#![feature(uint_carryless_mul)]

use std::hint::black_box;

fn by_shifts(a: u128, b: u128) -> u128 {
    let mut product = 0u128;
    for place in 0..128 {
        if (b >> place) & 1 == 1 {
            product ^= a << place;
        }
    }
    product
}

const EDGES: [u64; 10] = [
    0,
    1,
    2,
    3,
    0x8000_0000_0000_0000,
    0xffff_ffff_ffff_ffff,
    0x0123_4567_89ab_cdef,
    0xedb8_8320,
    0x1_db71_0641,
    0x8000_0000_0000_0001,
];

fn mask(bits: u32) -> u128 {
    if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }
}

fn main() {
    let mut checked = 0u32;
    let mut digest = 0u64;
    for &x in EDGES.iter() {
        for &y in EDGES.iter() {
            let (a, b) = (black_box(x), black_box(y));
            let full = by_shifts(a as u128, b as u128);

            assert_eq!(a.carryless_mul(b) as u128, full & mask(64));
            assert_eq!(a.widening_carryless_mul(b), full);
            assert_eq!((a as u32).carryless_mul(b as u32) as u128, by_shifts(a as u32 as u128, b as u32 as u128) & mask(32));
            assert_eq!((a as u32).widening_carryless_mul(b as u32) as u128, by_shifts(a as u32 as u128, b as u32 as u128));
            assert_eq!((a as u16).carryless_mul(b as u16) as u128, by_shifts(a as u16 as u128, b as u16 as u128) & mask(16));
            assert_eq!((a as u16).widening_carryless_mul(b as u16) as u128, by_shifts(a as u16 as u128, b as u16 as u128));
            assert_eq!((a as u8).carryless_mul(b as u8) as u128, by_shifts(a as u8 as u128, b as u8 as u128) & mask(8));
            assert_eq!((a as u8).widening_carryless_mul(b as u8) as u128, by_shifts(a as u8 as u128, b as u8 as u128));
            let wide = ((a as u128) << 64) | b as u128;
            assert_eq!(wide.carryless_mul(b as u128 | 1), by_shifts(wide, b as u128 | 1));

            digest = digest.rotate_left(7) ^ (full as u64) ^ ((full >> 64) as u64);
            checked += 1;
        }
    }
    println!("{} pairs, digest {:016x}", checked, digest);
}
