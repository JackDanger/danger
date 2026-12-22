#![feature(portable_simd)]

use std::hint::black_box;
use std::simd::cmp::SimdPartialEq;
use std::simd::Simd;

fn by_lanes(needle: u8, haystack: &[u8]) -> Option<usize> {
    let wanted = Simd::<u8, 16>::splat(needle);
    let mut at = 0;
    while at + 16 <= haystack.len() {
        let bits = Simd::<u8, 16>::from_slice(&haystack[at..at + 16]).simd_eq(wanted).to_bitmask();
        if bits != 0 {
            return Some(at + bits.trailing_zeros() as usize);
        }
        at += 16;
    }
    haystack[at..].iter().position(|&b| b == needle).map(|i| at + i)
}

fn main() {
    let data: Vec<u8> = (0..300u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8 | 0x80).collect();
    let mut checked = 0u32;
    for start in 0..17 {
        for length in 0..(data.len() - start) {
            let haystack = black_box(&data[start..start + length]);
            for needle in [0x00u8, 0x80, 0xff, haystack.last().copied().unwrap_or(0)] {
                assert_eq!(by_lanes(needle, haystack), haystack.iter().position(|&b| b == needle));
                checked += 1;
            }
        }
    }
    println!("memchr by lanes agrees on {} searches", checked);
}
