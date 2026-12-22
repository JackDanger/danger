#![feature(portable_simd)]

use std::hint::black_box;
use std::simd::prelude::*;

fn mix_lanes(xs: &[u32]) -> ([u32; 8], [u32; 8], [u32; 8]) {
    let (mut mixed, mut high, mut low) = (u32x8::splat(0), u32x8::splat(0), u32x8::splat(u32::MAX));
    let mut at = 0;
    while at + 8 <= xs.len() {
        let v = u32x8::from_slice(&xs[at..at + 8]);
        mixed ^= (v * u32x8::splat(3) + u32x8::splat(1)) ^ (v >> u32x8::splat(3)) ^ (v << u32x8::splat(2));
        high = high.simd_max(v);
        low = low.simd_min(v);
        at += 8;
    }
    (mixed.to_array(), high.to_array(), low.to_array())
}

fn mix_scalar(xs: &[u32]) -> ([u32; 8], [u32; 8], [u32; 8]) {
    let (mut mixed, mut high, mut low) = ([0u32; 8], [0u32; 8], [u32::MAX; 8]);
    for chunk in xs.chunks_exact(8) {
        for lane in 0..8 {
            let v = chunk[lane];
            mixed[lane] ^= (v * 3 + 1) ^ (v >> 3) ^ (v << 2);
            high[lane] = high[lane].max(v);
            low[lane] = low[lane].min(v);
        }
    }
    (mixed, high, low)
}

fn dot_lanes(a: &[f32], b: &[f32]) -> [f32; 4] {
    let mut total = f32x4::splat(0.0);
    let mut at = 0;
    while at + 4 <= a.len() {
        total += f32x4::from_slice(&a[at..at + 4]) * f32x4::from_slice(&b[at..at + 4]);
        at += 4;
    }
    total.to_array()
}

fn dot_scalar(a: &[f32], b: &[f32]) -> [f32; 4] {
    let mut total = [0.0f32; 4];
    for (x, y) in a.chunks_exact(4).zip(b.chunks_exact(4)) {
        for lane in 0..4 {
            total[lane] += x[lane] * y[lane];
        }
    }
    total
}

fn lookup_lanes(table: &[u8; 16], indices: &[u8]) -> u64 {
    let table = u8x16::from_array(*table);
    let mut sum = 0u64;
    let mut at = 0;
    while at + 16 <= indices.len() {
        let picked = table.swizzle_dyn(u8x16::from_slice(&indices[at..at + 16]));
        let wide: u16x16 = picked.cast();
        for lane in wide.to_array() {
            sum += lane as u64;
        }
        sum += picked.simd_lt(u8x16::splat(40)).to_bitmask().count_ones() as u64;
        at += 16;
    }
    sum
}

fn lookup_scalar(table: &[u8; 16], indices: &[u8]) -> u64 {
    let mut sum = 0u64;
    for chunk in indices.chunks_exact(16) {
        for &index in chunk {
            let picked = if (index as usize) < 16 { table[index as usize] } else { 0 };
            sum += picked as u64;
            sum += (picked < 40) as u64;
        }
    }
    sum
}

fn saturate_lanes(a: &[i16], b: &[i16]) -> [i16; 16] {
    let mut total = i16x16::splat(0);
    let mut at = 0;
    while at + 16 <= a.len() {
        let sum = i16x16::from_slice(&a[at..at + 16]).saturating_add(i16x16::from_slice(&b[at..at + 16]));
        total = total.saturating_add(sum);
        at += 16;
    }
    total.to_array()
}

fn saturate_scalar(a: &[i16], b: &[i16]) -> [i16; 16] {
    let mut total = [0i16; 16];
    for (x, y) in a.chunks_exact(16).zip(b.chunks_exact(16)) {
        for lane in 0..16 {
            total[lane] = total[lane].saturating_add(x[lane].saturating_add(y[lane]));
        }
    }
    total
}

fn main() {
    let n = 1027u32;
    let xs: Vec<u32> = black_box((0..n).map(|i| i.wrapping_mul(2654435761) >> 12).collect());
    let fa: Vec<f32> = black_box((0..n).map(|i| i as f32 * 0.25 - 100.0).collect());
    let fb: Vec<f32> = black_box((0..n).map(|i| (i % 17) as f32 * 0.5).collect());
    let indices: Vec<u8> = black_box((0..n).map(|i| (i * 37 % 23) as u8).collect());
    let shorts_a: Vec<i16> = black_box((0..n).map(|i| (i as i16).wrapping_mul(97)).collect());
    let shorts_b: Vec<i16> = black_box((0..n).map(|i| (i as i16).wrapping_mul(-61)).collect());
    let mut table = [0u8; 16];
    for (index, entry) in table.iter_mut().enumerate() {
        *entry = (index as u8) * 11 + 3;
    }

    let mixed = mix_lanes(&xs);
    assert_eq!(mixed, mix_scalar(&xs));
    let dot = dot_lanes(&fa, &fb);
    assert_eq!(dot.map(f32::to_bits), dot_scalar(&fa, &fb).map(f32::to_bits));
    let looked = lookup_lanes(&table, &indices);
    assert_eq!(looked, lookup_scalar(&table, &indices));
    let saturated = saturate_lanes(&shorts_a, &shorts_b);
    assert_eq!(saturated, saturate_scalar(&shorts_a, &shorts_b));

    println!("mixed {:08x} {:08x} {:08x}", mixed.0.iter().fold(0, |a, b| a ^ b), mixed.1[0], mixed.2[7]);
    println!("dot {:08x} {:08x}", dot[0].to_bits(), dot[3].to_bits());
    println!("lookup {looked}");
    println!("saturated {} {}", saturated[0], saturated[15]);
}
