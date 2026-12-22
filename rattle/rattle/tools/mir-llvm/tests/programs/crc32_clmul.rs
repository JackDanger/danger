#![feature(uint_carryless_mul, portable_simd)]

use std::hint::black_box;
use std::simd::Simd;

const K3: u64 = 0x1_7519_97d0;
const K4: u64 = 0x0_ccaa_009e;

fn table() -> [u32; 256] {
    let mut t = [0u32; 256];
    for i in 0..256u32 {
        let mut c = i;
        for _ in 0..8 {
            c = if c & 1 != 0 { 0xedb8_8320 ^ (c >> 1) } else { c >> 1 };
        }
        t[i as usize] = c;
    }
    t
}

fn update(t: &[u32; 256], mut register: u32, data: &[u8]) -> u32 {
    for &b in data {
        register = t[((register ^ b as u32) & 0xff) as usize] ^ (register >> 8);
    }
    register
}

fn by_table(t: &[u32; 256], data: &[u8]) -> u32 {
    !update(t, !0, data)
}

fn block(data: &[u8]) -> Simd<u64, 2> {
    Simd::from_array([
        u64::from_le_bytes(data[0..8].try_into().unwrap()),
        u64::from_le_bytes(data[8..16].try_into().unwrap()),
    ])
}

fn fold(x: Simd<u64, 2>, next: Simd<u64, 2>) -> Simd<u64, 2> {
    let [low, high] = x.to_array();
    let a = low.widening_carryless_mul(K3);
    let b = high.widening_carryless_mul(K4);
    let folded = Simd::from_array([a as u64, (a >> 64) as u64]) ^ Simd::from_array([b as u64, (b >> 64) as u64]);
    folded ^ next
}

fn by_folding(t: &[u32; 256], data: &[u8]) -> u32 {
    if data.len() < 32 {
        return by_table(t, data);
    }
    let mut x = block(data) ^ Simd::from_array([!0u32 as u64, 0]);
    let mut rest = &data[16..];
    while rest.len() >= 16 {
        x = fold(x, block(rest));
        rest = &rest[16..];
    }
    let [low, high] = x.to_array();
    let mut bytes = [0u8; 16];
    bytes[..8].copy_from_slice(&low.to_le_bytes());
    bytes[8..].copy_from_slice(&high.to_le_bytes());
    !update(t, update(t, 0, &bytes), rest)
}

fn main() {
    let t = table();
    let data: Vec<u8> = (0..4096u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8).collect();
    assert_eq!(by_table(&t, b"123456789"), 0xcbf4_3926);
    let mut digest = 0u32;
    for length in 0..=4096 {
        let slice = black_box(&data[..length]);
        let expected = by_table(&t, slice);
        assert_eq!(by_folding(&t, slice), expected, "length {}", length);
        digest = digest.rotate_left(5) ^ expected;
    }
    println!("crc32 by folding agrees on 4097 lengths, digest {:08x}", digest);
}
