use std::arch::x86_64::*;
use std::hint::black_box;

const K1: i64 = 0x1_5444_2bd4;
const K2: i64 = 0x1_c6e4_1596;
const K3: i64 = 0x1_7519_97d0;
const K4: i64 = 0x0_ccaa_009e;
const K5: i64 = 0x1_63cd_6124;
const P_X: i64 = 0x1_db71_0641;
const U_PRIME: i64 = 0x1_f701_1641;

fn table() -> [u32; 256] {
    let mut table = [0u32; 256];
    for index in 0..256u32 {
        let mut value = index;
        for _ in 0..8 {
            value = if value & 1 == 1 { (value >> 1) ^ 0xedb8_8320 } else { value >> 1 };
        }
        table[index as usize] = value;
    }
    table
}

fn update(table: &[u32; 256], previous: u32, data: &[u8]) -> u32 {
    let mut crc = !previous;
    for &byte in data {
        crc = table[((crc ^ byte as u32) & 0xff) as usize] ^ (crc >> 8);
    }
    !crc
}

unsafe fn load(data: &[u8], at: usize) -> __m128i {
    unsafe { _mm_loadu_si128(data.as_ptr().add(at) as *const __m128i) }
}

#[inline(always)]
unsafe fn reduce128(a: __m128i, b: __m128i, keys: __m128i) -> __m128i {
    unsafe {
        let low = _mm_clmulepi64_si128(a, keys, 0x00);
        let high = _mm_clmulepi64_si128(a, keys, 0x11);
        _mm_xor_si128(_mm_xor_si128(b, low), high)
    }
}

#[inline(always)]
unsafe fn fold(table: &[u32; 256], previous: u32, data: &[u8]) -> u32 {
    if data.len() < 128 {
        return update(table, previous, data);
    }
    unsafe {
        let (mut x3, mut x2, mut x1, mut x0) = (load(data, 0), load(data, 16), load(data, 32), load(data, 48));
        let mut at = 64;
        x3 = _mm_xor_si128(x3, _mm_cvtsi32_si128(!previous as i32));
        let k1k2 = _mm_set_epi64x(K2, K1);
        while data.len() - at >= 64 {
            x3 = reduce128(x3, load(data, at), k1k2);
            x2 = reduce128(x2, load(data, at + 16), k1k2);
            x1 = reduce128(x1, load(data, at + 32), k1k2);
            x0 = reduce128(x0, load(data, at + 48), k1k2);
            at += 64;
        }
        let k3k4 = _mm_set_epi64x(K4, K3);
        let mut x = reduce128(x3, x2, k3k4);
        x = reduce128(x, x1, k3k4);
        x = reduce128(x, x0, k3k4);
        while data.len() - at >= 16 {
            x = reduce128(x, load(data, at), k3k4);
            at += 16;
        }
        let x = _mm_xor_si128(_mm_clmulepi64_si128(x, k3k4, 0x10), _mm_srli_si128(x, 8));
        let low32 = _mm_set_epi32(0, 0, 0, !0);
        let x = _mm_xor_si128(_mm_clmulepi64_si128(_mm_and_si128(x, low32), _mm_set_epi64x(0, K5), 0x00), _mm_srli_si128(x, 4));
        let pu = _mm_set_epi64x(U_PRIME, P_X);
        let t1 = _mm_clmulepi64_si128(_mm_and_si128(x, low32), pu, 0x10);
        let t2 = _mm_clmulepi64_si128(_mm_and_si128(t1, low32), pu, 0x00);
        let c = _mm_extract_epi32(_mm_xor_si128(x, t2), 1) as u32;
        update(table, !c, &data[at..])
    }
}

#[target_feature(enable = "pclmulqdq,sse2,sse4.1")]
unsafe fn by_instruction(table: &[u32; 256], data: &[u8]) -> u32 {
    unsafe { fold(table, 0, data) }
}

fn by_bodies(table: &[u32; 256], data: &[u8]) -> u32 {
    unsafe { fold(table, 0, data) }
}

fn main() {
    let table = table();
    let mut data = Vec::new();
    let mut state = 0x2545_f491u32;
    for _ in 0..4200 {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        data.push((state >> 24) as u8);
    }
    let detected = is_x86_feature_detected!("pclmulqdq") && is_x86_feature_detected!("sse4.1");
    let mut lengths: Vec<usize> = (0..=300).collect();
    lengths.extend([511, 512, 513, 1000, 4095, 4096]);
    let mut agreed = 0u32;
    for &length in &lengths {
        for start in [0usize, 1, 7] {
            let slice = black_box(&data[start..start + length]);
            let expected = update(&table, 0, slice);
            assert_eq!(by_bodies(&table, slice), expected, "length {length} from {start}");
            if detected {
                assert_eq!(unsafe { by_instruction(&table, slice) }, expected, "length {length} from {start}");
            }
            agreed += 1;
        }
    }
    println!("crc32 by pclmulqdq agrees with the table on {agreed} inputs");
    println!("{:08x}", by_bodies(&table, &[b'1'; 200]));
    println!("{:08x}", update(&table, 0, b"123456789"));
}
