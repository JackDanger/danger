use std::arch::x86_64::*;
use std::hint::black_box;

#[inline(always)]
unsafe fn find16(needle: u8, other: u8, haystack: &[u8]) -> Option<usize> {
    let wanted = _mm_set1_epi8(needle as i8);
    let also = _mm_set1_epi8(other as i8);
    let mut at = 0;
    while at + 16 <= haystack.len() {
        let chunk = unsafe { _mm_loadu_si128(haystack.as_ptr().add(at) as *const __m128i) };
        let hits = _mm_or_si128(_mm_cmpeq_epi8(chunk, wanted), _mm_cmpeq_epi8(chunk, also));
        let bits = _mm_movemask_epi8(hits) as u32;
        if bits != 0 {
            return Some(at + bits.trailing_zeros() as usize);
        }
        at += 16;
    }
    haystack[at..].iter().position(|&b| b == needle || b == other).map(|i| at + i)
}

#[target_feature(enable = "avx2")]
unsafe fn find32(needle: u8, other: u8, haystack: &[u8]) -> Option<usize> {
    unsafe {
        let wanted = _mm256_set1_epi8(needle as i8);
        let also = _mm256_set1_epi8(other as i8);
        let mut at = 0;
        while at + 32 <= haystack.len() {
            let chunk = _mm256_loadu_si256(haystack.as_ptr().add(at) as *const __m256i);
            let hits = _mm256_or_si256(_mm256_cmpeq_epi8(chunk, wanted), _mm256_cmpeq_epi8(chunk, also));
            let bits = _mm256_movemask_epi8(hits) as u32;
            if bits != 0 {
                return Some(at + bits.trailing_zeros() as usize);
            }
            at += 32;
        }
        find16(needle, other, &haystack[at..]).map(|i| at + i)
    }
}

fn by_sse2(needle: u8, other: u8, haystack: &[u8]) -> Option<usize> {
    unsafe { find16(needle, other, haystack) }
}

fn main() {
    let data: Vec<u8> = (0..300u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8 | 0x80).collect();
    let avx2 = is_x86_feature_detected!("avx2");
    let mut checked = 0u32;
    for start in 0..17 {
        for length in 0..(data.len() - start) {
            let haystack = black_box(&data[start..start + length]);
            for (needle, other) in [(0x00u8, 0x00u8), (0x80, 0x81), (0xff, 0x00), (haystack.last().copied().unwrap_or(0), 0x7f)] {
                let expected = haystack.iter().position(|&b| b == needle || b == other);
                assert_eq!(by_sse2(needle, other, haystack), expected);
                if avx2 {
                    assert_eq!(unsafe { find32(needle, other, haystack) }, expected);
                }
                checked += 1;
            }
        }
    }
    println!("memchr2 by SSE2 and AVX2 agrees on {} searches", checked);
}
