use std::arch::aarch64::*;
use std::hint::black_box;

#[inline(always)]
unsafe fn movemask(hits: uint8x16_t) -> u64 {
    let halves = vreinterpretq_u16_u8(hits);
    let nibbles = vshrn_n_u16(halves, 4);
    vget_lane_u64::<0>(vreinterpret_u64_u8(nibbles)) & 0x8888_8888_8888_8888
}

#[inline(always)]
unsafe fn any(hits: uint8x16_t) -> bool {
    vgetq_lane_u64(vreinterpretq_u64_u8(vpmaxq_u8(hits, hits)), 0) != 0
}

#[target_feature(enable = "neon")]
unsafe fn find2(needle: u8, other: u8, haystack: &[u8]) -> Option<usize> {
    unsafe {
        let wanted = vdupq_n_u8(needle);
        let also = vdupq_n_u8(other);
        let mut at = 0;
        while at + 16 <= haystack.len() {
            let chunk = vld1q_u8(haystack.as_ptr().add(at));
            let hits = vorrq_u8(vceqq_u8(chunk, wanted), vceqq_u8(chunk, also));
            if any(hits) {
                return Some(at + (movemask(hits).trailing_zeros() >> 2) as usize);
            }
            at += 16;
        }
        haystack[at..].iter().position(|&b| b == needle || b == other).map(|i| at + i)
    }
}

#[target_feature(enable = "neon")]
unsafe fn rfind(needle: u8, haystack: &[u8]) -> Option<usize> {
    unsafe {
        let wanted = vdupq_n_u8(needle);
        let mut end = haystack.len();
        while end >= 16 {
            let chunk = vld1q_u8(haystack.as_ptr().add(end - 16));
            let hits = vceqq_u8(chunk, wanted);
            if vmaxvq_u8(hits) != 0 {
                return Some(end - 1 - (movemask(hits).leading_zeros() >> 2) as usize);
            }
            end -= 16;
        }
        haystack[..end].iter().rposition(|&b| b == needle)
    }
}

#[target_feature(enable = "neon")]
unsafe fn count_below(limit: u8, haystack: &[u8]) -> usize {
    unsafe {
        let bound = vdupq_n_u8(limit);
        let ones = vdupq_n_u8(1);
        let mut total = 0usize;
        let mut at = 0;
        while at + 16 <= haystack.len() {
            let chunk = vld1q_u8(haystack.as_ptr().add(at));
            let below = vandq_u8(vcltq_u8(chunk, bound), ones);
            let mut lanes = [0u8; 16];
            vst1q_u8(lanes.as_mut_ptr(), below);
            total += lanes.iter().map(|&b| b as usize).sum::<usize>();
            at += 16;
        }
        total + haystack[at..].iter().filter(|&&b| b < limit).count()
    }
}

fn shuffled() -> bool {
    let table: [u8; 16] = [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0];
    let indices: [u8; 16] = [0, 1, 2, 3, 16, 200, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let mut out = [0u8; 16];
    let mut joined = [0u8; 16];
    unsafe {
        let t = vld1q_u8(table.as_ptr());
        vst1q_u8(out.as_mut_ptr(), vqtbl1q_u8(t, vld1q_u8(indices.as_ptr())));
        vst1q_u8(joined.as_mut_ptr(), vextq_u8(t, vdupq_n_u8(0xaa), 5));
    }
    let expected_out: Vec<u8> = indices.iter().map(|&i| if i < 16 { table[i as usize] } else { 0 }).collect();
    let expected_joined: Vec<u8> = (0..16).map(|i| if i + 5 < 16 { table[i + 5] } else { 0xaa }).collect();
    out[..] == expected_out[..] && joined[..] == expected_joined[..]
}

fn main() {
    let data: Vec<u8> = (0..300u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8 | 0x80).collect();
    let neon = is_aarch64_feature_detected!("neon");
    let mut checked = 0u32;
    for start in 0..17 {
        for length in 0..(data.len() - start) {
            let haystack = black_box(&data[start..start + length]);
            for (needle, other) in [(0x00u8, 0x00u8), (0x80, 0x81), (0xff, 0x00), (haystack.last().copied().unwrap_or(0), 0x7f)] {
                let expected = haystack.iter().position(|&b| b == needle || b == other);
                assert_eq!(unsafe { find2(needle, other, haystack) }, expected);
                assert_eq!(unsafe { rfind(needle, haystack) }, haystack.iter().rposition(|&b| b == needle));
                checked += 1;
            }
            let limit = haystack.first().copied().unwrap_or(0x90);
            assert_eq!(unsafe { count_below(limit, haystack) }, haystack.iter().filter(|&&b| b < limit).count());
        }
    }
    assert!(shuffled());
    let _ = black_box(neon);
    println!("memchr2 and memrchr by NEON agree on {} searches", checked);
}
