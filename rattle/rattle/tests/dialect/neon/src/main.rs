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

// Use the same source with rustc, Rattle and MIR-LLVM. Keep the operands
// opaque so this exercises code generation even in optimized builds.
fn masks_and_pairs() {
    unsafe {
        let bytes = black_box([0, 1, 0, 128, 255, 0, 17, 0, 255, 255, 255, 255, 255, 255, 255, 255]);
        let v = vld1q_u8(bytes.as_ptr());
        assert_eq!(vaddlv_u8(vget_high_u8(v)), 2040);
        assert_eq!(vaddlv_u8(vget_low_u8(v)), 401);
        let mut eq = [0u8; 16];
        vst1q_u8(eq.as_mut_ptr(), vceqzq_u8(v));
        for i in 0..16 {
            assert_eq!(eq[i], if bytes[i] == 0 { 255 } else { 0 });
        }

        let a = vld1q_u32(black_box(&[10, 11, 12, 13]).as_ptr());
        let b = vld1q_u32(black_box(&[20, 21, 22, 23]).as_ptr());
        let mut out = [0u32; 4];
        vst1q_u32(out.as_mut_ptr(), vzip1q_u32(a, b));
        assert_eq!(out, [10, 20, 11, 21]);
        vst1q_u32(out.as_mut_ptr(), vzip2q_u32(a, b));
        assert_eq!(out, [12, 22, 13, 23]);
        let masks = black_box([0, u32::MAX, 0x5555_5555, 0xaaaa_aaaa]);
        vst1q_u32(out.as_mut_ptr(), vbslq_u32(vld1q_u32(masks.as_ptr()), a, b));
        for i in 0..4 {
            assert_eq!(out[i], ((10 + i as u32) & masks[i]) | ((20 + i as u32) & !masks[i]));
        }

        let x = vld1q_u64(black_box(&[1u64 << 63, 17]).as_ptr());
        let y = vld1q_u64(black_box(&[u64::MAX >> 1, 17]).as_ptr());
        let mut cmp = [0u64; 2];
        vst1q_u64(cmp.as_mut_ptr(), vcgtq_u64(x, y));
        assert_eq!(cmp, [u64::MAX, 0]);
        vst1q_u64(cmp.as_mut_ptr(), vcgtq_u64(y, x));
        assert_eq!(cmp, [0, 0]);
        vst1q_u32(out.as_mut_ptr(), vreinterpretq_u32_u64(x));
        assert_eq!(out, [0, 1 << 31, 17, 0]);
        vst1q_u64(cmp.as_mut_ptr(), vreinterpretq_u64_u32(a));
        assert_eq!(cmp, [10 | (11 << 32), 12 | (13 << 32)]);
    }
}

fn wide_masks_and_costs() {
    unsafe {
        let words = black_box([0u16, 65535, 32768, 127, 5, 6, 7, 8]);
        let lanes = vld1q_u16(words.as_ptr());
        let mut gt = [0u16; 8];
        vst1q_u16(gt.as_mut_ptr(), vcgtq_u16(lanes, vdupq_n_u16(32768)));
        assert_eq!(gt, [0, 65535, 0, 0, 0, 0, 0, 0]);
        assert_eq!(vmaxvq_u16(lanes), 65535);

        // Exactly two f32 lanes, including an offset load and store.
        let old = black_box([7.0f32, 3.75, -1.25, 8.0]);
        let mut costs = [9.0f32; 4];
        let prev = vcvt_f64_f32(vld1_f32(old.as_ptr().add(1)));
        let terms = vld1q_f64(black_box(&[1.0f64, -2.0]).as_ptr());
        let sum = vaddq_f64(terms, vdupq_n_f64(black_box(0.875)));
        let mut mask = [0u64; 2];
        vst1q_u64(mask.as_mut_ptr(), vcltq_f64(sum, prev));
        assert_eq!(mask, [u64::MAX, 0]);
        vst1_f32(costs.as_mut_ptr().add(1), vcvt_f32_f64(vminq_f64(sum, prev)));
        assert_eq!(costs, [9.0, 1.875, -1.25, 9.0]);

        let mut values = [0.0f64; 2];
        let a = vld1q_f64(black_box(&[-0.0f64, 0.0]).as_ptr());
        let b = vld1q_f64(black_box(&[0.0f64, -0.0]).as_ptr());
        vst1q_f64(values.as_mut_ptr(), vminq_f64(a, b));
        assert_eq!(values[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(values[1].to_bits(), (-0.0f64).to_bits());
        let c = vld1q_f64(black_box(&[f64::NAN, 1.0]).as_ptr());
        let d = vld1q_f64(black_box(&[2.0f64, f64::NAN]).as_ptr());
        vst1q_f64(values.as_mut_ptr(), vminq_f64(c, d));
        assert!(values[0].is_nan() && values[1].is_nan());
        vst1q_u64(mask.as_mut_ptr(), vcltq_f64(c, d));
        assert_eq!(mask, [0, 0]);
    }
}

fn prefetch_hints() {
    let mut count = 0usize;
    let mut data = [1u8, 2, 3];
    unsafe {
        core::arch::asm!(
            "prfm pldl1keep, [{src}]",
            src = in(reg) { count += 1; data.as_ptr() },
            options(nostack, preserves_flags, readonly),
        );
        core::arch::asm!("prfm pstl1keep, [{}]", in(reg) data.as_mut_ptr(), options(nostack));
        core::arch::asm!("prfm pldl3strm, [{0}]", in(reg) data.as_ptr());
    }
    assert_eq!(count, 1);
    assert_eq!(data, [1, 2, 3]);
}

fn main() {
    prefetch_hints();
    masks_and_pairs();
    wide_masks_and_costs();
    let data: Vec<u8> = (0..300u32).map(|i| (i.wrapping_mul(2654435761) >> 24) as u8 | 0x80).collect();
    let neon = std::arch::is_aarch64_feature_detected!("neon");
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
