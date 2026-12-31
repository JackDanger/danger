// SIMD byte scan + LUT classification + pairwise/zip/saturating lane ops.
// Exercises native AArch64 NEON lowering on ARM64 and verifies bit-for-bit parity with rustc -O.

const LEN: usize = 1 << 19; // 512 KiB

#[cfg(target_arch = "aarch64")]
fn scan_block(buf: &[u8], lut: &[u8; 16]) -> (u64, u64, u8) {
    use core::arch::aarch64::*;
    let mut sum_lo: u64 = 0;
    let mut eq_hits: u64 = 0;
    let mut max_byte: u8 = 0;

    unsafe {
        let tbl = vld1q_u8(lut.as_ptr());
        let mask_lo = vdupq_n_u8(0x0f);
        let needle = vdupq_n_u8(b':');
        let one = vdupq_n_u8(1);
        let bump = vdupq_n_u8(7);

        let mut i = 0;
        while i + 32 <= buf.len() {
            let a = vld1q_u8(buf.as_ptr().add(i));
            let b = vld1q_u8(buf.as_ptr().add(i + 16));

            // Nibble LUT lookup + saturating add + pairwise widen
            let la = vqtbl1q_u8(tbl, vandq_u8(a, mask_lo));
            let lb = vqtbl1q_u8(tbl, vandq_u8(b, mask_lo));
            let sat = vqaddq_u8(la, bump);
            let zipped = vzip1q_u8(sat, lb);
            let unzipped = vuzp1q_u8(zipped, lb);
            let p16 = vpaddlq_u8(unzipped);
            let p32 = vpadalq_u16(vdupq_n_u32(0), p16);
            sum_lo = sum_lo.wrapping_add(vaddvq_u32(p32) as u64);

            // Equality hit count
            let eq_a = vandq_u8(vceqq_u8(a, needle), one);
            let eq_b = vandq_u8(vceqq_u8(b, needle), one);
            let eq_sum = vaddq_u8(eq_a, eq_b);
            let eq16 = vpaddlq_u8(eq_sum);
            let eq32 = vpadalq_u16(vdupq_n_u32(0), eq16);
            eq_hits = eq_hits.wrapping_add(vaddvq_u32(eq32) as u64);

            // Vector max
            let m = vmaxvq_u8(vmaxq_u8(a, b));
            if m > max_byte {
                max_byte = m;
            }
            i += 32;
        }
    }
    (sum_lo, eq_hits, max_byte)
}

#[cfg(not(target_arch = "aarch64"))]
fn scan_block(buf: &[u8], lut: &[u8; 16]) -> (u64, u64, u8) {
    let mut sum_lo: u64 = 0;
    let mut eq_hits: u64 = 0;
    let mut max_byte: u8 = 0;
    let mut i = 0;
    while i + 32 <= buf.len() {
        let a = &buf[i..i + 16];
        let b = &buf[i + 16..i + 32];
        let mut sat = [0u8; 16];
        let mut lb = [0u8; 16];
        for k in 0..16 {
            sat[k] = lut[(a[k] & 0x0f) as usize].saturating_add(7);
            lb[k] = lut[(b[k] & 0x0f) as usize];
            if a[k] == b':' {
                eq_hits += 1;
            }
            if b[k] == b':' {
                eq_hits += 1;
            }
            let m = if a[k] > b[k] { a[k] } else { b[k] };
            if m > max_byte {
                max_byte = m;
            }
        }
        // vzip1q_u8(sat, lb) -> [sat[0], lb[0], ..., sat[7], lb[7]]
        // vuzp1q_u8(zipped, lb) -> [sat[0..8], lb[0], lb[2], ..., lb[14]]
        for k in 0..8 {
            sum_lo = sum_lo.wrapping_add(sat[k] as u64);
            sum_lo = sum_lo.wrapping_add(lb[2 * k] as u64);
        }
        i += 32;
    }
    (sum_lo, eq_hits, max_byte)
}

fn main() {
    let mut buf = vec![0u8; LEN];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for b in buf.iter_mut() {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *b = (x & 0xff) as u8;
    }
    let lut: [u8; 16] = [3, 11, 29, 47, 71, 97, 127, 151, 179, 199, 211, 229, 239, 241, 250, 254];
    let mut total_sum = 0u64;
    let mut total_hits = 0u64;
    let mut peak = 0u8;
    for round in 0..32u8 {
        buf[(round as usize) * 1024] = b':';
        let (s, h, m) = scan_block(&buf, &lut);
        total_sum = total_sum.wrapping_add(s);
        total_hits = total_hits.wrapping_add(h);
        if m > peak {
            peak = m;
        }
    }
    println!("simd_scan {total_sum:016x} {total_hits:016x} {peak:02x}");
}
