// LZ77 hash-chain match finder + RLE/backref codec with full roundtrip verification.

const INPUT_LEN: usize = 256 * 1024;
const HASH_BITS: usize = 14;
const HASH_SIZE: usize = 1 << HASH_BITS;

fn hash4(data: &[u8], pos: usize) -> usize {
    let v = (data[pos] as u32)
        | ((data[pos + 1] as u32) << 8)
        | ((data[pos + 2] as u32) << 16)
        | ((data[pos + 3] as u32) << 24);
    ((v.wrapping_mul(2654435761u32)) >> (32 - HASH_BITS)) as usize
}

fn compress_lz(src: &[u8], dst: &mut Vec<u8>) {
    dst.clear();
    let mut table = vec![u32::MAX; HASH_SIZE];
    let mut i = 0usize;
    let n = src.len();
    while i < n {
        if i + 4 <= n {
            let h = hash4(src, i);
            let prev = table[h];
            table[h] = i as u32;
            if prev != u32::MAX {
                let p = prev as usize;
                let dist = i - p;
                if dist > 0 && dist <= 4095 {
                    let mut mlen = 0usize;
                    let max_len = (n - i).min(10);
                    while mlen < max_len && src[p + mlen] == src[i + mlen] {
                        mlen += 1;
                    }
                    if mlen >= 3 {
                        // Match token: 0x80 | ((mlen - 3) << 4) | (dist >> 8), dist & 0xff
                        dst.push(0x80 | (((mlen - 3) as u8) << 4) | ((dist >> 8) as u8));
                        dst.push((dist & 0xff) as u8);
                        i += mlen;
                        continue;
                    }
                }
            }
        }
        // Literal run up to 127 bytes
        let start = i;
        let mut lit_len = 1usize;
        i += 1;
        while i < n && lit_len < 127 {
            if i + 4 <= n {
                let h = hash4(src, i);
                let prev = table[h];
                if prev != u32::MAX {
                    let p = prev as usize;
                    let dist = i - p;
                    if dist > 0 && dist <= 4095 && src[p] == src[i] && src[p + 1] == src[i + 1] && src[p + 2] == src[i + 2] {
                        break;
                    }
                }
                table[h] = i as u32;
            }
            i += 1;
            lit_len += 1;
        }
        dst.push(lit_len as u8);
        dst.extend_from_slice(&src[start..start + lit_len]);
    }
}

fn decompress_lz(src: &[u8], dst: &mut Vec<u8>) {
    dst.clear();
    let mut i = 0usize;
    while i < src.len() {
        let tag = src[i];
        i += 1;
        if (tag & 0x80) == 0 {
            let len = tag as usize;
            dst.extend_from_slice(&src[i..i + len]);
            i += len;
        } else {
            let mlen = (((tag >> 4) & 0x07) as usize) + 3;
            let dist = (((tag & 0x0f) as usize) << 8) | (src[i] as usize);
            i += 1;
            let start = dst.len() - dist;
            for k in 0..mlen {
                let b = dst[start + k];
                dst.push(b);
            }
        }
    }
}

fn main() {
    let mut input = Vec::with_capacity(INPUT_LEN);
    let phrases: [&[u8]; 4] = [
        b"danger-verified-compute-kernel:",
        b"zero-cost-proof-guided-elision;",
        b"0123456789abcdef0123456789abcdef",
        b"inbounds-noalias-neon-vectorized!",
    ];
    let mut rng = 0xfeed_face_cafe_beefu64;
    while input.len() < INPUT_LEN {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        let p = phrases[((rng >> 32) as usize) & 3];
        let take = (((rng >> 40) as usize) % p.len()).max(4).min(INPUT_LEN - input.len());
        input.extend_from_slice(&p[..take]);
    }

    let mut comp = Vec::with_capacity(INPUT_LEN);
    let mut decomp = Vec::with_capacity(INPUT_LEN);
    let mut digest = 0u64;
    for r in 0..8usize {
        input[r * 997] ^= (r as u8).wrapping_mul(37);
        compress_lz(&input, &mut comp);
        decompress_lz(&comp, &mut decomp);
        assert_eq!(input, decomp, "roundtrip mismatch");
        digest = digest.wrapping_mul(131).wrapping_add(comp.len() as u64);
        for &b in &comp {
            digest = digest.wrapping_mul(33) ^ (b as u64);
        }
    }
    println!("lz_match {} {digest:016x}", comp.len());
}
