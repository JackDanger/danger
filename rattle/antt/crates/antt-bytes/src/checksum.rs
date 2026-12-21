// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! XXH64, the checksum that guards a cached file's BYTES against damage (a flipped bit, an edit by hand). It is Yann Collet's xxHash, the 64-bit variant with seed 0, as its specification gives it
//! (<https://github.com/Cyan4973/xxHash/blob/dev/doc/xxhash_spec.md>). It is no cryptographic hash: whoever wants two files
//! with one sum can make them. Forged files are outside antt's threat model. A source's hash, a
//! module's content hash and the kernel items' content hashes are SHA-256. An author can also make two TEXTS whose honest files have
//! one sum, so equal sums never show that two things are the same.

const P1: u64 = 0x9E37_79B1_85EB_CA87;
const P2: u64 = 0xC2B2_AE3D_27D4_EB4F;
const P3: u64 = 0x1656_67B1_9E37_79F9;
const P4: u64 = 0x85EB_CA77_C2B2_AE63;
const P5: u64 = 0x27D4_EB2F_1656_67C5;

/// The sum of the bytes given so far, in pieces of any length ([`Xxh64::update`]).
pub struct Xxh64 {
    lanes: [u64; 4],
    /// the bytes given since the last whole stripe of 32: the first `held` of these
    tail: [u8; 32],
    held: usize,
    total: u64,
}

fn round(lane: u64, input: u64) -> u64 {
    lane.wrapping_add(input.wrapping_mul(P2))
        .rotate_left(31)
        .wrapping_mul(P1)
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().expect("eight bytes"))
}

impl Xxh64 {
    pub fn new() -> Xxh64 {
        Xxh64 {
            lanes: [P1.wrapping_add(P2), P2, 0, 0u64.wrapping_sub(P1)],
            tail: [0; 32],
            held: 0,
            total: 0,
        }
    }

    fn stripe(lanes: &mut [u64; 4], stripe: &[u8]) {
        for (lane, input) in lanes.iter_mut().zip(stripe.as_chunks::<8>().0) {
            *lane = round(*lane, word(input));
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        self.total = self.total.wrapping_add(bytes.len() as u64);
        if self.held > 0 {
            let take = bytes.len().min(32 - self.held);
            self.tail[self.held..self.held + take].copy_from_slice(&bytes[..take]);
            (self.held, bytes) = (self.held + take, &bytes[take..]);
            if self.held < 32 {
                return;
            }
            Xxh64::stripe(&mut self.lanes, &self.tail);
            self.held = 0;
        }
        let (stripes, rest) = bytes.as_chunks::<32>();
        for stripe in stripes {
            Xxh64::stripe(&mut self.lanes, stripe);
        }
        self.tail[..rest.len()].copy_from_slice(rest);
        self.held = rest.len();
    }

    pub fn finish(self) -> u64 {
        let [a, b, c, d] = self.lanes;
        let mut h = match self.total >= 32 {
            true => {
                let mixed = (a.rotate_left(1))
                    .wrapping_add(b.rotate_left(7))
                    .wrapping_add(c.rotate_left(12))
                    .wrapping_add(d.rotate_left(18));
                self.lanes.iter().fold(mixed, |h, &lane| {
                    (h ^ round(0, lane)).wrapping_mul(P1).wrapping_add(P4)
                })
            }
            false => P5,
        };
        h = h.wrapping_add(self.total);
        let mut rest = &self.tail[..self.held];
        while rest.len() >= 8 {
            h = (h ^ round(0, word(rest)))
                .rotate_left(27)
                .wrapping_mul(P1)
                .wrapping_add(P4);
            rest = &rest[8..];
        }
        if rest.len() >= 4 {
            let four = u32::from_le_bytes(rest[..4].try_into().expect("four bytes"));
            h = (h ^ u64::from(four).wrapping_mul(P1))
                .rotate_left(23)
                .wrapping_mul(P2)
                .wrapping_add(P3);
            rest = &rest[4..];
        }
        for &byte in rest {
            h = (h ^ u64::from(byte).wrapping_mul(P5))
                .rotate_left(11)
                .wrapping_mul(P1);
        }
        h = (h ^ (h >> 33)).wrapping_mul(P2);
        h = (h ^ (h >> 29)).wrapping_mul(P3);
        h ^ (h >> 32)
    }
}

#[cfg(test)]
mod tests {
    use super::Xxh64;

    fn sum(pieces: &[&[u8]]) -> u64 {
        let mut h = Xxh64::new();
        pieces.iter().for_each(|p| h.update(p));
        h.finish()
    }

    /// `n` bytes that repeat with no short period
    fn pattern(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 131 + (i >> 8) * 7 + 5) as u8).collect()
    }

    /// The sums are those of the reference implementation (python-xxhash 3, `xxh64`, seed 0). The lengths go round every
    /// branch: under a stripe, whole stripes, and each kind of rest.
    #[test]
    fn the_sums_are_those_of_the_reference() {
        assert_eq!(sum(&[b"abc"]), 0x44bc_2cf5_ad77_0999);
        assert_eq!(
            sum(&[b"Nobody inspects the spammish repetition"]),
            0xfbce_a83c_8a37_8bf1
        );
        for (n, expected) in [
            (0, 0xef46_db37_51d8_e999_u64),
            (1, 0x50ff_15a8_1340_970f),
            (3, 0x8c70_4fa7_bd71_2bdf),
            (4, 0xd71f_1e99_6cd4_cb3a),
            (7, 0xf782_c384_8e53_2481),
            (8, 0xe1df_83c2_69c4_9579),
            (15, 0xca39_c52c_b883_2594),
            (31, 0x87c2_cbbb_147a_5ad0),
            (32, 0x35fd_97a9_e414_1fa0),
            (33, 0xf750_77d1_257c_a1b2),
            (63, 0x7d79_0ad7_d27b_d8c0),
            (64, 0x2ce0_1112_832b_1039),
            (65, 0x5c33_2765_8d1b_b405),
            (100, 0x4568_dd5b_02a2_e5e3),
            (1000, 0x4460_29d5_6de4_6a49),
            (4096, 0x76a7_c66f_bf82_39ad),
            (100_003, 0xaa3d_6e1c_838c_3726),
        ] {
            assert_eq!(sum(&[&pattern(n)]), expected, "{n} bytes");
        }
    }

    /// How the bytes are cut into pieces does not show.
    #[test]
    fn the_pieces_do_not_show() {
        let all = pattern(300);
        let whole = sum(&[&all]);
        for cut in 0..=all.len() {
            assert_eq!(sum(&[&all[..cut], &all[cut..]]), whole, "cut at {cut}");
        }
        let bytes: Vec<&[u8]> = all.chunks(1).collect();
        assert_eq!(sum(&bytes), whole);
        let sevens: Vec<&[u8]> = all.chunks(7).collect();
        assert_eq!(sum(&sevens), whole);
    }
}
