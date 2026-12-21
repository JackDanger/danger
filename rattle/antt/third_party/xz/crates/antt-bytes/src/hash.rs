// SPDX-License-Identifier: 0BSD
// The C code is based on the public domain SHA-256 code found from
// Crypto++ Library 5.5.1 released in 2007: https://www.cryptopp.com/
// A few minor tweaks have been made in liblzma.
// Authors:    Wei Dai
//             Lasse Collin
// Modified by Anthropic, 2026-12-15

//! SHA-256 (FIPS 180-4), with no third-party code, for the verdict-cache content hashes of
//! `antt_text::digest`.
//!
//! What it is for: the elaborator's cache keeps, with a verdict, a content hash of every interface that the check read and
//! every body it looked through (`docs/parallelism.md`), and takes the
//! verdict again only while every hash kept with it still matches, so a collision would be a
//! wrong verdict. Hence a 256-bit cryptographic hash over an explicit, injective encoding of terms
//! (`antt_text::digest` states the encoding).
//! (It is ≈ one page, checked against the NIST test vectors below.)
//!
//! This file's own code is plain and portable: no `unsafe` (the crate forbids it), no platform
//! intrinsics, no attempt at constant time (nothing secret is hashed). Its compression code serves a
//! CPU that has no SHA instructions. Where the CPU has them, whole blocks go to the code for them in
//! antt-appendvec (`Sha256::compress_all`). The tests below compare the two.

/// A SHA-256 digest.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Digest(pub [u8; 32]);

impl std::fmt::Debug for Digest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_hex())
    }
}

impl Digest {
    pub fn to_hex(&self) -> String {
        let digit = |d: u8| char::from(b"0123456789abcdef"[usize::from(d)]);
        let mut hex = String::with_capacity(64);
        hex.extend(self.0.iter().flat_map(|b| [digit(b >> 4), digit(b & 15)]));
        hex
    }
}

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// An incremental SHA-256 state: `update` with bytes, `finish` for the digest.
#[derive(Clone)]
pub struct Sha256 {
    h: [u32; 8],
    /// bytes not yet forming a whole 64-byte block
    buf: [u8; 64],
    buf_len: usize,
    /// total message length in bytes so far
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

impl Sha256 {
    pub fn new() -> Sha256 {
        Sha256 {
            h: H0,
            buf: [0; 64],
            buf_len: 0,
            len: 0,
        }
    }

    #[inline]
    pub fn update(&mut self, mut data: &[u8]) {
        self.len = self.len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress_all(&[block]);
                self.buf_len = 0;
            }
        }
        let (blocks, rest) = data.as_chunks::<64>();
        if !blocks.is_empty() {
            self.compress_all(blocks);
        }
        if !rest.is_empty() {
            self.buf[..rest.len()].copy_from_slice(rest);
            self.buf_len = rest.len();
        }
    }

    /// [`Sha256::compress`] for each of `blocks` in turn: by the CPU's SHA instructions if it has them, else by the code
    /// here. (`sha256_by_the_cpu` is named through `super` because antt-elab's build script and the kernel's tests compile this
    /// file by its path. The script cannot use this crate's dependencies, so it has a function of that name that always says no.)
    fn compress_all(&mut self, blocks: &[[u8; 64]]) {
        if !super::sha256_by_the_cpu(&mut self.h, blocks) {
            blocks.iter().for_each(|block| self.compress(block));
        }
    }

    pub fn finish(mut self) -> Digest {
        let bit_len = self.len.wrapping_mul(8);
        // padding: 0x80, zeros to 56 mod 64, then the 64-bit big-endian bit length
        let mut pad = [0u8; 72];
        pad[0] = 0x80;
        let pad_len = if self.buf_len < 56 {
            56 - self.buf_len
        } else {
            120 - self.buf_len
        };
        self.update_no_len(&pad[..pad_len]);
        self.update_no_len(&bit_len.to_be_bytes());
        let mut out = [0u8; 32];
        for (i, w) in self.h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
        }
        Digest(out)
    }

    /// `update` without counting the bytes toward the message length (for the padding).
    fn update_no_len(&mut self, data: &[u8]) {
        let len = self.len;
        self.update(data);
        self.len = len;
    }

    /// FIPS 180-4, 6.2.2, unrolled for speed: the eight working variables change their roles and are not moved, and only the newest sixteen words of the
    /// message schedule are kept. The rotations of each Σ and σ are nested: by 9, 11 and 2 in turn is by 22, 13 and 2.
    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 16];
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        macro_rules! round {
            ($a:ident $b:ident $c:ident $d:ident $e:ident $f:ident $g:ident $h:ident, $k:expr, $w:expr) => {
                let t1 = $h.wrapping_add($k).wrapping_add($w);
                let s1 = (($e.rotate_right(14) ^ $e).rotate_right(5) ^ $e).rotate_right(6);
                let t1 = t1.wrapping_add($g ^ ($e & ($f ^ $g))).wrapping_add(s1);
                $d = $d.wrapping_add(t1);
                let s0 = (($a.rotate_right(9) ^ $a).rotate_right(11) ^ $a).rotate_right(2);
                $h = (t1.wrapping_add(($a & $b) ^ ($c & ($a ^ $b)))).wrapping_add(s0);
            };
        }
        // rounds `t + j` to `t + j + 7`, with the words that `word` puts into the places `j` to `j + 7`
        macro_rules! eight {
            ($t:expr, $j:expr, $word:ident) => {
                round!(a b c d e f g h, K[$t + $j], $word!($j));
                round!(h a b c d e f g, K[$t + $j + 1], $word!($j + 1));
                round!(g h a b c d e f, K[$t + $j + 2], $word!($j + 2));
                round!(f g h a b c d e, K[$t + $j + 3], $word!($j + 3));
                round!(e f g h a b c d, K[$t + $j + 4], $word!($j + 4));
                round!(d e f g h a b c, K[$t + $j + 5], $word!($j + 5));
                round!(c d e f g h a b, K[$t + $j + 6], $word!($j + 6));
                round!(b c d e f g h a, K[$t + $j + 7], $word!($j + 7));
            };
        }
        macro_rules! read {
            ($j:expr) => {{
                w[$j] = u32::from_be_bytes(block.as_chunks::<4>().0[$j]);
                w[$j]
            }};
        }
        macro_rules! next {
            ($j:expr) => {{
                let (x, y) = (w[($j + 1) % 16], w[($j + 14) % 16]);
                w[$j] = (w[$j].wrapping_add(w[($j + 9) % 16]))
                    .wrapping_add((x.rotate_right(11) ^ x).rotate_right(7) ^ (x >> 3))
                    .wrapping_add((y.rotate_right(2) ^ y).rotate_right(17) ^ (y >> 10));
                w[$j]
            }};
        }
        eight!(0, 0, read);
        eight!(0, 8, read);
        for t in [16, 32, 48] {
            eight!(t, 0, next);
            eight!(t, 8, next);
        }
        for (x, y) in self.h.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *x = x.wrapping_add(y);
        }
    }

    /// One-shot.
    pub fn digest(data: &[u8]) -> Digest {
        let mut s = Sha256::new();
        s.update(data);
        s.finish()
    }

    // ---- the explicit encoding primitives `antt_text::digest` builds on (fixed width, little-endian;
    // variable-length data length-prefixed, so concatenations cannot collide) ----

    #[inline]
    pub fn u8(&mut self, x: u8) {
        self.update(&[x]);
    }
    #[inline]
    pub fn u32(&mut self, x: u32) {
        self.update(&x.to_le_bytes());
    }
    #[inline]
    pub fn u64(&mut self, x: u64) {
        self.update(&x.to_le_bytes());
    }
    /// A length-prefixed byte string.
    #[inline]
    pub fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.update(b);
    }
    #[inline]
    pub fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
    #[inline]
    pub fn digest_in(&mut self, d: &Digest) {
        self.update(&d.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(d: Digest) -> String {
        d.to_hex()
    }

    /// FIPS 180-4 / NIST CSRC example vectors.
    #[test]
    fn nist_vectors() {
        assert_eq!(
            hex(Sha256::digest(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(Sha256::digest(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex(Sha256::digest(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        assert_eq!(
            hex(Sha256::digest(
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
            )),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        // one million 'a's, fed in uneven pieces to exercise the buffering
        let mut s = Sha256::new();
        let chunk = [b'a'; 1000];
        for i in 0..1000 {
            let k = (i * 7) % 1000; // split each 1000-byte chunk at a moving point
            s.update(&chunk[..k]);
            s.update(&chunk[k..]);
        }
        assert_eq!(
            hex(s.finish()),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }

    /// Block-boundary lengths (55, 56, 57, 63, 64, 65 bytes) against the one-shot path, and
    /// incremental == one-shot for every split point of a 130-byte message.
    #[test]
    fn padding_boundaries_and_incremental_agreement() {
        // known answers for n × 'a' at the padding boundaries (computed with a reference SHA-256)
        let known: [(usize, &str); 6] = [
            (
                55,
                "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
            ),
            (
                56,
                "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
            ),
            (
                57,
                "f13b2d724659eb3bf47f2dd6af1accc87b81f09f59f2b75e5c0bed6589dfe8c6",
            ),
            (
                63,
                "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
            ),
            (
                64,
                "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
            ),
            (
                65,
                "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
            ),
        ];
        for (n, want) in known {
            let msg = vec![b'a'; n];
            assert_eq!(hex(Sha256::digest(&msg)), want, "{n} bytes");
        }
        let msg: Vec<u8> = (0..130u32).map(|i| (i * 37 % 251) as u8).collect();
        let one = Sha256::digest(&msg);
        for cut in 0..=msg.len() {
            let mut s = Sha256::new();
            s.update(&msg[..cut]);
            s.update(&msg[cut..]);
            assert_eq!(s.finish(), one, "split at {cut}");
        }
    }

    /// The digest by the code of this file alone, whatever the CPU has: the padding is made by hand, and each block goes
    /// to [`Sha256::compress`].
    fn portable(data: &[u8]) -> Digest {
        let mut padded = data.to_vec();
        padded.push(0x80);
        while padded.len() % 64 != 56 {
            padded.push(0);
        }
        padded.extend((data.len() as u64 * 8).to_be_bytes());
        let mut s = Sha256::new();
        for block in padded.as_chunks::<64>().0 {
            s.compress(block);
        }
        let mut out = [0u8; 32];
        for (i, w) in s.h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&w.to_be_bytes());
        }
        Digest(out)
    }

    /// On a CPU that has SHA instructions the tests above never come to [`Sha256::compress`]. Here it meets the same
    /// vectors by itself.
    #[test]
    fn the_portable_code_meets_the_vectors() {
        for (message, expected) in [
            (
                Vec::new(),
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                b"abc".to_vec(),
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(),
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
            (
                vec![b'a'; 1_000_000],
                "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
            ),
        ] {
            assert_eq!(hex(portable(&message)), expected, "{} bytes", message.len());
        }
    }

    /// The CPU's instructions and the portable code give one digest: for every length up to five blocks, so on both sides
    /// of each edge of a block and of the padding, and for 200 longer messages; each whole and in two pieces. On a CPU
    /// without the instructions the portable code is compared with itself (`--nocapture` shows a line that says so).
    #[test]
    fn the_cpus_instructions_and_the_portable_code_agree() {
        // (a linear congruential generator's high bits: bytes and lengths with no pattern, the same in every run)
        let mut x = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = || {
            x = x
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (x >> 33) as usize
        };
        let bytes: Vec<u8> = (0..70_000).map(|_| next() as u8).collect();
        let longer: Vec<usize> = (0..200).map(|_| next() % bytes.len()).collect();
        for n in (0..=320).chain(longer) {
            // (taken from the end, so that the messages begin at every alignment)
            let message = &bytes[bytes.len() - n..];
            let expected = portable(message);
            assert_eq!(Sha256::digest(message), expected, "{n} bytes");
            let cut = next() % (n + 1);
            let mut s = Sha256::new();
            s.update(&message[..cut]);
            s.update(&message[cut..]);
            assert_eq!(s.finish(), expected, "{n} bytes, split at {cut}");
        }
        if !super::super::sha256_by_the_cpu(&mut [0; 8], &[]) {
            eprintln!(
                "this CPU has no SHA instructions: the portable code was compared with itself"
            );
        }
    }
}
