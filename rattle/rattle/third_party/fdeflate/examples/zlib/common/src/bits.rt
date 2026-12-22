// Modified by Anthropic, 2026-12-14

//! Reads the input as bits, the lowest of each byte first.

use bytes::load64;

/// The next `count` bits are the low bits of `word`, and the byte at `next` follows them.
/// Above them, `word` may hold some more of the input, and then zeros.
#[derive(Clone, Copy)]
pub struct Bits {
    pub word: u64,
    pub count: u64,
    pub next: usize,
}

impl Bits {
    /// Loads 64 bits, and counts at least 56 of them.
    #[inline(always)]
    pub fn refill(self, input: &[u8]) -> Bits
        requires reads { specs.Reads input.now self 0 }
        requires inside { self.next + 8 ≤ length input.now }
        ensures reads { specs.Reads input.now result 64 }
        ensures stays { specs.position result ≡ specs.position self }
        ensures full { 56 ≤ result.count }
    {
        Bits {
            word: self.word | load64(input, self.next) << self.count,
            count: self.count | 56,
            next: self.next + ((self.count ^ 63) >> 3) as usize,
        }
    }

    /// The same anywhere. It loads zeros past the end of the input, and doesn't count them.
    #[inline(always)]
    pub fn fill(self, input: &[u8]) -> Bits
        requires { specs.Reads input.now self 0 }
        ensures reads { specs.Reads input.now result 64 }
        ensures stays { specs.position result ≡ specs.position self }
        ensures full { 56 ≤ result.count ⊎ (result.next ≡ length input.now) }
    {
        if input.len() - self.next >= 8 {
            self.refill(input)
        } else {
            self.fill_last(input)
        }
    }

    #[inline(never)]
    fn fill_last(self, input: &[u8]) -> Bits
        requires reads { specs.Reads input.now self 0 }
        requires last { length input.now < self.next + 8 }
        ensures reads { specs.Reads input.now result 64 }
        ensures stays { specs.position result ≡ specs.position self }
        ensures full { 56 ≤ result.count ⊎ (result.next ≡ length input.now) }
    {
        let mut last = [0; 8];
        bytes::put(&mut last, 0, input.split_at(self.next).1);
        let taken = (input.len() - self.next).min(((63 - self.count) / 8) as usize);
        Bits {
            word: self.word | load64(&last, 0) << self.count,
            count: self.count + taken as u64 * 8,
            next: self.next + taken,
        }
    }

    #[inline(always)]
    pub fn skip(self, count: u64) -> Bits
        requires { count ≤ self.count × self.count < 64 }
        ensures word { result.word ≡ self.word / 2 ^ count }
        ensures count { result.count ≡ self.count - count }
        ensures next { result.next ≡ self.next }
        ensures reads {
            (input : List ℕ) (n : ℕ)
            → specs.Reads input self n
            → specs.Reads input result (n - count) × (specs.position result ≡ specs.position self + count)
        }
    {
        Bits {
            word: self.word >> count,
            count: self.count - count,
            next: self.next,
        }
    }

    /// The first byte of which no bit was taken.
    pub fn byte(self) -> usize
        requires { self.count ≤ self.next * 8 }
        ensures { result ≡ (specs.position self + 7) / 8 }
    {
        self.next - (self.count / 8) as usize
    }
}
