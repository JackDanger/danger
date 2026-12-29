//! Numbers packed into as few bits as the largest of them needs, each with a place of its own.

use std::io;

/// Numbers of as many bits each as the largest needs.
#[derive(Default)]
pub(super) struct Bits {
    pub width: u32,
    pub words: Vec<u64>,
}

impl Bits {
    pub fn new(width: u32, count: usize) -> io::Result<Self> {
        let size = Self::size(width, count).ok_or_else(|| io::Error::other("too many numbers to pack"))?;
        let mut words = Vec::new();
        words.try_reserve_exact(size).map_err(io::Error::other)?;
        words.resize(size, 0);
        Ok(Bits { width, words })
    }

    /// The bits that numbers up to `most` need.
    pub fn width(most: u64) -> u32 {
        u64::BITS - most.leading_zeros()
    }

    /// The words that `count` numbers take.
    pub fn size(width: u32, count: usize) -> Option<usize> {
        Some(count.checked_mul(width as usize)?.div_ceil(64))
    }

    pub fn set(&mut self, i: usize, value: u64) {
        if self.width == 0 {
            return;
        }
        let at = i * self.width as usize;
        let (word, shift) = (at / 64, (at % 64) as u32);
        self.words[word] |= value << shift;
        if shift + self.width > 64 {
            self.words[word + 1] |= value >> (64 - shift);
        }
    }

    #[inline]
    pub fn get(&self, i: usize) -> u64 {
        if self.width == 0 {
            return 0;
        }
        let at = i * self.width as usize;
        let (word, shift) = (at / 64, (at % 64) as u32);
        let mut value = self.words[word] >> shift;
        if shift + self.width > 64 {
            value |= self.words[word + 1] << (64 - shift);
        }
        value & (u64::MAX >> (64 - self.width))
    }
}

/// Numbers that are close to each other, each as what it is above the least of them.
pub(super) struct Near {
    least: u64,
    bits: Bits,
}

impl Near {
    pub fn of(numbers: impl Iterator<Item = u64> + Clone) -> io::Result<Self> {
        let least = numbers.clone().min().unwrap_or(0);
        let most = numbers.clone().max().unwrap_or(0);
        let mut bits = Bits::new(Bits::width(most - least), numbers.clone().count())?;
        numbers.enumerate().for_each(|(i, number)| bits.set(i, number - least));
        Ok(Near { least, bits })
    }

    #[inline]
    pub fn get(&self, i: usize) -> u64 {
        self.least + self.bits.get(i)
    }

    pub fn bytes(&self) -> usize {
        self.bits.words.capacity() * 8
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_of_every_width_are_read_back() {
        for width in 0..=64 {
            for least in [0, 1, u64::MAX >> width.min(63) >> 1] {
                let most = if width == 0 { 0 } else { u64::MAX >> (64 - width) };
                let numbers: Vec<u64> = (0..200u64).map(|k| least.saturating_add(k.wrapping_mul(0x9e37_79b9_7f4a_7c15) & most)).chain([least, least.saturating_add(most)]).collect();
                let near = Near::of(numbers.iter().copied()).unwrap();
                assert!(near.bits.width <= width);
                assert!(numbers.iter().enumerate().all(|(i, &number)| near.get(i) == number), "{width} {least}");
            }
        }
        assert_eq!(Near::of(std::iter::empty()).unwrap().bytes(), 0);
    }
}
