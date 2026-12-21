// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Texts are made of their needles' pieces, so that long matches fail.

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % limit
    }

    fn letter(&mut self) -> char {
        ['a', 'b', 'a', 'b', 'c', 'é'][self.below(6)]
    }

    /// It is periodic, but for at most two letters.
    fn needle(&mut self) -> Vec<char> {
        let (period, mut letters) = (1 + self.below(6), Vec::new());
        for index in 0..self.below(30) {
            let letter = if index < period { self.letter() } else { letters[index - period] };
            letters.push(letter);
        }
        for _ in 0..self.below(3) {
            let index = self.below(letters.len() + 1);
            letters.insert(index, self.letter());
        }
        letters
    }

    fn text(&mut self, needle: &[char]) -> String {
        let mut text = String::new();
        for _ in 0..self.below(8) {
            let (front, back) = needle.split_at(self.below(needle.len() + 1));
            for letter in [front, back, needle, front, back][self.below(5)] {
                text.push(*letter);
            }
            if self.below(3) == 0 {
                text.push(self.letter());
            }
        }
        text
    }
}

fn main() {
    let (mut random, mut digest, mut hits) = (Random(1), 0u64, 0);
    for _ in 0..60 {
        let letters = random.needle();
        let (text, needle) = (random.text(&letters), letters.iter().copied().collect::<String>());
        let (first, last) = (text.find(&needle), text.rfind(needle.as_str()));
        let counts = (text.split(&needle.as_str()).count(), text.rsplit(&needle).count());
        for number in [first.unwrap_or(999), last.unwrap_or(999), counts.0, counts.1] {
            digest = digest.wrapping_mul(1_000_003).wrapping_add(number as u64);
        }
        hits += first.is_some() as u32;
    }
    println!("{hits} {digest}");

    println!("{:?} {:?}", "aé=>ü=>".split_once("=>"), "aé=>ü=>".rsplit_once("ü="));
    println!("{:?} {:?} {:?}", "é".split("").collect::<Vec<_>>(), "ab".rfind(""), "".find("a"));
}
