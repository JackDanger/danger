// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const LIMIT: usize = 100;

fn sieve(limit: usize) -> Vec<usize> {
    let mut is_prime = vec![true; limit + 1];
    let mut n = 2;
    while n * n <= limit {
        if is_prime[n] {
            for multiple in (n * n..=limit).step_by(n) {
                is_prime[multiple] = false;
            }
        }
        n += 1;
    }
    (2..=limit).filter(|&n| is_prime[n]).collect()
}

/// Yields the prime factors of a number, smallest first.
struct Factors {
    remaining: u64,
    divisor: u64,
}

impl Factors {
    fn of(n: u64) -> Self {
        Factors { remaining: n, divisor: 2 }
    }
}

impl Iterator for Factors {
    type Item = u64;

    fn next(&mut self) -> Option<Self::Item> {
        while self.remaining > 1 {
            if self.remaining % self.divisor == 0 {
                self.remaining /= self.divisor;
                return Some(self.divisor);
            }
            self.divisor += 1;
        }
        None
    }
}

#[derive(Debug)]
enum Kind {
    Deficient,
    Perfect,
    Abundant { excess: u64 },
}

fn classify(n: u64) -> Kind {
    match (1..n).filter(|d| n % d == 0).sum::<u64>() {
        sum if sum == n => Kind::Perfect,
        sum if sum > n => Kind::Abundant { excess: sum - n },
        _ => Kind::Deficient,
    }
}

fn main() {
    let primes = sieve(LIMIT);
    println!("There are {} primes up to {LIMIT}", primes.len());
    println!("The first ten: {:?}", &primes[..10]);

    let twins: Vec<(usize, usize)> = primes
        .windows(2)
        .filter(|pair| pair[1] - pair[0] == 2)
        .map(|pair| (pair[0], pair[1]))
        .collect();
    println!("Twin primes: {twins:?}");

    for n in [28, 97, 360, 496, 1001] {
        let factors: Vec<String> = Factors::of(n).map(|f| f.to_string()).collect();
        println!("{n:>4} = {} ({:?})", factors.join(" x "), classify(n));
    }

    if let Some(largest) = Factors::of(9_876_543_210).max() {
        println!("The largest prime factor of 9876543210 is {largest}");
    }
}
