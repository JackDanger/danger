// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct Collatz {
    current: Option<u64>,
}

impl Iterator for Collatz {
    type Item = u64;

    fn next(&mut self) -> Option<Self::Item> {
        let n = self.current?;
        self.current = match n {
            1 => None,
            n if n % 2 == 0 => Some(n / 2),
            n => Some(3 * n + 1),
        };
        Some(n)
    }
}

fn collatz(start: u64) -> impl Iterator<Item = u64> {
    Collatz { current: Some(start) }
}

fn primes_up_to(limit: usize) -> Vec<usize> {
    let mut is_prime = vec![true; limit + 1];
    let mut i = 2;
    while i * i <= limit {
        if is_prime[i] {
            for multiple in (i * i..=limit).step_by(i) {
                is_prime[multiple] = false;
            }
        }
        i += 1;
    }
    (2..=limit).filter(|&n| is_prime[n]).collect()
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn main() {
    let chain: Vec<String> = collatz(12).map(|n| n.to_string()).collect();
    println!("{}", chain.join(" -> "));

    let (start, length) = (1..1000)
        .map(|n| (n, collatz(n).count()))
        .max_by_key(|&(_, length)| length)
        .unwrap();
    let peak = collatz(start).max().unwrap_or(start);
    println!("Longest chain below 1000 starts at {start}: {length} terms, peak {peak}");

    let primes = primes_up_to(100);
    println!("{} primes up to 100, starting {:?}", primes.len(), &primes[..5]);

    let twins: Vec<_> = primes
        .windows(2)
        .filter(|pair| pair[1] - pair[0] == 2)
        .map(|pair| (pair[0], pair[1]))
        .collect();
    println!("Twin primes: {twins:?}");

    print!("Largest three:");
    for p in primes.iter().rev().take(3) {
        print!(" {p} ({p:#b})");
    }
    println!();

    let lcm = (1..=15).fold(1, |acc, n| acc / gcd(acc, n) * n);
    println!("Smallest number divisible by 1 through 15: {lcm}");
}
