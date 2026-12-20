use std::time::Instant;

fn steps(mut n: u64) -> u32 {
    let mut count = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        count += 1;
    }
    count
}

fn main() {
    let start = Instant::now();
    let mut best = (0u64, 0u32);
    let mut total = 0u64;
    for n in 1..3_000_000u64 {
        let s = steps(n);
        total += s as u64;
        if s > best.1 {
            best = (n, s);
        }
    }
    println!("longest below 3000000: {} with {} steps, total {}", best.0, best.1, total);
    eprintln!("collatz: finished in {:?}", start.elapsed());
}
