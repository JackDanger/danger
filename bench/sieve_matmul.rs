use std::time::Instant;

const LIMIT: usize = 20_000_000;
const SIZE: usize = 256;

fn sieve(limit: usize) -> Vec<bool> {
    let mut composite = vec![false; limit + 1];
    composite[0] = true;
    composite[1] = true;
    let mut p = 2;
    while p * p <= limit {
        if !composite[p] {
            let mut multiple = p * p;
            while multiple <= limit {
                composite[multiple] = true;
                multiple += p;
            }
        }
        p += 1;
    }
    composite
}

fn multiply(a: &[u32], b: &[u32], c: &mut [u32], n: usize) {
    for i in 0..n {
        for k in 0..n {
            let scale = a[i * n + k];
            for j in 0..n {
                c[i * n + j] = c[i * n + j].wrapping_add(scale.wrapping_mul(b[k * n + j]));
            }
        }
    }
}

fn main() {
    let start = Instant::now();
    let composite = sieve(LIMIT);
    let primes = composite.iter().filter(|&&c| !c).count();
    let mut last = 0;
    for (i, &c) in composite.iter().enumerate().rev() {
        if !c {
            last = i;
            break;
        }
    }
    let sieved = start.elapsed();

    let a: Vec<u32> = (0..SIZE * SIZE).map(|i| (i as u32).wrapping_mul(2654435761) >> 20).collect();
    let b: Vec<u32> = (0..SIZE * SIZE).map(|i| (i as u32).wrapping_mul(40503) >> 4).collect();
    let mut c = vec![0u32; SIZE * SIZE];
    for _ in 0..4 {
        multiply(&a, &b, &mut c, SIZE);
    }
    let checksum = c.iter().fold(0u32, |sum, &x| sum.rotate_left(5) ^ x);
    let multiplied = start.elapsed() - sieved;

    println!("{} primes up to {}, the last {}; matrix checksum {:08x}", primes, LIMIT, last, checksum);
    eprintln!("sieve {:?}, matmul {:?}", sieved, multiplied);
    eprintln!("sieve_matmul: finished in {:?}", start.elapsed());
}
