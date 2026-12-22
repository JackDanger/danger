fn depth(n: u64, pad: [u64; 64]) -> u64 {
    if n == 0 { pad[3] } else { depth(n - 1, pad) + pad[(n % 64) as usize] }
}

fn main() {
    println!("shallow {}", depth(1000, [1; 64]));
    println!("deep {}", depth(100_000_000, [1; 64]));
}
