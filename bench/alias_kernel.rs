use std::time::Instant;

const LENGTH: usize = 64;
const ROUNDS: u32 = 20_000_000;

#[inline(never)]
fn blend(out: &mut [u32], first: &[u32], second: &[u32], weights: &[u32]) {
    let n = out.len().min(first.len()).min(second.len());
    for i in 0..n {
        out[i] = out[i].wrapping_add(first[i].wrapping_mul(weights[0])).wrapping_add(second[i].wrapping_mul(weights[1]));
    }
}

#[inline(never)]
fn shift_into(out: &mut [u32], from: &[u32]) {
    let n = out.len().min(from.len());
    for i in 0..n {
        out[i] = from[i].rotate_left(7) ^ out[i];
    }
}

fn main() {
    let start = Instant::now();
    let first: Vec<u32> = (0..LENGTH as u32).map(|i| i.wrapping_mul(2654435761)).collect();
    let second: Vec<u32> = (0..LENGTH as u32).map(|i| i.wrapping_mul(40503) ^ 0x9e37).collect();
    let mut out = vec![1u32; LENGTH];
    let mut scratch = vec![0u32; LENGTH];
    let mut weights = [3u32, 5u32];
    for round in 0..ROUNDS {
        weights[0] = round | 1;
        blend(&mut out, &first, &second, &weights);
        shift_into(&mut scratch, &out);
    }
    let checksum = scratch.iter().fold(0u32, |sum, &x| sum.rotate_left(3) ^ x);
    println!("alias_kernel checksum {checksum:08x}");
    eprintln!("alias_kernel: finished in {:?}", start.elapsed());
}
