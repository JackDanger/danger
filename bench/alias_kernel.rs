use std::time::Instant;

const LENGTH: usize = 64;
const ROUNDS: u32 = 20_000_000;

type Row = [u32; LENGTH];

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

#[inline(never)]
fn blend_rows(out: &mut Row, first: &Row, second: &Row, weights: &[u32; 2]) {
    for i in 0..LENGTH {
        out[i] = out[i].wrapping_add(first[i].wrapping_mul(weights[0])).wrapping_add(second[i].wrapping_mul(weights[1]));
    }
}

#[inline(never)]
fn shift_row(out: &mut Row, from: &Row) {
    for i in 0..LENGTH {
        out[i] = from[i].rotate_left(7) ^ out[i];
    }
}

fn checksum(values: &[u32]) -> u32 {
    values.iter().fold(0u32, |sum, &x| sum.rotate_left(3) ^ x)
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
    let sliced = start.elapsed();

    let mut first_row: Row = [0; LENGTH];
    let mut second_row: Row = [0; LENGTH];
    first_row.copy_from_slice(&first);
    second_row.copy_from_slice(&second);
    let mut out_row: Row = [1; LENGTH];
    let mut scratch_row: Row = [0; LENGTH];
    for round in 0..ROUNDS {
        weights[0] = round | 1;
        blend_rows(&mut out_row, &first_row, &second_row, &weights);
        shift_row(&mut scratch_row, &out_row);
    }
    let thin = start.elapsed() - sliced;

    println!("alias_kernel checksum {:08x} {:08x}", checksum(&scratch), checksum(&scratch_row));
    eprintln!("slices {:?}, thin references {:?}", sliced, thin);
    eprintln!("alias_kernel: finished in {:?}", start.elapsed());
}
