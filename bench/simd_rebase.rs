use std::time::Instant;

const ENTRIES: usize = 1 << 16;
const SLIDES: usize = 100_000;

#[inline(never)]
fn matchfinder_rebase(data: &mut [i16]) {
    for d in data.iter_mut() {
        let v = *d;
        *d = (0x8000u16 as i16) | (v & !(v >> 15));
    }
}

fn main() {
    let start = Instant::now();
    let mut table: Vec<i16> = (0..ENTRIES)
        .map(|i| ((i as u32).wrapping_mul(2654435761) >> 16) as u16 as i16)
        .collect();
    let mut checksum = 0u32;
    for round in 0..SLIDES {
        matchfinder_rebase(&mut table);
        let i = (round * 7919) % ENTRIES;
        table[i] = (round as i16).wrapping_mul(31);
        checksum = checksum.rotate_left(3) ^ (table[(round * 104729) % ENTRIES] as u16 as u32);
    }
    let total = table
        .iter()
        .fold(0u32, |sum, &x| sum.wrapping_mul(31).wrapping_add(x as u16 as u32));
    println!("rebase checksum {:08x} {:08x}", checksum, total);
    eprintln!("simd_rebase: finished in {:?}", start.elapsed());
}
