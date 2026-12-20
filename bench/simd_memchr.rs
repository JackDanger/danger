use std::time::Instant;

const BYTES: usize = 1 << 20;
const SEARCHES: usize = 1000;

#[inline(never)]
fn memchr(needle: u8, haystack: &[u8]) -> Option<usize> {
    haystack.iter().position(|&b| b == needle)
}

fn main() {
    let start = Instant::now();
    let mut data: Vec<u8> = (0..BYTES)
        .map(|i| (((i as u32).wrapping_mul(2654435761) >> 24) as u8) | 0x80)
        .collect();
    let mut found = 0usize;
    for s in 0..SEARCHES {
        let at = BYTES - 1 - (s * 7919) % (BYTES / 4);
        let needle = (s % 0x7f) as u8;
        data[at] = needle;
        found = found.wrapping_add(memchr(needle, &data).unwrap_or(usize::MAX));
        data[at] = 0x80;
    }
    println!("memchr total {}", found);
    eprintln!("simd_memchr: finished in {:?}", start.elapsed());
}
