use std::time::Instant;

const BYTES: usize = 1 << 20;
const PASSES: usize = 400;

fn tables() -> Vec<[u32; 256]> {
    let mut t = vec![[0u32; 256]; 16];
    for i in 0..256u32 {
        let mut c = i;
        for _ in 0..8 {
            c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
        }
        t[0][i as usize] = c;
    }
    for i in 0..256 {
        for k in 1..16 {
            let prev = t[k - 1][i];
            t[k][i] = (prev >> 8) ^ t[0][(prev & 0xff) as usize];
        }
    }
    t
}

#[inline(never)]
fn crc32(t: &[[u32; 256]], crc: u32, mut data: &[u8]) -> u32 {
    let mut c = !crc;
    while data.len() >= 16 {
        let a = c ^ u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
        c = t[15][(a & 0xff) as usize]
            ^ t[14][((a >> 8) & 0xff) as usize]
            ^ t[13][((a >> 16) & 0xff) as usize]
            ^ t[12][(a >> 24) as usize]
            ^ t[11][data[4] as usize]
            ^ t[10][data[5] as usize]
            ^ t[9][data[6] as usize]
            ^ t[8][data[7] as usize]
            ^ t[7][data[8] as usize]
            ^ t[6][data[9] as usize]
            ^ t[5][data[10] as usize]
            ^ t[4][data[11] as usize]
            ^ t[3][data[12] as usize]
            ^ t[2][data[13] as usize]
            ^ t[1][data[14] as usize]
            ^ t[0][data[15] as usize];
        data = &data[16..];
    }
    for &b in data {
        c = t[0][((c ^ b as u32) & 0xff) as usize] ^ (c >> 8);
    }
    !c
}

fn main() {
    let start = Instant::now();
    let t = tables();
    let data: Vec<u8> = (0..BYTES)
        .map(|i| ((i as u32).wrapping_mul(2654435761) >> 24) as u8)
        .collect();
    let mut crc = 0u32;
    for pass in 0..PASSES {
        crc = crc32(&t, crc, &data[pass % 7..]);
    }
    println!("crc32 {:08x} of 123456789 {:08x}", crc, crc32(&t, 0, b"123456789"));
    eprintln!("simd_crc32: finished in {:?}", start.elapsed());
}
