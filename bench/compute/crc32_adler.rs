// Combined Adler-32 + table-driven CRC-32C streaming checksum kernel (4 MiB).

const BUF_LEN: usize = 4 * 1024 * 1024;
const ADLER_MOD: u32 = 65521;

fn build_crc32c_table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut crc = i as u32;
        let mut b = 0;
        while b < 8 {
            crc = if (crc & 1) != 0 { (crc >> 1) ^ 0x82f6_3b78 } else { crc >> 1 };
            b += 1;
        }
        table[i] = crc;
        i += 1;
    }
    table
}

fn adler32(data: &[u8]) -> u32 {
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    let mut i = 0usize;
    while i < data.len() {
        let chunk_end = (i + 5552).min(data.len());
        while i + 4 <= chunk_end {
            s1 += data[i] as u32;
            s2 += s1;
            s1 += data[i + 1] as u32;
            s2 += s1;
            s1 += data[i + 2] as u32;
            s2 += s1;
            s1 += data[i + 3] as u32;
            s2 += s1;
            i += 4;
        }
        while i < chunk_end {
            s1 += data[i] as u32;
            s2 += s1;
            i += 1;
        }
        s1 %= ADLER_MOD;
        s2 %= ADLER_MOD;
    }
    (s2 << 16) | s1
}

fn crc32c(data: &[u8], table: &[u32; 256]) -> u32 {
    let mut crc = 0xffff_ffffu32;
    for &b in data {
        crc = table[((crc ^ (b as u32)) & 0xff) as usize] ^ (crc >> 8);
    }
    !crc
}

fn main() {
    let mut data = vec![0u8; BUF_LEN];
    let mut x = 0x243f_6a88_85a3_08d3u64;
    for b in data.iter_mut() {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        *b = (x >> 56) as u8;
    }
    let table = build_crc32c_table();
    let mut a_acc = 0u32;
    let mut c_acc = 0u32;
    for round in 0..4u8 {
        data[(round as usize) * 4096] = round.wrapping_mul(19);
        a_acc ^= adler32(&data);
        c_acc ^= crc32c(&data, &table);
    }
    println!("crc32_adler {a_acc:08x} {c_acc:08x}");
}
