use std::arch::x86_64::{__cpuid, CpuidResult};

fn table() -> [u32; 256] {
    let mut table = [0u32; 256];
    for index in 0..256u32 {
        let mut value = index;
        for _ in 0..8 {
            value = if value & 1 == 1 { (value >> 1) ^ 0xedb8_8320 } else { value >> 1 };
        }
        table[index as usize] = value;
    }
    table
}

fn crc_portable(table: &[u32; 256], bytes: &[u8]) -> u32 {
    let mut crc = !0u32;
    for &byte in bytes {
        crc = table[((crc ^ byte as u32) & 0xff) as usize] ^ (crc >> 8);
    }
    !crc
}

#[target_feature(enable = "pclmulqdq,sse2", enable = "sse4.1")]
unsafe fn crc_bitwise(bytes: &[u8]) -> u32 {
    let step = |crc: u32| if crc & 1 == 1 { (crc >> 1) ^ 0xedb8_8320 } else { crc >> 1 };
    let mut crc = !0u32;
    for &byte in bytes {
        crc ^= byte as u32;
        for _ in 0..8 {
            crc = step(crc);
        }
    }
    !crc
}

fn crc(table: &[u32; 256], bytes: &[u8]) -> u32 {
    if is_x86_feature_detected!("pclmulqdq") && std::arch::is_x86_feature_detected!("sse4.1") {
        unsafe { crc_bitwise(bytes) }
    } else {
        crc_portable(table, bytes)
    }
}

fn main() {
    let table = table();
    let mut bytes = Vec::new();
    let mut state = 0x1234_5678u32;
    for _ in 0..4096 {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        bytes.push((state >> 24) as u8);
    }
    for length in [0usize, 1, 15, 16, 17, 127, 128, 1000, 4096] {
        let slice = &bytes[..length];
        let portable = crc_portable(&table, slice);
        let dispatched = crc(&table, slice);
        let bitwise = unsafe { crc_bitwise(slice) };
        println!("{length} {portable:08x} {}", portable == dispatched && portable == bitwise);
    }
    println!("{:08x}", crc(&table, b"123456789"));
    let leaf: CpuidResult = __cpuid(0);
    println!("{}", leaf == leaf);
}
