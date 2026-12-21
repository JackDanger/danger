use std::arch::x86_64::*;

#[target_feature(enable = "popcnt")]
unsafe fn ones_fast(words: &[u64]) -> u32 {
    let mut total = 0;
    for word in words {
        total += word.count_ones();
    }
    total
}

#[target_feature(enable = "sse2", enable = "sse4.1,pclmulqdq")]
fn checked_sum(words: &[u64]) -> u64 {
    words.iter().fold(0u64, |sum, word| sum.wrapping_add(*word))
}

#[target_feature(enable = "sse2,fxsr", enable = "sse")]
fn baseline_sum(a: u32, b: u32) -> u32 {
    a + b
}

#[target_feature(enable = "neon")]
fn neon_sum(a: u32, b: u32) -> u32 {
    a + b
}

#[target_feature(enable = "crc,aes")]
unsafe fn crc_step(crc: u32, byte: u8) -> u32 {
    std::arch::aarch64::__crc32b(crc, byte)
}

fn ones_portable(words: &[u64]) -> u32 {
    let mut total = 0;
    for word in words {
        let mut rest = *word;
        while rest != 0 {
            rest &= rest - 1;
            total += 1;
        }
    }
    total
}

fn ones(words: &[u64]) -> u32 {
    if is_x86_feature_detected!("popcnt") {
        unsafe { ones_fast(words) }
    } else {
        ones_portable(words)
    }
}

fn main() {
    let words = [0u64, 1, 0xff, u64::MAX, 0x8000_0000_0000_0001];
    println!("{}", ones(&words));
    println!("{}", unsafe { checked_sum(&words) });
    println!("{}", unsafe { ones_fast(&words) } == ones_portable(&words));
    println!(
        "{} {} {} {}",
        is_x86_feature_detected!("sse2"),
        std::is_x86_feature_detected!("pclmulqdq"),
        std::arch::is_x86_feature_detected!("avx2"),
        is_x86_feature_detected!("sse4.1"),
    );
    let leaf = __cpuid(1);
    println!("{} {}", leaf.ecx, unsafe { _xgetbv(0) });
    println!("{}", _MM_SHUFFLE(3, 2, 1, 0));
    println!("{} {}", baseline_sum(2, 3), neon_sum(4, 5));
    println!(
        "{} {} {}",
        cfg!(target_feature = "sse2"),
        cfg!(target_feature = "avx2"),
        cfg!(target_feature = "neon"),
    );
    println!("{}", _mm_cvtsi128_si32(_mm_srli_si128(_mm_set_epi32(4, 3, 2, 1), 4)));
    println!(
        "{} {} {:08x}",
        is_aarch64_feature_detected!("neon"),
        std::arch::is_aarch64_feature_detected!("crc"),
        unsafe { crc_step(!0, b'a') },
    );
}
