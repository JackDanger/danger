use std::hint::black_box as bb;
fn wide(hi: u64, lo: u64) -> u128 { ((bb(hi) as u128) << 64) | bb(lo) as u128 }
fn main() {
    let (min, max, m1) = (bb(i32::MIN), bb(i32::MAX), bb(-1i32));
    println!("a {:?} {:?} {:?} {:?}", min.wrapping_abs(), min.checked_abs(), min.overflowing_neg(), min.checked_neg());
    println!("b {:?} {:?} {:?} {:?}", min.checked_div(m1), min.wrapping_div(m1), min.wrapping_rem(m1), min.checked_rem(m1));
    println!("c {:?} {:?} {:?}", min.overflowing_div(m1), min.overflowing_rem(m1), min.saturating_div(m1));
    println!("d {:?} {:?} {:?} {:?}", max.checked_add(1), max.saturating_add(bb(5)), min.saturating_sub(bb(5)), max.wrapping_add(bb(1)));
    println!("e {:?} {:?} {:?} {:?}", max.checked_mul(bb(2)), max.saturating_mul(m1 * 2), min.saturating_mul(m1), max.wrapping_mul(max));
    println!("f {:?} {:?} {:?}", bb(2i32).checked_pow(bb(40)), bb(3i32).wrapping_pow(bb(40)), bb(-2i32).saturating_pow(bb(31)));
    println!("g {:?} {:?} {:?} {:?}", bb(1u32).wrapping_shl(bb(40)), bb(1u32).checked_shl(bb(40)), bb(0x80000001u32).rotate_left(bb(33)), bb(-8i32).wrapping_shr(bb(33)));
    println!("h {:?} {:?} {:?}", min.unsigned_abs(), min.abs_diff(max), bb(i64::MIN).signum());
    println!("i {:?} {:?} {:?} {:?}", bb(-7i32).div_euclid(bb(2)), bb(-7i32).rem_euclid(bb(2)), bb(7i32).div_euclid(bb(-2)), min.checked_div_euclid(m1));
    println!("j {:?} {:?} {:?}", bb(u32::MAX).checked_next_power_of_two(), bb(5u32).next_power_of_two(), bb(0u32).leading_zeros());
    println!("k {} {} {} {}", bb(300i32) as u8, bb(-1i32) as u32, bb(255u8) as i8, bb(-1i8) as u64);
    println!("l {} {} {} {}", bb(1e10f32) as i32, bb(f64::NAN) as i32, bb(-1.5f64) as u8, bb(-1e300f64) as i64);
    println!("m {} {} {}", bb(u64::MAX) as f32, bb(i64::MIN) as f64, bb(16777217i32) as f32);
    println!("n {} {} {}", bb(3.9999f64) as u8, bb(255.5f32) as u8, bb(f32::INFINITY) as u64);
    let big = wide(u64::MAX, u64::MAX);
    println!("o {:?} {:?} {:?}", big.wrapping_mul(big), big.checked_add(1), big.wrapping_add(wide(0, 2)));
    println!("p {} {} {}", big / wide(0, 10), big % wide(1, 7), (big as i128) / (wide(0, 3) as i128));
    println!("q {} {} {}", big >> bb(65u32), wide(0, 1) << bb(127u32), (big as i128) >> bb(100u32));
    println!("t {:?} {:?} {:?}", "-128".parse::<i8>(), "128".parse::<i8>(), "340282366920938463463374607431768211456".parse::<u128>());
    println!("u {} {} {}", bb(i128::MIN), big, bb(i64::MIN));
    println!("v {:?} {:?} {:?}", bb(f64::MAX), bb(5e-324f64), bb(0.1f32) + bb(0.2f32));
    println!("w {:?} {:?}", bb(1u64 << 63).leading_zeros(), big.count_ones());
    println!("x {:?} {:?}", bb(u8::MAX).checked_mul(bb(2)), bb(i8::MIN).checked_mul(bb(-1)));
    println!("y {:?} {:?}", bb(i16::MIN).wrapping_neg(), bb(i64::MIN).wrapping_abs());
    println!("z {:?} {:?}", (bb(250u8)..=255).count(), (bb(0u8)..=bb(255)).map(|x| x as u32).sum::<u32>());
}
