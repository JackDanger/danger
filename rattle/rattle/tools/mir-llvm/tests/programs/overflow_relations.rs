use std::hint::black_box as bb;
#[inline(never)] fn inc_gt(x: i32) -> bool { x + 1 > x }
#[inline(never)] fn inc_assign(x: i32) -> bool { let mut y = x; y += 1; y > x }
#[inline(never)] fn dec_lt(x: i32) -> bool { x - 1 < x }
#[inline(never)] fn mul_div(x: i32) -> bool { x * 2 / 2 == x }
#[inline(never)] fn uinc(x: u32) -> bool { x + 1 > x }
#[inline(never)] fn usub(x: u32, y: u32) -> bool { x - y <= x }
#[inline(never)] fn umul(x: u64) -> bool { let mut y = x; y *= 4; y / 4 == x }
#[inline(never)] fn neg(x: i32) -> bool { -x != x || x == 0 }
#[inline(never)] fn size(x: usize) -> bool { x + 8 > x }
#[inline(never)] fn isz(x: isize) -> bool { let mut y = x; y -= 1; y < x }
#[inline(never)] fn small(x: i8) -> i8 { x + 1 }
#[inline(never)] fn shl(x: i32, n: u32) -> i32 { x << n }
#[inline(never)] fn shr(x: i32, n: i32) -> i32 { x >> n }
#[inline(never)] fn shl8(x: u8, n: u64) -> u8 { x << n }
#[inline(never)] fn total(v: &[i32]) -> i32 { let mut t = 0; for x in v { t += *x; } t }
#[inline(never)] fn count(n: u8) -> u32 { let mut i = n; let mut c = 0; while i != 5 { i += 1; c += 1; } c }
fn main() {
    println!("{} {} {} {}", inc_gt(bb(i32::MAX)), inc_assign(bb(i32::MAX)), dec_lt(bb(i32::MIN)), mul_div(bb(i32::MAX)));
    println!("{} {} {}", uinc(bb(u32::MAX)), usub(bb(1), bb(2)), umul(bb(u64::MAX)));
    println!("{} {} {}", neg(bb(i32::MIN)), size(bb(usize::MAX)), isz(bb(isize::MIN)));
    println!("{} {} {} {}", small(bb(127)), shl(bb(1), bb(33)), shr(bb(-16), bb(-31)), shl8(bb(1), bb(1 << 40 | 9)));
    println!("{} {}", total(&[bb(i32::MAX), 1, 1]), count(bb(250)));
    println!("{:?}", bb(i32::MIN).checked_div(bb(-1)));
    let d = bb(0i32);
    if bb(false) { println!("{}", bb(1i32) / d); }
    println!("{}", bb(i32::MIN) % bb(-1));
}
