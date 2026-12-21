use std::hint::black_box;

#[inline(never)]
fn fill(out: &mut [u16; 1024]) {
    for i in 0..512 {
        out[512 + i] = (512 + i) as u16;
    }
}

#[inline(never)]
fn low(x: u32) -> (u32, i8, u16) {
    let sum = x + 65_535;
    (sum, sum as i8, (65_535 + x) as u16)
}

#[inline(never)]
fn signed(x: i64) -> u8 {
    (x + 35) as u8
}

fn main() {
    let mut data = [42; 1024];
    fill(black_box(&mut data));
    for i in 0..1024 {
        assert_eq!(data[i], if i < 512 { 42 } else { i as u16 });
    }
    for x in [0, 1, 128, 256, 65537, u32::MAX - 65535] {
        let (wide, byte, short) = low(black_box(x));
        println!("{} {} {}", wide, byte, short);
    }
    for x in [i64::MIN, -128, -36, -35, 0, 127, i64::MAX - 35] {
        println!("{}", signed(black_box(x)));
    }
    #[cfg(not(debug_assertions))]
    {
        let (wide, byte, short) = low(black_box(u32::MAX));
        println!("{} {} {} {}", wide, byte, short, signed(black_box(i64::MAX)));
    }
}
