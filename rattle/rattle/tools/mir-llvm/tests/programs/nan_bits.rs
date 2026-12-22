use std::hint::black_box;

fn shape_64(value: f64) -> String {
    let bits = value.to_bits();
    let exponent_ones = (bits >> 52) & 0x7ff == 0x7ff;
    let mantissa_set = bits & ((1 << 52) - 1) != 0;
    format!("nan {} exponent ones {} mantissa set {}", value.is_nan(), exponent_ones, mantissa_set)
}

fn shape_32(value: f32) -> String {
    let bits = value.to_bits();
    let exponent_ones = (bits >> 23) & 0xff == 0xff;
    let mantissa_set = bits & ((1 << 23) - 1) != 0;
    format!("nan {} exponent ones {} mantissa set {}", value.is_nan(), exponent_ones, mantissa_set)
}

fn main() {
    let zero = black_box(0.0f64);
    let infinity = black_box(f64::INFINITY);
    println!("0/0: {}", shape_64(zero / zero));
    println!("inf-inf: {}", shape_64(infinity - infinity));
    println!("0*inf: {}", shape_64(zero * infinity));
    println!("sqrt(-1): {}", shape_64(black_box(-1.0f64).sqrt()));
    let zero_32 = black_box(0.0f32);
    println!("0/0 f32: {}", shape_32(zero_32 / zero_32));
    let nan = zero / zero;
    println!("compares: {} {} {}", nan == nan, nan < 1.0, nan.max(1.0));
}
