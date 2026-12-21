use std::hint::black_box;

fn main() {
    println!("{} {} {}", black_box(i8::MIN).saturating_abs(), black_box(-5i8).saturating_abs(), black_box(i8::MAX).saturating_abs());
    println!("{} {}", black_box(i32::MIN).saturating_abs(), black_box(-7i32).saturating_abs());
    println!("{} {}", black_box(i64::MIN).saturating_abs(), black_box(i64::MIN + 1).saturating_abs());
    println!("{} {}", black_box(i128::MIN).saturating_abs(), black_box(-1i128).saturating_abs());
    println!("{} {}", black_box(i16::MIN).wrapping_abs(), black_box(i16::MIN).unsigned_abs());
}
