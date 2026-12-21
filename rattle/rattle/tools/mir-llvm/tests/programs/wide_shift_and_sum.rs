use std::hint::black_box;
fn main() {
    let amount: u128 = black_box(1u128 << 64) + 5;
    println!("shift {}", black_box(1u32) << amount);
    let v = [black_box(i32::MAX), 1];
    let narrow = black_box(i32::MAX) + black_box(1);
    println!("narrow {}", narrow);
    let wide: u128 = black_box(u128::MAX) + black_box(1u128);
    println!("wide {}", wide);
    let total: i32 = v.iter().sum();
    println!("sum {}", total);
    let product: u8 = [black_box(16u8), 16].iter().product();
    println!("product {}", product);
}
