use std::hint::black_box;

macro_rules! overflow {
    ($($T:ident)*) => {$(
        let big = black_box($T::MAX);
        let small = black_box($T::MIN);
        let sum: $T = [big, big, big].iter().sum();
        let sum_owned: $T = [small, small, 3].into_iter().sum();
        let product: $T = [big, big, 3].iter().product();
        let product_owned: $T = [small, 3, 5].into_iter().product();
        let times = big * black_box(7 as $T);
        println!("{} sum {} {} product {} {} times {}", stringify!($T), sum, sum_owned, product, product_owned, times);
    )*};
}

fn main() {
    overflow!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);
    let wide = black_box(0x1234_5678_9abc_def0_1122_3344_5566_7788u128);
    println!("u128 square {}", wide * wide);
    let signed = black_box(-0x1234_5678_9abc_def0_1122_3344_5566_7788i128);
    println!("i128 square {}", signed * signed);
}
