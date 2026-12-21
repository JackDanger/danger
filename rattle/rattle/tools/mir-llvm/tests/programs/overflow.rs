fn grow(start: u8, times: u32) -> u8 {
    let mut value = start;
    for _ in 0..times {
        value += 50;
    }
    value
}

fn main() {
    println!("before {}", grow(10, 2));
    println!("after {}", grow(10, 6));
}
