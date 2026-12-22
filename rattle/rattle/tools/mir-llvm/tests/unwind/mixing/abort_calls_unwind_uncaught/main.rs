fn main() {
    println!("start");
    println!("not reached: {}", other::boom(std::hint::black_box(1)));
}
