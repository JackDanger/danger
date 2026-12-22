fn main() {
    println!("start");
    println!("guarded: {}", other::guarded(std::hint::black_box(1)));
    println!("guarded: {}", other::guarded(std::hint::black_box(0)));
}
