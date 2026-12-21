fn discard<T>(value: T) -> u8 {
    let _kept = value;
    1
}

fn main() {
    if discard(String::from("dropped")) != 1 {
        std::process::abort();
    }
}
