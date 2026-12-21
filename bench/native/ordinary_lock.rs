fn main() {
    let count = std::sync::Mutex::new(0u64);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for _ in 0..2_000_000 {
                *count.lock().unwrap() += 1;
            }
            println!("count {}", count.lock().unwrap());
        });
    });
}
