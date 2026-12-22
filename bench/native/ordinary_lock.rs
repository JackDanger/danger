fn main() {
    let count = std::sync::Mutex::new(0u64);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            #[cfg(hoisted)]
            {
                let mut guard = count.lock().unwrap();
                for _ in 0..2_000_000 {
                    *guard += 1;
                }
            }
            #[cfg(not(hoisted))]
            for _ in 0..2_000_000 {
                *count.lock().unwrap() += 1;
            }
            println!("count {}", count.lock().unwrap());
        });
    });
}
