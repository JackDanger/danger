fn main() {
    let (tx, rx) = std::sync::mpsc::channel();
    let producer = std::thread::spawn(move || {
        for i in 0..200_000u64 {
            tx.send(i).unwrap();
        }
    });
    let consumer = std::thread::spawn(move || {
        let mut sum = 0u64;
        for _ in 0..200_000 {
            sum = sum.wrapping_mul(31).wrapping_add(rx.recv().unwrap());
        }
        println!("digest {sum}");
    });
    producer.join().unwrap();
    consumer.join().unwrap();
}
