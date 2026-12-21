// Compile with --cfg local for the manually specialized, single-owner queue.
fn main() {
    std::thread::spawn(|| {
        #[cfg(local)]
        let mut queue = std::collections::VecDeque::new();
        #[cfg(not(any(local, direct)))]
        let (tx, rx) = std::sync::mpsc::channel();
        let mut sum = 0u64;
        for i in 0..200_000u64 {
            let data = vec![i as u8; 1024];
            #[cfg(direct)]
            let bytes = data;
            #[cfg(not(any(local, direct)))]
            let bytes = {
                tx.send(data).unwrap();
                rx.recv().unwrap()
            };
            #[cfg(local)]
            let bytes = {
                queue.push_back(data);
                queue.pop_front().unwrap()
            };
            sum += bytes[0] as u64;
        }
        println!("sum {sum}");
    })
    .join()
    .unwrap();
}
