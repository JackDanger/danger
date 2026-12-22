use std::thread;

const THREADS: u64 = 10_000;
const STACK_BYTES: usize = 16 << 30;

fn main() {
    let mut total = 0u64;
    for index in 0..THREADS {
        let worker = thread::Builder::new().stack_size(STACK_BYTES).spawn(move || index % 7).unwrap();
        total += worker.join().unwrap();
    }
    println!("{THREADS} threads with 16 GiB stacks joined, total {total}");
}
