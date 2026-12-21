use std::hint::black_box;
use std::sync::atomic::{AtomicBool, Ordering};

fn main() {
    for start in [false, true] {
        for operand in [false, true] {
            for ordering in [Ordering::Relaxed, Ordering::SeqCst] {
                let flag = AtomicBool::new(black_box(start));
                let old = flag.fetch_nand(black_box(operand), ordering);
                let new = flag.load(Ordering::Relaxed);
                println!("{start} nand {operand}: returned {old}, holds {new}, as byte {}", new as u8);
            }
        }
    }
    let flag = AtomicBool::new(true);
    flag.fetch_nand(true, Ordering::SeqCst);
    flag.fetch_nand(false, Ordering::SeqCst);
    println!("twice: {}", flag.fetch_xor(true, Ordering::SeqCst) as u8);
}
