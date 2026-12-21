#![panic(unwind)]

struct Noisy;

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop in the unwind crate");
    }
}

pub fn boom(n: u32) -> u32 {
    let _noisy = Noisy;
    if n > 0 {
        panic!("boom in the unwind crate");
    }
    n
}
