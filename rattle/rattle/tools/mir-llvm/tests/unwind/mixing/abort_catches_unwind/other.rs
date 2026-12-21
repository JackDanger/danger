#![panic(unwind)]

pub fn boom(n: u32) -> u32 {
    if n > 0 {
        panic!("boom in the unwind crate");
    }
    n
}
