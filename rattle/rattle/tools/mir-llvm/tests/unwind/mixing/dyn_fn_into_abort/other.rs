pub fn run_boxed(f: Box<dyn Fn(u32) -> u32>, n: u32) -> u32 {
    f(n) + 1
}
