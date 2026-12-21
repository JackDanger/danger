pub fn call<F: Fn() -> u32>(f: F) -> u32 {
    f() + 1
}
