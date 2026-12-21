pub fn make() -> Box<dyn Fn(u32) -> u32> {
    Box::new(|n| {
        if n > 0 {
            panic!("boom in the abort crate's closure");
        }
        n
    })
}
