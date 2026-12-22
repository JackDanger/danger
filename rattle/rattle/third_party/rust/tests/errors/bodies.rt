// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

// Each function fails in a different pass, and all are reported in source order.

fn syntax(a: u8, b: u8) -> bool {
    a < b < 3
}

fn types() -> u8 {
    true
}

fn patterns(value: Option<u8>) -> u8 {
    match value {
        Some(byte) => byte,
    }
}

fn borrows() -> &'static u8 {
    let local = 1;
    &local
}

fn linear<T>(_value: T) {}

static LOWERING: u8 = types();
