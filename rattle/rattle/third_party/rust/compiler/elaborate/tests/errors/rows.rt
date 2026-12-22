// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

#![dialect(Rust)]

fn moved_row<'a>(mut m: &'a [[u8; 1]], other: &'a [[u8; 1]]) -> u8 {
    m[0][{ m = other; 0 }]
}

fn same_row(m: &mut [[u8; 1]; 1], f: fn() -> usize) {
    m[0][f()] += 1;
}

fn moved_box<'a>(mut q: &'a mut Box<[[u8; 1]; 1]>, other: &'a mut Box<[[u8; 1]; 1]>) {
    q[0][{ q = other; 0 }] = 9;
}

fn moved_boxed_row<'a>(mut m: &'a [Box<[u8]>; 1], other: &'a [Box<[u8]>; 1]) -> u8 {
    m[0][{ m = other; 0 }]
}

fn moved_in_element<'a>(mut m: [&'a Box<[u8; 1]>; 1], other: &'a Box<[u8; 1]>) -> u8 {
    m[0][{ m[0] = other; 0 }]
}

fn moved_in_box<'a>(mut m: Box<[&'a Box<[u8]>; 1]>, other: &'a Box<[u8]>) -> u8 {
    m[0][{ m[0] = other; 0 }]
}
