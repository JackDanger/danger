// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 8 8 4 8 4 4 2 8 8 1 2 2 returns 0

//! Prints the size of each type that is inferred.

trait Wide { fn touch(&self) {} }
impl Wide for u64 {}
fn wide<T: Wide>(value: T) -> T { value }
const ONE: u16 = 1;

fn main() -> u8 {
    let a = 1; a.touch(); show(&a);
    show(&wide(1));
    let b = 1; let _ = b as u8; show(&b);
    let c = 1; let _object: &dyn Wide = &c; show(&c);
    let d = 1; let _ = 1u8 >> d; show(&d);
    show(&(1 << 2u8));
    let e = 1; if let ONE = e {} show(&e);
    let f = 0; let _ = [1][f]; show(&f);
    let g = 1.0; let _never_called = || g as f32; show(&g);
    let add = |left, right| left + right; show(&add(1u8, 2));
    show(&'exit: { if a == 0 { break 'exit 1; } 2u16 });
    let mut later = None;
    if let Some(h) = later { let _ = h; }
    later = Some(1u16);
    if let Some(i) = later { show(&i); }
    0
}

fn show<T>(_value: &T) {
    let _ = std::io::write(1, &[b'0' + core::mem::size_of::<T>() as u8, b'\n']);
}
