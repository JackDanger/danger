// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 1 2 2 1 1 2 1 8 2 1 4 1 returns 0

//! Each method's result has a size of its own.

use core::ops::Deref;

#[derive(Clone, Copy)]
struct Plain;

#[derive(Clone, Copy)]
struct Wrap<T>(T);

static PLAIN: Plain = Plain;

impl Deref for Wrap<u8> {
    type Target = Plain;
    fn deref(&self) -> &Plain { &PLAIN }
}

trait Rival {
    fn first(&self) -> u8 { 0 }
    fn second(&self) -> u8 { 0 }
}

impl Rival for Plain {}

impl Plain {
    fn first(&mut self) -> u16 { 0 }
    fn second(&self) -> u16 { 0 }
}

trait Wide {}
impl Wide for u64 {}
impl<T: Wide> Wrap<T> { fn third(&self) -> u8 { 0 } }
trait Other { fn third(&self) -> u16 { 0 } }
impl<T> Other for Wrap<T> {}

fn main() -> u8 {
    show(&Plain.first());
    show(&(&mut Plain).first());
    show(&Plain.second());
    show(&Rival::second(&Plain));
    show(&Wrap(1u64).third());
    show(&Wrap(1u8).third());
    let a = Wrap(1); show(&a.third()); show(&a);
    let b = Wrap(1); show(&b.second()); show(&b);
    let c = Wrap(1); let _same: &Wrap<_> = &c; show(&c);
    let d = Wrap(1); let _target: &Plain = &d; show(&d);
    0
}

fn show<T>(_value: &T) {
    let _ = std::io::write(1, &[b'0' + core::mem::size_of::<T>() as u8, b'\n']);
}
