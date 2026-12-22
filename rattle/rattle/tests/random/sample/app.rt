// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The main crate of a random program, without its wrong lines.

use library::{a, base};
pub mod b {
    use crate::base::*; use crate::a::*;
    pub fn run() {
        {
            {
            }
        }
        let S = || 716u32;
        let V = || 717u32;
        {
        }
        let S = || 723u32;
        show(&S());
        (&(&mut Loud(783))).show();
        1u8.show();
    }
}
use crate::base::*;
#[derive(Clone, Copy)] struct S { pub x: u32 } impl Show for S { fn show(&self) { say(803) } } impl Make for S { fn make(x: u32) -> Self { Self { x } } }
#[derive(Clone, Copy, Drop)] pub struct Wrap<X>(pub X); impl<X> core::ops::Deref for Wrap<X> { type Target = X; fn deref(&self) -> &X { say(804); &self.0 } }
pub trait T { fn id(&self);
    fn n(self) where Self: Drop { say(805); <Self as T>::id(&self) }
    fn others(&self) where Self: Drop {
        (&self).n();
        (&self).m();
    }
    fn m(&self) { say(806); <Self as T>::id(self) }
} impl<X: Copy> T for X { fn id(&self) { say(807) }
}
impl S {
}
impl Wrap<Loud> {
    fn n(&self) { say(825) }
}
impl S {
    pub fn m() { say(826) }
}
impl Wrap<u8> {
    pub fn m(&mut self) { say(830) }
}
pub fn run() {
    show(&(&Loud(908)).m());
    show(&Box::new((&mut make::<u8>(911))).m());
    show(&Wrap(make::<S>(913)).m());
    show(&(&make::<S>(920)).n());
    show(&(&mut Wrap(1u8)).m());
    show(&Box::new(Guard(make::<u8>(921))).m());
    show(&make::<Option<Box<S>>>(928).n());
    show(&(&make::<Option<u8>>(930) as &dyn T).m());
    show(&make::<i32>(933).n());
    show(&Guard((&Box::new(make::<u8>(935)))).m());
    show(&(&Loud(936)).m());
    (&make::<List<Box<u8>>>(942)).others();
    show(&(&make::<Loud>(943)).m());
    show(&Box::new(make::<i32>(944)).m());
    show(&Guard(1u8).m());
    Wrap((&1u8 as &dyn T)).id();
    show(&(&mut (&make::<i32>(962))).m());
    show(&make::<S>(963).m());
    show(&(&Box::new((&Loud(964)))).m());
    show(&Guard(make::<Loud>(968)).n());
    show(&1u8.n());
    show(&Wrap(make::<u8>(976)).m());
    show(&make::<S>(978).m());
    show(&1u8.m());
    show(&make::<S>(979).m());
    show(&Box::new((&make::<i32>(980))).m());
    show(&(&make::<Loud>(981)).m());
    { let pointer: fn(&u8) = <u8>::m; pointer(&make(983)); }
    show(&(&(&1) as &dyn T).m());
    show(&1u8.m());
    show(&(&(&Loud(990))).m());
    show(&1u8.m());
}
fn main() -> u8 {
    self::run();
    library::run();
    a::run();
    b::run();
    a::children();
    0 }
