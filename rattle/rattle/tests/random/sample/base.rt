// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What every random program builds on: types whose values log what happens to them.

use core::future::Future;
use core::ops::{Deref, DerefMut};
use core::task::{Context, Poll, Waker};

/// Prints the last five digits of a number.
pub fn say(mut number: u32) {
    let mut line = [10u8; 6];
    let mut index = 5;
    while index > 0 {
        index -= 1;
        line[index] = 48 + (number % 10) as u8;
        number /= 10;
    }
    let _ = std::io::write(1, &line);
}

/// Logs a value's type and contents.
pub trait Show {
    fn show(&self);
}

/// Builds a value out of a number.
pub trait Make: Show + Drop {
    fn make(n: u32) -> Self;
}

/// Logs the value behind a `dyn`.
pub trait Object {
    fn describe(&self);
}

impl<T: Make> Object for T {
    fn describe(&self) { show(self) }
}

pub fn show<T: Show>(value: &T) { T::show(value) }
pub fn make<T: Make>(n: u32) -> T { T::make(n % 10007) }
pub fn look<T: Show, R>(value: &T, result: R) -> R { show(value); result }
pub fn convert<A: Make, B: Make>(value: A, flag: bool) -> B { show(&(value, flag)); make(28) }
pub fn pass<T>(value: T) -> T { say(1); value }
pub fn eat<T: Drop>(_value: T) { say(2) }
pub fn second<A: Drop, B>(_: A, value: B) -> B { say(3); value }
pub fn once<R: Drop, F: FnOnce() -> R + Drop>(go: bool, f: F) { if go { f(); } say(4) }
pub fn twice<R: Drop, F: FnMut() -> R + Drop>(mut f: F) { f(); f(); }
pub fn apply<A, R, F: Fn(A) -> R + Drop>(argument: A, f: F) -> R { f(argument) }

/// Is pending once, if it holds `false`.
#[derive(Drop)]
pub struct Pause(pub bool);

impl Future for Pause {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if core::mem::replace(&mut self.0, true) { Poll::Ready(()) } else { Poll::Pending }
    }

    fn finish(pin self) {}
}

pub async fn later<A: Drop, B: Drop>(_: A, value: B) -> B {
    Pause(false).await;
    value
}

/// Polls a future at most `polls` times, and then cancels it.
pub fn drive<F: Future + Drop>(mut polls: u32, mut future: F) -> Option<F::Output> {
    let mut context = Context::from_waker(Waker::noop());
    while polls > 0 {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return Some(output);
        }
        say(9);
        polls -= 1;
    }
    None
}

pub struct Loud(pub u32);
pub struct Empty;
pub struct Guard<X>(pub X);

#[derive(Clone, Copy)] pub struct Plain(pub u32);
#[derive(Drop)] pub struct List<X>(pub Option<Box<List<X>>>, pub X);
#[derive(Clone, Copy, Drop)] pub struct Pair<X>(pub X, pub X);
#[derive(Clone, Drop)] pub struct Mixed<X> { pub n: u8, pub x: X, pub y: Pair<X> }
#[derive(Clone, Drop)] pub enum Either<X> { Neither, One(X), Both(X, X), Named { n: u8, x: X } }

pub type Outcome<X> = Result<X, Pair<X>>;

impl Drop for Loud { fn drop(&mut self) { say(self.0 + 50000) } }
impl Drop for Empty { fn drop(&mut self) { say(5) } }
impl<X: Drop> Drop for Guard<X> { fn drop(&mut self) { say(6) } }
impl Clone for Loud { fn clone(&self) -> Loud { say(self.0 + 70000); Loud(self.0) } }
impl<X> Deref for Guard<X> { type Target = X; fn deref(&self) -> &X { say(7); &self.0 } }
impl<X> DerefMut for Guard<X> { fn deref_mut(&mut self) -> &mut X { say(8); &mut self.0 } }

impl Show for () { fn show(&self) { say(10) } }
impl Show for bool { fn show(&self) { say(11); say(*self as u32) } }
impl Show for u8 { fn show(&self) { say(12); say(*self as u32) } }
impl Show for i8 { fn show(&self) { say(13); show(&(*self as i64)) } }
impl Show for u16 { fn show(&self) { say(14); say(*self as u32) } }
impl Show for i32 { fn show(&self) { say(15); show(&(*self as i64)) } }
impl Show for u32 { fn show(&self) { say(*self) } }
impl Show for i64 { fn show(&self) { say((*self & 65535) as u32); say((*self >> 24 & 65535) as u32) } }
impl Show for Loud { fn show(&self) { say(self.0 + 20000) } }
impl Show for Plain { fn show(&self) { say(self.0 + 10000) } }
impl Show for Empty { fn show(&self) { say(17) } }
impl Show for Box<dyn Object + Drop> { fn show(&self) { say(18); self.describe() } }
impl Show for &dyn Object { fn show(&self) { say(19); self.describe() } }
impl<X: Show> Show for &X { fn show(&self) { say(20); X::show(self) } }
impl<X: Show> Show for &mut X { fn show(&self) { say(21); X::show(self) } }
impl<X: Show> Show for &[X] { fn show(&self) { say(22); show(&self[self.len() - 1]) } }
impl<X: Make, Y: Make> Show for fn(X, bool) -> Y { fn show(&self) { show(&(*self)(make(27), true)) } }
impl<X: Show> Show for Box<X> { fn show(&self) { say(23); X::show(self) } }
impl<X: Show> Show for Guard<X> { fn show(&self) { say(24); show(&self.0) } }
impl<Y: Show> Show for [Y; 2] { fn show(&self) { show(&self[0]); show(&self[1]) } }
impl<X: Show> Show for List<X> { fn show(&self) { show(&self.0); show(&self.1) } }
impl<X: Show> Show for Pair<X> { fn show(&self) { show(&self.0); show(&self.1) } }
impl<X: Show, Y: Show> Show for (X, Y) { fn show(&self) { show(&self.0); show(&self.1) } }
impl<X: Show> Show for Mixed<X> { fn show(&self) { show(&self.n); show(&self.x); show(&self.y) } }
impl<X: Show> Show for Option<X> { fn show(&self) { match self { Some(x) => show(x), None => say(25) } } }
impl<X: Show, Y: Show> Show for Result<X, Y> { fn show(&self) { match self { Ok(x) => show(x), Err(y) => show(&y) } } }

impl<X: Show> Show for Either<X> {
    fn show(&self) {
        match self {
            Either::Neither => say(26),
            Either::One(x) => show(x),
            Either::Both(x, y) => show(&(x, y)),
            Either::Named { n, x } => show(&(n, x)),
        }
    }
}

impl Make for () { fn make(_: u32) {} }
impl Make for bool { fn make(n: u32) -> Self { n % 2 == 0 } }
impl Make for u8 { fn make(n: u32) -> Self { (n % 4) as u8 } }
impl Make for i8 { fn make(n: u32) -> Self { (n as i32 % 255 - 127) as i8 } }
impl Make for u16 { fn make(n: u32) -> Self { !(n as u16) } }
impl Make for i32 { fn make(n: u32) -> Self { -(n as i32) } }
impl Make for u32 { fn make(n: u32) -> Self { n } }
impl Make for i64 { fn make(n: u32) -> Self { n as i64 * -123456789012 } }
impl Make for Loud { fn make(n: u32) -> Self { say(n + 30000); Loud(n) } }
impl Make for Plain { fn make(n: u32) -> Self { Plain(n) } }
impl Make for Empty { fn make(_: u32) -> Self { Empty } }
impl<X: Make + 'static> Make for &'static X { fn make(n: u32) -> Self { Box::leak(Box::new(make(n))) } }
impl<X: Make, Y: Make> Make for fn(X, bool) -> Y { fn make(_: u32) -> Self { convert::<X, Y> } }
impl<X: Make> Make for Box<X> { fn make(n: u32) -> Self { Box::new(make(n)) } }
impl<X: Make> Make for Guard<X> { fn make(n: u32) -> Self { Guard(make(n)) } }
impl<X: Make> Make for [X; 2] { fn make(n: u32) -> Self { [make(n), make(n * 7)] } }
impl<X: Make> Make for List<X> { fn make(n: u32) -> Self { List(make(n), make(n * 3)) } }
impl<X: Make> Make for Pair<X> { fn make(n: u32) -> Self { Pair(make(n), make(n * 11)) } }
impl<X: Make, Y: Make> Make for (X, Y) { fn make(n: u32) -> Self { (make(n), make(n * 13)) } }
impl<X: Make> Make for Mixed<X> { fn make(n: u32) -> Self { Mixed { n: make(n), x: make(n), y: make(n * 17) } } }
impl<X: Make> Make for Option<X> { fn make(n: u32) -> Self { if n % 3 == 0 { None } else { Some(make(n + 1)) } } }
impl<X: Make, Y: Make> Make for Result<X, Y> { fn make(n: u32) -> Self { if n % 5 == 0 { Err(make(n)) } else { Ok(make(n)) } } }

impl<X: Make> Make for Either<X> {
    fn make(n: u32) -> Self {
        match n % 4 {
            0 => Either::Neither,
            1 => Either::One(make(n + 1)),
            2 => Either::Both(make(n + 1), make(n * 19)),
            _ => Either::Named { n: make(n / 4), x: make(n + 2) },
        }
    }
}
