// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

use core::future::Future;
use core::ops::{Deref, DerefMut};
use core::task::{Context, Poll, Waker};
pub fn say(n: u32) {
    let line = [48 + (n / 10 % 10) as u8, 48 + (n % 10) as u8, 32];
    let _ = std::io::write(1, &line);
}
pub struct L(pub u32);
impl Drop for L {
    fn drop(&mut self) {
        say(self.0);
    }
}
impl L {
    pub fn get(&self) -> u32 {
        self.0
    }
}
impl Clone for L {
    fn clone(&self) -> L {
        say(70);
        L(self.0 + 10)
    }
}
pub struct G<X>(pub X, pub u32);
impl<X: Drop> Drop for G<X> {
    fn drop(&mut self) {
        say(60);
    }
}
#[derive(Drop)]
pub struct W<T>(pub T);
impl<T> Deref for W<T> {
    type Target = T;
    fn deref(&self) -> &T {
        say(80);
        &self.0
    }
}
impl<T> DerefMut for W<T> {
    fn deref_mut(&mut self) -> &mut T {
        say(81);
        &mut self.0
    }
}
#[derive(Drop, Clone)]
pub enum E {
    A(L, L),
    B { x: L, y: Option<L> },
    C,
}
#[derive(Drop, Clone)]
pub struct S {
    pub a: L,
    pub b: L,
    pub n: u32,
}
#[derive(Drop)]
pub struct Pause(pub bool);
impl Future for Pause {
    type Output = ();
    fn poll(&pin mut self, _c: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }
    fn finish(pin self) {}
}
pub fn run<F: Future<Output = u32> + Drop>(mut n: u32, mut f: F) {
    let mut c = Context::from_waker(Waker::noop());
    while n > 0 {
        if let Poll::Ready(x) = F::poll(&pin mut f, &mut c) {
            say(x);
            return;
        }
        n -= 1;
    }
    say(98);
}
pub fn eat<T: Drop>(_t: T) {}
pub fn y() -> bool {
    true
}
pub fn end() {
    say(99)
}
pub fn f3(_a: L, _b: u32, _c: u32) {}
