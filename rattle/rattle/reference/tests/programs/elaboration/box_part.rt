// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 9 1 returns 0

fn say(n: u32) {
    let line = [48 + n as u8, 32];
    let _ = std::io::write(1, &line);
}
struct L(u32);
impl Drop for L {
    fn drop(&mut self) {
        say(self.0);
    }
}
struct G<X>(X);
impl<X: Drop> Drop for G<X> {
    fn drop(&mut self) {
        say(6);
    }
}
struct N;
enum E {
    A(N),
    B(L),
}
fn main() -> u8 {
    t();
    0
}
fn t() {
    let b = Box::new((L(1), 2u8));
    let x = b.0;
    say(9);
}
