// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 8 7 1 7 2 9 returns 0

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
fn u(e: E) {
    match e {
        E::A(n) => {
            let N = n;
        }
        _ => say(7),
    }
}
fn t() {
    let e = E::B(L(1));
    if let E::B(_) = e {
        say(8)
    }
    u(e);
    let e = E::A(N);
    if let E::B(_) = e {
        say(8)
    }
    u(e);
    let e = E::B(L(2));
    let c = || match e {
        E::A(n) => {
            let N = n;
        }
        _ => say(7),
    };
    c();
    say(9);
}
