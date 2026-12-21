// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

macro_rules! twice {
    ($value:expr) => {{
        let x = 2;
        println!("{x} {}", $value);
    }};
}

fn next(counter: &mut u32) -> u32 {
    *counter += 1;
    *counter
}

fn arguments() {
    let (x, width, mut counter) = (5, 6usize, 0);
    println!();
    println!("{{{}}} \u{7b}} {0} {name} {x}", 'a', "b", name = true,);
    println!("{counter} {1} {0}", next(&mut counter), next(&mut counter));
    println!("[{:width$}] [{:1$}] [{:.*}]", x, width, 2, "abc");
    twice!(x);
}

fn text() {
    println!("[{:<5}] [{:^5}] [{:é>5}] [{:5.2}]", "añ", 'b', true, "añb");
    println!("{:?} {:?}", "a\"'\\\n\t\0é\u{7f}\u{301}", '\'');
}

fn integers() {
    println!("[{:5}] [{:<5}] [{:+05}] [{:05}]", 1u8, 2u16, 3u32, -4i64);
    println!("{:#b} {:#o} {:#06x} {:X} {:02x?}", 5u8, 8usize, 255u64, -1i8, Some(10u8));
    println!("{} {}", -128i8, u64::MAX);
}

fn floats() {
    println!("{} {:?} {} {:?}", 1.0f64, 1.0f64, 0.1f32, 1.5e-7f64);
    println!("[{:>8.1}] {:.0} {:+.3}", 92.666f64, 2.5f64, 0.0005f64);
}

fn main() {
    arguments();
    text();
    integers();
    floats();
}
