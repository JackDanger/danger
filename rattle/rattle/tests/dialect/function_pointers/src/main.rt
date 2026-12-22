// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const STEPS: &[(&str, fn(u8) -> u8)] = &[("up", |n| n + 1), ("down", |n| n - 1)];

#[derive(Debug)]
enum Side {
    Left(u8),
    Right(u8),
}

struct Reader<'text>(&'text str);

impl<'text> Reader<'text> {
    fn all(&mut self) -> &'text str {
        self.0
    }

    fn read<T>(&mut self, rule: fn(&mut Self) -> T) -> T {
        rule(self)
    }
}

fn double(n: u8) -> u8 {
    n * 2
}

fn initial<T: Default + 'static>() -> fn() -> T {
    || T::default()
}

fn in_branches(n: u8) {
    let step = match n {
        0 => |n| n + 10,
        1 => |n| n + 20,
        _ => double,
    };
    let side = if n == 0 { Side::Left } else { Side::Right };
    println!("{:?}", side(step(n)));
}

fn halves(split: impl Fn(&str, usize) -> (&str, &str)) -> usize {
    split("four", 2).1.len()
}

/// These take their caller's location, and their names are like any other's.
fn tracked() {
    let (swap, mut bytes) = (<[u8]>::swap, [1, 2, 3]);
    swap(&mut bytes, 0, 1);
    swap(&mut bytes, 1, 2);

    let pointer: fn(&mut [u8], usize, usize) = swap;
    pointer(&mut bytes, 0, 1);
    assert!(bytes == [3, 2, 1] && std::mem::size_of_val(&swap) == 0);
    assert!(halves(str::split_at) == 2);
}

fn main() {
    tracked();
    for (name, step) in STEPS {
        println!("{name} {}", step(5));
    }
    for step in [|n: u8| n - 1, |n| n, double] {
        in_branches(step(1));
    }

    let mut reader = Reader("text");
    println!("{} {}", reader.read(Reader::all), reader.read(|it| &it.all()[2..]));

    let closure = |n: u8| n + 3;
    let pair: [unsafe fn(u8) -> u8; 2] = [closure, double];
    println!("{} {}", unsafe { pair[0](pair[1](1)) }, initial::<bool>()());
}
