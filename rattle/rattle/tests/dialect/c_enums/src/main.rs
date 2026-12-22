// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::mem::size_of;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Debug)]
enum Color {
    Red,
    Green = 5,
    Blue,
}

#[repr(C)]
#[derive(Clone, Copy)]
enum Signed {
    Low = -2,
    High = 0x7fff_ffff,
}

#[repr(C, u8)]
#[derive(Clone, Copy)]
enum Small {
    A,
    B = 200,
}

#[repr(C)]
struct Holder {
    flag: u8,
    color: Color,
    tail: u8,
}

fn main() {
    println!("{}", size_of::<Color>());
    println!("{}", size_of::<Option<Color>>());
    println!("{}", size_of::<Signed>());
    println!("{}", size_of::<Small>());
    println!("{}", size_of::<Holder>());
    println!("{} {} {}", Color::Red as i32, Color::Green as i32, Color::Blue as i32);
    println!("{} {}", Signed::Low as i32, Signed::High as i32);
    println!("{} {}", Small::A as u8, Small::B as u8);
    let holder = Holder { flag: 1, color: Color::Blue, tail: 2 };
    println!("{} {:?} {}", holder.flag, holder.color, holder.tail);
    let bytes: [u8; 4] = unsafe { std::mem::transmute(Color::Blue) };
    println!("{:?}", bytes);
    let green: Color = unsafe { std::mem::transmute(5u32) };
    println!("{:?} {}", green, green == Color::Green);
}
