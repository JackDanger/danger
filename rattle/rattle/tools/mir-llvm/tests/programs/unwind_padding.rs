#![panic(unwind)]
use std::hint::black_box;
use std::panic;

#[derive(Clone, Debug, PartialEq, Default)]
struct Entry {
    version: u16,
    key: Vec<u64>,
    value: u32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(C)]
struct Gaps {
    a: u8,
    b: u64,
    c: u8,
    d: u32,
    e: u16,
    f: u128,
    g: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(C, packed(2))]
struct Tight {
    a: u8,
    b: u64,
    c: u8,
    d: u32,
}

#[derive(Clone, Debug, PartialEq)]
enum Held {
    Nothing,
    One(u8, Gaps),
    Two { entry: Entry, tight: Tight },
}

#[repr(C)]
#[derive(Clone, Copy)]
union Either {
    small: (u8, u32),
    large: [u8; 16],
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Mixed {
    first: u8,
    either: Either,
    last: u64,
}

fn gaps(n: u8) -> Gaps {
    Gaps { a: n, b: u64::MAX - n as u64, c: n + 1, d: 1 << 31 | n as u32, e: 0xbeef, f: u128::MAX / 3 + n as u128, g: n % 2 == 1 }
}

fn tight(n: u8) -> Tight {
    Tight { a: n, b: 0x0102_0304_0506_0708 + n as u64, c: !n, d: 0xdead_beef }
}

#[inline(never)]
fn pass(gaps: Gaps, tight: Tight, entry: Entry, fails: bool) -> (Tight, Entry, Gaps) {
    if fails {
        panic!("{gaps:?} {tight:?} {entry:?}");
    }
    (tight, entry, gaps)
}

fn main() {
    let filled = vec![Entry { version: 3, key: vec![5, 6], value: 7 }; black_box(5)];
    println!("{filled:?}");
    let mut held = vec![Held::Nothing; black_box(3)];
    held[1] = Held::One(9, gaps(4));
    held[2] = Held::Two { entry: filled[2].clone(), tight: tight(8) };
    held.swap(0, 2);
    println!("{held:?} {}", held.clone() == held);
    for n in 0..4 {
        let caught = panic::catch_unwind(|| pass(gaps(n), tight(n), Entry { version: n as u16, ..Entry::default() }, black_box(n) == 2));
        match caught {
            Ok(back) => println!("{back:?}"),
            Err(payload) => println!("caught {}", payload.downcast_ref::<String>().unwrap()),
        }
    }
    let mixed = black_box([Mixed { first: 1, either: Either { large: *b"every byte kept!" }, last: 2 }; 3]);
    let copied = mixed[black_box(1)];
    println!("{} {:?} {}", copied.first, unsafe { copied.either.large }, copied.last);
}
