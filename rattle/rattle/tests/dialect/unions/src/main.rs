// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::mem::{ManuallyDrop, align_of, size_of};

#[derive(Clone, Copy)]
union Bits {
    float: f64,
    word: u64,
    bytes: [u8; 8],
    flag: bool,
}

#[repr(C)]
union Small {
    byte: u8,
    half: u16,
}

union Holder {
    text: ManuallyDrop<String>,
    number: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Pair {
    low: u32,
    high: u32,
}

union Split {
    whole: u64,
    pair: Pair,
}

fn main() {
    println!("{} {}", size_of::<Bits>(), align_of::<Bits>());
    println!("{} {}", size_of::<Small>(), align_of::<Small>());
    println!("{}", size_of::<Option<Bits>>());
    let bits = Bits { float: 1.5 };
    println!("{:#x}", unsafe { bits.word });
    println!("{:?}", unsafe { bits.bytes });
    let copy = bits;
    println!("{}", unsafe { copy.float });
    let mut small = Small { half: 0x1234 };
    println!("{:#x}", unsafe { small.byte });
    small.byte = 0xff;
    println!("{:#x}", unsafe { small.half });
    let mut holder = Holder { text: ManuallyDrop::new(String::from("kept")) };
    println!("{}", unsafe { &*holder.text });
    unsafe { ManuallyDrop::drop(&mut holder.text) };
    holder.number = 7;
    println!("{}", unsafe { holder.number });
    let split = Split { whole: 0x0000_0002_0000_0001 };
    let pair = unsafe { split.pair };
    println!("{} {}", pair.low, pair.high);
    let flagged = Bits { word: 1 };
    println!("{}", unsafe { flagged.flag });
    unsafe {
        let Split { pair: Pair { low, .. } } = split;
        println!("{}", low);
        match small {
            Small { byte: 0 } => println!("even"),
            Small { half } => println!("{:#x}", half),
        }
    }
}
