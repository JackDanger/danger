use std::hint::black_box;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Plain { A, B, C, D, E }

#[derive(Clone, Copy, Debug)]
#[repr(i8)]
enum Signed { Low = -2, Below = -1, Zero = 0, One = 1, Two = 2 }

#[derive(Clone, Copy, Debug)]
#[repr(u16)]
enum Sparse { First = 1, Third = 3, Late = 700, Last = 701 }

#[derive(Clone, Debug)]
enum Payload { Byte(u8), Range { start: u32, end: u32 }, Empty, Text(String), Many(Vec<u64>), Wide(u64, u64) }

#[derive(Clone, Debug)]
enum Niche { None, Some(String), Other, Third, Fourth }

#[derive(Clone, Copy, Debug)]
enum Hosted { Before, Flag(bool), After, Last }

#[derive(Clone, Copy)]
enum Never {}

#[allow(dead_code)]
#[derive(Clone, Copy)]
enum Gap { A, B(Never), C, D(u32), E }

fn plain(value: Plain) -> u32 {
    match value { Plain::A => 10, Plain::B => 21, Plain::C => 32, Plain::D => 43, Plain::E => 54 }
}

fn payload(value: &Payload) -> u64 {
    match value {
        Payload::Byte(b) => *b as u64,
        Payload::Range { start, end } => (end - start) as u64,
        Payload::Empty => 1000,
        Payload::Text(text) => text.len() as u64 + 2000,
        Payload::Many(many) => many.iter().sum::<u64>() + 3000,
        Payload::Wide(a, b) => a ^ b,
    }
}

fn niche(value: &Niche) -> usize {
    match value { Niche::None => 1, Niche::Some(s) => 100 + s.len(), Niche::Other => 2, Niche::Third => 3, Niche::Fourth => 4 }
}

fn hosted(value: Hosted) -> u8 {
    match value { Hosted::Before => 1, Hosted::Flag(f) => 2 + f as u8, Hosted::After => 4, Hosted::Last => 5 }
}

fn gap(value: Gap) -> u32 {
    match value { Gap::A => 1, Gap::B(never) => match never {}, Gap::C => 3, Gap::D(d) => d, Gap::E => 5 }
}

fn main() {
    for value in black_box([Plain::A, Plain::B, Plain::C, Plain::D, Plain::E]) {
        println!("{value:?} {} {} {:?}", plain(value), value as u8, Some(value).map(plain));
    }
    println!("{}", black_box(None::<Plain>).map_or(7, plain));
    for value in black_box([Signed::Low, Signed::Below, Signed::Zero, Signed::One, Signed::Two]) {
        println!("{value:?} {}", value as i8);
    }
    for value in black_box([Sparse::First, Sparse::Third, Sparse::Late, Sparse::Last]) {
        println!("{value:?} {}", value as u16);
    }
    let payloads = [
        Payload::Byte(9), Payload::Range { start: 3, end: 12 }, Payload::Empty, Payload::Text("text".into()),
        Payload::Many(vec![1, 2, 3]), Payload::Wide(u64::MAX, 5),
    ];
    for value in black_box(&payloads) {
        println!("{value:?} {}", payload(value));
    }
    for value in black_box(&[Niche::None, Niche::Some("some".into()), Niche::Other, Niche::Third, Niche::Fourth]) {
        println!("{value:?} {}", niche(value));
    }
    for value in black_box([Hosted::Before, Hosted::Flag(false), Hosted::Flag(true), Hosted::After, Hosted::Last]) {
        println!("{value:?} {}", hosted(value));
    }
    for value in black_box([Gap::A, Gap::C, Gap::D(77), Gap::E]) {
        println!("{}", gap(value));
    }
}
