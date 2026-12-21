// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

#![dialect(Rust)]

use std::hash::{DefaultHasher, Hash, Hasher};

/// It keeps all that it is given.
struct Recorder(Vec<u8>);

impl Hasher for Recorder {
    fn finish(&self) -> u64 {
        self.0.len() as u64
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }
}

/// It takes a number as it is.
struct Identity(u64);

impl Hasher for Identity {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, _bytes: &[u8]) {
        unreachable!()
    }

    fn write_u32(&mut self, number: u32) {
        self.0 = number as u64;
    }
}

#[derive(PartialEq, Eq, Hash)]
struct Id(u32);

#[derive(PartialEq, Eq, Hash)]
enum Shape<T> {
    Empty,
    Named(String, T),
}

/// Only its number is hashed.
#[derive(PartialEq, Eq)]
struct Ticket {
    number: u32,
    seat: u8,
}

impl Hash for Ticket {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.number.hash(state);
    }
}

fn recorded<T: Hash>(value: T) -> Vec<u8> {
    let mut recorder = Recorder(Vec::new());
    value.hash(&mut recorder);
    recorder.0
}

fn main() {
    println!("{:?}", recorded((1u8, -2i16, 'a', true, "bc")));
    println!("{:?}", recorded((u128::MAX - 1, -3isize)));
    println!("{:?}", recorded((vec![1u16, 2], Some(Id(7)))));
    println!("{:?}", recorded([Shape::Empty, Shape::Named(String::from("x"), 5u8)]));
    println!("{:?}", recorded(Ticket { number: 3, seat: 4 }));

    let (mut identity, mut sip) = (Identity(0), DefaultHasher::new());
    Id(9).hash(&mut identity);
    ("key", 9u64).hash(&mut sip);
    println!("{} {}", identity.finish(), sip.finish());
}
