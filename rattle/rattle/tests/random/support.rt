// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! What every case builds on: a value that logs what happens to it, and a way to show a value with its type.

use std::cell::UnsafeCell;
use std::cmp::{Ordering, Reverse};
use std::fmt::{self, Debug, Display, Formatter};
use std::hash::Hash;
use std::ops::{Add, AddAssign, Deref, DerefMut, Index, IndexMut, Neg, Range};
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};

/// An atomic that a static can hold.
struct Counter(UnsafeCell<u32>);

unsafe impl Sync for Counter {}

impl Counter {
    /// Gives the new count. It wraps.
    fn change(&self, amount: i32) -> i32 {
        let atomic = unsafe { &*(self.0.get() as *const AtomicU32) };
        (atomic.fetch_add(amount as u32, SeqCst) as i32).wrapping_add(amount)
    }
}

static MADE: Counter = Counter(UnsafeCell::new(0));
static LIVE: Counter = Counter(UnsafeCell::new(0));
static MUTES: Counter = Counter(UnsafeCell::new(0));
static SHUFFLES: Counter = Counter(UnsafeCell::new(0));

/// Gives the number of the case to run.
pub fn start() -> u32 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

/// Shows a leak or a double drop, even after `mute`.
pub fn finish() {
    println!("{} live", LIVE.change(0));
}

/// Stops the log, before a call whose order of events is known to differ. Results are still shown.
pub fn mute() {
    MUTES.change(1);
}

/// Makes `drain` sort from here on, before a table whose order is unspecified. It also mutes.
pub fn shuffle() {
    SHUFFLES.change(1);
    mute();
}

/// After `shuffle`, this sorts the characters.
pub fn unshuffled(text: String) -> String {
    let mut characters: Vec<char> = text.chars().collect();
    if SHUFFLES.change(0) > 0 {
        characters.sort();
    }
    characters.into_iter().collect()
}

pub fn log(event: String) {
    if MUTES.change(0) == 0 {
        println!("{event}");
    }
}

pub fn say(number: u32) { log(number.to_string()) }
pub fn note<T>(number: u32, value: T) -> T { say(number); value }
pub fn show<T: Show>(value: &T) { println!("{}: {}", T::text(value), T::name()) }
pub fn show_value<T: Show>(value: T) { show(&value) }
pub fn seen<T: Show>(value: T) -> T { show(&value); value }
pub fn leak<T: 'static>(value: T) -> &'static mut T { Box::leak(Box::new(value)) }
pub fn same<T>(_: &T, _: &T) {}

/// Logs that a closure saw a value, and gives that value's first digit.
pub fn key<T: Show>(closure: u32, value: &T) -> u8 {
    let text = T::text(value);
    log(format!("call {closure} {text}"));
    text.bytes().find(|byte| byte.is_ascii_digit()).unwrap_or(b'0') - b'0'
}

/// Shows the first few items.
pub fn drain<I: IntoIterator>(items: I) where I::Item: Show {
    if SHUFFLES.change(0) > 0 {
        return drain_sorted(items.into_iter());
    }

    let mut left = 4;
    for item in items {
        show(&item);
        left -= 1;
        if left == 0 {
            break;
        }
    }
}

/// Shows items that come in no fixed order.
pub fn drain_sorted<I: Iterator>(items: I) where I::Item: Show {
    let mut texts: Vec<String> = items.map(|item| Show::text(&item)).collect();
    texts.sort();
    show(&texts);
}

/// A value with mixed bits, which the seed decides.
pub fn sample<T: Sample>(seed: u64) -> T { T::from_sample(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) }

pub trait Sample {
    fn from_sample(bits: u64) -> Self;
}

macro_rules! sampled {
    (|$bits:ident| $value:expr; $($ty:ty),*) => { $(
        impl Sample for $ty {
            fn from_sample($bits: u64) -> Self { $value }
        }
    )* };
}

sampled!(|bits| bits as i64 as Self; u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, isize, f32, f64);
sampled!(|bits| bits >> 63 == 1; bool);
sampled!(|_bits| (); ());
sampled!(|bits| &"abc"[bits as usize % 4..]; &'static str);

impl<T: Sample + 'static> Sample for &'static T {
    fn from_sample(bits: u64) -> Self { leak(sample(bits)) }
}

impl<T: Sample + 'static> Sample for &'static [T] {
    fn from_sample(bits: u64) -> Self { &leak([sample(bits), sample(!bits)])[bits as usize % 3..] }
}

/// A bound that says nothing.
pub trait Any {}

impl<T> Any for T {}

/// Tells a reference from a value of any other type.
pub struct Probe<T>(pub T);

pub trait NotAReference {
    fn is_reference(&self) -> bool { false }
}

impl<T> NotAReference for Probe<T> {}

impl<T> Probe<&&T> {
    pub fn is_reference(&self) -> bool { true }
}

/// Only the key is compared. The id tells equal values apart, and a clone from its original.
pub struct Loud {
    pub key: u8,
    pub id: u32,
}

pub fn loud(key: u8) -> Loud {
    LIVE.change(1);
    let id = MADE.change(1) as u32;
    log(format!("new {key}#{id}"));
    Loud { key, id }
}

impl Default for Loud {
    fn default() -> Loud { loud(0) }
}

impl Clone for Loud {
    fn clone(&self) -> Loud {
        log(format!("clone #{}", self.id));
        LIVE.change(1);
        Loud { key: self.key, id: self.id + 1000 }
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        log(format!("drop #{}", self.id));
        LIVE.change(-1);
    }
}

impl PartialEq for Loud {
    fn eq(&self, other: &Loud) -> bool {
        log(format!("eq #{} #{}", self.id, other.id));
        self.key == other.key
    }
}

impl Eq for Loud {}

impl PartialOrd for Loud {
    fn partial_cmp(&self, other: &Loud) -> Option<Ordering> {
        log(format!("partial_cmp #{} #{}", self.id, other.id));
        self.key.partial_cmp(&other.key)
    }
}

impl Ord for Loud {
    fn cmp(&self, other: &Loud) -> Ordering {
        log(format!("cmp #{} #{}", self.id, other.id));
        self.key.cmp(&other.key)
    }
}

impl Hash for Loud {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { self.key.hash(state) }
}

impl Display for Loud {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { write!(f, "{}#{}", self.key, self.id) }
}

impl Debug for Loud {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result { Display::fmt(self, f) }
}

impl Add for Loud {
    type Output = Loud;
    fn add(self, other: Loud) -> Loud { &self + &other }
}

impl Add<&Loud> for &Loud {
    type Output = Loud;
    fn add(self, other: &Loud) -> Loud { loud(key(1, &(self, other))) }
}

impl AddAssign for Loud {
    fn add_assign(&mut self, other: Loud) { self.key = key(2, &(other, &*self)) }
}

impl Neg for Loud {
    type Output = Loud;
    fn neg(self) -> Loud { loud(key(3, &self)) }
}

/// Logs each dereference and index, and its drop.
pub struct Guard<T>(pub T);
pub struct Table<T>(pub T, pub T);

impl<T> Drop for Guard<T> {
    fn drop(&mut self) { say(4) }
}

impl<T> Deref for Guard<T> {
    type Target = T;
    fn deref(&self) -> &T { note(5, &self.0) }
}

impl<T> DerefMut for Guard<T> {
    fn deref_mut(&mut self) -> &mut T { note(6, &mut self.0) }
}

impl<T, I: Show> Index<I> for Table<T> {
    type Output = T;
    fn index(&self, index: I) -> &T { if key(7, &index) == 0 { &self.0 } else { &self.1 } }
}

impl<T, I: Show> IndexMut<I> for Table<T> {
    fn index_mut(&mut self, index: I) -> &mut T { if key(8, &index) == 0 { &mut self.0 } else { &mut self.1 } }
}

/// An iterator that logs each step.
#[derive(Clone)]
pub struct Source<T>(Vec<T>);

pub fn source<T>(items: Vec<T>) -> Source<T> { Source(items) }

impl<T> Iterator for Source<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> { if note(9, self.0.is_empty()) { None } else { Some(self.0.remove(0)) } }
}

impl<T> DoubleEndedIterator for Source<T> {
    fn next_back(&mut self) -> Option<T> { note(10, self.0.pop()) }
}

/// Its functions have no receiver, so they compete with no method.
pub trait Show {
    fn name() -> String;
    fn text(_value: &Self) -> String { String::new() }
}

macro_rules! by_debug {
    ($($ty:ident $name:literal)*) => { $(
        impl Show for $ty {
            fn name() -> String { String::from($name) }
            fn text(value: &Self) -> String { format!("{value:?}") }
        }
    )* };
}

by_debug!(u8 "u8" u16 "u16" u32 "u32" u64 "u64" u128 "u128" usize "usize");
by_debug!(i8 "i8" i16 "i16" i32 "i32" i64 "i64" i128 "i128" isize "isize");
by_debug!(f32 "f32" f64 "f64" bool "bool" char "char" String "String" Ordering "Ordering" Loud "Loud");

macro_rules! shown {
    ([$($parameter:tt)*] $ty:ty, ($($name:tt)*), |$value:ident| $text:expr) => {
        impl<$($parameter)*> Show for $ty {
            fn name() -> String { format!($($name)*) }
            fn text($value: &Self) -> String { $text }
        }
    };
}

shown!([] (), ("()"), |_value| String::new());
shown!([] &str, ("&str"), |value| format!("{value:?}"));
shown!([T: Show] &T, ("&{}", T::name()), |value| T::text(value));
shown!([T: Show] &mut T, ("&mut {}", T::name()), |value| T::text(value));
shown!([T: Show] Box<T>, ("Box<{}>", T::name()), |value| T::text(value));
shown!([T: Show] Guard<T>, ("Guard<{}>", T::name()), |value| T::text(&value.0));
shown!([T: Show] Reverse<T>, ("Reverse<{}>", T::name()), |value| T::text(&value.0));
shown!([T: Show] Range<T>, ("Range<{}>", T::name()), |value| T::text(&value.start) + ".." + &T::text(&value.end));
shown!([T: Show] &[T], ("&[{}]", T::name()), |value| list(value));
shown!([T: Show] &mut [T], ("&mut [{}]", T::name()), |value| list(value));
shown!([T: Show] Vec<T>, ("Vec<{}>", T::name()), |value| list(value));
shown!([T: Show, const N: usize] [T; N], ("[{}; {}]", T::name(), N), |value| list(value));
shown!([A: Show] (A,), ("({},)", A::name()), |value| A::text(&value.0));
shown!([A: Show, B: Show] (A, B), ("({}, {})", A::name(), B::name()), |value| {
    format!("({}, {})", A::text(&value.0), B::text(&value.1))
});
shown!([A: Show, B: Show, C: Show] (A, B, C), ("({}, {}, {})", A::name(), B::name(), C::name()), |value| {
    format!("({}, {}, {})", A::text(&value.0), B::text(&value.1), C::text(&value.2))
});
shown!([T: Show] Option<T>, ("Option<{}>", T::name()), |value| match value {
    Some(content) => format!("Some({})", T::text(content)),
    None => String::from("None"),
});
shown!([T: Show, E: Show] Result<T, E>, ("Result<{}, {}>", T::name(), E::name()), |value| match value {
    Ok(content) => format!("Ok({})", T::text(content)),
    Err(error) => format!("Err({})", E::text(error)),
});

fn list<T: Show>(values: &[T]) -> String {
    let mut text = String::from("[");
    for value in values {
        text.push_str(&T::text(value));
        text.push(',');
    }
    text + "]"
}
