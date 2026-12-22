// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses every kind of item, and exits with 42.

#![dialect(Rust)]

// The last two of these are the empty path, and a leading `::`.
// id: 256
// id: 1025
// id: 2000
// id: 2001
// id: 2002
// id: 14695981039346656037
// id: 11892107863698401566

// id: -spare
// id: alloc
// id: app-tests::main
// id: app::Choice::Left
// id: app::Guard::impl-Drop
// id: app::LIMIT::constant-value
// id: app::LIMIT::constant-value::entry-point
// id: app::Point::ORIGIN
// id: app::Point::impl-Copy
// id: app::Point::impl-PartialEq::ne
// id: app::Whisper
// id: app::borrowed::string-0
// id: app::define!
// id: app::hiding::returned-type::impl-3
// id: app::impl-Shape-for-Point::SIDES::constant-value
// id: app::impl-Shape-for-Point::Unit
// id: app::impl-Tuned-for-Point::PITCH
// id: app::number::extern-crossing
// id: app::number::future
// id: app::number::returned-type
// id: app::number::{body}
// id: app::twenty!
// id: app::with_block::block-0
// id: app::with_closure::closure-2::FnOnce
// id: char
// id: const
// id: core
// id: core::iter::traits::IntoIterator::into_iter
// id: core::mem::size_of
// id: core::ops
// id: core::ops::Drop
// id: core::ops::Fn::{pointer}
// id: core::ops::impl-Drop-for-A-B
// id: core::option::Option
// id: core::slice::patterns::middle
// id: crate
// id: extern
// id: extern::main
// id: loud
// id: low::twice!
// id: os::thread_local::destroy_all
// id: side::thrice!
// id: soft
// id: std::lang::rust::names
// id: std::lang::rust::native
// id: std::lang::rust::prelude
// id: std::prelude
// id: std::prelude::unconfined
// id: the whole program
// id: use
// id: {bundle}::_::_
// id: {drop array}
// id: {drop nothing}
// id: {drop nothing}::method
// id: {drop owner}
// id: {drop tuple}::_::_
// id: {never}
// id: {tuple}::_::_

mod outer;

use core::future::Future;
use core::mem::size_of;
use core::task::{Context, Poll, Waker};
use low::nested::*;
use low::{Shape, Square};

mod inner {
    type u64 = u8;

    pub fn from_inner() -> u8 {
        core::mem::size_of::<u64>() as u8
    }
}

mod twin {
    pub fn number() -> u8 {
        4
    }
}

fn number() -> u8 {
    2
}

#[derive(Clone, PartialEq)]
struct Point(u8, u32);

enum Choice {
    Left(u8),
    Right,
}

type Alias = Point;

impl Point {
    const ORIGIN: u8 = 3;

    fn across(&self) -> u8 {
        self.0
    }
}

impl Shape for Point {
    type Unit = u32;

    const SIDES: u8 = 5;

    fn area(&self) -> u32 {
        self.1
    }
}

trait Speak {
    fn loud(&self) -> u8;

    fn soft(&self) -> u8 {
        8
    }
}

impl Speak for Point {
    fn loud(&self) -> u8 {
        9
    }
}

impl Speak for Point as Whisper {
    fn loud(&self) -> u8 {
        10
    }
}

trait Tuned {
    const PITCH: u8 = 7;
}

impl Tuned for Point {}

fn speak<T: Speak>(it: T) -> u8 {
    it.loud()
}

fn measure<T: Shape>(it: T) -> (T::Unit, u8) {
    (it.area(), it.corners())
}

trait Lend {
    type Lent<T: Speak>: Speak;

    fn lend<T: Speak>(it: T) -> Self::Lent<T>;
}

impl Lend for Choice {
    type Lent<T: Speak> = T;

    fn lend<T: Speak>(it: T) -> T {
        it
    }
}

fn lent<L: Lend>() -> u8 {
    L::lend(Point(0, 0)).loud()
}

struct Guard<'a>(&'a mut u8);

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        *self.0 += 11;
    }
}

fn dropped() -> u8 {
    let mut log = 0;
    drop(([Guard(&mut log)], 0u8));
    log
}

const fn computed() -> u8 {
    12
}

const LIMIT: u8 = computed();

struct Sorted(u16, char, u8);

const SORTED_SIZE: usize = size_of::<Sorted>();

static TABLE: [u8; 2] = [13, LIMIT];

access::thread_local! {
    static SLOT: u8 = 14;
}

fn borrowed() -> (&'static u8, &'static str) {
    (&15, "text")
}

fn with_block() -> u8 {
    type u32 = u8;

    fn from_block() -> u8 {
        15
    }

    from_block() + size_of::<u32>() as u8
}

fn with_closure(start: u8) -> u8 {
    run_twice(|| start + 1) + run_twice(number as fn() -> u8)
}

fn run_twice<F: Fn() -> u8>(step: F) -> u8 {
    step() + step()
}

extern "C" fn for_c() -> u8 {
    25
}

fn same<T>(it: T) -> T {
    it
}

/// A dev build declares a copy of `same` for the pointer.
fn through_pointer() -> u8 {
    let step: fn(Point) -> Point = same;
    step(Point(26, 0)).0
}

fn hiding() -> impl Speak {
    Point(0, 0)
}

async fn later(value: u8) -> u8 {
    value
}

fn awaited() -> u8 {
    let mut future = later(17);
    match Future::poll(&pin mut future, &mut Context::from_waker(Waker::noop())) {
        Poll::Ready(it) => it,
        Poll::Pending => 0,
    }
}

fn sliced(all: &[u8]) -> u8 {
    let mut sum = 0;
    if let [head, rest @ ..] = all {
        for it in &rest[..1] {
            sum += *head + *it;
        }
    }
    sum
}

macro_rules! define {
    ($name:ident, $value:expr) => {
        fn $name() -> u8 {
            $value
        }
    };
}

macro_rules! twenty {
    () => {
        20
    };
}

define!(eighteen, 18);
define!(nineteen, 19);

/// Its second `block` must not get the path of the function's second block.
mod second {
    pub fn block() {}

    pub enum block {
        Chosen,
        Other,
    }
}

const Chosen: second::block = second::block::Other;

fn second() -> u8 {
    {
        fn in_first() {}
    }
    {
        fn in_second() {}
        match Chosen {
            second::block::Chosen => 1,
            second::block::Other => 2,
        }
    }
}

fn main() -> u8 {
    let (point, own): (Alias, u8) = (Point(21, 22), 23);
    let object: &dyn Speak = &point;
    let holds = [
        (inner::from_inner(), outer::from_file()) == (1, 71),
        (number(), twin::number(), Point::PITCH) == (2, 4, 7),
        size_of::<u16>() + size_of::<u32>() + size_of::<u64>() == 14,
        (DEPTH, side::corner::DEPTH, side::weighed().1) == (6, 7, 63),
        (Square(3).edge(), low::adder(1)(2), measure(Square(3))) == (3, 55, (9, 4)),
        (Point::ORIGIN, point.across(), measure(point.clone())) == (3, 21, (22, 5)),
        point == point.clone() && point != Point(21, 0) && Point::SIDES == 5,
        matches!(low::pass(Choice::Left(24)), Choice::Left(24)),
        matches!(low::pass(Choice::Right), Choice::Right),
        (object.soft(), object.loud(), speak::<Whisper>(Point(0, 0))) == (8, 9, 10),
        (lent::<Choice>(), hiding().loud(), dropped()) == (9, 9, 11),
        (LIMIT, sliced(&TABLE), SLOT.replace(0)) == (12, 25, 14),
        *borrowed().0 == 15 && borrowed().1 == "text",
        (with_block(), with_closure(1), awaited()) == (16, 8, 17),
        (eighteen(), nineteen(), twenty!()) == (18, 19, 20),
        (low::twice!(own), side::thrice!(own)) == (46, 69),
        (::core::cmp::min(2u8, 3), second()) == (2, 2),
        (for_c(), through_pointer(), size_of::<Sorted>()) == (25, 26, SORTED_SIZE),
    ];
    match holds.iter().position(|it| !*it) {
        Some(first) => first as u8,
        None => 42,
    }
}
