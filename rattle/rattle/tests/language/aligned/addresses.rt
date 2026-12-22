// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! A value of a struct with `repr(align)` has that alignment wherever it is kept.

use std::any::Any;
use std::cell::Cell;
use std::collections::HashMap;
use std::future::{Future, poll_fn};
use std::hint::black_box;
use std::mem::{align_of, size_of};
use std::pin::pin;
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(align(64))]
struct Line(u8);

#[derive(Clone, Copy)]
#[repr(C, align(4096))]
struct Page {
    first: u8,
    second: u32,
}

#[repr(align(8))]
#[repr(align(32))]
struct Nothing;

#[repr(align(2))]
struct Lower(u64);

#[repr(align(16))]
struct Padded<T>(T);

struct Holder {
    before: u8,
    line: Line,
    after: u8,
}

trait Inside {
    fn off(&self) -> usize;
}

impl Inside for Holder {
    fn off(&self) -> usize {
        off(&self.line)
    }
}

const SIZES: (usize, usize) = (size_of::<Holder>(), align_of::<Holder>());
static BYTE: u8 = 1;
static LINE: Line = Line(2);
static PAGE: Page = Page { first: 3, second: 4 };
static ZEROS: [Line; 3] = [Line(0); 3];
static LOCKED: Mutex<Line> = Mutex::new(Line(5));

thread_local! {
    static SMALL: Cell<u8> = const { Cell::new(6) };
    static LOCAL: Cell<Page> = const { Cell::new(Page { first: 7, second: 8 }) };
}

fn off<T>(it: &T) -> usize {
    black_box(it as *const T as usize) % align_of::<T>()
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

#[inline(never)]
fn locals(depth: u8) -> usize {
    let byte = black_box(depth);
    let line = Line(byte);
    let page = Page { first: byte, second: 1 };
    let here = off(&byte) + off(&line) + off(&page);
    if depth == 0 { here } else { here + locals(depth - 1) }
}

#[inline(never)]
fn generic<T: Copy>(value: T) -> usize {
    let byte = black_box(0u8);
    let (pair, maybe) = ((byte, value), Some(value));
    let held = Padded(value);
    off(&value) + off(&pair.1) + maybe.as_ref().map_or(1, off) + off(&held) + off(&held.0)
}

#[inline(never)]
fn passed(first: u8, line: Line, page: Page) -> (Line, usize) {
    (Line(first + line.0 + page.first), off(&line) + off(&page))
}

async fn across<T>(value: T) -> usize {
    let byte = black_box(1u8);
    let line = Line(byte);
    let before = off(&line) + off(&value);
    let mut is_ready = false;
    poll_fn(move |_| if std::mem::replace(&mut is_ready, true) { Poll::Ready(()) } else { Poll::Pending }).await;
    before + off(&line) + off(&value)
}

fn finish(mut future: std::pin::Pin<&mut dyn Future<Output = usize>>) -> usize {
    loop {
        if let Poll::Ready(it) = future.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            return it;
        }
    }
}

fn main() {
    println!("{:?} {:?} {:?}", layout::<Line>(), layout::<Page>(), layout::<Nothing>());
    println!("{:?} {:?} {:?}", layout::<Lower>(), layout::<Padded<u8>>(), layout::<Padded<Line>>());
    println!("{:?} {:?} {SIZES:?}", layout::<Option<Line>>(), layout::<[Line; 3]>());

    let page = PAGE;
    println!("locals {}", locals(3) + off(&Nothing) + off(&Lower(1)));
    println!("generic {}", generic(1u8) + generic(Line(1)) + generic(page));
    println!("passed {:?}", passed(1, LINE, page));
    let holder = Holder { before: 1, line: Line(2), after: 3 };
    println!("fields {} {}", off(&holder.line), holder.before + holder.line.0 + holder.after);

    let locked = off(&*LOCKED.lock().unwrap());
    println!("statics {} {}", off(&BYTE) + off(&LINE) + off(&PAGE) + off(&ZEROS[2]) + locked, PAGE.second);
    let elsewhere = std::thread::spawn(|| SMALL.with(off) + LOCAL.with(off)).join().unwrap();
    println!("thread locals {}", SMALL.with(off) + LOCAL.with(off) + elsewhere);

    let mut all = Vec::new();
    let mut heap = off(&*Box::new(page)) + off(&*Rc::new(LINE)) + off(&*Arc::new(page));
    for index in 0..40 {
        all.push(Line(index));
        heap += off(&all[0]) + off(&all[index as usize]);
    }
    let map: HashMap<u8, Line> = all.iter().map(|it| (it.0, *it)).collect();
    let object: Rc<dyn Any> = Rc::new(page);
    heap += off(&map[&7]) + object.downcast_ref::<Page>().map_or(1, off) + off(&*Box::new(Nothing));
    println!("heap {heap} {:?}", map[&39]);

    let (boxed, lent): (Box<dyn Inside>, &dyn Inside) = (Box::new(Holder { before: 0, ..holder }), &holder);
    let (promoted, none): (&'static Line, [Line; 0]) = (&Line(9), []);
    println!("others {} {:?}", boxed.off() + lent.off() + off(promoted) + off(&none), layout::<[Line; 0]>());

    let closure = move || off(&page);
    println!("closure {}", closure());
    println!("futures {}", finish(pin!(across(page))) + finish(Box::pin(across(LINE)).as_mut()));
}
