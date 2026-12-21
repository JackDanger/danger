// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `ThreadLocal` starts out empty whatever its type's layout.
//! The status is 0 if each of three starts out empty, keeps its value and is destroyed once.

#![total]

use std::alloc::Global;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::thread_local::{self, ThreadLocal};

#[derive(Clone)]
struct Log(&'static AtomicU32);

impl Copy for Log {}

struct Flag(bool);

struct Peek(&'static AtomicU32);

#[derive(Drop)]
enum Shape {
    Boxed(Box<u32>),
    Dot,
    Line(u8),
}

#[thread_local]
static FLAG: ThreadLocal<Flag>;

fn replace_flag(value: Option<Flag>) -> Option<Flag> {
    unsafe {
        thread_local::replace(&raw const FLAG, value, thread_local::destroy::<Flag>, thread_local::stage(&raw const FLAG))
    }
}

#[thread_local]
static PEEK: ThreadLocal<Peek>;

fn replace_peek(value: Option<Peek>) -> Option<Peek> {
    unsafe {
        thread_local::replace(&raw const PEEK, value, thread_local::destroy::<Peek>, thread_local::stage(&raw const PEEK))
    }
}

#[thread_local(uses(Global))]
static SHAPE: ThreadLocal<Shape>;

fn replace_shape(value: Option<Shape>) -> Option<Shape> {
    unsafe {
        thread_local::replace(&raw const SHAPE, value, thread_local::destroy::<Shape>, thread_local::stage(&raw const SHAPE))
    }
}

impl Drop for Flag {
    fn drop(&mut self);
}

impl Drop for Peek {
    fn drop(&mut self) {
        self.0.fetch_add(0x1000, Ordering::Relaxed);
    }
}

fn flag_code(value: Option<Flag>) -> u32 {
    match value {
        Some(Flag(is_set)) => if is_set { 0x1 } else { 0x8 },
        None => 0,
    }
}

fn shape_code(value: Option<Shape>) -> u32 {
    match value {
        Some(Shape::Boxed(_block)) => 0x10,
        Some(Shape::Dot) => 0x40,
        Some(Shape::Line(_)) => 0x80,
        None => 0,
    }
}

fn peek_code(value: Option<Peek>) -> u32 {
    match value {
        Some(Peek(_)) => 0x100,
        None => 0,
    }
}

fn store_each(log: Log) {
    log.0.fetch_add(flag_code(replace_flag(Some(Flag(true)))), Ordering::Relaxed);
    log.0.fetch_add(shape_code(replace_shape(Some(Shape::Boxed(Box::new(1))))), Ordering::Relaxed);
    log.0.fetch_add(peek_code(replace_peek(Some(Peek(log.0)))), Ordering::Relaxed);
}

fn work(log: Log) {
    store_each(log);
    store_each(log);
}

fn check(log: Log) -> u8
    total_if { 2 < this-call.lock_limit }
{
    thread::join(move || work(log), || {});

    // One `Peek` was dropped when it was replaced, and the other when its thread ended.
    if log.0.load(Ordering::Relaxed) == 0x2111 { 0 } else { 1 }
}

fn main() -> u8 {
    check(Log(Box::leak(Box::new(AtomicU32::new(0)))))
}
