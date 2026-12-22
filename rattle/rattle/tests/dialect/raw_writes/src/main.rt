// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Boxes and references that are replaced through raw pointers.

#![dialect(Rust)]

use std::future::Future;
use std::mem;
use std::pin::pin;
use std::ptr::{self, NonNull};
use std::task::{Context, Waker};

struct Point {
    x: u8,
    y: u8,
}

struct Holder {
    point: Box<Point>,
}

fn origin() -> Box<Point> {
    Box::new(Point { x: 0, y: 0 })
}

unsafe fn exchange(pointer: *mut Box<Point>, other: &mut Box<Point>) {
    mem::swap(unsafe { &mut *pointer }, other);
}

unsafe fn renew_const(pointer: *const Box<Point>) -> Box<Point> {
    unsafe { ptr::replace(pointer.cast_mut(), origin()) }
}

unsafe fn renew_behind(pointer: &*mut *mut Box<Point>) -> Box<Point> {
    unsafe { ptr::replace(**pointer, origin()) }
}

/// The write after `$replace` has to go to the new box.
macro_rules! writes_new_box {
    (|$pointer:ident| $replace:expr) => {{
        let mut point = origin();
        let $pointer = ptr::from_mut(&mut point);
        let x = &mut point.x;
        *x = 1;
        let _old = unsafe { $replace };
        point.y = 2;
        assert_eq!(sum(point), 2);
    }};
}

fn sum(point: Box<Point>) -> u8 {
    point.x + point.y
}

fn replaces_a_box() {
    let (mut first, mut second) = (origin(), origin());
    let pointed: unsafe fn(*mut Box<Point>, &mut Box<Point>) = exchange;
    writes_new_box!(|it| mem::replace(&mut *it, origin()));
    writes_new_box!(|it| ptr::replace(it, origin()));
    writes_new_box!(|it| exchange(it, &mut first));
    writes_new_box!(|it| pointed(it, &mut second));
    writes_new_box!(|it| renew_const(it));
    writes_new_box!(|it| renew_behind(&ptr::from_mut(&mut { it })));
    writes_new_box!(|it| mem::replace(NonNull::new(it).unwrap().as_mut(), origin()));
    writes_new_box!(|it| *it = origin());
}

fn replaces_its_holder() {
    let mut holder = Holder { point: origin() };
    let pointer = ptr::from_mut(&mut holder);
    let x = &mut holder.point.x;
    *x = 1;
    let _old = unsafe { ptr::replace(pointer, Holder { point: origin() }) };
    holder.point.y = 2;
    assert_eq!(sum(holder.point), 2);
}

fn redirects_a_receiver() {
    let (mut first, mut second, mut third) = (vec![1], vec![2], vec![3]);
    let mut receiver = &mut first;
    let pointer = &raw mut receiver;
    receiver.push({
        unsafe { *pointer = &mut second };
        4
    });
    receiver.push({
        unsafe { pointer.write(&mut third) };
        5
    });
    assert_eq!((first, second, third), (vec![1, 4], vec![2, 5], vec![3]));
}

trait Redirect {
    unsafe fn redirect<'a>(self: Box<Self>, pointer: *mut &'a mut Vec<u8>, to: &'a mut Vec<u8>);
}

impl Redirect for u8 {
    unsafe fn redirect<'a>(self: Box<Self>, pointer: *mut &'a mut Vec<u8>, to: &'a mut Vec<u8>) {
        unsafe { pointer.write(to) }
    }
}

pub trait Go {
    unsafe fn go(self: Box<Self>);
}

pub async fn goes(object: Box<dyn Go>) {
    unsafe { object.go() }
}

fn redirects_it_through_a_dyn(object: Box<dyn Redirect>) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut receiver = &mut first;
    let pointer = &raw mut receiver;
    receiver.push({
        unsafe { object.redirect(pointer, &mut second) };
        3
    });
    receiver.push(4);
    assert_eq!((first, second), (vec![1, 3], vec![2, 4]));
}

/// Here the call is made by a closure that nobody wrote.
async fn redirects_it_in_a_future(object: Box<dyn Redirect>) {
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut receiver = &mut first;
    let pointer = &raw mut receiver;
    receiver.push({
        unsafe { object.redirect(pointer, &mut second) };
        3
    });
    receiver.push(4);
    assert_eq!((first, second), (vec![1, 3], vec![2, 4]));
}

macro_rules! redirect_last {
    ($($name:ident)*) => {
        unsafe fn redirect_last<'a>($($name: u8,)* pointer: *mut &'a mut Vec<u8>, to: &'a mut Vec<u8>) {
            unsafe { pointer.write(to) }
        }
    };
}

redirect_last!(_a _b _c _d _e _f _g _h _i _j _k _l _m _n _o _p);

/// A function pointer takes its last arguments in a tuple.
fn redirects_it_by_a_late_argument() {
    let pointed: unsafe fn(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) = redirect_last;
    let (mut first, mut second) = (vec![1], vec![2]);
    let mut receiver = &mut first;
    let pointer = &raw mut receiver;
    receiver.push({
        unsafe {
            pointed(
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                pointer,
                &mut second,
            )
        };
        3
    });
    assert_eq!((first, second), (vec![1, 3], vec![2]));
}

type Many = unsafe fn(
    usize,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
    u8,
) -> usize;

/// It has no pointer to write through.
pub fn reads_its_receiver(lengths: &mut Vec<usize>, many: Many) {
    lengths.push(unsafe {
        many(
            lengths.len(),
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        )
    });
}

/// Neither a safe call nor a write of another type ends a borrow.
fn keeps_borrows(count: *mut usize, other: *mut Box<Point>, lengths: &mut Vec<usize>) {
    let mut point = origin();
    let x = &mut point.x;
    assert!(other.is_null());
    unsafe { *count = 1 };
    point.y = 2;
    *x = 1;
    assert_eq!(sum(point), 3);

    lengths.push(unsafe { ptr::replace(count, 0) } + lengths.len());
    assert_eq!(lengths[0], 1);
}

fn main() {
    replaces_a_box();
    replaces_its_holder();
    redirects_a_receiver();
    redirects_it_through_a_dyn(Box::new(0u8));
    let future = pin!(redirects_it_in_a_future(Box::new(0u8)));
    assert!(future.poll(&mut Context::from_waker(Waker::noop())).is_ready());
    redirects_it_by_a_late_argument();
    keeps_borrows(&mut 0, ptr::null_mut(), &mut Vec::new());
}
