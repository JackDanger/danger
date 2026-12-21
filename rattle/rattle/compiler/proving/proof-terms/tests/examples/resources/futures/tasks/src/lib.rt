// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic types that hold a `dyn Future`.

use std::collections::BTreeSet;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

type Boxed<T> = Pin<Box<dyn Future<Output = T> + Drop>>;

#[derive(Drop)]
pub struct Task<T>(Boxed<T>);

pub fn make<T>(future: Boxed<T>) -> Task<T> {
    Task(future)
}

pub fn open<T>(task: Task<T>) -> Boxed<T> {
    let Task(future) = task;
    future
}

pub fn spawn(value: u8) -> Task<u8> {
    Task(Box::pin(async move { value }))
}

pub fn step<T>(task: &mut Task<T>, context: &mut Context<'_>) -> Poll<T> {
    task.0.as_mut().poll(context)
}

pub fn in_range(task: &mut Task<u8>, context: &mut Context<'_>) -> u32
    ensures { result < 256 }
{
    match step(task, context) {
        Poll::Ready(it) => it as u32,
        Poll::Pending => 0,
    }
}

#[derive(Drop)]
pub struct Unpolled<T>(Box<dyn Future<Output = T> + Drop>);

pub fn shed<T>(future: Box<dyn Future<Output = T> + Drop + Send>) -> Unpolled<T> {
    Unpolled(future)
}

pub fn opened(
    future: &pin mut (dyn Future<Output = u8> + Clone),
    context: &mut Context<'_>,
) -> Poll<u8> {
    future.poll(context)
}

pub trait Lends {
    fn lend<'a, 'b>(&self, first: &'a u8, second: &'b u8) -> Boxed<&'b u8>;
}

pub fn lent<'b>(from: &dyn Lends, first: &u8, second: &'b u8) -> Task<&'b u8> {
    Task(from.lend(first, second))
}

#[derive(Drop)]
pub struct Small<T> {
    number: u8,
    rest: T,
    ghost small: { number < 200 },
}

#[derive(Drop)]
pub struct Gives<T>(Boxed<Small<T>>, u8);

pub fn beside<T>(gives: &Gives<T>) -> u8 {
    gives.1
}

pub fn kept<T: Drop>(task: &mut Task<Small<T>>, context: &mut Context<'_>) -> u8
    ensures { result < 200 }
{
    match step(task, context) {
        Poll::Ready(it) => it.number,
        Poll::Pending => 0,
    }
}

#[derive(Drop)]
#[keyed_by(Ord)]
pub struct Sets<T: Ord>(Boxed<BTreeSet<T>>, u8);

pub fn beside_sets<T: Ord>(sets: &Sets<T>) -> u8 {
    sets.1
}

#[derive(Drop)]
pub struct Queue<T>(Vec<Task<T>>);

pub fn next<T>(queue: &mut Queue<T>) -> Option<Task<T>> {
    queue.0.pop()
}
