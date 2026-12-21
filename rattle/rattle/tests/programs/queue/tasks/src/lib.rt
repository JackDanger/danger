// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs tasks on two threads. A task may borrow from the caller, and spawn more tasks.

use std::marker::{Model, Owns};
use std::mem::replace;
use std::sync::{Leveled, Mutex};
use std::thread;

type Task<'a> = Box<dyn FnOnce(&Queue<'a>) + Drop + Send + 'a>;

struct Node<T> {
    item: T,
    next: Option<Box<Node<T>>>,
}

impl<T> Model for Node<T> {
    ghost Value = { List T };
    ghost Node = { λ item next. item ∷ specs.items next };
    ghost any = { [] };
}

impl<T: Drop> Drop for Node<T> {
    fn drop(&mut self)
        panics_only_if { specs.CanPanic T-Drop.drop-allows };
}

fn push<T: Drop>(list: &mut Option<Box<Node<T>>>, item: T)
    ensures { specs.items list.new ≡ item ∷ specs.items list.old }
    panics_only_if { specs.CanPanic T-Drop.drop-allows }
{
    let next = replace(list, None);
    *list = Some(Box::new(Node { item, next }));
}

fn pop<T: Drop>(list: &mut Option<Box<Node<T>>>) -> T
    requires { ¬ (list.old ≡ None) }
    ensures { specs.items list.old ≡ result ∷ specs.items list.new }
    panics_only_if { specs.CanPanic T-Drop.drop-allows }
{
    let Some(node) = replace(list, None) else {
        abort();
    };
    let Node { item, next } = Box::into_inner(node);
    *list = next;
    item
}

fn no_items<T>() -> Option<Box<Node<T>>>
    ensures { specs.items result ≡ [] }
    panics_only_if { ⊥ }
{
    None
}

fn discard<T: Drop>(_list: Option<Box<Node<T>>>)
    panics_only_if { specs.CanPanic T-Drop.drop-allows }
{
}

/// The tasks that no worker has taken yet.
struct Pending<'a>(Option<Box<Node<Task<'a>>>>);

unsafe impl<'a, level l> Owns for Pending<'a> logic l {
    /// Its queue's two ghost parameters, and which ghost names that queue has.
    ghost is_ready: { specs.Ends → specs.Model → Type l };
    ghost is_kept: { specs.Ends → specs.Model → Type l };
    ghost has_names: { specs.Ends → specs.Model → Type l };

    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.pending Self-mir lifetime-a Pending-ghosts };
}

pub struct Queue<'a>(Mutex<Pending<'a>, Leveled>);

unsafe impl<'a, level l> Owns for Queue<'a> logic l {
    /// When a job is ready to run, and what it promises.
    ghost is_ready: { specs.Ends → specs.Model → Type l };
    ghost is_kept: { specs.Ends → specs.Model → Type l };

    ghost Value = { specs.Spawned };
    ghost decode = { specs.decode_queue };
    ghost definition = { specs.queue Self-mir lifetime-a Queue-ghosts };
}

impl<'a> Queue<'a> {
    /// What the task ensures holds once `run` returns.
    pub fn spawn<F: FnOnce(&Queue<'a>) + Drop + Send + 'a>(&self, task: F)
        ghost tag: { specs.Model }
        requires { specs.DoesJobs (specs.jobs Queue-ghosts) F-decode tag F-FnOnce.pre λ it queue. F-FnOnce.post it queue tt }
        requires { specs.CanRun (specs.jobs Queue-ghosts) F-decode tag this-call.ends task }
        requires never_panics { specs.NeverPanics F-FnOnce.call_once-allows F-Drop.drop-allows }
        ensures { specs.Drains (specs.jobs Queue-ghosts) self.now → specs.Keeps (specs.jobs Queue-ghosts) F-decode tag this-call.ends task }
        panics_only_if { ⊥ }
    {
        let item: Task<'a> = Box::new(task);

        let mut guard = self.0.lock();
        push(&mut guard.0, item);
    }

    /// Runs tasks until it finds none waiting.
    fn work(&self)
        requires { specs.IsWorker self.now }
        ensures { specs.HasEmptied self.now }
        panics_only_if { ⊥ }
    {
        loop {
            let task = {
                let mut guard = self.0.lock();
                let list = &mut guard.0;
                if !list.is_some() {
                    return;
                }
                pop(list)
            };
            task(self);
        }
    }

    fn work_on_two_threads(&self)
        requires { specs.IsWorker self.now }
        ensures { specs.HasEmptied self.now }
        panics_only_if { ⊥ }
    {
        thread::join(
            ||
                requires { specs.IsWorker self.now }
                ensures { specs.HasEmptied self.now }
                panics_only_if { ⊥ }
            { self.work() },
            || requires { specs.IsWorker self.now } panics_only_if { ⊥ } { self.work() },
        );
    }
}

/// Runs `first`, and every task that it leads to.
pub fn run<'a, F: FnOnce(&Queue<'a>) + Drop + Send + 'a>(first: F)
    ghost tag: { specs.Model }
    requires { specs.DoesJobs (specs.jobs Queue-ghosts) F-decode tag F-FnOnce.pre λ it queue. F-FnOnce.post it queue tt }
    requires { specs.CanRun (specs.jobs Queue-ghosts) F-decode tag this-call.ends first }
    requires never_panics { specs.NeverPanics F-FnOnce.call_once-allows F-Drop.drop-allows }
    ensures { specs.Keeps (specs.jobs Queue-ghosts) F-decode tag this-call.ends first }
    panics_only_if { ⊥ }
{
    let queue = Queue(Mutex::with_level(Pending(no_items())));
    queue.spawn(first);
    queue.work_on_two_threads();

    let Queue(lock) = queue;
    let Pending(list) = lock.into_inner();
    discard(list);
}
