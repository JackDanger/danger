// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The work that is left, which all the threads share.
//!
//! A thread takes a few items at a time. Once none is left, it waits for a busy thread to find more,
//! to give back the rest of its turn, or to show the way to the instances that wait there.

ghost { from Rattle.specializer.specs.Waiting use MayWait, lock_level };

use base::ItemId;
use limits::{SPECIALIZED_ITEMS_PER_TASK, SPECIALIZED_PER_RUN};
use std::collections::VecDeque;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::Ordering::Relaxed;
use std::sync::{Condvar, Leveled, Mutex};

/// The way from a function to instances that wait. Its code depends only on what it reaches, so any
/// thread can follow it.
#[derive(Clone, Drop)]
pub struct Trail {
    pub(crate) function: ItemId,
    /// How many callees the function had looked at.
    pub(crate) explored: u32,
    /// How many threads have been let in, and how many of those are still to come. One that knows
    /// the function repeats little, and needs no room.
    pub(crate) followers: u32,
    pub(crate) room: u32,
    /// Each is called by the function, or by one before it.
    pub(crate) instances: Vec<ItemId>,
}

#[derive(Drop)]
pub enum Task<T> {
    Visit(VecDeque<T>),
    Follow(Trail),
}

#[derive(Drop)]
pub struct Queue<T> {
    threads: usize,
    pending: Mutex<Pending<T>, Leveled>,
    changed: Condvar,
    /// How many threads wait. Busy ones read it often, so it has no lock.
    idle: AtomicU32,
    ghost has_level: { pending ≡ lock_level },
}

#[derive(Drop)]
struct Pending<T> {
    /// Going breadth first gives more threads work sooner.
    items: VecDeque<T>,
    busy: usize,
    trail: Option<Trail>,
    /// How many trails have been shown. An older one than a thread waited for is probably used up.
    shown: u64,
}

impl<T: Copy> Queue<T> {
    #[never_panics]
    pub fn new(roots: Vec<T>, threads: usize) -> Self {
        let pending = Pending {
            items: VecDeque::from(roots),
            busy: 0,
            trail: None,
            shown: 0,
        };
        Queue {
            threads,
            pending: Mutex::with_level(pending),
            changed: Condvar::new(),
            idle: AtomicU32::new(0),
        }
    }

    /// A thread's first task, which it passes to `take_tasks`. It may get none.
    #[never_panics]
    pub fn enter(&self) -> Option<Task<T>> {
        self.pending.lock().enter();
        self.next(None)
    }

    /// `None` once no thread has anything left to do. The caller worked on `known` last.
    #[never_panics]
    pub(crate) fn next(&self, known: Option<ItemId>) -> Option<Task<T>> {
        let mut pending = self.pending.lock();
        if !pending.items.is_empty() {
            return Some(Task::Visit(pending.take_turn(self.threads)));
        }

        let seen = pending.shown;
        pending.leave();
        self.idle.fetch_add(1, Relaxed);
        let mut is_busy = pending.busy > 0;
        let mut listener = self.changed.listen();
        pending.unlock();

        while is_busy {
            listener.wait();

            let mut pending = self.pending.lock();
            let task = pending.take_task(self.threads, seen, known);
            if task.is_some() {
                pending.enter();
                self.idle.fetch_sub(1, Relaxed);
                return task;
            }
            is_busy = pending.busy > 0;
            listener = self.changed.listen();
            pending.unlock();
        }

        self.changed.notify_all();
        None
    }

    /// Adds items to the turn, and gives the length of a run. `None` with other threads, as no trail
    /// would lead them to the instances that a run leaves.
    #[never_panics]
    pub(crate) fn fill_run(&self, turn: &mut VecDeque<T>) -> Option<usize> {
        if self.threads > 1 {
            return None;
        }
        self.pending.lock().fill_run(turn);
        Some(SPECIALIZED_PER_RUN)
    }

    #[total]
    pub(crate) fn idle_threads(&self) -> u32 {
        self.idle.load(Relaxed)
    }

    #[total]
    pub(crate) fn has_idle_threads(&self) -> bool {
        self.idle_threads() > 0
    }

    #[never_panics]
    pub(crate) fn add(&self, found: &mut Vec<T>) {
        if !found.is_empty() {
            let mut all = VecDeque::from(std::mem::replace(found, Vec::new()));
            self.pending.lock().add(&mut all);
            self.changed.notify_all();
        }
    }

    #[never_panics]
    pub(crate) fn give_back(&self, turn: &mut VecDeque<T>) {
        if !turn.is_empty() {
            self.pending.lock().take_back(turn);
            self.changed.notify_all();
        }
    }

    pub(crate) fn show(&self, trail: Trail)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.pending.lock().show(trail);
        self.changed.notify_all();
    }

    /// The caller has failed. The others finish what they have started.
    pub(crate) fn give_up(&self) -> VecDeque<T>
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        let left = self.pending.lock().give_up();
        self.changed.notify_all();
        left
    }
}

impl<T> Pending<T> {
    #[total]
    fn enter(&mut self) {
        self.busy = self.busy.saturating_add(1);
    }

    #[total]
    fn leave(&mut self) {
        self.busy = self.busy.saturating_sub(1);
    }

    /// Half of a thread's share, so that the threads finish at about the same time. Neighbors
    /// mostly call the same functions.
    #[total]
    fn take_turn(&mut self, threads: usize) -> VecDeque<T>
        ensures { result ++ self.new.items ≡ self.old.items }
    {
        let share = self.items.len() / threads.max(1) / 2;
        let mut turn = VecDeque::new();
        for _index in 0..share.min(SPECIALIZED_ITEMS_PER_TASK).max(1) {
            if let Some(item) = self.items.pop_front() {
                turn.push_back(item);
            }
        }
        turn
    }

    #[total]
    fn fill_run(&mut self, turn: &mut VecDeque<T>) {
        for _ in turn.len()..SPECIALIZED_PER_RUN {
            let Some(item) = self.items.pop_front() else {
                break
            };
            turn.push_back(item);
        }
    }

    #[total]
    fn take_task(&mut self, threads: usize, seen: u64, known: Option<ItemId>) -> Option<Task<T>> {
        if !self.items.is_empty() {
            return Some(Task::Visit(self.take_turn(threads)));
        }
        if self.shown == seen {
            return None;
        }
        let trail = self.trail.as_mut()?;
        if known != Some(trail.function) {
            trail.room = trail.room.checked_sub(1)?;
        }
        Some(Task::Follow(trail.clone()))
    }

    #[total]
    fn add(&mut self, found: &mut VecDeque<T>)
        ensures added { self.new.items ≡ self.old.items ++ found.old }
        ensures moved { found.new ≡ [] }
    {
        self.items.append(found);
    }

    /// Few items are left while threads are idle.
    #[total]
    fn take_back(&mut self, turn: &mut VecDeque<T>)
        ensures added { self.new.items ≡ turn.old ++ (self.old.items) }
        ensures moved { turn.new ≡ [] }
    {
        turn.append(&mut self.items);
        std::mem::swap(&mut self.items, turn);
    }

    #[total]
    fn show(&mut self, trail: Trail) {
        self.trail = Some(trail);
        self.shown = self.shown.wrapping_add(1);
    }

    #[total]
    fn give_up(&mut self) -> VecDeque<T> {
        self.leave();
        std::mem::replace(&mut self.items, VecDeque::new())
    }
}
