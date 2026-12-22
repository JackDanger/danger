// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The loops that idle workers may join.

ghost { from Rattle.pool.specs.Waiting use MayWait, lock_level };

use limits::MAX_SINGLE_WAKES;
use std::mem;
use std::sync::{Condvar, Leveled, Mutex};
use std::thread::Deferred;

/// Names an open loop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct LoopId(u64);

/// A closure that a worker runs in order to join a loop.
pub struct Helper {
    work: Deferred,
    // A clause sees a `Deferred` as whether it may panic.
    ghost never_panics: { work ≡ false },
}

impl Helper {
    pub fn new(work: Deferred) -> Self
        requires { work ≡ false }
    {
        Helper { work }
    }

    #[partial]
    #[never_panics]
    pub fn run(self) {
        let Helper { work } = self;
        work.run()
    }
}

/// Dropping a helper runs it, so this may not end.
impl Drop for Helper {
    #[partial]
    #[never_panics]
    fn drop(&mut self);
}

/// A loop that is running.
struct OpenLoop {
    id: LoopId,
    helpers: Vec<Helper>,
    /// Those that aren't offered yet.
    held: Vec<Helper>,
}

impl Drop for OpenLoop {
    #[partial]
    #[never_panics]
    fn drop(&mut self);
}

struct State {
    /// Oldest first.
    loops: Vec<OpenLoop>,
    next_id: u64,
    /// How many more workers may run. It is negative if a caller woke while a spare had its place.
    places: isize,
    is_shut_down: bool,
}

/// A loop's caller closes it, so none is left here. That isn't proved, and this has to end, so it drops none.
impl Drop for State {
    fn drop(&mut self) {
        while let Some(open) = self.loops.pop() {
            mem::forget(open);
        }
    }
}

#[derive(Drop)]
pub struct Queue {
    state: Mutex<State, Leveled>,
    changed: Condvar,
    // A clause sees a lock as its level.
    ghost has_level: { state ≡ lock_level },
}

impl Queue {
    pub fn new(places: usize) -> Self {
        let state = State {
            loops: Vec::new(),
            next_id: 0,
            places: isize::try_from(places).unwrap_or(isize::MAX),
            is_shut_down: false,
        };
        Queue {
            state: Mutex::with_level(state),
            changed: Condvar::new(),
        }
    }

    /// Offers a loop's helpers to the workers.
    #[partial]
    pub fn open(&self, helpers: Vec<Helper>) -> LoopId
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        let count = helpers.len();
        let id = self.state.lock().open(helpers);
        self.wake(count);
        id
    }

    #[partial]
    pub fn new_id(&self) -> LoopId
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.state.lock().name_loop()
    }

    /// Opens a loop, but offers none of its helpers yet.
    #[partial]
    pub fn hold(&self, id: LoopId, held: Vec<Helper>)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        let helpers = Vec::with_capacity(held.len());
        self.state.lock().loops.push(OpenLoop { id, helpers, held });
    }

    /// Offers this many more, or all that are left.
    #[partial]
    pub fn release(&self, id: LoopId, count: usize)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        if count > 0 {
            self.state.lock().offer(id, count);
            self.wake(count);
        }
    }

    /// A worker that wakes to find no helper left has only fought for the lock.
    #[partial]
    fn wake(&self, count: usize)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        if count > MAX_SINGLE_WAKES {
            return self.changed.notify_all();
        }
        for _ in 0..count {
            self.changed.notify_one();
        }
    }

    /// Takes back the helpers that no worker has taken.
    #[partial]
    pub fn close(&self, id: LoopId) -> Vec<Helper>
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.state.lock().close(id)
    }

    /// Lets one more worker run, until `take_place_back`.
    #[partial]
    pub fn lend_place(&self)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        let has_work = self.state.lock().lend_place();
        if has_work {
            self.changed.notify_one();
        }
    }

    #[partial]
    pub fn take_place_back(&self)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.state.lock().add_places(-1);
    }

    /// Waits for a helper and a place, or gives `None` once the pool has shut down.
    #[partial]
    #[never_panics]
    pub fn next_helper(&self, has_place: bool) -> Option<Helper> {
        let mut returned = has_place as isize;
        loop {
            let mut state = self.state.lock();
            state.add_places(returned);
            returned = 0;

            let is_shut_down = state.is_shut_down;
            let helper = if is_shut_down {
                None
            } else {
                state.take_helper()
            };
            let listener = self.changed.listen();
            state.unlock();

            if is_shut_down || helper.is_some() {
                return helper;
            }
            listener.wait();
        }
    }

    #[partial]
    pub fn shut_down(&self)
        total_if { MayWait this-call.lock_limit }
        panics_only_if { ⊥ }
    {
        self.state.lock().is_shut_down = true;
        self.changed.notify_all();
    }
}

impl OpenLoop {
    fn offer_held(&mut self, count: usize) {
        for _ in 0..count {
            if let Some(helper) = self.held.pop() {
                self.helpers.push(helper);
            }
        }
    }
}

impl State {
    fn open(&mut self, helpers: Vec<Helper>) -> LoopId {
        let (id, held) = (self.name_loop(), Vec::new());
        self.loops.push(OpenLoop { id, helpers, held });
        id
    }

    fn name_loop(&mut self) -> LoopId {
        let id = LoopId(self.next_id);
        self.next_id = self.next_id.wrapping_add(1);
        id
    }

    fn offer(&mut self, id: LoopId, count: usize) {
        if let Some(it) = self.loops.iter_mut().find(|it| it.id == id) {
            it.offer_held(count);
        }
    }

    fn close(&mut self, id: LoopId) -> Vec<Helper> {
        let mut position = 0;
        while position < self.loops.len() {
            if self.loops[position].id == id {
                let OpenLoop {
                    id: _,
                    mut helpers,
                    mut held,
                } = self.loops.remove(position);
                helpers.append(&mut held);
                held.destroy_empty();
                return helpers;
            }
            position = position.wrapping_add(1);
        }
        Vec::new()
    }

    fn add_places(&mut self, count: isize) {
        self.places = self.places.saturating_add(count);
    }

    /// Says whether a helper is waiting for it.
    fn lend_place(&mut self) -> bool {
        self.add_places(1);
        self.loops.iter().any(|it| !it.helpers.is_empty())
    }

    /// The oldest loop goes first, since an outer loop tends to have the most work left.
    fn take_helper(&mut self) -> Option<Helper> {
        if self.places <= 0 {
            return None;
        }
        let helper = self.loops.iter_mut().find_map(|it| it.helpers.pop())?;
        self.add_places(-1);
        Some(helper)
    }
}
