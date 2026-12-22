// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

struct Buffer;

impl Drop for Buffer {
    fn drop(&mut self) {}
}

struct Open {
    front: Buffer,
    back: Buffer,
}

fn bad_early_return(open: Open, is_done: bool) {
    if is_done {
        return;
    }
    let Open { front: _front, back: _ } = open;
}

fn bad_assigned_field(mut open: Open) {
    open.front = Buffer;
}

fn bad_assigned_over(mut open: Open, other: Open) -> Buffer {
    open = other;
    open.front
}

fn bad_put_together_again(mut open: Open) {
    let front = open.front;
    open.front = front;
}

fn either_field(open: Open, is_front: bool) -> Buffer {
    if is_front { open.front } else { open.back }
}

fn other_field_assigned(mut open: Open) {
    let _front = open.front;
    open.back = Buffer;
}

fn one_of_two_put_back(mut open: Open) {
    let (front, _back) = (open.front, open.back);
    open.front = front;
}

enum Stage {
    Started(Buffer),
    Done,
}

struct Job {
    stage: Stage,
    log: Buffer,
}

fn enum_field_used_up(job: Job, is_wanted: bool) {
    match job.stage {
        Stage::Started(_buffer) if is_wanted => {}
        Stage::Started(_) => {}
        Stage::Done => {}
    }
}

// Dropping these fields does nothing.

#[derive(Drop)]
struct Handle(u8);

struct Held {
    handle: Handle,
}

fn bad_question(held: Held, number: Option<u8>) -> Option<Handle> {
    number?;
    Some(held.handle)
}

fn bad_break(is_done: bool) {
    loop {
        let held = Held { handle: Handle(0) };
        if is_done {
            break;
        }
        let _handle = held.handle;
    }
}

fn used_on_both_ways(held: Held, is_done: bool) -> Option<Handle> {
    let handle = held.handle;
    if is_done {
        return None;
    }
    Some(handle)
}

fn bad_guarded_arm(open: Open, is_done: bool) {
    match open {
        Open { .. } if is_done => {}
        Open { front: _, back: _ } => {}
    }
}

fn kept_by_a_guarded_arm(stage: Stage, is_wanted: bool) -> Option<Stage> {
    match stage {
        Stage::Started(..) if is_wanted => Some(stage),
        Stage::Started(_) => None,
        Stage::Done => None,
    }
}

// A struct that a pattern has used up can't be dereferenced.

struct Guard {
    turn: u8,
    value: u8,
    lock: Buffer,
}

impl core::ops::Deref for Guard {
    type Target = u8;
    fn deref(&self) -> &u8 { &self.value }
}

impl core::ops::DerefMut for Guard {
    fn deref_mut(&mut self) -> &mut u8 { &mut self.value }
}

fn bad_read_through(guard: Guard) -> bool {
    let Guard { turn, value: _, lock: _ } = guard;
    u8::eq(&*guard, &turn)
}

fn bad_written_through(mut guard: Guard) {
    match guard {
        Guard { turn, value: _, lock: _ } => _ = core::mem::replace(&mut *guard, turn),
    }
}

fn read_once_assigned(mut guard: Guard, other: Guard) -> (u8, Guard) {
    let Guard { turn: _, value: _, lock: _ } = guard;
    guard = other;
    (*guard, guard)
}
