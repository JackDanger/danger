// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function or a type is refused exactly if its name starts with `bad`.

enum Job {
    Idle,
    Busy(Box<u8>),
}

impl Drop for Job { fn drop(&mut self) {} }

impl Job {
    fn bad_own_impl(self) { if let Job::Busy(_work) = self {} }
    fn only_looks(self) -> Job { if let Job::Idle = self {} self }
}

struct NoDestructor(Box<u8>);
impl Drop for NoDestructor { fn drop(&mut self); }
fn inner(it: NoDestructor) -> Box<u8> { let NoDestructor(boxed) = it; boxed }

struct Guard(u8);
impl Drop for Guard { fn drop(&'_ mut self) {} }
fn copies(guard: Guard) { let Guard(_id) = guard; }

fn bad_method(job: Job) { job.drop() }
fn bad_path(job: Job) { Drop::drop(job) }
fn bad_value<T: Drop>() { let _pointer = T::drop; }

struct BadLinear<T>(T);
impl<T> Drop for BadLinear<T> { fn drop(&mut self) { loop {} } }

fn poll<T>(_: &pin mut T) {}

struct Pinned<T>(pin T);
impl<T: Drop> Drop for Pinned<T> { fn drop(&pin mut self) { poll(&pin mut self.0); } }

struct Untouched<T>(pin T);
impl<T: Drop> Drop for Untouched<T> { fn drop(&mut self); }

struct Loose(pin u8);
impl Drop for Loose { fn drop(&mut self) { self.0 = 0; } }

struct BadLent<T>(pin T, u8);
impl<T: Drop> Drop for BadLent<T> { fn drop(&mut self) { self.1 = 0; } }

struct BadMoved<T>(pin T, T);
impl<T: Drop> Drop for BadMoved<T> { fn drop(&pin mut self) { core::mem::swap(&mut self.0, &mut self.1); } }
