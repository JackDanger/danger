// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs antt's parser on threads that have a large stack. They stay until a check begins, since starting one
//! costs more than parsing most texts does.

use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Arc;
use std::sync::Condvar;
use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::PoisonError;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::mpsc::Sender;
use std::sync::mpsc::channel;
use std::thread::JoinHandle;

use antt_terms::STACK_BYTES;
use antt_terms::StackBudget;

type Job = Box<dyn FnOnce(StackBudget) + Send>;

struct Parser {
    jobs: Sender<Job>,
    thread: JoinHandle<()>,
}

/// Each stack takes 1 GiB of address space, which `ulimit -v` counts.
const MOST_PARSERS: usize = 4;

/// A caller holds one while its job runs, so a job mustn't call `on_large_stack` or begin a check.
static PARSERS: [Mutex<Option<Parser>>; MOST_PARSERS] = [const { Mutex::new(None) }; MOST_PARSERS];

/// Like `antt_terms::with_large_stack`.
pub(crate) fn on_large_stack<T: Send + 'static>(
    work: impl FnOnce(StackBudget) -> T + Send + 'static,
) -> T {
    let mut held = hold_one();
    if held.is_none() {
        *held = start();
    }
    let Some(parser) = &*held else {
        drop(held);
        return antt_terms::with_large_stack(work);
    };

    let reply = Arc::new((Mutex::new(None), Condvar::new()));
    let theirs = reply.clone();
    let job = move |stack| {
        *lock(&theirs.0) = Some(catch_unwind(AssertUnwindSafe(|| work(stack))));
        theirs.1.notify_one();
    };
    let sent = parser.jobs.send(Box::new(job));
    sent.expect("a parser runs until its sender is dropped");

    let mut slot = lock(&reply.0);
    let outcome = loop {
        match slot.take() {
            Some(outcome) => break outcome,
            None => slot = reply.1.wait(slot).unwrap_or_else(PoisonError::into_inner),
        }
    };
    drop(held);
    outcome.unwrap_or_else(|panic| resume_unwind(panic))
}

/// Waits for running jobs, then ends the threads to give back their address space.
pub(crate) fn end_parsers() {
    for parser in &PARSERS {
        if let Some(Parser { jobs, thread }) = lock(parser).take() {
            drop(jobs);
            _ = thread.join();
        }
    }
}

/// The first that is free. If none is, waiting callers are spread evenly among them.
fn hold_one() -> MutexGuard<'static, Option<Parser>> {
    static TURN: AtomicUsize = AtomicUsize::new(0);
    let free = PARSERS.iter().find_map(|it| it.try_lock().ok());
    free.unwrap_or_else(|| lock(&PARSERS[TURN.fetch_add(1, Ordering::Relaxed) % MOST_PARSERS]))
}

/// The system may refuse the thread.
fn start() -> Option<Parser> {
    let (jobs, queue) = channel::<Job>();
    let run = move || {
        let stack = StackBudget::at_thread_entry(STACK_BYTES);
        queue.into_iter().for_each(|job| job(stack));
    };
    let thread = std::thread::Builder::new().stack_size(STACK_BYTES).spawn(run).ok()?;
    Some(Parser { jobs, thread })
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}
