// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Jobs that wait for one another.
//!
//! Each thread takes one ready job after another, and leaves when none is ready. So no thread waits
//! for a job. One whose job makes several ready calls a helper for each of the others.

use crate::Pool;
use std::sync::Mutex;

/// Decides which jobs may start. Its methods run on the workers, so they mustn't panic.
pub trait Agenda: Send + Drop {
    type Job: Send + Drop;

    type Done: Send + Drop;

    /// How many jobs may start now.
    fn ready(&self) -> usize;

    /// The most urgent of those.
    fn take(&mut self) -> Option<Self::Job>;

    fn run(job: Self::Job, pool: &Pool) -> Self::Done;

    /// This may make more jobs ready.
    fn finish(&mut self, done: Self::Done);
}

#[derive(Drop)]
pub(crate) struct Shared<A> {
    state: Mutex<State<A>>,
}

#[derive(Drop)]
struct State<A> {
    agenda: A,
    running: usize,
    /// The helpers that were called and have yet to take a job.
    called: usize,
    is_closed: bool,
}

impl<A: Agenda> Shared<A> {
    pub(crate) fn new(agenda: A) -> Self
        panics_only_if { ⊥ }
    {
        let state = State {
            agenda,
            running: 0,
            called: 1,
            is_closed: false,
        };
        Shared {
            state: Mutex::new(state),
        }
    }

    pub(crate) fn into_agenda(self) -> A
        panics_only_if { ⊥ }
    {
        let State { agenda, .. } = self.state.into_inner();
        agenda
    }

    /// Runs jobs until none is ready, and says whether they have all ended.
    #[partial]
    pub(crate) fn run_ready<C: Drop + Fn(usize)>(&self, pool: &Pool, call: &C) -> bool
        requires is_ready { (count : ℕ) → C-Fn.pre call.now count }
        requires never_panics { (made : _) (it : _) (arguments : _) → C-Fn.call-allows made it arguments panic → ⊥ }
        requires ready { (call : _) (it : _) → A-Agenda.ready-allows call it panic → ⊥ }
        requires take { (call : _) (it : _) → A-Agenda.take-allows call it panic → ⊥ }
        requires run { (call : _) (job : _) (pool : _) → A-Agenda.run-allows call job pool panic → ⊥ }
        requires finish { (call : _) (it : _) (done : _) → A-Agenda.finish-allows call it done panic → ⊥ }
        panics_only_if { ⊥ }
    {
        let mut next = self.state.lock().arrive();
        loop {
            let Next {
                job,
                others,
                is_last,
            } = next;
            let Some(job) = job else {
                return is_last;
            };
            call(others);
            let done = A::run(job, pool);
            next = self.state.lock().end_job(done);
        }
    }
}

#[derive(Drop)]
struct Next<J> {
    job: Option<J>,
    /// How many other jobs are ready, with no helper on the way.
    others: usize,
    /// Only one thread learns that all the jobs have ended.
    is_last: bool,
}

impl<A: Agenda> State<A> {
    #[partial]
    fn arrive(&mut self) -> Next<A::Job>
        requires ready { (call : _) (it : _) → A-Agenda.ready-allows call it panic → ⊥ }
        requires take { (call : _) (it : _) → A-Agenda.take-allows call it panic → ⊥ }
        requires run { (call : _) (job : _) (pool : _) → A-Agenda.run-allows call job pool panic → ⊥ }
        requires finish { (call : _) (it : _) (done : _) → A-Agenda.finish-allows call it done panic → ⊥ }
        panics_only_if { ⊥ }
    {
        self.called = self.called.saturating_sub(1);
        self.choose()
    }

    #[partial]
    fn end_job(&mut self, done: A::Done) -> Next<A::Job>
        requires ready { (call : _) (it : _) → A-Agenda.ready-allows call it panic → ⊥ }
        requires take { (call : _) (it : _) → A-Agenda.take-allows call it panic → ⊥ }
        requires run { (call : _) (job : _) (pool : _) → A-Agenda.run-allows call job pool panic → ⊥ }
        requires finish { (call : _) (it : _) (done : _) → A-Agenda.finish-allows call it done panic → ⊥ }
        panics_only_if { ⊥ }
    {
        self.running = self.running.saturating_sub(1);
        self.agenda.finish(done);
        self.choose()
    }

    #[partial]
    fn choose(&mut self) -> Next<A::Job>
        requires ready { (call : _) (it : _) → A-Agenda.ready-allows call it panic → ⊥ }
        requires take { (call : _) (it : _) → A-Agenda.take-allows call it panic → ⊥ }
        requires run { (call : _) (job : _) (pool : _) → A-Agenda.run-allows call job pool panic → ⊥ }
        requires finish { (call : _) (it : _) (done : _) → A-Agenda.finish-allows call it done panic → ⊥ }
        panics_only_if { ⊥ }
    {
        let job = self.agenda.take();
        if job.is_some() {
            self.running = self.running.saturating_add(1);
        }
        let others = self.agenda.ready().saturating_sub(self.called);
        self.called = self.called.saturating_add(others);

        let is_last = self.running == 0 && !self.is_closed;
        self.is_closed |= is_last;
        Next {
            job,
            others,
            is_last,
        }
    }
}
