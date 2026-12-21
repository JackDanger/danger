// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use pool::{Agenda, Pool};
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

const THREAD_COUNTS: [usize; 5] = [0, 1, 2, 3, 16];

fn range(len: usize) -> Vec<usize> {
    (0..len).collect()
}

#[test]
fn calls_the_closure_once_for_each_input() {
    for threads in THREAD_COUNTS {
        let pool = Pool::new(threads);

        for len in [0, 1, 2, 17, 10_000] {
            let calls = AtomicUsize::new(0);
            pool.map(
                &range(len),
                |_|
                    panics_only_if { ⊥ }
                { calls.fetch_add(1, Ordering::Relaxed) },
            );
            assert_eq!(calls.into_inner(), len);

            let calls = AtomicUsize::new(0);
            pool.map_aside(
                &range(len),
                |_| assert!(calls.fetch_add(1, Ordering::Relaxed) < len),
            );
            assert_eq!(calls.into_inner(), len);
        }
    }
}

/// A loop of `len` calls that each wait at the barrier, so it ends only if `len` threads join it.
fn meet(pool: &Pool, len: usize, barrier: &Barrier)
    panics_only_if { ⊥ }
{
    pool.map(
        &vec![(); len],
        |_|
            panics_only_if { ⊥ }
        { barrier.wait() },
    );
}

#[test]
fn every_thread_joins_a_loop() {
    meet(&Pool::new(8), 8, &Barrier::new(8));
}

#[test]
fn a_loop_aside_has_as_many_threads() {
    let barrier = Barrier::new(8);
    Pool::new(8).map_aside(&range(8), |_| barrier.wait());
}

/// A loop that ends only if a second thread joins it. Its first call also waits at `started`.
fn straggle(pool: &Pool, started: &Barrier, joined: &Barrier)
    panics_only_if { ⊥ }
{
    pool.map(
        &[true, false],
        |is_first|
            panics_only_if { ⊥ }
        {
            if *is_first {
                started.wait();
            }
            joined.wait();
        },
    );
}

#[test]
fn a_worker_that_becomes_idle_joins_an_inner_loop() {
    let pool = Pool::new(3);
    let (started, joined) = (Barrier::new(3), Barrier::new(2));

    // Every thread is busy until the inner loop has started.
    pool.map(
        &[true, false, false],
        |is_straggler|
            panics_only_if { ⊥ }
        {
            started.wait();
            if *is_straggler {
                straggle(&pool, &started, &joined);
            } else {
                started.wait();
            }
        },
    );
}

#[test]
fn a_spare_works_while_a_caller_waits() {
    let pool = Pool::new(2);

    // In one of these, the inner loop is the worker's.
    for inputs in [[false, true], [true, false]] {
        let (started, joined) = (Barrier::new(2), Barrier::new(2));
        pool.map(
            &inputs,
            |has_inner_loop|
                panics_only_if { ⊥ }
            {
                started.wait();
                if *has_inner_loop {
                    meet(&pool, 2, &joined);
                }
            },
        );
    }
}

#[test]
fn two_threads_run_loops_at_once() {
    let pool = Pool::new(5);
    let barrier = Barrier::new(6);
    thread::join(|| meet(&pool, 3, &barrier), || meet(&pool, 3, &barrier));
}

#[never_panics]
fn nest(pool: &Pool, inputs: &[usize]) {
    pool.map(
        inputs,
        |_| pool.map(inputs, |_| pool.map(inputs, |input| *input)),
    );
}

#[test]
fn many_small_nested_loops_end() {
    let inputs = range(5);

    for threads in THREAD_COUNTS {
        let pool = Pool::new(threads);
        for _ in 0..20u32 {
            nest(&pool, &inputs);
        }
    }
}

/// Job `n` makes `2n` and `2n + 1` ready, up to `last`.
#[derive(Drop)]
struct Tree {
    ready: Vec<u32>,
    last: u32,
    done: u32,
}

impl Agenda for Tree {
    type Job = u32;

    type Done = u32;

    #[total]
    fn ready(&self) -> usize {
        self.ready.len()
    }

    #[total]
    fn take(&mut self) -> Option<u32> {
        self.ready.pop()
    }

    #[never_panics]
    fn run(job: u32, pool: &Pool) -> u32 {
        pool.map(&[job, job], |it| *it);
        job
    }

    #[total]
    fn finish(&mut self, job: u32) {
        self.done = self.done.saturating_add(1);
        for next in [job.saturating_mul(2), job.saturating_mul(2) | 1] {
            if next <= self.last {
                self.ready.push(next);
            }
        }
    }
}

#[test]
fn an_agenda_runs_each_job_once() {
    for threads in THREAD_COUNTS {
        let pool = Pool::new(threads);

        // It may be told of too few jobs.
        for (last, told) in [(1, 0), (2, 1), (200, 3), (200, 200)] {
            let tree = Tree {
                ready: vec![1],
                last,
                done: 0,
            };
            assert_eq!(pool.work_off(tree, told).done, last);
        }
    }
}
