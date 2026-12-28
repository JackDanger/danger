//! Threads that stay for the whole search and run one job at a time, all of them together, while the
//! thread that hands it out waits. Starting threads for each round of a search costs more than the
//! round on a busy machine.

use std::any::Any;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;

type Job = &'static (dyn Fn() + Sync);

#[derive(Default)]
struct Round {
    job: Option<Job>,
    /// Counts the jobs handed out, so that a thread runs each once.
    number: u64,
    running: usize,
    panicked: Option<Box<dyn Any + Send>>,
    over: bool,
}

#[derive(Default)]
struct Shared {
    round: Mutex<Round>,
    begun: Condvar,
    ended: Condvar,
}

pub(super) struct Pool {
    shared: Arc<Shared>,
    threads: Vec<JoinHandle<()>>,
}

impl Pool {
    pub fn new(threads: usize) -> Self {
        let shared = Arc::new(Shared::default());
        let threads = (0..threads)
            .map(|_| {
                let shared = Arc::clone(&shared);
                std::thread::spawn(move || work(&shared))
            })
            .collect();
        Pool { shared, threads }
    }

    /// Runs `job` once on every thread of the pool and `here` on this one, and returns when all of
    /// them have. A panic in one goes on in the caller.
    pub fn run(&self, job: &(dyn Fn() + Sync), here: &dyn Fn()) {
        // SAFETY: the job is gone from every thread before this returns: `running` comes back to
        // zero only after each thread has dropped its reference, and the slot is cleared under the
        // lock. So nothing that `job` borrows is used after it.
        let job: Job = unsafe { std::mem::transmute::<&(dyn Fn() + Sync), Job>(job) };
        let mut round = self.shared.round.lock().unwrap_or_else(|e| e.into_inner());
        round.job = Some(job);
        round.number += 1;
        round.running = self.threads.len();
        self.shared.begun.notify_all();
        drop(round);
        let ran = catch_unwind(AssertUnwindSafe(here));
        let mut round = self.shared.round.lock().unwrap_or_else(|e| e.into_inner());
        if let Err(payload) = ran {
            round.panicked.get_or_insert(payload);
        }
        while round.running > 0 {
            round = self.shared.ended.wait(round).unwrap_or_else(|e| e.into_inner());
        }
        round.job = None;
        if let Some(payload) = round.panicked.take() {
            drop(round);
            resume_unwind(payload);
        }
    }
}

fn work(shared: &Shared) {
    let mut seen = 0;
    loop {
        let job = {
            let mut round = shared.round.lock().unwrap_or_else(|e| e.into_inner());
            while !round.over && round.number == seen {
                round = shared.begun.wait(round).unwrap_or_else(|e| e.into_inner());
            }
            if round.over {
                return;
            }
            seen = round.number;
            round.job.expect("a round has a job")
        };
        let ran = catch_unwind(AssertUnwindSafe(job));
        let mut round = shared.round.lock().unwrap_or_else(|e| e.into_inner());
        if let Err(payload) = ran {
            round.panicked.get_or_insert(payload);
        }
        round.running -= 1;
        if round.running == 0 {
            shared.ended.notify_all();
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.shared.round.lock().unwrap_or_else(|e| e.into_inner()).over = true;
        self.shared.begun.notify_all();
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn every_thread_runs_each_job_once() {
        let pool = Pool::new(4);
        let count = AtomicUsize::new(0);
        for round in 1..=50 {
            let job = || {
                count.fetch_add(1, Ordering::Relaxed);
            };
            pool.run(&job, &job);
            assert_eq!(count.load(Ordering::Relaxed), 5 * round);
        }
    }

    #[test]
    fn a_panic_reaches_the_caller_and_the_pool_goes_on() {
        let pool = Pool::new(2);
        let caught = catch_unwind(AssertUnwindSafe(|| pool.run(&|| panic!("one"), &|| ())));
        assert!(caught.is_err());
        let count = AtomicUsize::new(0);
        let job = || {
            count.fetch_add(1, Ordering::Relaxed);
        };
        pool.run(&job, &job);
        assert_eq!(count.load(Ordering::Relaxed), 3);
    }
}
