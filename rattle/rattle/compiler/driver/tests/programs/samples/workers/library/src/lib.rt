// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A queue of jobs that several threads empty.

use collections::List;
pub use collections::{Output, Random, mix};
use std::sync::Mutex;

type Job = Box<dyn FnOnce(u64) -> u64 + Drop + Send>;

#[derive(Drop)]
struct Jobs(List<Job>);

unsafe impl Send for Jobs {}

#[derive(Drop)]
pub struct Queue {
    jobs: Mutex<Jobs>,
    total: Mutex<u64>,
}

impl Queue {
    pub fn new() -> Queue {
        Queue {
            jobs: Mutex::new(Jobs(List::new())),
            total: Mutex::new(0),
        }
    }

    pub fn add<F: FnOnce(u64) -> u64 + Drop + Send + 'static>(&self, job: F) {
        let boxed: Job = Box::new(job);
        self.jobs.lock().0.push(boxed);
    }

    fn take(&self) -> Option<Job> {
        self.jobs.lock().0.pop()
    }

    /// Gives how many jobs this thread ran. The total doesn't depend on their order.
    pub fn work(&self, key: u64) -> u64 {
        let mut count = 0;
        while let Some(job) = self.take() {
            let found = job(key);
            let mut total = self.total.lock();
            *total = total.wrapping_add(found);
            count += 1;
        }
        count
    }

    pub fn total(&self) -> u64 {
        *self.total.lock()
    }
}
