//! Work that threads do ahead of the one that needs it, which takes the results in the order in
//! which it asked for them. It does some of the work itself rather than wait.

use std::collections::VecDeque;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::{Condvar, Mutex, MutexGuard};

struct Queue<T, R> {
    /// The work that no thread has taken, each with its number.
    waiting: VecDeque<(usize, T)>,
    /// A place for each result not yet taken. The first is that of the work with number `first`.
    results: VecDeque<Option<std::thread::Result<R>>>,
    first: usize,
    /// Threads that wait for work, and whether `take` waits for the first result.
    idle: usize,
    awaited: bool,
    over: bool,
}

pub(super) struct Flow<T, R> {
    queue: Mutex<Queue<T, R>>,
    more: Condvar,
    done: Condvar,
}

/// Ends the threads of a flow when it goes, also by a panic.
pub(super) struct Ends<'a, T, R>(&'a Flow<T, R>);

impl<T, R> Drop for Ends<'_, T, R> {
    fn drop(&mut self) {
        self.0.queue().over = true;
        self.0.more.notify_all();
    }
}

impl<T, R> Flow<T, R> {
    pub fn new() -> Self {
        let queue = Queue { waiting: VecDeque::new(), results: VecDeque::new(), first: 0, idle: 0, awaited: false, over: false };
        Flow { queue: Mutex::new(queue), more: Condvar::new(), done: Condvar::new() }
    }

    pub fn ends(&self) -> Ends<'_, T, R> {
        Ends(self)
    }

    fn queue(&self) -> MutexGuard<'_, Queue<T, R>> {
        self.queue.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Asks for one more piece of work. The search hands its shares over in batches, `ask_all`.
    #[cfg(test)]
    pub fn ask(&self, work: T) {
        self.ask_all(std::iter::once(work));
    }

    /// Asks for more work, taking the lock once for the batch and waking as many idle threads as
    /// the batch can feed, so a hand-off of many shares pays one lock and one wake each, not four.
    pub fn ask_all(&self, works: impl IntoIterator<Item = T>) {
        let mut queue = self.queue();
        let mut added = 0;
        for work in works {
            let number = queue.first + queue.results.len();
            queue.results.push_back(None);
            queue.waiting.push_back((number, work));
            added += 1;
        }
        for _ in 0..added.min(queue.idle) {
            self.more.notify_one();
        }
    }

    /// What a thread does until the flow ends.
    pub fn work(&self, mut each: impl FnMut(T) -> R) {
        let mut queue = self.queue();
        loop {
            if queue.over {
                return;
            }
            let Some((number, work)) = queue.waiting.pop_front() else {
                queue.idle += 1;
                queue = self.more.wait(queue).unwrap_or_else(|e| e.into_inner());
                queue.idle -= 1;
                continue;
            };
            drop(queue);
            let result = catch_unwind(AssertUnwindSafe(|| each(work)));
            queue = self.queue();
            let at = number - queue.first;
            queue.results[at] = Some(result);
            if at == 0 && queue.awaited {
                self.done.notify_one();
            }
        }
    }

    /// The next result, in the order of `ask`. A panic in the work goes on here. None if nothing was
    /// asked for.
    pub fn take(&self, mut each: impl FnMut(T) -> R) -> Option<R> {
        let mut queue = self.queue();
        loop {
            if queue.results.front()?.is_some() {
                let result = queue.results.pop_front()??;
                queue.first += 1;
                drop(queue);
                return Some(result.unwrap_or_else(|payload| resume_unwind(payload)));
            }
            if let Some((number, work)) = queue.waiting.pop_front() {
                drop(queue);
                let result = catch_unwind(AssertUnwindSafe(|| each(work)));
                queue = self.queue();
                let at = number - queue.first;
                queue.results[at] = Some(result);
                continue;
            }
            queue.awaited = true;
            queue = self.done.wait(queue).unwrap_or_else(|e| e.into_inner());
            queue.awaited = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_come_in_the_order_they_were_asked_for() {
        for threads in [0, 1, 4] {
            let flow = Flow::new();
            let slowly = |n: u64| {
                std::thread::sleep(std::time::Duration::from_micros(n * 37 % 200));
                n * 2
            };
            std::thread::scope(|scope| {
                let _ends = flow.ends();
                for _ in 0..threads {
                    scope.spawn(|| flow.work(slowly));
                }
                assert_eq!(flow.take(slowly), None);
                (0..8).for_each(|n| flow.ask(n));
                for n in 0..500 {
                    flow.ask(n + 8);
                    assert_eq!(flow.take(slowly), Some(n * 2), "{threads}");
                }
            });
        }
    }

    #[test]
    fn a_panic_comes_out_in_its_turn_and_ends_the_threads() {
        let taken = Mutex::new(Vec::new());
        let caught = catch_unwind(AssertUnwindSafe(|| {
            let flow = Flow::new();
            let each = |n: u32| if n == 2 { std::panic::panic_any("two") } else { n };
            std::thread::scope(|scope| {
                let _ends = flow.ends();
                scope.spawn(|| flow.work(each));
                (0..5).for_each(|n| flow.ask(n));
                while let Some(n) = flow.take(each) {
                    taken.lock().unwrap().push(n);
                }
            });
        }));
        assert_eq!(caught.unwrap_err().downcast_ref(), Some(&"two"));
        assert_eq!(*taken.lock().unwrap(), [0, 1]);
    }
}
