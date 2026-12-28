use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex};
use std::time::Duration;

/// Mailboxes for the native build: one blocking queue per process, holding each message with its
/// sender.
pub struct Mailboxes<M> {
    boxes: Vec<(Mutex<Queue<M>>, Condvar)>,
}

/// Each waiting message with its sender.
type Queue<M> = VecDeque<(usize, M)>;

// Only for programs where every receiver consumes the head unconditionally.
// Keep both endpoints alive for the process lifetime, like the global queues.
// A finished worker must neither disconnect a sender nor drop queued payloads.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod streams {
    use std::sync::{mpsc, Mutex};

    type Reader<M> = mpsc::Receiver<(usize, M)>;

    struct Stream<M> {
        tx: mpsc::Sender<(usize, M)>,
        rx: Mutex<Option<Reader<M>>>,
    }

    pub struct Streams<M>(Vec<Stream<M>>);

    impl<M> Streams<M> {
        pub fn new(processes: usize) -> Self {
            Self(
                (0..processes)
                    .map(|_| {
                        let (tx, rx) = mpsc::channel();
                        Stream {
                            tx,
                            rx: Mutex::new(Some(rx)),
                        }
                    })
                    .collect(),
            )
        }

        pub fn reader(&self, me: usize) -> &'static mut Reader<M> {
            let rx = self.0[me]
                .rx
                .lock()
                .unwrap()
                .take()
                .expect("one reader per PID");
            Box::leak(Box::new(rx))
        }

        pub fn send(&self, to: usize, from: usize, message: M) {
            assert!(self.0[to].tx.send((from, message)).is_ok());
        }

        pub fn send_fifo(&self, to: usize, from: usize, message: M) {
            self.send(to, from, message);
        }

        pub fn receive_fifo(&self, _me: usize, reader: &mut Reader<M>) -> (usize, M) {
            reader.recv().unwrap()
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use self::streams::Streams;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub type Streams<M> = Mailboxes<M>;

impl<M> Mailboxes<M> {
    pub fn reader(&self, _me: usize) -> &'static mut Queue<M> {
        Box::leak(Box::new(VecDeque::new()))
    }

    pub fn new(processes: usize) -> Self {
        Mailboxes {
            boxes: (0..processes)
                .map(|_| (Mutex::new(VecDeque::new()), Condvar::new()))
                .collect(),
        }
    }

    pub fn send(&self, to: usize, from: usize, message: M) {
        let (queue, ready) = &self.boxes[to];
        queue.lock().unwrap().push_back((from, message));
        ready.notify_all();
    }

    /// For one reader that always takes the head. The reader can sleep only
    /// on an empty queue, so only the first insertion needs a wake-up.
    /// On Apple Silicon unconditional notification measured faster than
    /// testing the queue on every send. Keep the test on futex platforms.
    pub fn send_fifo(&self, to: usize, from: usize, message: M) {
        let (queue, ready) = &self.boxes[to];
        let wake = {
            let mut shared = queue.lock().unwrap();
            let notify =
                cfg!(all(target_os = "macos", target_arch = "aarch64")) || shared.is_empty();
            shared.push_back((from, message));
            notify
        };
        if wake {
            ready.notify_one();
        }
    }

    /// Publish a bounded contiguous prefix at a time. Construct every
    /// message outside the mutex and reuse the old empty buffer on swap.
    pub fn send_batch(&self, to: usize, from: usize, mut messages: impl Iterator<Item = M>) {
        let (queue, ready) = &self.boxes[to];
        let mut batch = VecDeque::new();
        loop {
            for _ in 0..256 {
                let Some(message) = messages.next() else {
                    break;
                };
                batch.push_back((from, message));
            }
            if batch.is_empty() {
                break;
            }
            let mut shared = queue.lock().unwrap();
            if shared.is_empty() {
                std::mem::swap(&mut *shared, &mut batch);
                drop(shared);
                ready.notify_one();
            } else {
                while let Some(pair) = batch.pop_front() {
                    shared.push_back(pair);
                }
            }
        }
    }

    /// The receiver's prefix plus the locked suffix is the logical queue.
    /// Refill only after consuming the prefix. A single arrival stays on
    /// the shared allocation, avoiding buffer churn for request/reply.
    pub fn receive_fifo(&self, me: usize, prefix: &mut VecDeque<(usize, M)>) -> (usize, M) {
        if let Some(head) = prefix.pop_front() {
            return head;
        }
        let (queue, ready) = &self.boxes[me];
        let mut shared = queue.lock().unwrap();
        loop {
            if let Some(head) = shared.pop_front() {
                if !shared.is_empty() {
                    std::mem::swap(prefix, &mut *shared);
                }
                return head;
            }
            shared = ready.wait(shared).unwrap();
        }
    }

    /// A selective receive: takes the oldest message that `wanted` accepts, and leaves the others
    /// queued. Without a timeout it waits for one; with a timeout it gives up with `None`.
    pub fn receive(
        &self,
        me: usize,
        wanted: impl Fn(&M) -> bool,
        timeout: Option<Duration>,
    ) -> Option<(usize, M)> {
        let (queue, ready) = &self.boxes[me];
        let deadline = timeout.map(|t| std::time::Instant::now() + t);
        let mut queue = queue.lock().unwrap();
        loop {
            if let Some(at) = queue.iter().position(|(_, m)| wanted(m)) {
                return queue.remove(at);
            }
            match deadline {
                None => queue = ready.wait(queue).unwrap(),
                Some(deadline) => {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        return None;
                    }
                    queue = ready.wait_timeout(queue, deadline - now).unwrap().0;
                }
            }
        }
    }
}

thread_local! {
    static RNG: Cell<u64> = Cell::new(seed());
}

fn seed() -> u64 {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let thread = std::thread::current().id();
    let mixed = nanos as u64
        ^ (format!("{thread:?}").len() as u64).rotate_left(17)
        ^ (&RNG as *const _ as u64);
    mixed | 1
}

/// The native resolution of `choose`: a fast thread-local xorshift generator.
pub fn choose_range<T>(range: std::ops::Range<T>) -> T
where
    T: TryFrom<u128> + TryInto<u128> + Copy,
{
    let lo: u128 = range
        .start
        .try_into()
        .ok()
        .expect("choose: range start out of bounds");
    let hi: u128 = range
        .end
        .try_into()
        .ok()
        .expect("choose: range end out of bounds");
    assert!(hi > lo, "choose over an empty range");
    let random = RNG.with(|state| {
        let mut x = state.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.set(x);
        x
    });
    T::try_from(lo + offset_below(random, hi - lo))
        .ok()
        .expect("choose: value out of bounds")
}

/// `random % span`, computed in 64 bits: a span past `u64::MAX` leaves every 64-bit value
/// unchanged, and the LLVM back end's freestanding runtime has no 128-bit division.
fn offset_below(random: u64, span: u128) -> u128 {
    match u64::try_from(span) {
        Ok(span) => u128::from(random % span),
        Err(_) => u128::from(random),
    }
}

pub fn spin_wait(attempt: &mut u32) {
    *attempt += 1;
    if *attempt < 64 {
        std::hint::spin_loop();
    } else {
        std::thread::yield_now();
    }
}

/// A held `Mutex` with its condition variable: dropping it unlocks and wakes every waiter, on any
/// exit from the `lock` block.
pub struct Locked<'a, T> {
    guard: Option<std::sync::MutexGuard<'a, T>>,
    released: &'a Condvar,
}

/// `lock g = m [until COND]`: waits until the lock is free and `COND` holds of its data.
pub fn lock<'a, T>(
    mutex: &'a Mutex<T>,
    released: &'a Condvar,
    until: impl Fn(&T) -> bool,
) -> Locked<'a, T> {
    let mut guard = mutex.lock().unwrap();
    while !until(&guard) {
        guard = released.wait(guard).unwrap();
    }
    Locked {
        guard: Some(guard),
        released,
    }
}

impl<T> std::ops::Deref for Locked<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.guard.as_ref().unwrap()
    }
}

impl<T> std::ops::DerefMut for Locked<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.guard.as_mut().unwrap()
    }
}

impl<T> Drop for Locked<'_, T> {
    fn drop(&mut self) {
        drop(self.guard.take());
        self.released.notify_all();
    }
}

/// The start gates of `dormant` processes: each waits at its gate until a `start` opens it.
pub struct Gates {
    opened: Mutex<Vec<bool>>,
    changed: Condvar,
}

impl Gates {
    pub fn new(processes: usize) -> Self {
        Gates {
            opened: Mutex::new(vec![false; processes]),
            changed: Condvar::new(),
        }
    }

    pub fn open(&self, pid: usize, name: &str) {
        let mut opened = self.opened.lock().unwrap();
        assert!(!opened[pid], "{name} was started twice");
        opened[pid] = true;
        self.changed.notify_all();
    }

    pub fn wait(&self, pid: usize) {
        let mut opened = self.opened.lock().unwrap();
        while !opened[pid] {
            opened = self.changed.wait(opened).unwrap();
        }
    }

    pub fn is_open(&self, pid: usize) -> bool {
        self.opened.lock().unwrap()[pid]
    }
}
