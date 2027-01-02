use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex};
use std::time::Duration;

/// Mailboxes for the native build: one blocking queue per process, holding each message with its
/// sender.
pub struct Mailboxes<M> {
    boxes: Vec<(Mutex<Queue<M>>, Condvar)>,
    /// Whether each receiver waits, set and cleared under its queue's lock: a send to a waiting
    /// receiver counts it as no longer waiting at once, ahead of its wakeup (see [`life::quiescent`]).
    waiting: Vec<std::sync::atomic::AtomicBool>,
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
            Self((0..processes).map(|_| {
                let (tx, rx) = mpsc::channel();
                Stream { tx, rx: Mutex::new(Some(rx)) }
            }).collect())
        }

        pub fn reader(&self, me: usize) -> &'static mut Reader<M> {
            let rx = self.0[me].rx.lock().unwrap().take().expect("one reader per PID");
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
        Mailboxes { boxes: (0..processes).map(|_| (Mutex::new(VecDeque::new()), Condvar::new())).collect(), waiting: (0..processes).map(|_| std::sync::atomic::AtomicBool::new(false)).collect() }
    }

    pub fn send(&self, to: usize, from: usize, message: M) {
        let (queue, ready) = &self.boxes[to];
        let mut queue = queue.lock().unwrap();
        queue.push_back((from, message));
        self.woken(to);
        drop(queue);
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
            let notify = cfg!(all(target_os = "macos", target_arch = "aarch64")) || shared.is_empty();
            shared.push_back((from, message));
            self.woken(to);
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
                let Some(message) = messages.next() else { break };
                batch.push_back((from, message));
            }
            if batch.is_empty() { break; }
            let mut shared = queue.lock().unwrap();
            self.woken(to);
            if shared.is_empty() {
                std::mem::swap(&mut *shared, &mut batch);
                drop(shared);
                ready.notify_one();
            } else {
                while let Some(pair) = batch.pop_front() { shared.push_back(pair); }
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
            if life::CANCEL.load(std::sync::atomic::Ordering::Relaxed) {
                drop(shared);
                life::cancelled();
            }
            shared = self.wait(me, || ready.wait(shared).unwrap());
        }
    }

    /// A selective receive: takes the oldest message that `wanted` accepts, and leaves the others
    /// queued. Without a timeout it waits for one; with a timeout it gives up with `None`.
    pub fn receive(&self, me: usize, wanted: impl Fn(&M) -> bool, timeout: Option<Duration>) -> Option<(usize, M)> {
        let (queue, ready) = &self.boxes[me];
        let deadline = timeout.map(|t| std::time::Instant::now() + t);
        let mut queue = queue.lock().unwrap();
        loop {
            if let Some(at) = queue.iter().position(|(_, m)| wanted(m)) {
                return queue.remove(at);
            }
            if life::CANCEL.load(std::sync::atomic::Ordering::Relaxed) {
                drop(queue);
                life::cancelled();
            }
            match deadline {
                None => queue = self.wait(me, || ready.wait(queue).unwrap()),
                Some(deadline) => {
                    let now = std::time::Instant::now();
                    if now >= deadline {
                        return None;
                    }
                    queue = self.wait(me, || ready.wait_timeout(queue, deadline - now).unwrap().0);
                }
            }
        }
    }

    /// A message for `to` is queued, under its queue's lock: if it waited, it does no longer.
    #[inline(always)]
    fn woken(&self, to: usize) {
        use std::sync::atomic::Ordering::SeqCst;
        if self.waiting[to].load(std::sync::atomic::Ordering::Relaxed) && self.waiting[to].swap(false, SeqCst) {
            life::IDLE.fetch_sub(1, SeqCst);
            life::EPOCH.fetch_add(1, SeqCst);
        }
    }

    /// `me` waits for a message, called with its queue's lock held, which `wait` releases.
    fn wait<T>(&self, me: usize, wait: impl FnOnce() -> T) -> T {
        use std::sync::atomic::Ordering::SeqCst;
        self.waiting[me].store(true, SeqCst);
        life::IDLE.fetch_add(1, SeqCst);
        life::EPOCH.fetch_add(1, SeqCst);
        let woke = wait();
        if self.waiting[me].swap(false, SeqCst) {
            life::IDLE.fetch_sub(1, SeqCst);
        }
        life::EPOCH.fetch_add(1, SeqCst);
        woke
    }

    /// The host's wait for a reply to its call from `me`, a pid past the processes: the first
    /// message queued there, or `None` once `ended` is set (and the box woken), as a cancel does.
    /// The host is no process, so its wait is not counted as one that is idle.
    pub fn await_reply(&self, me: usize, ended: &std::sync::atomic::AtomicBool) -> Option<(usize, M)> {
        let (queue, ready) = &self.boxes[me];
        let mut queue = queue.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if let Some(reply) = queue.pop_front() {
                return Some(reply);
            }
            if ended.load(std::sync::atomic::Ordering::SeqCst) {
                return None;
            }
            queue = ready.wait(queue).unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Takes what is queued for `me`: a reply that came after its caller stopped waiting.
    pub fn clear(&self, me: usize) {
        self.boxes[me].0.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }

    /// Wakes every receiver, under each queue's lock so that none misses it: for a cancel.
    pub fn wake_all(&self) {
        for (queue, ready) in &self.boxes {
            drop(queue.lock());
            ready.notify_all();
        }
    }
}

/// The life of a runtime that a host links (`danger build FILE.dg --lib`): whether a shutdown cancels
/// the processes, whether the host may still post, and how many processes are alive and how many of
/// them wait. A native program that is not a library never cancels, and only reads these.
pub mod life {
    use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::{Relaxed, SeqCst}};
    use std::sync::Mutex;

    /// Set by a cancelling shutdown: each process stops at its next operation or wait.
    pub static CANCEL: AtomicBool = AtomicBool::new(false);
    /// Whether the host may post: from a start to a shutdown.
    pub static OPEN: AtomicBool = AtomicBool::new(false);
    /// Posts that have passed the `OPEN` test and not yet been queued.
    pub static POSTING: AtomicUsize = AtomicUsize::new(0);
    /// Processes that run, and those of them that wait (in a `receive`, a `lock .. until`, a `load
    /// .. until` or at a `dormant` gate).
    pub static ALIVE: AtomicUsize = AtomicUsize::new(0);
    pub static IDLE: AtomicUsize = AtomicUsize::new(0);
    /// Moves each time a process starts or stops waiting, so that a drain sees a quiet moment whole.
    pub static EPOCH: AtomicU64 = AtomicU64::new(0);
    static WAKERS: Mutex<Vec<Box<dyn Fn() + Send + Sync>>> = Mutex::new(Vec::new());

    /// What a cancelled process unwinds with: its thread ends, and its locks are released.
    pub struct Cancelled;

    /// A step boundary of a library's process: it stops here once a shutdown cancels.
    #[inline(always)]
    pub fn point() {
        if CANCEL.load(Relaxed) {
            cancelled()
        }
    }

    #[cold]
    pub fn cancelled() -> ! {
        std::panic::resume_unwind(Box::new(Cancelled))
    }

    /// A lock whose holder unwound: a cancel, or a panic of the holder.
    #[cold]
    pub fn poisoned() -> ! {
        if CANCEL.load(SeqCst) {
            cancelled()
        }
        panic!("a lock's holder panicked while it held it")
    }

    /// Runs a wait, counted as one.
    #[inline]
    pub fn idle<T>(wait: impl FnOnce() -> T) -> T {
        IDLE.fetch_add(1, SeqCst);
        EPOCH.fetch_add(1, SeqCst);
        let woke = wait();
        IDLE.fetch_sub(1, SeqCst);
        EPOCH.fetch_add(1, SeqCst);
        woke
    }

    /// Something that wakes the waits of one runtime, called by [`cancel`].
    pub fn on_cancel(wake: Box<dyn Fn() + Send + Sync>) {
        WAKERS.lock().unwrap_or_else(|e| e.into_inner()).push(wake);
    }

    pub fn cancel() {
        CANCEL.store(true, SeqCst);
        for wake in WAKERS.lock().unwrap_or_else(|e| e.into_inner()).iter() {
            wake();
        }
    }

    /// Before a start: nothing cancelled, and nothing to wake.
    pub fn reset() {
        CANCEL.store(false, SeqCst);
        WAKERS.lock().unwrap_or_else(|e| e.into_inner()).clear();
        IDLE.store(0, SeqCst);
    }

    /// Whether no process can move without the host: every one that is alive waits, and did for
    /// all of `settle`. A message sent to a waiting receiver counts it as moving at once; a lock
    /// released to a `lock .. until` waiter does when it wakes, which `settle` gives it time for.
    pub fn quiescent(settle: std::time::Duration) -> bool {
        let then = EPOCH.load(SeqCst);
        if IDLE.load(SeqCst) != ALIVE.load(SeqCst) || POSTING.load(SeqCst) != 0 {
            return false;
        }
        std::thread::sleep(settle);
        IDLE.load(SeqCst) == ALIVE.load(SeqCst) && EPOCH.load(SeqCst) == then
    }
}

thread_local! {
    static RNG: Cell<u64> = Cell::new(seed());
}

fn seed() -> u64 {
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let thread = std::thread::current().id();
    let mixed = nanos as u64 ^ (format!("{thread:?}").len() as u64).rotate_left(17) ^ (&RNG as *const _ as u64);
    mixed | 1
}

/// The native resolution of `choose`: a fast thread-local xorshift generator.
pub fn choose_range<T>(range: std::ops::Range<T>) -> T
where
    T: TryFrom<u128> + TryInto<u128> + Copy,
{
    let lo: u128 = range.start.try_into().ok().expect("choose: range start out of bounds");
    let hi: u128 = range.end.try_into().ok().expect("choose: range end out of bounds");
    assert!(hi > lo, "choose over an empty range");
    let random = RNG.with(|state| {
        let mut x = state.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.set(x);
        x
    });
    T::try_from(lo + offset_below(random, hi - lo)).ok().expect("choose: value out of bounds")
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
    life::point();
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
pub fn lock<'a, T>(mutex: &'a Mutex<T>, released: &'a Condvar, until: impl Fn(&T) -> bool) -> Locked<'a, T> {
    let mut guard = mutex.lock().unwrap_or_else(|_| life::poisoned());
    while !until(&guard) {
        if life::CANCEL.load(std::sync::atomic::Ordering::Relaxed) {
            drop(guard);
            life::cancelled();
        }
        guard = life::idle(|| released.wait(guard)).unwrap_or_else(|_| life::poisoned());
    }
    Locked { guard: Some(guard), released }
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
        Gates { opened: Mutex::new(vec![false; processes]), changed: Condvar::new() }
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
            if life::CANCEL.load(std::sync::atomic::Ordering::Relaxed) {
                drop(opened);
                life::cancelled();
            }
            opened = life::idle(|| self.changed.wait(opened).unwrap());
        }
    }

    /// Wakes every process at its gate, under the lock: for a cancel.
    pub fn wake_all(&self) {
        drop(self.opened.lock());
        self.changed.notify_all();
    }

    pub fn is_open(&self, pid: usize) -> bool {
        self.opened.lock().unwrap()[pid]
    }
}

/// How many returns broke an `ensures NAME on return`, in a release build.
pub static CONTRACTS_BROKEN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A return of `proc` broke its `ensures NAME on return`. A build with debug assertions panics,
/// naming it, as a broken `assert!` does; a release build says so on stderr and counts it.
#[cold]
pub fn contract_broken(proc: &str, name: &str) {
    if cfg!(debug_assertions) {
        panic!("danger: `ensures {name} on return` of `{proc}` is broken at a return");
    }
    CONTRACTS_BROKEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    eprintln!("danger: `ensures {name} on return` of `{proc}` is broken at a return");
}
