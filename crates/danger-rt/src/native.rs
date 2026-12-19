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

impl<M> Mailboxes<M> {
    pub fn new(processes: usize) -> Self {
        Mailboxes { boxes: (0..processes).map(|_| (Mutex::new(VecDeque::new()), Condvar::new())).collect() }
    }

    pub fn send(&self, to: usize, from: usize, message: M) {
        let (queue, ready) = &self.boxes[to];
        queue.lock().unwrap().push_back((from, message));
        ready.notify_all();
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
    T::try_from(lo + (random as u128) % (hi - lo)).ok().expect("choose: value out of bounds")
}

pub fn spin_wait(attempt: &mut u32) {
    *attempt += 1;
    if *attempt < 64 {
        std::hint::spin_loop();
    } else {
        std::thread::yield_now();
    }
}
