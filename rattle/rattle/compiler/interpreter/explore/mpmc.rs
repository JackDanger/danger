use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::thread;

const CAP: usize = 2;
const PER_PRODUCER: u64 = 2;
const PRODUCERS: usize = 2;
const TOTAL: u64 = PRODUCERS as u64 * PER_PRODUCER;

pub struct Queue {
    enqueue_pos: AtomicU64,
    dequeue_pos: AtomicU64,
    sequence: [AtomicU64; CAP],
    slot: [AtomicU64; CAP],
}

static QUEUE: Queue = Queue {
    enqueue_pos: AtomicU64::new(0),
    dequeue_pos: AtomicU64::new(0),
    sequence: [AtomicU64::new(0), AtomicU64::new(1)],
    slot: [AtomicU64::new(0), AtomicU64::new(0)],
};

impl Queue {
    fn enqueue(&self, value: u64) {
        let mut pos = self.enqueue_pos.load(SeqCst);
        loop {
            let seq = self.sequence[pos as usize % CAP].load(SeqCst);
            if seq == pos && self.enqueue_pos.compare_exchange(pos, pos + 1, SeqCst, SeqCst).is_ok() {
                break;
            }
            pos = self.enqueue_pos.load(SeqCst);
        }
        #[cfg(not(feature = "publish_first"))]
        {
            self.slot[pos as usize % CAP].store(value, SeqCst);
            self.sequence[pos as usize % CAP].store(pos + 1, SeqCst);
        }
        #[cfg(feature = "publish_first")]
        {
            self.sequence[pos as usize % CAP].store(pos + 1, SeqCst);
            self.slot[pos as usize % CAP].store(value, SeqCst);
        }
    }

    fn try_dequeue(&self) -> Option<u64> {
        let mut pos = self.dequeue_pos.load(SeqCst);
        loop {
            let seq = self.sequence[pos as usize % CAP].load(SeqCst);
            if seq == pos + 1 {
                if self.dequeue_pos.compare_exchange(pos, pos + 1, SeqCst, SeqCst).is_ok() {
                    let value = self.slot[pos as usize % CAP].load(SeqCst);
                    self.sequence[pos as usize % CAP].store(pos + CAP as u64, SeqCst);
                    return Some(value);
                }
                pos = self.dequeue_pos.load(SeqCst);
            } else if seq < pos + 1 {
                if self.enqueue_pos.load(SeqCst) == pos {
                    return None;
                }
                pos = self.dequeue_pos.load(SeqCst);
            } else {
                pos = self.dequeue_pos.load(SeqCst);
            }
        }
    }
}

pub fn positions_ordered(queue: &Queue) -> bool {
    let dequeued = queue.dequeue_pos.load(SeqCst);
    let enqueued = queue.enqueue_pos.load(SeqCst);
    dequeued <= enqueued && enqueued <= dequeued + CAP as u64
}

fn main() {
    let producers: Vec<_> = (0..PRODUCERS)
        .map(|p| {
            thread::spawn(move || {
                for n in 0..PER_PRODUCER {
                    QUEUE.enqueue(p as u64 * 100 + n + 1);
                }
            })
        })
        .collect();
    let mut last = [0u64; PRODUCERS];
    let mut received = 0;
    while received < TOTAL {
        if let Some(value) = QUEUE.try_dequeue() {
            let from = (value / 100) as usize;
            assert!(from < PRODUCERS && value % 100 >= 1, "dequeued {value}, which no producer enqueued");
            assert!(value > last[from], "items from producer {from} left out of order or twice");
            last[from] = value;
            received += 1;
        }
    }
    for producer in producers {
        producer.join().unwrap();
    }
}
