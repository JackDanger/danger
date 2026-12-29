// An independent Rust static library, as a host may already link one: its own std, its own
// `#[global_allocator]`, threads, thread locals and a caught panic. It is built by plain rustc,
// so it exports everything, as every Rust staticlib does.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};

struct Counting;
static ALLOCS: AtomicU64 = AtomicU64::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

thread_local!(static HITS: Cell<u64> = const { Cell::new(0) });
thread_local!(static BUMPS: Cell<u64> = const { Cell::new(0) });

/// How many allocations went through this library's allocator.
#[no_mangle]
pub extern "C" fn foreign_allocs() -> u64 {
    ALLOCS.load(Ordering::Relaxed)
}

/// Allocates, spawns threads with thread locals, and catches a panic of its own.
#[no_mangle]
pub extern "C" fn foreign_work(n: u64) -> u64 {
    let handles: Vec<_> = (0..4)
        .map(|t| {
            std::thread::spawn(move || {
                let v: Vec<u64> = (0..n).collect();
                HITS.with(|h| h.set(h.get() + t + 1));
                v.iter().sum::<u64>() + HITS.with(|h| h.get())
            })
        })
        .collect();
    let caught = std::panic::catch_unwind(|| panic!("foreign panic, caught")).is_err() as u64;
    handles.into_iter().map(|h| h.join().unwrap()).sum::<u64>() + caught
}

/// This library's thread local: per thread, and not shared with any other library's.
#[no_mangle]
pub extern "C" fn foreign_tls_bump() -> u64 {
    BUMPS.with(|h| {
        h.set(h.get() + 1);
        h.get()
    })
}
