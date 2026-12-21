// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A panic hook for programs that link antt. A panic hook is process-global state, so nothing here
//! installs one or reads the environment: a program's `main` takes Rust's hook, reads
//! `RUST_BACKTRACE` once and sets what [`quiet_resource_limit_unwinds`] returns, or a hook of its
//! own around that.

use antt_terms::store::{Resource, ResourceLimitExceeded};
use std::panic::PanicHookInfo;

/// Puts a [`ResourceLimitExceeded`] into words, for a program that catches it and reports it itself.
pub use antt_text::words::in_words;

/// A panic hook as `std::panic::take_hook` returns one and `std::panic::set_hook` takes one.
pub type Hook = Box<dyn Fn(&PanicHookInfo<'_>) + Sync + Send + 'static>;

/// The hook to install in place of `default` (Rust's own). `backtrace_asked`: `RUST_BACKTRACE` is
/// set and not `0`; the caller reads it once, because reading it inside the hook would allocate.
///
/// The kernel refuses an item that runs past one of its limits by unwinding with a
/// `ResourceLimitExceeded` payload that the task's front door catches and turns into the item's
/// `[ResourceLimit]` rejection (antt-terms `store`). A limit that a task's value store raises
/// itself (bytes, rows, steps, stack) never calls a panic hook, and neither does the stack limit that
/// the elaborator's own walks raise inside a task (`MetaCxt::probe_stack`). The others do (the term arena's
/// capacity, an allocation the system refused, the printer's limit, the end of a list's ids), because they can unwind where
/// nothing catches them, and for those Rust's default hook would print "thread '…' panicked at …"
/// to stderr ahead of the proper error, and would not say which limit.
///
/// For that payload this hook writes one line to stderr: `antt: `, the limit's own sentence (a
/// fixed one for refused memory) and who says it. It does so the first time it sees each kind of
/// limit in the process; later ones of that kind are silent. It cannot tell whether the unwind will
/// be caught. A program that catches the payload everywhere and reports it wraps this hook in one
/// of its own, which returns at once for that payload, as `antt`'s `main.rs` does.
///
/// Any other panic goes to `default`, but for one
/// case: when a backtrace was asked for and [`BACKTRACE_ROOM`] bytes cannot be had at that
/// instant, the hook prints the panic's line itself, with no backtrace. Rust's hook holds std's
/// backtrace lock while it prints a backtrace, and an allocation that fails under that lock runs
/// std's allocation-error hook, which takes the same lock on the same thread: the process then
/// waits for ever instead of ending (std `alloc.rs`, `default_alloc_error_hook`). The session's
/// task boundary lets a run go on after a panic, so a process can meet several. The test lowers
/// the odds and is no proof: memory can still run out while a backtrace is printed.
///
/// Call it on the main thread, before anything can panic: only that thread's handle is made at its
/// first use, which allocates. Made here, so that printing a panic's line later allocates nothing.
pub fn quiet_resource_limit_unwinds(default: Hook, backtrace_asked: bool) -> Hook {
    let _ = std::thread::current();
    // one bit for each kind of limit
    let said = std::sync::atomic::AtomicU32::new(0);
    Box::new(move |info| {
        if let Some(limit) = info.payload().downcast_ref::<ResourceLimitExceeded>() {
            let bit = 1 << kind(limit.resource);
            if said.fetch_or(bit, std::sync::atomic::Ordering::Relaxed) & bit == 0 {
                limit_line(limit);
            }
            return;
        }
        if backtrace_asked && Vec::<u8>::new().try_reserve_exact(BACKTRACE_ROOM).is_err() {
            plain_panic_line(info);
        } else {
            default(info);
        }
    })
}

/// A number below 32 for each kind of limit, which no other kind has.
fn kind(resource: Resource) -> u32 {
    use antt_terms::syntax::ArenaFull;
    match resource {
        Resource::StoreBytes => 0,
        Resource::Stack => 1,
        Resource::Steps => 2,
        Resource::Toil => 3,
        Resource::Rows => 4,
        Resource::Ids => 5,
        Resource::Memory => 6,
        Resource::TermArena(ArenaFull::Table { .. }) => 7,
        Resource::TermArena(ArenaFull::Commit) => 8,
        Resource::TermArena(ArenaFull::IdSpace) => 9,
        Resource::TermArena(ArenaFull::ScratchIds) => 10,
        Resource::Body => 11,
    }
}

/// `limit` in one line on stderr. For refused memory the sentence is fixed, because [`in_words`]'s
/// `Display` allocates.
fn limit_line(limit: &ResourceLimitExceeded) {
    use std::io::Write;
    const WHO: &str = "[said by antt's panic hook, once for each kind of limit; if nothing catches the limit, the process ends here with status 101]";
    let mut err = std::io::stderr().lock();
    let _ = match limit.resource {
        Resource::Memory => writeln!(
            err,
            "antt: the process could not allocate more memory: raise its address-space or memory limit (ulimit -v, the container's memory cap); if none is set, the computation is too large for this machine {WHO}"
        ),
        _ => writeln!(err, "antt: {} {WHO}", in_words(limit)),
    };
}

/// The address space that must still be obtainable for a panic's backtrace to be attempted
/// ([`quiet_resource_limit_unwinds`]). Chosen generously, not measured: what Rust's printer
/// needs for these binaries' debug information is not known.
pub const BACKTRACE_ROOM: usize = 512 << 20;

/// A panic printed in the shape of Rust's own line (thread, place, message) straight to stderr,
/// and a second line saying why no backtrace follows: no allocation, no backtrace.
fn plain_panic_line(info: &PanicHookInfo<'_>) {
    use std::io::Write;
    let thread = std::thread::current();
    let name = thread.name().unwrap_or("<unnamed>");
    let payload = info.payload();
    let message = (payload.downcast_ref::<&str>().copied())
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("Box<dyn Any>");
    let mut err = std::io::stderr().lock();
    let _ = match info.location() {
        Some(at) => writeln!(err, "\nthread '{name}' panicked at {at}:\n{message}"),
        None => writeln!(err, "\nthread '{name}' panicked:\n{message}"),
    };
    let _ = writeln!(
        err,
        "note: this process is too short of memory to print a backtrace"
    );
}
