// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A task's limits, the unwind past them, and the hasher of the crate's tables.

use crate::stack::StackBudget;
use std::hash::{BuildHasherDefault, Hasher};

/// A task's resource limits. They are passed as a value when the task opens; not a flag, not a static.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most bytes a task may hold ([`super::Tables::holds_outside`]): past it the task unwinds with
    /// [`ResourceLimitExceeded`], so that a definition too big for the machine is a clean rejection
    /// of that definition, not an OOM kill.
    pub max_bytes: u64,
    /// Where the stack of the thread running this task ends ([`StackBudget`]): deep recursions
    /// probe it ([`super::Tables::probe_stack`]) and unwind with [`ResourceLimitExceeded`]
    /// below its floor, so that a term nested deeper than the thread's stack can take is
    /// a rejection of that item, not a process abort. [`StackBudget::UNLIMITED`] probes nothing; the
    /// thread that knows its own size supplies a real one (`with_large_stack`, the parallel checker's
    /// workers).
    pub stack: StackBudget,
    /// The most steps a task may take ([`super::Tables::step`]): the step past it unwinds with
    /// [`ResourceLimitExceeded`] (`Resource::Steps`), so that a computation that would not
    /// finish in reasonable time is a rejection of that item, located at it. The count does not
    /// vary with the machine, the build or the thread schedule (`docs/tooling.md`).
    pub max_steps: u64,
    /// How much address space the session's term arena reserves (`syntax::ArenaCapacity`);
    /// past it an item is refused with `Resource::TermArena`. `None`: what
    /// `ArenaCapacity::for_this_process` gives when the session opens ([`Limits::arena_capacity`]).
    pub arena: Option<crate::syntax::ArenaCapacity>,
}

impl Limits {
    /// The default limits for work on the thread whose budget `stack` is:
    /// [`Limits::DEFAULT_MAX_BYTES`], [`Limits::DEFAULT_MAX_STEPS`] steps, and an arena sized for the
    /// process when the session opens. It takes the budget so that no caller gets an unchecked stack
    /// without saying so: under [`StackBudget::UNLIMITED`], input nested deeply enough aborts the
    /// process.
    pub const fn on(stack: StackBudget) -> Limits {
        Limits {
            max_bytes: Limits::DEFAULT_MAX_BYTES,
            stack,
            max_steps: Limits::DEFAULT_MAX_STEPS,
            arena: None,
        }
    }

    /// 8 GiB.
    pub const DEFAULT_MAX_BYTES: u64 = 8 << 30;

    /// Fifty million steps.
    pub const DEFAULT_MAX_STEPS: u64 = 50_000_000;
    /// The most that [`Limits::with_max_steps`] sets. No task comes to it but by one charge, and counts that reach it can still be added up and shared out.
    pub const MOST_STEPS: u64 = 10_000_000_000_000_000;
    /// What a second look may take that only puts a refusal into words, however high the limit is.
    pub const STEPS_FOR_WORDS: u64 = Limits::DEFAULT_MAX_STEPS / 8;

    pub const fn with_max_bytes(self, max_bytes: u64) -> Limits {
        Limits { max_bytes, ..self }
    }

    pub const fn with_stack(self, stack: StackBudget) -> Limits {
        Limits { stack, ..self }
    }

    /// The session arena's reservation (`syntax::ArenaCapacity`).
    pub const fn with_arena(self, arena: crate::syntax::ArenaCapacity) -> Limits {
        Limits {
            arena: Some(arena),
            ..self
        }
    }

    /// What the arena of a session opened under these limits reserves.
    pub fn arena_capacity(&self) -> crate::syntax::ArenaCapacity {
        (self.arena).unwrap_or_else(crate::syntax::ArenaCapacity::for_this_process)
    }

    /// At most [`Limits::MOST_STEPS`].
    pub fn with_max_steps(self, max_steps: u64) -> Limits {
        let max_steps = max_steps.min(Limits::MOST_STEPS);
        Limits { max_steps, ..self }
    }

    /// For antt's own fixed text.
    pub const fn with_no_step_limit(self) -> Limits {
        let max_steps = u64::MAX;
        Limits { max_steps, ..self }
    }
}

/// The payload with which a task unwinds past a limit. Whatever opens a task catches exactly this payload
/// ([`catch_resource_limit`]), the doors report it as `ErrorKind::ResourceLimit`, and anything else
/// unwinding is raised again. The limits that a store raises itself (bytes, steps, stack) do not call the
/// process's panic hook, so a program that links this crate sees the returned error and no "thread
/// panicked" line. The same payload raised by code that also runs outside a task (the term arena, a
/// refused allocation, the end of a list's ids) can unwind where nothing catches it, and does call
/// the hook, inside a task too. A kernel reports its own limits in this form ([`crate::behind::Said::Limit`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ResourceLimitExceeded {
    pub resource: Resource,
    /// The bytes that the task held (for the byte budget: the count that crossed it).
    pub bytes: u64,
    /// The limit crossed: [`Limits::max_bytes`], the stack's size in bytes, [`Limits::max_steps`] (or the lower
    /// ceiling that a caller had set: [`super::Tables::set_step_ceiling`]), or what [`Resource`] says.
    pub limit: u64,
    /// The steps the task had taken when the limit — whichever — fired (for the step limit itself: exactly `limit`;
    /// fewer when one charge of several steps at once would have crossed it; more when a caller had set a ceiling
    /// below what was taken already). A refusal raised outside any task says 0.
    pub steps: u64,
}

/// How many rows of toil ([`Resource::Toil`]) a task may do for each step of its step limit.
pub const TOIL_PER_STEP: u64 = 32;

/// Which limit a [`ResourceLimitExceeded`] is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resource {
    /// The bytes that the task holds ([`Limits::max_bytes`]).
    StoreBytes,
    /// The checking thread's stack ([`Limits::stack`]).
    Stack,
    /// The task's steps ([`Limits::max_steps`]).
    Steps,
    /// The task's toil: rows copied or read again by loops that no step counts.
    /// `limit` is in rows: [`TOIL_PER_STEP`] for each step of [`Limits::max_steps`].
    Toil,
    /// The body of a definition that is in by its type alone (`globals::DefBody::Withheld`). The figures are 0.
    Body,
    /// One value table's row capacity (`limit` is in rows).
    Rows,
    /// The end of the `u32` ids by which a list of the task's, or of the session's, names its
    /// entries (`table::next_id`; `limit` is in entries). The list knows nothing of the task, so
    /// `bytes` is 0, and `steps` too outside a task.
    Ids,
    /// The session's term arena (`syntax::SharedTerms`) cannot take more; the payload says how.
    /// `limit` is the arena's reserved NODE capacity (the figure `--arena-nodes` sets) when a table
    /// is full, 0 when the operating system would not commit more of the reservation,
    /// `u32::MAX` when a table met the `u32` id space, and 3 × 2³⁰ when the session's scratch ids of one
    /// kind are spent. The arena knows nothing of the task, so
    /// `bytes` is 0, and `steps` too outside a task. A full table of the session's is met by later tasks too; a full
    /// scratch table goes with its region or its task's arena.
    TermArena(crate::syntax::ArenaFull),
    /// The allocator refused to grow a structure of the task
    /// (`table::refuse_growth`): the process has met its address-space or memory limit (`ulimit -v`,
    /// a container's cap), the one limit here that is the machine's rather than the kernel's.
    /// `bytes` is what that structure had room for (what it asked for, if new); `limit` is 0, and
    /// `steps` too outside a task. Raised instead of the allocator's abort, so that the declaration gets its refusal.
    Memory,
}

/// Run `f`; if it unwinds with [`ResourceLimitExceeded`] — whichever limit's — return that as
/// `Err`, resume any other panic untouched. For whatever opens a task, for a ceiling that a task's
/// owner set inside it, and for a caller of something that raises the payload outside any task. The
/// caller's obligation (this is what the `AssertUnwindSafe` inside asserts on its behalf): whatever
/// `f` captured is either discarded on the `Err` path or restored by `f`'s own unwind handling.
pub fn catch_resource_limit<R>(f: impl FnOnce() -> R) -> Result<R, ResourceLimitExceeded> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
        Ok(r) => Ok(r),
        Err(payload) => match payload.downcast::<ResourceLimitExceeded>() {
            Ok(limit) => Err(*limit),
            Err(other) => std::panic::resume_unwind(other),
        },
    }
}

/// Unwind with a limit that code met which has no store in hand, and so says no steps. It calls the process's panic hook, since
/// it can unwind where nothing catches it.
#[cold]
#[inline(never)]
pub(crate) fn raise_loudly(resource: Resource, bytes: u64, limit: u64) -> ! {
    std::panic::panic_any(ResourceLimitExceeded {
        resource,
        bytes,
        limit,
        steps: 0,
    })
}

/// One table's share of what a task held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TableCensus {
    pub table: &'static str,
    pub rows: u32,
    pub row_bytes: u32,
}

impl TableCensus {
    pub fn bytes(&self) -> u64 {
        u64::from(self.rows) * u64::from(self.row_bytes)
    }
}

/// A fixed, in-crate hasher (Fx-style multiply–rotate): `std`'s `RandomState` is seeded per
/// process, and nothing here may depend on the process (an iteration over a table must be
/// reproducible run to run). Not for adversarial keys; most keys are the crate's own ids.
/// Some keys are the text's to choose, where a text made to collide would cost time and nothing
/// else. In this crate: one declaration's names, checked for repeats. Outside it, the tables of `antt_text::hashed`
/// take this hasher by default, for antt's own ids; those keyed on a text's names are meant for
/// its seeded one, where some twenty of the elaborator's have yet to go.
#[derive(Default, Clone, Copy)]
pub struct FixedHasher(u64);

impl Hasher for FixedHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        // eight bytes a round, the tail zero-padded, then the length (so that a padded tail
        // cannot read as a longer key's): string keys — the elaborator's names — cost a round
        // per eight bytes rather than one per byte
        let (chunks, rest) = bytes.as_chunks::<8>();
        for c in chunks {
            self.write_u64(u64::from_le_bytes(*c));
        }
        if !rest.is_empty() {
            self.write_u64(match bytes.last_chunk::<8>() {
                Some(last) => u64::from_le_bytes(*last) >> (64 - 8 * rest.len()),
                None => (rest.iter().rev()).fold(0, |word, &b| word << 8 | u64::from(b)),
            });
        }
        self.write_usize(bytes.len());
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    fn write_u8(&mut self, x: u8) {
        self.write_u64(u64::from(x));
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(u64::from(x));
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

pub type FixedState = BuildHasherDefault<FixedHasher>;
