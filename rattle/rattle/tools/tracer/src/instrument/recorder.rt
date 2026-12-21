// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The code that is added to a program, which writes its trace.
//!
//! The trace's file is mapped, so nothing has to be flushed, and a crash loses nothing. A thread
//! finds its record by hashing `r15`, where Rattle's code keeps the stack's limit.
//!
//! While a probe runs, `rcx` has the record and `rbx` the place for the next entry, and `rax` and
//! `rdx` are free. The program sees only the flags change.

#![dialect(Rust)]

use super::code::{
    ADD, AND, BELOW, CMP, Code, LESS, NOT_BELOW, NOT_EQUAL, R8, R9, R10, R11, R15, RAX, RBX, RCX,
    RDI, RDX, RSI, RSP, Register, SUB,
};
use super::probes::{Action, Source};
use crate::format::{
    CHUNK_BYTES, CHUNK_ENTRIES, CHUNK_SECONDS, CHUNK_THREAD, CHUNK_TICKS, RETURN_TAG, Field, Kind,
    MAX_TEXT_BYTES, USAGE_TAG,
};

const MAX_TRACE_BITS: u8 = 34;

const THREAD_BITS: u8 = 12;

const RECORD_BITS: u8 = 14;

const RECORD_BYTES: i32 = 1 << RECORD_BITS;

pub const MAX_ACTIONS: usize = 8;

/// A probe starts with at least this much room in its chunk, which is enough for any.
const SLACK_BYTES: i32 = 1024;

// Offsets into a thread's record. Other threads read its key, so that is far from the rest.
const KEY: i32 = 0;
const CURSOR: i32 = 128;
const LIMIT: i32 = 136;
const NUMBER: i32 = 144;
const RETURNS_BYTES: i32 = 152;
/// The page faults that its chunks cost, which aren't the program's.
const OWN_FAULTS: i32 = 160;
const ANSWER: i32 = 168;
const RETURNS: i32 = 320;

// Offsets into the state. It has a record of its own, whose chunk tells when the program started.
const FILE: i32 = 0;
const MAPPING: i32 = 8;
const USED: i32 = 16;
const THREADS: i32 = 24;
const FIRST_RECORD: usize = 4096;
const ZEROS: usize = 8192;
const RECORDS: usize = ZEROS + CHUNK_BYTES;

pub const STATE_BYTES: usize = RECORDS + (1 << (THREAD_BITS + RECORD_BITS));

const SYS_WRITE: i32 = 1;
const SYS_OPEN: i32 = 2;
const SYS_MMAP: i32 = 9;
const SYS_PWRITE: i32 = 18;
const SYS_MADVISE: i32 = 28;
const SYS_GETRUSAGE: i32 = 98;
const SYS_CLOCK_GETTIME: i32 = 228;
const SYS_EXIT_GROUP: i32 = 231;

/// `O_RDWR`, `O_CREAT`, `O_TRUNC` and `O_CLOEXEC`.
const OPEN_FLAGS: i32 = 0x8_0242;
const PROT_READ_WRITE: i32 = 3;
const MAP_SHARED: i32 = 1;
const MADV_NOHUGEPAGE: i32 = 15;
const MADV_POPULATE_WRITE: i32 = 23;
const CLOCK_MONOTONIC: i32 = 1;
const CLOCK_THREAD_CPUTIME: i32 = 3;
const RUSAGE_THREAD: i32 = 1;
const RUSAGE_MINOR_FAULTS: i32 = 64;

const SAVED: [Register; 4] = [RAX, RDX, RCX, RBX];

/// Where the return address is, above those.
const RETURN_ADDRESS: i32 = 32;

const ARGUMENTS: [Register; 6] = [RDI, RSI, RDX, RCX, R8, R9];

pub struct Recorder {
    /// The program's new entry.
    pub start: usize,
    find_record: usize,
}

impl Recorder {
    /// Writes what all probes share. `state` is the address of `STATE_BYTES` zeros.
    pub fn new(code: &mut Code, state: usize, entry: usize, path: &str, header: &[u8]) -> Self {
        let take_chunk = take_chunk(code, state, path);
        let find_record = find_record(code, state, take_chunk);
        let open = open(code, state, path, header);

        let start = code.routine();
        code.push(&[RDX]);
        code.call(open);
        code.set_address(RCX, state + FIRST_RECORD);
        code.call(take_chunk);
        code.pop(&[RDX]);
        code.jump(entry);
        Recorder { start, find_record }
    }

    /// Writes what runs in a function's place, and gives its address. A zone's action comes first.
    pub fn probe(&self, code: &mut Code, actions: &[Action], original: usize) -> usize {
        let kind = actions[0].kind;
        let pass = code.here();
        code.pop(&SAVED);
        code.jump(original);

        let start = code.routine();
        code.push(&SAVED);
        code.call(self.find_record);
        if !kind.spans_call() {
            record_all(code, actions, false);
            code.store(RCX, CURSOR, RBX);
            code.jump(pass);
            return start;
        }

        // The record keeps the return address, so that arguments on the stack stay where they are.
        code.load(RAX, RCX, RETURNS_BYTES);
        code.apply_number(CMP, RAX, RECORD_BYTES - RETURNS);
        code.jump_if(NOT_BELOW, pass);
        code.set_sum(RDX, RAX, 8);
        code.store(RCX, RETURNS_BYTES, RDX);
        code.apply(ADD, RAX, RCX);
        code.load(RDX, RSP, RETURN_ADDRESS);
        code.store(RAX, RETURNS, RDX);

        record_usage(code, kind);
        record_all(code, actions, false);
        code.store(RCX, CURSOR, RBX);
        code.pop(&SAVED);

        code.set_sum(RSP, RSP, 8);
        code.call(original);
        code.set_sum(RSP, RSP, -8);

        code.push(&SAVED);
        code.call(self.find_record);
        record_all(code, actions, true);
        record_usage(code, kind);
        record(code, Field::Ticks, RETURN_TAG, Source::Result);
        code.store(RCX, CURSOR, RBX);

        code.load(RAX, RCX, RETURNS_BYTES);
        code.apply_number(SUB, RAX, 8);
        code.store(RCX, RETURNS_BYTES, RAX);
        code.apply(ADD, RAX, RCX);
        code.load(RDX, RAX, RETURNS);
        code.store(RSP, RETURN_ADDRESS, RDX);
        code.pop(&SAVED);
        code.ret();
        start
    }
}

fn record_all(code: &mut Code, actions: &[Action], has_returned: bool) {
    for action in actions {
        if (action.source == Source::Result) == has_returned {
            let (first, second) = action.kind.fields();
            record(code, first, action.tag, action.source);
            if let Some(second) = second {
                record(code, second, action.tag, action.source.after(first.words()));
            }
        }
    }
}

fn record_usage(code: &mut Code, zone: Kind) {
    if zone.has_usage() {
        record(code, Field::Faults, USAGE_TAG, Source::Result);
        record(code, Field::Processor, USAGE_TAG, Source::Result);
    }
}

/// The tag is stored last, so the entry counts only once it is whole.
fn record(code: &mut Code, field: Field, tag: u16, source: Source) {
    match field {
        Field::Nothing => {}
        Field::Ticks => {
            code.read_ticks();
            code.apply_number(AND, RDX, 0xffff);
            code.store_32(RBX, 0, RAX);
            code.store_32(RBX, 4, RDX);
        }
        Field::Word => {
            fetch(code, RAX, source);
            code.shift_left(RAX, 16);
            code.shift_right(RAX, 16);
            code.store(RBX, 0, RAX);
        }
        Field::Text => copy_text(code, source),
        Field::Faults => {
            count_faults(code);
            code.store(RBX, 0, RAX);
        }
        Field::Processor => {
            ask(code, SYS_CLOCK_GETTIME, CLOCK_THREAD_CPUTIME);
            code.load(RAX, RCX, ANSWER);
            code.multiply(RAX, 1_000_000_000);
            code.load(RDX, RCX, ANSWER + 8);
            code.apply(ADD, RAX, RDX);
            code.store(RBX, 0, RAX);
        }
    }
    code.store_16(RBX, 6, tag);
    code.set_sum(RBX, RBX, 8);
    if field == Field::Text {
        code.apply(ADD, RBX, RDX);
    }
}

/// Leaves the bytes that it used in `rdx`.
fn copy_text(code: &mut Code, source: Source) {
    fetch(code, RAX, source);
    fetch(code, RDX, source.after(1));
    code.apply_number(CMP, RDX, MAX_TEXT_BYTES as i32);
    let fits = code.skip_if(BELOW);
    code.set(RDX, MAX_TEXT_BYTES as i32);
    code.land(fits);

    code.push(&[RSI, RDI, RCX]);
    code.copy(RSI, RAX);
    code.set_sum(RDI, RBX, 8);
    code.copy(RCX, RDX);
    code.copy_bytes();
    code.pop(&[RSI, RDI, RCX]);

    code.store(RBX, 0, RDX);
    code.apply_number(ADD, RDX, 7);
    code.apply_number(AND, RDX, -8);
}

/// Gets what a register held when the probe started.
fn fetch(code: &mut Code, to: Register, source: Source) {
    let from = match source {
        Source::Argument(word) => ARGUMENTS[word],
        Source::Result => RAX,
    };
    match SAVED.iter().position(|it| *it == from) {
        Some(index) => code.load(to, RSP, RETURN_ADDRESS - 8 - 8 * index as i32),
        None => code.copy(to, from),
    }
}

/// Puts the thread's page faults in `rax`, less `OWN_FAULTS`.
fn count_faults(code: &mut Code) {
    ask(code, SYS_GETRUSAGE, RUSAGE_THREAD);
    code.load(RAX, RCX, ANSWER + RUSAGE_MINOR_FAULTS);
    code.load(RDX, RCX, OWN_FAULTS);
    code.apply(SUB, RAX, RDX);
}

/// A pair of these adds the faults between them to `OWN_FAULTS`, which meanwhile has the program's.
fn set_faults_aside(code: &mut Code) {
    count_faults(code);
    code.store(RCX, OWN_FAULTS, RAX);
}

/// Makes a system call that writes to the record's `ANSWER`.
fn ask(code: &mut Code, call: i32, question: i32) {
    code.push(&[RSI, RDI, RCX, R11]);
    code.set(RDI, question);
    code.set_sum(RSI, RCX, ANSWER);
    code.system_call(call);
    code.pop(&[RSI, RDI, RCX, R11]);
}

/// Ends the program with an error.
fn fail(code: &mut Code, reason: &str) -> usize {
    let text = format!("error: the tracer {reason}\n");
    let message = code.here();
    code.raw(text.as_bytes());

    let start = code.routine();
    code.set(RDI, 2);
    code.set_address(RSI, message);
    code.set(RDX, text.len() as i32);
    code.system_call(SYS_WRITE);
    code.set(RDI, 1);
    code.system_call(SYS_EXIT_GROUP);
    start
}

/// Creates the file, writes its header, and maps all that it may grow to.
fn open(code: &mut Code, state: usize, path: &str, header: &[u8]) -> usize {
    let unwritable = fail(code, &format!("can't create {path}"));
    let unmapped = fail(code, &format!("can't map {path}"));
    let header_address = code.here();
    code.raw(header);
    let path_address = code.here();
    code.raw(path.as_bytes());
    code.raw(&[0]);

    // A thread touches only a page of the state, so a huge one would be wasted.
    let start = code.routine();
    code.set_address(RBX, state);
    code.copy(RDI, RBX);
    code.set(RSI, STATE_BYTES as i32);
    code.set(RDX, MADV_NOHUGEPAGE);
    code.system_call(SYS_MADVISE);

    code.set_address(RDI, path_address);
    code.set(RSI, OPEN_FLAGS);
    code.set(RDX, 0o644);
    code.system_call(SYS_OPEN);
    code.store(RBX, FILE, RAX);

    code.copy(RDI, RAX);
    code.set_address(RSI, header_address);
    code.set(RDX, header.len() as i32);
    code.system_call(SYS_WRITE);
    code.apply(CMP, RAX, RDX);
    code.jump_if(NOT_EQUAL, unwritable);
    code.store(RBX, USED, RDX);

    code.copy(R8, RDI);
    code.set(RDI, 0);
    code.set(RSI, 1);
    code.shift_left(RSI, MAX_TRACE_BITS);
    code.set(RDX, PROT_READ_WRITE);
    code.set(R10, MAP_SHARED);
    code.set(R9, 0);
    code.system_call(SYS_MMAP);
    code.apply_number(CMP, RAX, 0);
    code.jump_if(LESS, unmapped);
    code.store(RBX, MAPPING, RAX);
    code.ret();
    start
}

/// Moves the record in `rcx` to a new chunk of the file, and points `rbx` at its first entry.
fn take_chunk(code: &mut Code, state: usize, path: &str) -> usize {
    let too_long = fail(code, "has written all that a trace can hold");
    let unwritable = fail(code, &format!("can't add to {path}"));

    let start = code.routine();
    set_faults_aside(code);
    code.push(&[RSI, RDI, RCX, R10, R11]);
    code.set_address(RDX, state);
    code.set(R10, CHUNK_BYTES as i32);
    code.fetch_add(RDX, USED, R10);
    code.set_sum(RAX, R10, CHUNK_BYTES as i32);
    code.shift_right(RAX, MAX_TRACE_BITS);
    code.jump_if(NOT_EQUAL, too_long);
    code.load(RBX, RDX, MAPPING);
    code.apply(ADD, RBX, R10);

    code.load(RDI, RDX, FILE);
    code.set_address(RSI, state + ZEROS);
    code.set(RDX, CHUNK_BYTES as i32);
    code.system_call(SYS_PWRITE);
    code.apply(CMP, RAX, RDX);
    code.jump_if(NOT_EQUAL, unwritable);

    // This only saves a fault for each page, so it may fail.
    code.copy(RDI, RBX);
    code.copy(RSI, RDX);
    code.set(RDX, MADV_POPULATE_WRITE);
    code.system_call(SYS_MADVISE);

    code.set(RDI, CLOCK_MONOTONIC);
    code.set_sum(RSI, RBX, CHUNK_SECONDS as i32);
    code.system_call(SYS_CLOCK_GETTIME);
    code.read_ticks();
    code.shift_left(RDX, 32);
    code.apply(ADD, RAX, RDX);
    code.store(RBX, CHUNK_TICKS as i32, RAX);
    code.pop(&[RSI, RDI, RCX, R10, R11]);
    set_faults_aside(code);

    code.load(RAX, RCX, NUMBER);
    code.store(RBX, CHUNK_THREAD as i32, RAX);
    code.set_sum(RAX, RBX, CHUNK_BYTES as i32 - SLACK_BYTES);
    code.store(RCX, LIMIT, RAX);
    code.set_sum(RBX, RBX, CHUNK_ENTRIES as i32);
    code.store(RCX, CURSOR, RBX);
    code.ret();
    start
}

/// Sets `rcx` and `rbx` for a probe. A new thread claims the first free record from its hash on.
fn find_record(code: &mut Code, state: usize, take_chunk: usize) -> usize {
    let too_many = fail(code, "has seen too many threads");

    let start = code.routine();
    code.copy(RCX, R15);
    code.shift_right(RCX, 12);
    // The first 32 bits of the fraction of the root of 2.
    code.multiply(RCX, 0x6a09_e667);
    code.shift_right(RCX, 32 - THREAD_BITS - RECORD_BITS);

    let again = code.here();
    code.apply_number(AND, RCX, ((1 << THREAD_BITS) - 1) * RECORD_BYTES);
    code.set_address(RBX, state + RECORDS);
    code.apply(ADD, RCX, RBX);
    code.load(RAX, RCX, KEY);
    code.apply(CMP, RAX, R15);
    let is_not_ours = code.skip_if(NOT_EQUAL);
    code.load(RBX, RCX, CURSOR);
    code.load(RAX, RCX, LIMIT);
    code.apply(CMP, RBX, RAX);
    code.jump_if(NOT_BELOW, take_chunk);
    code.ret();

    code.land(is_not_ours);
    code.apply_number(CMP, RAX, 0);
    let is_taken = code.skip_if(NOT_EQUAL);
    code.compare_exchange(RCX, KEY, R15);
    let was_just_taken = code.skip_if(NOT_EQUAL);
    code.set(RAX, 1);
    code.set_address(RDX, state);
    code.fetch_add(RDX, THREADS, RAX);
    code.apply_number(ADD, RAX, 1);
    code.store(RCX, NUMBER, RAX);
    code.apply_number(CMP, RAX, 1 << THREAD_BITS);
    code.jump_if(NOT_BELOW, too_many);
    code.jump(take_chunk);

    code.land(is_taken);
    code.land(was_just_taken);
    code.apply(SUB, RCX, RBX);
    code.apply_number(ADD, RCX, RECORD_BYTES);
    code.jump(again);
    start
}
