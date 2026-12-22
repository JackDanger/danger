// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every outcome of a few accesses by a few threads.

use crate::build::*;
use Line::*;
use interpreter::{Fault, Options, Outcome, Program};
use mir::Ordering::{AcquireRelease, SeqCst};
use mir::{BinaryOp, Intrinsic, Mode, Operand, Ordering, Rvalue, Ty};

// The offsets of `u32`s in a shared page.
const X: u64 = 0;

const Y: u64 = 4;

const FLAGS: u64 = 256;

const DIGITS: u64 = 512;

const RACE: Outcome = Outcome::Faulted(Fault::DataRace);

#[derive(Clone, Copy)]
enum Line {
    Read(u64),
    Write(u64, u64),
    Load(Ordering, u64),
    Store(Ordering, u64, u64),
    StoreByte(u64),
    Swap(Ordering, u64, u64),
    CompareExchange(Ordering, u64, u64, u64),
    Increment(u64),
    Fence,
    /// Sleeps if the word is zero.
    Wait(u64),
    Wake(u64),
    WakeAll(u64),
    /// Reads from the empty standard input, which counts as a write.
    Receive(u64),
    /// The thread's other lines run only if its last read gave this.
    If(u64),
}

/// Writes one thread, which records a digit for each of its reads.
#[derive(Drop)]
struct Writer {
    f: Code,
    page: Operand,
    last_read: Operand,
    next_digit: u64,
}

fn word(number: u64) -> Operand {
    constant(U32, number)
}

fn flag(thread: usize) -> u64 {
    FLAGS.saturating_add((thread as u64).saturating_mul(4))
}

impl Writer {
    fn cell(&mut self, offset: u64) -> Operand {
        self.f.map_address(self.page, ADD, offset)
    }

    fn on_cell(&mut self, ty: Ty, name: Intrinsic<'_>, offset: u64, rest: &[Operand]) -> Operand {
        let mut operands = vec![self.cell(offset)];
        operands.extend_from_slice(rest);
        self.f.intrinsic(ty, name, &operands)
    }

    fn perform(&mut self, name: Intrinsic<'_>, offset: u64, rest: &[Operand]) {
        self.on_cell(Ty::Unit, name, offset, rest);
    }

    fn observe(&mut self, name: Intrinsic<'_>, offset: u64, rest: &[Operand]) {
        let number = self.on_cell(U32, name, offset, rest);
        self.record(number);
    }

    fn read(&mut self, offset: u64) -> Operand {
        let pointer = self.cell(offset);
        self.f.load(pointer, U32)
    }

    fn write(&mut self, offset: u64, source: Operand) {
        let pointer = self.cell(offset);
        self.f.store(pointer, U32, source);
    }

    fn record(&mut self, number: Operand) {
        self.write(self.next_digit, number);
        self.next_digit = self.next_digit.saturating_add(4);
        self.last_read = number;
    }

    fn line(&mut self, line: Line) {
        match line {
            Read(at) => {
                let number = self.read(at);
                self.record(number);
            }
            Write(at, new) => self.write(at, word(new)),
            Load(order, at) => self.observe(Intrinsic::AtomicLoad(order, U32), at, &[]),
            Store(order, at, new) => {
                self.perform(Intrinsic::AtomicStore(order, U32), at, &[word(new)])
            }
            StoreByte(at) => self.perform(
                Intrinsic::AtomicStore(AcquireRelease, U8),
                at,
                &[constant(U8, 1)],
            ),
            Swap(order, at, new) => self.observe(Intrinsic::Swap(order, U32), at, &[word(new)]),
            CompareExchange(order, at, old, new) => self.observe(
                Intrinsic::CompareExchange(order, U32),
                at,
                &[word(old), word(new)],
            ),
            Increment(at) => self.observe(
                Intrinsic::Fetch(BinaryOp::Add(Mode::Wrapping), AcquireRelease, U32),
                at,
                &[word(1)],
            ),
            Fence => {
                self.f.intrinsic(Ty::Unit, Intrinsic::Fence, &[]);
            }
            Wait(at) => self.perform(Intrinsic::Wait, at, &[word(0)]),
            Wake(at) => self.perform(Intrinsic::Wake, at, &[word(1)]),
            WakeAll(at) => self.perform(Intrinsic::Wake, at, &[]),
            Receive(at) => {
                let buffer = self.cell(at);
                self.f.system_call("read", &[long(0), buffer, long(4)]);
            }
            If(number) => self.f.begin(Scope::IfEqual(self.last_read, number)),
        }
    }

    fn lines(&mut self, lines: &[Line]) {
        for line in lines {
            self.line(*line);
        }
        self.f.end_all();
    }

    fn set_flag(&mut self, flag: u64) {
        self.lines(&[Store(AcquireRelease, flag, 1), Wake(flag)]);
    }

    fn await_flag(&mut self, flag: u64) {
        let pointer = self.cell(flag);
        self.f.await_flag(pointer);
    }

    fn return_digits(&mut self) {
        let mut total = long(0);
        for offset in (DIGITS..self.next_digit).step_by(4) {
            let read = self.read(offset);
            let digit = self.f.bind(U64, Rvalue::Cast(U32, U64, read));
            let shifted = self.f.binary(MUL, total, long(10));
            total = self.f.binary(ADD, shifted, digit);
        }
        self.f.returns(total);
    }

    /// Spawns a thread, and gives its function.
    fn spawn(&mut self, thread: usize, lines: &[Line]) -> Code {
        let name = format!("thread_{thread}");
        self.f.spawn(&name, self.page);

        let mut f = Code::new(&name, Ty::Unit);
        let page = f.parameter(Ty::RawPointer);
        let mut child = Writer {
            f,
            page,
            last_read: UNIT,
            next_digit: self.next_digit,
        };
        child.lines(lines);
        child.set_flag(flag(thread));
        child.f.returns(UNIT);

        self.next_digit = child.next_digit;
        child.f
    }
}

/// `main` spawns and joins the threads, and then runs its own lines. It returns what was read as
/// decimal digits, in the order that the lines are listed.
fn litmus(threads: &[&[Line]], afterwards: &[Line]) -> Program {
    let mut f = Code::new("main", U64);
    let page = f.map_pages(4096);
    let mut main = Writer {
        f,
        page,
        last_read: UNIT,
        next_digit: DIGITS,
    };

    let mut functions = Vec::new();
    for (thread, lines) in threads.iter().enumerate() {
        functions.push(main.spawn(thread, lines));
    }
    for thread in 0..threads.len() {
        main.await_flag(flag(thread));
    }
    main.lines(afterwards);
    main.return_digits();

    functions.push(main.f);
    link(functions)
}

#[unconfined]
fn reads(threads: &[&[Line]], afterwards: &[Line], digits: &[u128]) {
    let expected: Vec<Outcome> = digits
        .iter()
        .map(|number| Outcome::Returned(*number))
        .collect();
    ends(&litmus(threads, afterwards), &expected);
}

#[unconfined]
fn race(first: Line, second: Line) {
    ends(&litmus(&[&[first], &[second]], &[]), &[RACE]);
}

#[test]
#[unconfined]
fn conflicting_accesses_race() {
    let store = Store(AcquireRelease, X, 1);
    race(Write(X, 1), Write(X, 1));
    race(Write(X, 1), Read(X));
    race(Write(X, 1), Wait(X));
    race(Receive(X), Read(X));
    race(store, Read(X));
    race(store, StoreByte(X));
}

#[test]
#[unconfined]
fn others_do_not() {
    let store = Store(AcquireRelease, X, 1);
    reads(&[&[Read(X)], &[Read(X)]], &[Write(X, 1)], &[00]);
    reads(&[&[store], &[store]], &[Read(X)], &[1]);
    reads(
        &[&[Write(X, 1)], &[Write(Y, 2)]],
        &[Read(X), Read(Y)],
        &[12],
    );
}

/// The later accesses conflict with less than the write does, so they can't stand in for it.
#[test]
#[unconfined]
fn a_write_outlives_weaker_accesses() {
    let (load, store) = (Load(AcquireRelease, X), Store(AcquireRelease, X, 1));
    ends(
        &litmus(&[&[Write(X, 1), Read(X)], &[Read(X)]], &[]),
        &[RACE],
    );
    ends(
        &litmus(&[&[Write(X, 1), store, load], &[store]], &[]),
        &[RACE],
    );
}

/// Nor can a read stand in for one that it hasn't seen, or a write for one to other bytes.
#[test]
#[unconfined]
fn only_covered_accesses_are_forgotten() {
    ends(
        &litmus(&[&[Read(X)], &[Read(X), Write(X, 1)]], &[]),
        &[RACE],
    );
    ends(
        &litmus(&[&[Write(X, 1), Write(Y, 1)], &[Read(X)]], &[]),
        &[RACE],
    );
}

#[test]
#[unconfined]
fn message_passing() {
    let (release, acquire) = (Store(AcquireRelease, Y, 1), Load(AcquireRelease, Y));
    reads(
        &[&[Write(X, 7), release], &[acquire, If(1), Read(X)]],
        &[],
        &[00, 17],
    );
    reads(
        &[
            &[Store(AcquireRelease, X, 7), release],
            &[acquire, Load(AcquireRelease, X)],
        ],
        &[],
        &[00, 07, 17],
    );
}

#[test]
#[unconfined]
fn both_increments_count() {
    reads(&[&[Increment(X)], &[Increment(X)]], &[Read(X)], &[012, 102]);
}

/// Whoever takes the lock reads the word plainly. The loser can't write, so it can't race with that.
#[test]
#[unconfined]
fn one_thread_takes_a_lock() {
    let attempt = [CompareExchange(AcquireRelease, X, 0, 1), If(0), Read(X)];
    reads(&[&attempt, &attempt], &[], &[0110, 1001]);
}

#[unconfined]
fn store_buffering(order: Ordering, digits: &[u128]) {
    reads(
        &[
            &[Store(order, X, 1), Load(order, Y)],
            &[Store(order, Y, 1), Load(order, X)],
        ],
        &[],
        digits,
    );
}

#[test]
#[unconfined]
fn only_weak_stores_are_buffered() {
    store_buffering(AcquireRelease, &[00, 01, 10, 11]);
    store_buffering(SeqCst, &[01, 10, 11]);
}

#[test]
#[unconfined]
fn fences_flush_them() {
    let first = [Store(AcquireRelease, X, 1), Fence, Load(AcquireRelease, Y)];
    let second = [Store(AcquireRelease, Y, 1), Fence, Load(AcquireRelease, X)];
    reads(&[&first, &second], &[], &[01, 10, 11]);
}

#[unconfined]
fn buffering_by_updates(order: Ordering, digits: &[u128]) {
    let first = [Swap(order, X, 1), CompareExchange(order, Y, 9, 9)];
    let second = [Swap(order, Y, 1), CompareExchange(order, X, 9, 9)];
    reads(&[&first, &second], &[], digits);
}

#[test]
#[unconfined]
fn a_failed_exchange_is_just_a_load() {
    buffering_by_updates(AcquireRelease, &[0000, 0001, 0100, 0101]);
    buffering_by_updates(SeqCst, &[0001, 0100, 0101]);
}

#[unconfined]
fn crossed_writes(order: Ordering, digits: &[u128]) {
    let first = [Store(order, X, 1), Store(order, Y, 2)];
    let second = [Store(order, Y, 1), Store(order, X, 2)];
    reads(&[&first, &second], &[Read(X), Read(Y)], digits);
}

#[test]
#[unconfined]
fn both_first_writes_may_win() {
    crossed_writes(AcquireRelease, &[11, 12, 21, 22]);
    crossed_writes(SeqCst, &[12, 21, 22]);
}

#[unconfined]
fn may_read(threads: &[&[Line]], digits: u128) -> bool {
    outcomes(&litmus(threads, &[]), Options::new(), 5000).contains(&Outcome::Returned(digits))
}

#[unconfined]
fn readers_disagree(order: Ordering) -> bool {
    let (x, y) = (Load(order, X), Load(order, Y));
    may_read(
        &[
            &[Store(order, X, 1)],
            &[Store(order, Y, 1)],
            &[x, y],
            &[y, x],
        ],
        1010,
    )
}

#[test]
#[unconfined]
fn only_weak_readers_disagree() {
    assert!(readers_disagree(AcquireRelease));
    assert!(!readers_disagree(SeqCst));
}

/// With one release store among `SeqCst` accesses, the machine allows this and C++20 doesn't.
#[test]
#[unconfined]
fn mixing_is_weaker() {
    let (x, y) = (Load(SeqCst, X), Load(SeqCst, Y));
    assert!(may_read(
        &[
            &[Store(AcquireRelease, X, 1)],
            &[x, y],
            &[Store(SeqCst, Y, 1), x]
        ],
        100
    ));
}

/// `asleep.store(1); wait(word, 0)  ||  word.store(1); if asleep.load() == 1 { wake(word, 1) }`
fn handshake(order: Ordering) -> Program {
    litmus(
        &[
            &[Store(order, Y, 1), Wait(X)],
            &[Store(order, X, 1), Load(order, Y), If(1), Wake(X)],
        ],
        &[],
    )
}

#[test]
#[unconfined]
fn only_seq_cst_always_wakes() {
    let (missed, woken) = (Outcome::Returned(0), Outcome::Returned(1));
    ends(&handshake(SeqCst), &[missed, woken]);
    ends(
        &handshake(AcquireRelease),
        &[missed, woken, Outcome::Deadlocked],
    );
}

#[test]
#[unconfined]
fn a_wait_may_miss_a_store_but_not_a_wake() {
    let store = Store(AcquireRelease, X, 1);
    ends(
        &litmus(&[&[Wait(X)], &[store]], &[]),
        &[Outcome::Returned(0), Outcome::Deadlocked],
    );
    gives(&litmus(&[&[Wait(X)], &[store, Wake(X)]], &[]), 0);
}

#[test]
#[unconfined]
fn a_wake_takes_its_count() {
    let (wait, store) = ([Wait(X)], Store(AcquireRelease, X, 1));
    ends(
        &litmus(&[&wait, &wait, &[store, Wake(X)]], &[]),
        &[Outcome::Returned(0), Outcome::Deadlocked],
    );
    gives(&litmus(&[&wait, &wait, &[store, Wake(X), Wake(X)]], &[]), 0);
    gives(&litmus(&[&wait, &wait, &[store, WakeAll(X)]], &[]), 0);
}

/// Nothing wakes the first thread, but the second gives it time.
#[test]
#[unconfined]
fn a_sleeper_may_wake_for_no_reason() {
    ends(
        &litmus(&[&[Wait(X)], &[Fence; 100]], &[]),
        &[Outcome::Returned(0), Outcome::Deadlocked],
    );
}
