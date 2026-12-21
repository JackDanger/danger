// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading the clock, sleeping and timing out.

use crate::build::*;
use interpreter::{Options, Outcome, Program};
use mir::{Intrinsic, Operand, Ty};

const EINTR: u128 = (1 << 64) - 4;

const EINVAL: u128 = (1 << 64) - 22;

fn time(f: &mut Code, seconds: u64, nanoseconds: u64) -> Operand {
    let time = f.map_pages(16);
    let rest = f.map_address(time, ADD, 8);
    f.store(time, U64, long(seconds));
    f.store(rest, U64, long(nanoseconds));
    time
}

fn returns_the_seconds(mut f: Code) -> Code {
    let read = time(&mut f, 0, 0);
    f.system_call("clock_gettime", &[constant(U32, 1), read]);
    let seconds = f.load(read, U64);
    f.returns(seconds);
    f
}

#[test]
#[unconfined]
fn a_sleep_lasts_as_long_as_asked() {
    let mut f = Code::new("main", U64);
    let asked = time(&mut f, 3600, 0);
    f.system_call("nanosleep", &[asked, asked]);
    gives(&link(vec![returns_the_seconds(f)]), 3600);
}

#[test]
#[unconfined]
fn a_lone_wait_times_out_at_its_deadline() {
    let mut f = Code::new("main", U64);
    let word = time(&mut f, 0, 0);
    f.intrinsic(
        Ty::Unit,
        Intrinsic::Wait,
        &[word, constant(U32, 0), long(5_000_000_000)],
    );
    gives(&link(vec![returns_the_seconds(f)]), 5);
}

/// The child sets a flag after it has slept for two seconds, and `main` waits for that.
#[test]
#[unconfined]
fn nothing_wakes_a_sleeping_thread() {
    let mut f = Code::new("main", U64);
    let flag = f.map_pages(16);
    f.spawn("child", flag);
    f.await_flag(flag);

    let mut child = Code::new("child", Ty::Unit);
    let flag = child.parameter(Ty::RawPointer);
    let asked = time(&mut child, 2, 0);
    child.system_call("nanosleep", &[asked, asked]);
    child.intrinsic(
        Ty::Unit,
        Intrinsic::AtomicStore(mir::Ordering::AcquireRelease, U32),
        &[flag, constant(U32, 1)],
    );
    child.intrinsic(Ty::Unit, Intrinsic::Wake, &[flag, constant(U32, 1)]);
    child.returns(UNIT);

    let program = link(vec![returns_the_seconds(f), child]);
    assert_eq!(
        outcomes(&program, Options::new(), 200),
        [Outcome::Returned(2)]
    );
}

fn answer_to_sleep(nanoseconds: u64) -> Program {
    let mut f = Code::new("main", Ty::Isize);
    let asked = time(&mut f, 0, nanoseconds);
    let answer = f.system_call("nanosleep", &[asked, asked]);
    f.returns(answer);
    link(vec![f])
}

#[test]
#[unconfined]
fn a_time_has_less_than_a_second_of_nanoseconds() {
    gives(&answer_to_sleep(999_999_999), 0);
    gives(&answer_to_sleep(1_000_000_000), EINVAL);
}

#[test]
#[unconfined]
fn only_an_unreliable_platform_interrupts() {
    let mut options = Options::new();
    options.is_unreliable = true;
    let found = outcomes(&answer_to_sleep(1), options, 200);
    assert!(found.contains(&Outcome::Returned(EINTR)));
}
