// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Results of 17 to 57 bytes from C's functions, and to C from ours.

#[repr(C)]
#[derive(Clone, Copy)]
struct Bytes<const SIZE: usize>([u8; SIZE]);

#[repr(C)]
#[derive(Clone, Copy)]
struct Mixed {
    a: f64,
    b: f32,
    c: f32,
    d: i64,
    e: f64,
}

type Make<const SIZE: usize> = extern "C" fn(u8, i32, i32, i32, i32, i32, u64) -> Bytes<SIZE>;

type Call<const SIZE: usize> = extern "C" fn(Make<SIZE>) -> bool;

unsafe extern "C" {
    safe fn make_17(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<17>;
    safe fn call_17(make: Make<17>) -> bool;
    safe fn call_on_new_thread_17(make: Make<17>) -> bool;

    safe fn make_21(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<21>;
    safe fn call_21(make: Make<21>) -> bool;
    safe fn call_on_new_thread_21(make: Make<21>) -> bool;

    safe fn make_24(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<24>;
    safe fn call_24(make: Make<24>) -> bool;
    safe fn call_on_new_thread_24(make: Make<24>) -> bool;

    safe fn make_33(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<33>;
    safe fn call_33(make: Make<33>) -> bool;
    safe fn call_on_new_thread_33(make: Make<33>) -> bool;

    safe fn make_40(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<40>;
    safe fn call_40(make: Make<40>) -> bool;
    safe fn call_on_new_thread_40(make: Make<40>) -> bool;

    safe fn make_49(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<49>;
    safe fn call_49(make: Make<49>) -> bool;
    safe fn call_on_new_thread_49(make: Make<49>) -> bool;

    safe fn make_56(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<56>;
    safe fn call_56(make: Make<56>) -> bool;
    safe fn call_on_new_thread_56(make: Make<56>) -> bool;

    safe fn make_57(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<57>;
    safe fn call_57(make: Make<57>) -> bool;
    safe fn call_on_new_thread_57(make: Make<57>) -> bool;

    safe fn mixed(by: f64) -> Mixed;
    safe fn sum_mixed(make: extern "C" fn(f64) -> Mixed) -> f64;
    safe fn sum_exported() -> f64;
}

fn made<const SIZE: usize>(first: u8, e: i32, step: u64) -> Bytes<SIZE> {
    let mut bytes = [0; SIZE];
    for index in 0..SIZE {
        bytes[index] = (first as u64 + index as u64 * step + e as u64) as u8;
    }
    Bytes(bytes)
}

extern "C" fn ours_17(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<17> {
    made(first, e, step)
}

extern "C" fn ours_21(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<21> {
    made(first, e, step)
}

extern "C" fn ours_24(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<24> {
    made(first, e, step)
}

extern "C" fn ours_33(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<33> {
    made(first, e, step)
}

extern "C" fn ours_40(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<40> {
    made(first, e, step)
}

extern "C" fn ours_49(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<49> {
    made(first, e, step)
}

extern "C" fn ours_56(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<56> {
    made(first, e, step)
}

extern "C" fn ours_57(first: u8, _: i32, _: i32, _: i32, _: i32, e: i32, step: u64) -> Bytes<57> {
    made(first, e, step)
}

#[unsafe(no_mangle)]
extern "C" fn exported(by: f64) -> Mixed {
    let theirs = mixed(by);
    Mixed { d: -5, ..theirs }
}

/// `got` came from a direct call of C, and from calls through pointers to C's function and to ours.
fn check<const SIZE: usize>(
    got: [Bytes<SIZE>; 3],
    ours: Make<SIZE>,
    calls: [Call<SIZE>; 2],
) {
    let wanted = made::<SIZE>(3, 1, 5).0;
    for bytes in got {
        assert!(bytes.0 == wanted);
    }
    for call in calls {
        assert!(call(ours));
    }
}

fn main() {
    let calls: [Call<17>; 2] = [call_17, call_on_new_thread_17];
    let (theirs, ours): (Make<17>, Make<17>) = (make_17, ours_17);
    let direct = make_17(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<21>; 2] = [call_21, call_on_new_thread_21];
    let (theirs, ours): (Make<21>, Make<21>) = (make_21, ours_21);
    let direct = make_21(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<24>; 2] = [call_24, call_on_new_thread_24];
    let (theirs, ours): (Make<24>, Make<24>) = (make_24, ours_24);
    let direct = make_24(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<33>; 2] = [call_33, call_on_new_thread_33];
    let (theirs, ours): (Make<33>, Make<33>) = (make_33, ours_33);
    let direct = make_33(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<40>; 2] = [call_40, call_on_new_thread_40];
    let (theirs, ours): (Make<40>, Make<40>) = (make_40, ours_40);
    let direct = make_40(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<49>; 2] = [call_49, call_on_new_thread_49];
    let (theirs, ours): (Make<49>, Make<49>) = (make_49, ours_49);
    let direct = make_49(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<56>; 2] = [call_56, call_on_new_thread_56];
    let (theirs, ours): (Make<56>, Make<56>) = (make_56, ours_56);
    let direct = make_56(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);
    let calls: [Call<57>; 2] = [call_57, call_on_new_thread_57];
    let (theirs, ours): (Make<57>, Make<57>) = (make_57, ours_57);
    let direct = make_57(3, 0, 0, 0, 0, 1, 5);
    let pointed = (theirs(3, 0, 0, 0, 0, 1, 5), ours(3, 0, 0, 0, 0, 1, 5));
    check([direct, pointed.0, pointed.1], ours, calls);

    let it = mixed(2.0);
    assert!(it.a == 2.0 && it.b == 4.0 && it.c == 6.0 && it.d == -4 && it.e == 10.0);
    assert!(sum_mixed(mixed) == 12.5 && sum_mixed(exported) == 11.5 && sum_exported() == 11.5);
}
