//! Makes the raw calls whose parameters are unusual. A sandbox or an older kernel may refuse some.

#![never_panics]

use std::os::linux;

const WORKING_DIRECTORY: u32 = 0xffff_ff9c;
const F_DUPFD: u32 = 0;
const NO_QUEUE: u32 = 0xffff_ffff;
const IPC_NOWAIT: u32 = 0x800;

/// `EPERM`, `ENOSYS` or `EOPNOTSUPP`.
fn is_refusal(answer: isize) -> bool {
    answer == -1 || answer == -38 || answer == -95
}

/// It reads from the first descriptor what is written to the second.
#[unconfined]
fn make_pipe(from: u32, to: u32) {
    let mut ends = [0; 8];
    linux::pipe(&mut ends);
    linux::fcntl_dupfd(ends[0] as u32, F_DUPFD, from);
    linux::fcntl_dupfd(ends[4] as u32, F_DUPFD, to);
}

#[unconfined]
fn moves_between_pipes() -> bool {
    make_pipe(40, 41);
    make_pipe(42, 43);
    linux::write(41, b"hi") == 2 && linux::tee(40, 43, 9, 0) == 2 && linux::splice(40, None, 43, None, 9, 0) == 2
}

/// Of descriptors 40 and 42, only 42 has anything to read.
#[unconfined]
fn finds_the_full_pipe() -> bool {
    let mut first = [0; 128];
    first[5] = 0b101;
    let mut second = first;
    linux::select(1024, &mut first, &mut [0; 128], &mut [0; 128], Some(&mut [0; 16])) == 1
        && linux::pselect6(1024, &mut second, &mut [0; 128], &mut [0; 128], None, 0) == 1
        && first[5] == 0b100
        && second[5] == 0b100
}

#[unconfined]
fn marks_a_range() -> bool {
    linux::close_range_cloexec(40, 41, 4) == 0 && linux::fcntl_getfd(41, 1) == 1 && linux::fcntl_getfd(42, 1) == 0
}

#[unconfined]
fn tells_the_time() -> bool {
    let mut time = [0; 16];
    linux::gettimeofday(&mut time, &mut [0; 8]) == 0 && time[3] != 0
}

#[unconfined]
fn finds_no_file() -> bool {
    let only_no_terminal = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let opened = linux::openat2(WORKING_DIRECTORY, b"none\0", &only_no_terminal, 24);

    let mut handle = [0; 128];
    handle[0] = 120;
    let named = linux::name_to_handle_at(WORKING_DIRECTORY, b"none\0", &mut handle, &mut [0; 4], 0, 128);
    (opened == -2 || is_refusal(opened)) && (named == -2 || is_refusal(named))
}

/// No mount has the number 0.
#[unconfined]
fn finds_no_mount() -> bool {
    let mut question = [0; 128];
    question[0] = 128;
    linux::statmount(&question, &mut [0; 512], 512, 0, 128) < 0
        && linux::listmount(&question, &mut [0; 16], 2, 0, 128) < 0
}

#[unconfined]
fn finds_no_queue() -> bool {
    let mut message = [1, 0, 0, 0, 0, 0, 0, 0, 7, 7];
    linux::msgsnd(NO_QUEUE, &message, 2, IPC_NOWAIT) < 0 && linux::msgrcv(NO_QUEUE, &mut message, 2, 0, IPC_NOWAIT) < 0
}

/// It names another process, and an attribute that doesn't exist.
#[unconfined]
fn changes_no_rights() -> bool {
    let header = [0x22, 0x05, 0x08, 0x20, 0xff, 0xff, 0xff, 0x7f];
    linux::capset(&header, &[0; 24]) < 0
        && linux::lsm_get_self_attr(0, &mut [0; 128], &mut [128, 0, 0, 0], 0, 128) < 0
}

#[unconfined]
#[never_panics]
fn main() -> u8 {
    if !moves_between_pipes() {
        1
    } else if !finds_the_full_pipe() {
        2
    } else if !marks_a_range() {
        3
    } else if !tells_the_time() {
        4
    } else if !finds_no_file() {
        5
    } else if !finds_no_mount() {
        6
    } else if !finds_no_queue() {
        7
    } else if !changes_no_rights() {
        8
    } else {
        42
    }
}
