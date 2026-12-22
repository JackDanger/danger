//! Makes a raw call with each kind of parameter, and claims nothing about them.

use std::os::linux;

const WORKING_DIRECTORY: u32 = 0xffff_ff9c;
const O_NOCTTY: u32 = 0x100;
const CLOCK_MONOTONIC: u32 = 1;
const TIMER_ABSTIME: u32 = 1;

#[unconfined]
#[never_panics]
fn main() -> u8 {
    let mut status = [0; 144];
    let mut input = [0; 4];

    if linux::open(b"none\0", O_NOCTTY, 0) >= 0 {
        return 1;
    }
    if linux::openat(WORKING_DIRECTORY, b"none\0", O_NOCTTY, 0) >= 0 {
        return 2;
    }
    if linux::renameat2(WORKING_DIRECTORY, b"none\0", WORKING_DIRECTORY, b"other\0", 0) >= 0 {
        return 3;
    }
    if linux::fstat(1, &mut status) != 0 || status[25] == 0 {
        return 4;
    }
    if linux::read(0, &mut input) != 0 {
        return 5;
    }
    if linux::write(1, b"hi\n") != 3 {
        return 6;
    }
    if unsafe { linux::close(0) } != 0 || unsafe { linux::close(0) } != -9 {
        return 7;
    }
    if linux::nanosleep(Some(&[0; 16]), Some(&mut [0; 16])) != 0 {
        return 8;
    }
    if linux::readlink(b"none\0", &mut [0; 32], 32) >= 0 {
        return 9;
    }
    if unsafe { linux::dup2(1, 9) } != 9 {
        return 10;
    }

    // Whether descriptor 9 can be written.
    let mut entry = [9, 0, 0, 0, 4, 0, 0, 0];
    if linux::poll(&mut entry, 1, 0) != 1 || entry[6] != 4 {
        return 11;
    }

    // Null pointers. Linux answers the second with EFAULT.
    if linux::clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, Some(&[0; 16]), None) != 0 {
        return 12;
    }
    if linux::nanosleep(None, None) != -14 {
        return 13;
    }
    if linux::sched_getattr(0, None, 0, 0) >= 0 {
        return 14;
    }

    // The first thread's id is the process's.
    if linux::getpid() <= 0 || linux::getpid() != linux::gettid() || std::process::id() == 0 {
        return 15;
    }
    linux::exit_group(42)
}
