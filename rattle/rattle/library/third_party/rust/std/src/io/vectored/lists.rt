// Modified by Anthropic, 2026-12-14

//! `read_vectored` and `write_vectored` for a stream that makes no such system call.

use core::slice::words::rfind_byte;
use crate::io::{IoSlice, IoSliceMut};

/// The first buffer that isn't empty, or else an empty one.
pub(crate) fn first_filled<'a>(buffers: &'a [IoSlice<'_>]) -> &'a [u8] {
    for buffer in buffers {
        if buffer.len() > 0 {
            return buffer;
        }
    }
    core::slice::empty()
}

pub(crate) fn first_with_room<'a>(buffers: &'a mut [IoSliceMut<'_>]) -> &'a mut [u8] {
    for buffer in buffers {
        if buffer.len() > 0 {
            return buffer;
        }
    }
    core::slice::empty_mut()
}

/// The buffers may overlap, so the true sum needn't fit.
pub(crate) fn total_size(buffers: &[IoSlice<'_>]) -> usize {
    let mut total: usize = 0;
    for buffer in buffers {
        total = total.saturating_add(buffer.len());
    }
    total
}

pub(crate) fn total_room(buffers: &[IoSliceMut<'_>]) -> usize {
    let mut total: usize = 0;
    for buffer in buffers {
        total = total.saturating_add(buffer.len());
    }
    total
}

/// Splits the list after the last buffer that has a line's end.
pub(crate) fn split_after_lines<'a, 'b>(
    buffers: &'a [IoSlice<'b>],
) -> (&'a [IoSlice<'b>], &'a [IoSlice<'b>]) {
    let mut end = buffers.len();
    while end > 0 && rfind_byte(b'\n', &buffers[end - 1]).is_none() {
        end -= 1;
    }
    buffers.split_at(end)
}

// These two are macros, since a total method can't pass its own impl to a function.

/// Fills the buffers in turn, until one is left short. It is for a reader that neither waits nor fails.
macro_rules! read_each {
    ($reader:ident, $buffers:ident) => {{
        let mut total: usize = 0;
        for buffer in $buffers {
            let count = Read::read($reader, buffer)?;
            total = total.saturating_add(count);
            if count < buffer.len() {
                break;
            }
        }
        Ok(total)
    }};
}

/// Writes the buffers in turn, until one is left short. Like `writev`, it drops an error that follows some
/// bytes, so it isn't for an author's writer, which may report one only once. It has no `return`, since
/// its caller may have a lock to release.
macro_rules! write_each {
    ($writer:ident, $buffers:ident) => {
        'writing: {
            let mut total: usize = 0;
            for buffer in $buffers {
                let count = match Write::write($writer, buffer) {
                    Ok(count) => count,
                    Err(error) if total == 0 => break 'writing Err(error),
                    Err(_) => break,
                };
                total = total.saturating_add(count);
                if count < buffer.len() {
                    break;
                }
            }
            Ok(total)
        }
    };
}

pub(crate) use {read_each, write_each};
