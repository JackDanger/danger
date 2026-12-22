// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::marker::Owns;
use crate::intrinsics;
use crate::io::{self, Errno, decode};

/// Standard output, as a session of its own. So each thread that has one can print, in any order.
/// This is for a program that claims what it prints. Any other uses `Stdout`.
pub struct StdoutSession {}

unsafe impl<level l> Owns for StdoutSession logic l {
    ghost allows: { specs.fs.Ends → specs.fs.Model → Type l };

    ghost Value = { specs.fs.Session };
    ghost decode = { specs.owning_files.decode_stream };
    ghost definition = { specs.owning_files.stream_definition StdoutSession-ghosts.allows };
}

/// This makes no system call, but it counts among the caller's own, to number the session.
pub fn stdout_session() -> StdoutSession
    requires io { specs.fs.MayOpen StdoutSession-ghosts.allows this-call.ends io.old specs.fs.IsStart }
    always io { specs.fs.Follows StdoutSession-ghosts.allows io.log }
    ensures io { specs.fs.Starts this-call.ends io.old io.new result }
{
    StdoutSession {}
}

impl StdoutSession {
    /// Writes the start of the bytes, and returns how many that was.
    #[partial]
    pub fn write(&mut self, bytes: &[u8]) -> io::Result<usize>
        requires not_empty { 0 < length bytes.now }
        requires allowed { specs.fs.MayDo StdoutSession-ghosts.allows self.old (specs.fs.IsWrite 1 bytes.now) }
        ensures {
            (call : specs.io.Exchange)
            × specs.fs.IsWrite 1 bytes.now call
            × specs.fs.Added self.old call self.new
            × (result ≡ specs.io.decode Ok Err call.result)
        }
        panics_only_if { ⊥ }
    {
        io::described(self.call_write(bytes))
    }

    #[partial]
    fn call_write(&mut self, bytes: &[u8]) -> Result<usize, Errno>
        requires not_empty { 0 < length bytes.now }
        requires allowed { specs.fs.MayDo StdoutSession-ghosts.allows self.old (specs.fs.IsWrite 1 bytes.now) }
        ensures {
            (call : specs.io.Exchange)
            × specs.fs.IsWrite 1 bytes.now call
            × specs.fs.Added self.old call self.new
            × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) call.result)
        }
        panics_only_if { ⊥ }
    {
        let len = bytes.len();
        let start = io::start_for(bytes.as_ptr(), len);
        decode(unsafe { intrinsics::write(1, start, len) })
    }

    /// Gives the session up, with no system call. Unlike a drop, this says that it made no other call.
    pub fn end(self)
        ensures { specs.fs.HasEnded self }
    {
        intrinsics::forget(self);
    }
}

impl Drop for StdoutSession {
    fn drop(&mut self);
}

/// Standard input, as a session of its own. It has no buffer, so it doesn't see what `Stdin` has read ahead.
/// This is for a program that claims what it reads. Any other uses `Stdin`.
pub struct StdinSession {}

unsafe impl<level l> Owns for StdinSession logic l {
    ghost allows: { specs.fs.Ends → specs.fs.Model → Type l };

    ghost Value = { specs.fs.Session };
    ghost decode = { specs.owning_files.decode_stream };
    ghost definition = { specs.owning_files.stream_definition StdinSession-ghosts.allows };
}

/// This makes no system call, but it counts among the caller's own, to number the session.
pub fn stdin_session() -> StdinSession
    requires io { specs.fs.MayOpen StdinSession-ghosts.allows this-call.ends io.old specs.fs.IsStart }
    always io { specs.fs.Follows StdinSession-ghosts.allows io.log }
    ensures io { specs.fs.Starts this-call.ends io.old io.new result }
{
    StdinSession {}
}

impl StdinSession {
    /// Fills the start of the buffer, and returns how many bytes that was. 0 means the input's end.
    #[partial]
    pub fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize>
        requires not_empty { 0 < length buffer.old }
        requires allowed { specs.fs.MayDo StdinSession-ghosts.allows self.old (specs.fs.IsRead 0 (length buffer.old)) }
        ensures same_length { length buffer.new ≡ length buffer.old }
        ensures reads {
            (call : specs.io.Exchange)
            × specs.fs.IsRead 0 (length buffer.old) call
            × specs.fs.Added self.old call self.new
            × specs.io.StartsWith buffer.new call
            × (result ≡ specs.io.decode Ok Err call.result)
        }
        panics_only_if { ⊥ }
    {
        io::described(self.call_read(buffer))
    }

    #[partial]
    fn call_read(&mut self, buffer: &mut [u8]) -> Result<usize, Errno>
        requires not_empty { 0 < length buffer.old }
        requires allowed { specs.fs.MayDo StdinSession-ghosts.allows self.old (specs.fs.IsRead 0 (length buffer.old)) }
        ensures same_length { length buffer.new ≡ length buffer.old }
        ensures reads {
            (call : specs.io.Exchange)
            × specs.fs.IsRead 0 (length buffer.old) call
            × specs.fs.Added self.old call self.new
            × specs.io.StartsWith buffer.new call
            × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) call.result)
        }
        panics_only_if { ⊥ }
    {
        let len = buffer.len();
        let start = io::start_for(buffer.as_mut_ptr(), len);
        decode(unsafe { intrinsics::read(0, start, len) })
    }

    /// Gives the session up, with no system call. Unlike a drop, this says that it made no other call.
    pub fn end(self)
        ensures { specs.fs.HasEnded self }
    {
        intrinsics::forget(self);
    }
}

impl Drop for StdinSession {
    fn drop(&mut self);
}
