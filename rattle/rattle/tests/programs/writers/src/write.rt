// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Anything that takes bytes.

use std::io::Errno;
use vec::Vec;

pub trait Write {
    /// All that it has taken so far.
    ghost written: { Self → specs.Taken };

    /// What it may be asked to take in all. A file can't break its program's claim.
    ghost Allows: { List ℕ → Type 0 };

    /// What a borrowed writer's lender will find that it has taken. No write changes this.
    ghost finally: { Self → specs.Taken } = { λ _. record { bytes = []; failed = false } };

    /// Takes the start of the bytes, and returns how many that was.
    fn write(&mut self, bytes: &[u8]) -> Result<usize, Errno>
        requires not_empty { 0 < length bytes.now }
        requires allowed { Allows ((written self.old).bytes ++ bytes.now) }
        ensures at_most { specs.count_in result ≤ length bytes.now }
        ensures takes { written self.new ≡ specs.after_write (written self.old) bytes.now result }
        ensures stays { finally self.new ≡ finally self.old };
}

pub fn write_all<W: Write>(writer: &mut W, mut bytes: &[u8]) -> Result<(), Errno>
    requires { W-Write.Allows ((W-Write.written writer.old).bytes ++ bytes.now) }
    ensures takes { specs.Took (W-Write.written writer.old) bytes.now (W-Write.written writer.new) result }
    ensures stays { W-Write.finally writer.new ≡ W-Write.finally writer.old }
{
    while bytes.len() > 0 {
        let count = writer.write(bytes)?;
        bytes = bytes.split_at(count).1;
    }
    Ok(())
}

/// It takes one byte at a time, so that `write_all` has work to do.
impl Write for Vec<u8> {
    ghost written = { λ it. record { bytes = it; failed = false } };
    ghost Allows = { λ _. ⊤ };

    fn write(&mut self, bytes: &[u8]) -> Result<usize, Errno> {
        self.push(bytes[0]);
        Ok(1)
    }
}

impl Write for &mut (dyn Write + Send + 'static) {
    ghost written = { λ it. dyn-Write.written it.old };
    ghost Allows = { dyn-Write.Allows };
    ghost finally = { λ it. dyn-Write.written it.new };

    fn write(&mut self, bytes: &[u8]) -> Result<usize, Errno> {
        (*self).write(bytes)
    }
}
