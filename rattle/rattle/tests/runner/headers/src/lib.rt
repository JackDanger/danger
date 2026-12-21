// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A test needs `io` clauses to call a function that has them.

use std::io::{self, Errno};

ghost { from Rattle.std.specs.System.Io use Own, Writes, bytes_out };

/// Nothing may come before a header.
pub fn write_header(file: u32, header: &[u8]) -> Result<usize, Errno>
    requires { 0 < length header.now }
    requires io { bytes_out file io.old ≡ [] }
    always io { Own (Writes file header.now io.old) io.log }
{
    io::write(file, header)
}

#[cfg(test)]
mod tests {
    use super::write_header;

    #[test]
    fn writes_it_all()
        requires io { [] ≡ io.old }
        always io { ⊤ }
    {
        assert!(matches!(write_header(2, b"P6\n"), Ok(3)));
    }

    #[test]
    #[should_panic]
    fn needs_an_open_file()
        requires io { [] ≡ io.old }
        always io { ⊤ }
    {
        assert!(write_header(999, b"P6\n").is_ok());
    }

    #[test]
    #[unconfined]
    fn prints_beside_them() {
        eprintln!("this one has no log");
    }
}
