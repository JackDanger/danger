// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Greets a buffer and a file through one trait, both generically and through a `dyn`.

mod stdout;
mod write;

use core::mem;
use std::io::Errno;
use stdout::Stdout;
use vec::Vec;
use write::{Write, write_all};

fn greet<W: Write>(writer: &mut W) -> Result<(), Errno>
    requires { W-Write.Allows ((W-Write.written writer.old).bytes ++ specs.greeting) }
    ensures takes { specs.Took (W-Write.written writer.old) specs.greeting (W-Write.written writer.new) result }
    ensures stays { W-Write.finally writer.new ≡ W-Write.finally writer.old }
{
    write_all(writer, &[104, 105, 10])
}

fn greet_any(mut writer: &mut (dyn Write + Send + 'static)) -> Result<(), Errno>
    requires { dyn-Write.Allows ((dyn-Write.written writer.old).bytes ++ specs.greeting) }
    ensures { specs.Took (dyn-Write.written writer.old) specs.greeting (dyn-Write.written writer.new) result }
{
    let outcome = greet(&mut writer);
    mem::drop(writer);
    outcome
}

fn greet_twice<W: Write + Send + 'static>(writer: &mut W) -> Result<(), Errno>
    requires once { W-Write.Allows ((W-Write.written writer.old).bytes ++ specs.greeting) }
    requires twice { W-Write.Allows ((W-Write.written writer.old).bytes ++ specs.greetings) }
    ensures { specs.Took (W-Write.written writer.old) specs.greetings (W-Write.written writer.new) result }
{
    greet(writer)?;
    greet_any(writer)
}

struct Finished {
    out: Stdout,
    status: u8,
}

fn run(mut out: Stdout) -> Finished
    requires { out.bytes ≡ [] }
    ensures { specs.Ends result.status result.out }
{
    let mut buffer: Vec<u8> = Vec::new();
    if let Ok(()) = greet_twice(&mut buffer) && buffer.len() != 6 {
        return Finished { out, status: 2 };
    }

    let status = match greet_twice(&mut out) {
        Ok(()) => 0,
        Err(_) => 1,
    };
    Finished { out, status }
}

fn main() -> u8
    always io { specs.Own specs.Greets io.log }
    ensures io { specs.Ends result (specs.output (specs.all_calls io.log)) }
{
    let Finished { out: Stdout {}, status } = run(Stdout {});
    status
}
