// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two threads print to one descriptor, with no lock.

#![never_panics]

use std::io::{self, StdoutSession};
use std::thread;

fn say(mut out: StdoutSession, first: u8, second: u8)
    requires claim { specs.IsClaim StdoutSession-ghosts.allows }
    requires is_new { specs.IsToSay out first second }
    ensures { specs.Said out first second }
{
    let _ = out.write(&[first]);
    let _ = out.write(&[second]);
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.Interleaved io.log }
    ensures io { specs.BothAreDone io.log }
{
    let one = io::stdout_session();
    let other = io::stdout_session();
    thread::join(
        move ||
            requires { specs.IsClaim StdoutSession-ghosts.allows × specs.IsToSay one 97 98 }
            ensures { specs.Said one 97 98 }
        {
            say(one, 97, 98)
        },
        move ||
            requires { specs.IsClaim StdoutSession-ghosts.allows × specs.IsToSay other 120 121 }
            ensures { specs.Said other 120 121 }
        {
            say(other, 120, 121)
        },
    );
    0
}
