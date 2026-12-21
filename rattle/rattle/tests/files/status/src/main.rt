// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opens the working directory. It claims to exit with 7 only if an `fstat` found a directory.

#![never_panics]

use std::fs::File;
use std::fs::logged::Logged;
use std::io;

fn is_directory() -> io::Result<bool>
    requires io { length io.old ≡ 0 }
    always io { specs.Kept specs.Any io.log }
    ensures io { result ≡ Ok true → specs.FromNowOn this-call.ends specs.SawDirectory }
{
    let mut here = File::open(".")?;
    let metadata = Logged::metadata(&mut here)?;

    Ok(metadata.is_dir())
}

#[never_panics]
fn main() -> u8
    always io { specs.Kept specs.Any io.log }
    ensures io { result ≡ 7 → specs.SawDirectory io.log }
{
    let Ok(found) = is_directory() else {
        return 1;
    };
    if found {
        return 7;
    }

    0
}
