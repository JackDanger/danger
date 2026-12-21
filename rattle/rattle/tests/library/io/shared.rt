// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::env;
use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::sync::Arc;

fn main() -> io::Result<()> {
    let all: Vec<String> = env::args().collect();
    let mut backward: Vec<String> = env::args().rev().collect();
    backward.reverse();
    println!("{} {}", backward == all, env::args_os().next_back() == env::args_os().last());

    let mut arguments = env::args();
    println!("{} {}", arguments.next_back().as_ref() == all.last(), arguments.next().as_ref() == all.first());
    println!("{}", arguments.len() + 2 == all.len() && arguments.eq(all[1..all.len() - 1].iter().cloned()));

    (&io::stdout()).write_all(b"through a reference\n")?;
    writeln!(&io::stdout(), "{}", 1)?;
    (&io::stderr()).flush()?;

    let mut file = Arc::new(File::open("/dev/null")?);
    let mut other = file.clone();
    println!("{} {}", file.read(&mut [0; 4])?, other.seek(SeekFrom::Start(0))?);
    println!("{:?}", other.write(b"a").map_err(|error| error.raw_os_error()));
    Ok(())
}
