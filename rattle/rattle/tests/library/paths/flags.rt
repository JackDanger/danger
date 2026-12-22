// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::env;
use std::os::unix::fs::{OpenOptionsExt, symlink};

const O_WRONLY: i32 = 0o1;
const O_CREAT: i32 = 0o100;
const O_DIRECTORY: i32 = 0o200000;
const O_NOFOLLOW: i32 = 0o400000;

fn open(path: &str, flags: i32) -> Result<File, Option<i32>> {
    OpenOptions::new().read(true).custom_flags(flags).open(path).map_err(|error| error.raw_os_error())
}

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;
    File::create("file")?;
    symlink("file", "link")?;
    println!("{} {:?}", open("link", 0).is_ok(), open("link", O_NOFOLLOW).err());
    println!("{} {:?}", open(".", O_DIRECTORY).is_ok(), open("file", O_DIRECTORY).err());
    println!("{:?}", open("file", O_WRONLY).unwrap().write(b"a").map_err(|error| error.raw_os_error()));
    println!("{} {}", open("new", O_CREAT).is_ok(), open("new", 0).is_ok());
    Ok(())
}
