// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fs::{self, File};
use std::os::linux::fs::MetadataExt as Linux;
use std::os::linux::net::SocketAddrExt;
use std::os::raw::{c_int, c_ulong};
use std::os::unix::fs::{DirEntryExt, MetadataExt};
use std::os::unix::net::SocketAddr;
use std::{env, io};

fn main() -> io::Result<()> {
    env::set_current_dir(env::args().nth(1).unwrap())?;

    // The test's output is in that folder too, and entries come in any order.
    fs::create_dir("own")?;
    env::set_current_dir("own")?;
    File::create("file")?;
    let entry = fs::read_dir(".")?.next().unwrap()?;
    let status = fs::metadata("file")?;
    println!("{} {} {}", entry.ino() == status.ino(), status.st_ino() == status.ino(), status.rdev());
    println!("{} {} {}", status.st_size(), status.st_nlink(), status.st_mtime() == status.mtime());
    println!("{} {}", fs::metadata("/dev/null")?.rdev(), File::open("/dev/null")?.metadata()?.st_rdev());

    let address = SocketAddr::from_abstract_name(b"a\0b")?;
    println!("{:?} {:?} {}", address.as_abstract_name(), address.as_pathname(), address.is_unnamed());
    println!("{:?}", SocketAddr::from_pathname("a")?.as_abstract_name());
    println!("{:?}", SocketAddr::from_abstract_name([1; 108]).map_err(|error| error.to_string()).err());
    println!("{}", SocketAddr::from_abstract_name([1; 107]).is_ok());

    println!("{} {}", size_of::<c_int>(), size_of::<c_ulong>());
    Ok(())
}
