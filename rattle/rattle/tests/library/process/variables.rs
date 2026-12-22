// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::env::{self, consts};
use std::ffi::{OsStr, OsString};

fn main() {
    let name = String::from("UNSET_NAME");
    println!("{:?} {:?}", env::var("UNSET_NAME"), env::var(&name));
    println!("{:?} {:?}", env::var(OsStr::new(&name)), env::var(OsString::from(&name)));
    println!("{:?}", env::var(name));
    println!("{} {} {} {}", consts::ARCH, consts::DLL_PREFIX, consts::DLL_SUFFIX, consts::DLL_EXTENSION);
}
