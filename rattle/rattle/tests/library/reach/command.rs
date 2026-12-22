// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::io::ErrorKind;
use std::os::unix::process::ExitStatusExt;
use std::process::{Command, ExitStatus, Stdio};

fn main() {
    let mut shown = Command::new("rustc");
    shown.arg("--version").args(["-v", "--quiet"]);
    println!("{shown:?}");

    let mut probe = Command::new("rustc");
    probe.arg("-V").env("LANG", "C").stdout(Stdio::piped()).stderr(Stdio::null());
    println!("{:?}", probe.get_program());
    let args: Vec<_> = shown.get_args().collect();
    println!("{args:?}");

    let ok = ExitStatus::from_raw(0);
    let failed = ExitStatus::from_raw(3 << 8);
    let killed = ExitStatus::from_raw(9);
    println!("{} {:?} {}", ok.success(), failed.code(), failed);
    println!("{} {:?} {:?}", killed.success(), killed.code(), killed.signal());

    match Command::new("no-such-program-anywhere").output() {
        Ok(_) => println!("ran"),
        Err(error) => println!("{}", error.kind() == ErrorKind::NotFound || error.kind() == ErrorKind::Unsupported),
    }
}
