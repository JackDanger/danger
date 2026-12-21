// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::env;

fn main() {
    let before = env::var("REPLACED").unwrap();
    unsafe {
        env::set_var("REPLACED", "new");
        env::set_var("ADDED", "x=y");
        env::set_var("EMPTY", "");
        env::remove_var("REMOVED");
        env::remove_var("ABSENT");
    }
    println!("{before}");
    println!("{:?}", env::var("REPLACED"));
    println!("{:?}", env::var("ADDED"));
    println!("{:?}", env::var("EMPTY"));
    println!("{:?}", env::var("REMOVED"));
    println!("{:?}", env::var("KEPT"));
    let mut found = 0;
    for (name, value) in env::vars() {
        if name.as_str() == "REPLACED" {
            found += 1;
            println!("{value}");
        }
    }
    println!("{found}");
    for argument in env::args().skip(1) {
        println!("{argument}");
    }
}
