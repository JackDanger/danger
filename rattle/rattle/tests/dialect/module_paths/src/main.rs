// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `#[path]` on modules.

#[path = "other_name.rs"]
mod renamed;

#[path = "./parts/table.in"]
mod table;

#[cfg_attr(unix, path = "parts/unix.rs")]
#[cfg_attr(not(unix), path = "parts/missing.rs")]
mod system;

#[path = "parts"]
mod in_folder {
    pub mod leaf;
}

mod plain;

#[path = "other_name.rs"]
mod again;

fn main() {
    println!("{} {} {}", renamed::NAME, again::NAME, table::ROWS.len());
    println!("{} {}", system::NAME, system::beside::NAME);
    println!("{} {} {}", in_folder::leaf::NAME, plain::near::NAME, plain::inline::far::NAME);
}
