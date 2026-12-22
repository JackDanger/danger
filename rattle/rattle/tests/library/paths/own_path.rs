// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program's own type can be passed as a path.

use std::path::{Path, PathBuf};

struct Place(&'static str);

impl AsRef<Path> for Place {
    fn as_ref(&self) -> &Path {
        Path::new(self.0)
    }
}

fn main() {
    let joined: PathBuf = vec![Place("a"), Place("/b"), Place("c/"), Place("d")].into_iter().collect();
    println!("{joined:?}");

    let mut pushed = PathBuf::from("x");
    pushed.push(Place("y"));
    println!("{:?}", pushed.join(Place("z")));

    println!("{}", std::fs::metadata(Place("/")).unwrap().is_dir());
    println!("{}", std::fs::read(&Place("/no/such/file")).is_err());
}
