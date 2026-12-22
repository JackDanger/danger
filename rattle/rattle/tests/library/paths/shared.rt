// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

fn main() {
    let one: Rc<Path> = Rc::from(Path::new("a//b.txt"));
    let same: Rc<Path> = PathBuf::from("a/b.txt").into();
    let copy = one.clone();
    println!("{one:?} {:?} {}", one.file_stem(), one == same);
    println!("{} {} {}", Rc::strong_count(&one), Rc::ptr_eq(&one, &copy), Rc::ptr_eq(&one, &same));

    let boxed: Box<Path> = Path::new("/c").into();
    let sent: Arc<Path> = boxed.into();
    let other = Arc::clone(&sent);
    let joined = std::thread::spawn(move || other.join("d")).join().unwrap();
    println!("{joined:?} {}", sent < Arc::from(joined.as_path()));

    let hashed = HashMap::from([(one, 1), (same, 2)]);
    let sorted = BTreeMap::from([(sent, 3)]);
    println!("{:?} {:?}", hashed.get(Path::new("a/./b.txt")), sorted.get(Path::new("/c/")));

    let squares: Rc<[u32]> = (1..4).map(|x| x * x).collect();
    let words: Arc<[String]> = "e f".split(' ').map(String::from).collect();
    let none: Rc<[u8]> = std::iter::empty().collect();
    println!("{squares:?} {words:?} {none:?}");
}
