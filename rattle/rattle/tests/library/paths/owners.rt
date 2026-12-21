// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::borrow::Cow;
use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};

fn absolute(path: &Path) -> Cow<'_, Path> {
    if path.is_absolute() {
        Cow::from(path)
    } else {
        Cow::from(Path::new("/home").join(path))
    }
}

fn boxes() {
    let boxed: Box<Path> = PathBuf::from("a/b.txt").into_boxed_path();
    println!("{boxed:?} {:?} {:?}", boxed.extension(), boxed.parent());

    let same = Box::<Path>::from(Path::new("a//b.txt"));
    let other: Box<Path> = PathBuf::from("a/c").into();
    println!("{} {} {:?}", boxed == same, boxed < other, other.cmp(&boxed));
    println!("{:?} {:?}", same.clone().into_path_buf(), PathBuf::from(other.clone()));

    let hashed: HashSet<Box<Path>> = [boxed.clone(), same.clone(), other.clone()]
        .into_iter()
        .collect();
    let sorted: BTreeSet<Box<Path>> = [other, same, boxed].into_iter().collect();
    println!("{} {}", hashed.len(), sorted.len());
    println!("{} {}", hashed.contains(Path::new("a/./c")), sorted.contains(Path::new("c")));
}

fn cows() {
    for text in ["/etc", "user", ""] {
        let path = absolute(Path::new(text));
        println!("{path:?} {} {:?}", matches!(path, Cow::Borrowed(_)), path.file_name());
    }

    let owner = PathBuf::from("/home/user/");
    let (borrowed, owned) = (Cow::from(&owner), absolute(Path::new("user")));
    println!("{} {} {:?}", borrowed == owned, borrowed < owned, owned.cmp(&borrowed));
    let hashed = HashSet::from([borrowed.clone(), owned.clone()]);
    let sorted = BTreeSet::from([borrowed.clone(), owned.clone()]);
    println!("{} {}", hashed.contains(Path::new("/home//user")), sorted.contains(Path::new("/home")));
    println!("{:?} {:?}", PathBuf::from(borrowed), Box::<Path>::from(owned));
}

fn texts() {
    println!("{:?} {:?}", str::from_utf8(b"caf\xc3\xa9"), str::from_utf8(b"caf\xc3"));
    println!("{}", unsafe { str::from_utf8_unchecked(b"plain") });
}

fn main() {
    boxes();
    cows();
    texts();
}
