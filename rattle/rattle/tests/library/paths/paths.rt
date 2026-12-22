// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeMap, HashSet};
use std::ffi::{CStr, CString, OsStr, OsString};
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};

fn parts(text: &str) {
    let path = Path::new(text);
    println!("{path:?}: {:?} {:?} {:?}", path.parent(), path.file_stem(), path.extension());

    let mut components = path.components();
    println!("  {:?} {:?} {:?}", components.next(), components.next_back(), components.as_path());
}

fn normalized(text: &str) -> PathBuf {
    let mut path = PathBuf::new();
    for component in Path::new(text).components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                path.pop();
            }
            other => path.push(other),
        }
    }
    path
}

fn edits() {
    let mut path = PathBuf::from("/usr").join("lib").join(String::from("a.tar.gz"));
    path.set_extension("xz");
    println!("{} {:?}", path.display(), path.with_file_name("b").with_added_extension("c"));
    println!("{:?} {:?}", path.strip_prefix("/usr/"), path.strip_prefix("/us"));
    println!("{} {} {:?}", path.starts_with(&path), path.ends_with("xz"), path.join("/etc"));
    println!("{:?}", path.ancestors().collect::<Vec<_>>());
    println!("{:?}", path.extension().and_then(|it| it.to_str()));
    println!("{:?}", normalized("./a/b/../c/."));
}

fn comparisons() {
    let mut sizes = BTreeMap::new();
    let mut seen = HashSet::new();
    for text in ["a-b", "a/b", "a//b/.", "..", "/z", "./a"] {
        sizes.insert(PathBuf::from(text), text.len());
        seen.insert(PathBuf::from(text));
    }
    println!("{sizes:?} {:?}", sizes.get(Path::new("a/b/")));
    println!("{} {}", seen.len(), seen.contains(Path::new("/z/")));

    let source = PathBuf::from("a/b.rs");
    println!("{} {}", source == Path::new("a//b.rs"), &source != Path::new("a"));
    println!("{} {}", source.extension().unwrap() == "rs", OsString::from("x") == "y");
}

fn strings() {
    let odd = OsStr::from_bytes(b"a\xff\"b");
    println!("{odd:?} {:?} {}", odd.to_str(), odd.to_string_lossy());

    let mut name = OsString::from("a");
    name.push(".txt");
    println!("{:?}", name.into_string());

    println!("{:?} {:?}", CString::new("a\n\x01"), CString::new("a\0b"));
    println!("{:?} {:?}", CStr::from_bytes_until_nul(b"a\0b"), CStr::from_bytes_with_nul(b"a\0b"));
}

fn main() {
    for text in ["", "/", "//a/", "./.b", "a/./b.c.d/.", "a/.."] {
        parts(text);
    }
    edits();
    comparisons();
    strings();
}
