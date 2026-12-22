// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nor can any text, address, queue or signal.

use std::borrow::CowStr;
use std::collections::{BinaryHeap, VecDeque};
use std::ffi::{CStr, OsStr};
use std::fs::File;
use std::io;
use std::net::{IpAddr, SocketAddr};
use std::path::Path;
use std::rc::{self, Rc};
use std::signal::{Signal, Signals};
use std::sync::{self, Arc};
use std::time::{Duration, Instant};

pub fn lossy(bytes: &[u8]) -> CowStr<'_> {
    String::from_utf8_lossy(bytes)
}

pub fn from_units(units: &[u16]) -> String {
    match String::from_utf16(units) {
        Ok(text) => text,
        Err(_) => String::from_utf16_lossy(units),
    }
}

pub fn names<'a>(path: &'a Path, name: &'a OsStr, text: &'a CStr) -> [CowStr<'a>; 3] {
    [
        path.to_string_lossy(),
        name.to_string_lossy(),
        text.to_string_lossy(),
    ]
}

pub fn is_at_an_end(path: &Path, part: &Path) -> bool {
    path.starts_with(part) || path.ends_with(part)
}

pub fn is_address(text: &str) -> bool {
    text.parse::<IpAddr>().is_ok() || text.parse::<SocketAddr>().is_ok()
}

pub fn has(queue: &VecDeque<u8>, wanted: &u8) -> bool {
    queue.binary_search(wanted).is_ok() || queue.contains(wanted)
}

pub fn keep_small(heap: &mut BinaryHeap<u8>) {
    heap.retain(|it| *it < 10);
}

pub trait Shape: Drop {
    fn sides(&self) -> u8;
}

pub fn owner(weak: &rc::Weak<dyn Shape>) -> Option<Rc<dyn Shape>> {
    weak.upgrade()
}

pub fn shared_owner(weak: &sync::Weak<dyn Shape>) -> Option<Arc<dyn Shape>> {
    weak.upgrade()
}

#[unconfined]
pub fn until_terminated() -> io::Result<Duration> {
    let start = Instant::try_now()?;
    Signals::new(&[Signal::Terminate])?.wait()?;
    Ok(Instant::try_now()?.duration_since(start))
}

#[unconfined]
pub fn another(file: &File) -> io::Result<File> {
    file.try_clone()
}
