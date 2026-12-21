// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `File` has ghost parameters, and these callers mention it only through an impl, a `dyn` or a future.

use std::fs::File;

pub trait Store {
    type Handle: Drop;

    fn cached(&self) -> Option<Self::Handle>;
}

#[derive(Drop)]
pub struct Disk;

impl Store for Disk {
    type Handle = File;

    fn cached(&self) -> Option<File> {
        None
    }
}

#[derive(Drop)]
pub struct Log(File);

impl Store for u8 {
    type Handle = Log;

    fn cached(&self) -> Option<Log> {
        None
    }
}

fn is_cached<S: Store>(store: &S) -> bool {
    store.cached().is_some()
}

#[unconfined]
pub fn on_disk() -> bool {
    is_cached(&Disk)
}

#[unconfined]
pub fn in_a_field() -> bool {
    is_cached(&1u8)
}

#[unconfined]
pub fn in_a_dyn() -> bool {
    let store: &dyn Store<Handle = File> = &Disk;
    store.cached().is_some()
}

#[unconfined]
pub fn in_a_dyn_closure() -> bool {
    let cut: &dyn Fn(&File) -> bool = &|file| file.set_len(0).is_ok();
    match Disk.cached() {
        Some(file) => cut(&file),
        None => false,
    }
}

async fn open() -> Option<File> {
    None
}

#[unconfined]
pub fn in_a_future() {
    let _future = open();
}
