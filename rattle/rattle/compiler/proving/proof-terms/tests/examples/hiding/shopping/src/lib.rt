// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The public fields of structs that have private ones, and `Sync` bounds that go through private or
//! recursive fields.

use shelves::{Aisle, Bin, Lent, Size, Tag};
pub use shelves::{Pile, Shelf, Ticket};
use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;
use std::sync::atomic::AtomicBool;

fn count(shelf: &Shelf) -> u8
    ensures { result ≡ shelf.now.count }
{
    shelf.count
}

fn width(size: Size) -> u8 {
    size.0
}

fn empty(shelf: &mut Shelf)
    ensures emptied { shelf.new.count ≡ 0 }
    ensures as_heavy { shelf.new.weight ≡ shelf.old.weight }
{
    shelf.count = 0;
}

fn relabel(mut shelf: Shelf, label: Box<u8>) -> Shelf {
    shelf.label = label;
    shelf
}

fn counter(shelf: &mut Shelf) -> &mut u8 {
    let Shelf { count, .. } = shelf;
    count
}

fn fill(is_wanted: bool) {
    let mut shelf = shelves::heavy();
    if is_wanted {
        shelf.count = 1;
    }
    while shelf.count < 5 {
        shelf.count += 1;
    }
    shelves::lift(&shelf);
}

async fn delivered() -> Shelf {
    shelves::heavy()
}

async fn restock() -> Shelf {
    let mut shelf = delivered().await;
    shelf.count = delivered().await.count;
    shelf
}

fn swap_keeping_count(shelf: &mut Shelf, is_wanted: bool) -> u8 {
    if is_wanted {
        let count = shelf.count;
        *shelf = shelves::heavy();
        shelf.count = count;
    }
    shelf.count
}

fn use_once<T: Drop>(lent: &mut Lent<'_, T>, item: T) {
    lent.uses = 1;
    *lent.item = item;
}

fn give_back(lent: Lent<'_, u8>) {
    *lent.item = lent.uses;
}

fn top_up(bin: &mut Bin) {
    bin.count += bin.capacity - bin.count;
}

struct Request<T> {
    ticket: Ticket<T>,
    weigh: Option<fn(T) -> u8>,
}

fn request<T>() -> Request<T> {
    Request { ticket: shelves::ticket(), weigh: None }
}

struct Tree<T> {
    item: T,
    children: Vec<Tree<T>>,
}

enum Order<'a> {
    One(&'a str),
    Several(Box<Orders<'a>>),
}

struct Orders<'a>(Order<'a>, Order<'a>);

fn share<T: Sync>(_value: &T) {}

fn share_hidden<T: Sync>(all: &(Shelf, Pile<T>, String)) {
    share(all)
}

fn share_aisle<T: Sync, U: Send>(aisle: &Option<Aisle<'_, Option<&T>, U>>) {
    share(aisle)
}

fn share_maps<T: Sync>(maps: &HashMap<String, BTreeMap<u8, T>>) {
    share(maps)
}

fn share_recursive<T: Sync>(tree: &Tree<(T, Order<'_>)>) {
    share(tree)
}

fn share_written<T: Send + Sync>(all: &(Tag<T>, OnceLock<T>, AtomicBool)) {
    share(all)
}

fn clear_padded(it: &mut shelves::Padded)
    ensures { it.new.count ≡ 0 }
{
    it.count = 0;
}
