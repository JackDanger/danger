// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::boxed::{BoxSlice, BoxStr};
use std::cell::{Cell, LazyCell, OnceCell, Ref, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::{RcSlice, RcStr};
use std::sync::ArcStr;

#[derive(Debug, Clone)]
enum Tree {
    Leaf(BoxStr),
    Node(BoxSlice<Tree>),
}

fn slices() {
    let mut boxed: BoxSlice<u32> = vec![3, 1, 2].into_boxed_slice();
    boxed.sort();
    boxed[0] += 10;
    for element in &mut boxed {
        *element *= 2;
    }
    let squares: BoxSlice<u32> = (1..4).map(|n| n * n).collect();
    println!("{boxed:?} {:?} {} {}", &squares[1..], boxed.len(), boxed > squares);

    let shared: RcSlice<u32> = boxed.into_vec().into();
    let other = shared.clone();
    println!("{other:?} {} {}", other.iter().sum::<u32>(), RcSlice::ptr_eq(&shared, &other));

    let tree = Tree::Node([Tree::Leaf("a".into()), Tree::Node(Default::default())].into());
    println!("{:?}", tree.clone());
}

fn text() {
    let boxed: BoxStr = String::from("b\n").into_boxed_str();
    let shared: ArcStr = boxed.clone().into();
    println!("{boxed:?} {:>4} {:?}", shared.trim(), Some(shared.clone()).as_deref());

    let mut hashed: HashMap<RcStr, u32> = HashMap::new();
    let mut ordered: BTreeMap<BoxStr, u32> = BTreeMap::new();
    hashed.insert("one".into(), 1);
    ordered.insert("two".into(), 2);
    println!("{:?} {:?} {:?}", hashed.get("one"), hashed.get("two"), ordered.get("two"));
}

fn cells() {
    let (mut one, two) = (Cell::new(1), Cell::new(2));
    one.swap(&two);
    one.swap(&one);
    two.update(|n| n * 7);
    *one.get_mut() += 1;
    println!("{one:?} {two:?}");

    let mut words = RefCell::new(vec!["a"]);
    words.get_mut().push("b");
    println!("{:?} {words:?}", words.replace_with(|old| old.split_off(1)));
    let first = Ref::map(words.borrow(), |all| &all[0]);
    println!("{first} {}", words.try_borrow_mut().is_err());

    let mut once = OnceCell::new();
    println!("{}", once.get_or_init(|| 5));
    *once.get_mut().unwrap() += 1;
    println!("{:?} {:?}", once.take(), once.into_inner());

    let lazy = LazyCell::new(|| {
        println!("made");
        9
    });
    println!("{} {}", LazyCell::force(&lazy), LazyCell::force(&lazy));
}

fn main() {
    slices();
    text();
    cells();
}
