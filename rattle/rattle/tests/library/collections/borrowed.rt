// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::io::{BufWriter, Write};
use std::rc::Rc;

#[derive(PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Name(String);

impl Borrow<str> for Name {
    fn borrow(&self) -> &str {
        &self.0
    }
}

#[derive(PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Path(Vec<u32>);

impl Borrow<[u32]> for Path {
    fn borrow(&self) -> &[u32] {
        &self.0
    }
}

fn maps() {
    let (mut hashed, mut ordered) = (HashMap::new(), BTreeMap::new());
    for (index, name) in ["", "a", "ab", "é"].into_iter().enumerate() {
        hashed.insert(Name(name.to_string()), index);
        ordered.insert(Name(name.to_string()), index);
    }
    for name in ["", "a", "b", "ab", "é", "e"] {
        println!("{:?} {:?}", hashed.get(name), ordered.get(name));
    }
    println!("{:?} {:?} {} {}", hashed.remove("a"), ordered.remove("é"), hashed.len(), ordered.len());

    let paths: HashSet<Path> = [Path(vec![]), Path(vec![1, 2])].into_iter().collect();
    let sorted: BTreeSet<Path> = [Path(vec![3]), Path(vec![1, 2])].into_iter().collect();
    let pairs: HashSet<[u8; 2]> = [[1, 2], [3, 4]].into_iter().collect();
    let shared: BTreeSet<Rc<[u8]>> = [Rc::from(vec![5u8]), Rc::from(vec![])]
        .into_iter()
        .collect();
    println!("{} {}", paths.contains(&[1, 2][..]), paths.contains(&[1][..]));
    println!("{} {}", sorted.contains(&[3][..]), sorted.contains(&[][..]));
    println!("{} {}", pairs.contains(&[3, 4][..]), pairs.contains(&[3][..]));
    println!("{} {}", shared.contains(&[5][..]), shared.contains(&[6][..]));
}

fn queues() {
    for turns in 0..4 {
        let mut queue: VecDeque<u8> = VecDeque::with_capacity(4);
        for _ in 0..turns {
            queue.push_back(0);
            queue.pop_front();
        }
        queue.extend([1, 2, 3]);
        let mut same = [1, 2, 3];
        print!("{} {} {} ", queue == vec![1, 2, 3], queue == vec![1, 2], queue == vec![1, 2, 4]);
        print!("{} {} {} ", queue == [1, 2, 3], queue == [1, 2, 3, 4], queue != [0, 2, 3]);
        print!("{} {} ", queue == &same, queue == &same[..]);
        println!("{} {}", queue == &mut same, queue == &mut same[1..]);
    }
    let words: VecDeque<String> = ["a".to_string()].into_iter().collect();
    println!("{} {}", words == ["a"], VecDeque::<u8>::new() == []);
}

fn main() {
    maps();
    queues();

    let mut writer = BufWriter::with_capacity(4, Vec::new());
    writer.write_all(b"abcde").unwrap();
    writer.write_all(b"fg").unwrap();
    let (written, left) = writer.into_parts();
    println!("{:?} {:?}", written, left.unwrap());

    let (empty, none) = (VecDeque::<i64>::new(), VecDeque::<Option<u8>>::from([None]));
    assert_eq!(empty, VecDeque::new());
    println!("{} {}", empty != VecDeque::with_capacity(3), none == VecDeque::from([None]) && none == [None]);
}
