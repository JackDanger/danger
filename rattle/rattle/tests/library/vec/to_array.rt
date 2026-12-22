// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

struct Counted(u8, Rc<Cell<u32>>);

impl Drop for Counted {
    fn drop(&mut self) {
        self.1.set(self.1.get() + 1);
    }
}

static EMPTY_DROPS: AtomicU32 = AtomicU32::new(0);

struct Empty;

impl Drop for Empty {
    fn drop(&mut self) {
        EMPTY_DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

fn main() {
    // Each element moves, and is dropped once.
    let drops = Rc::new(Cell::new(0));
    let mut items = Vec::with_capacity(10);
    items.extend((0..3).map(|index| Counted(index, drops.clone())));
    let Err(items) = <[Counted; 2]>::try_from(items) else {
        return;
    };
    let Err(items) = <[Counted; 4]>::try_from(items) else {
        return;
    };
    println!("{} {} {}", items.len(), items.capacity(), drops.get());
    let Ok(array) = <[Counted; 3]>::try_from(items) else {
        return;
    };
    println!("{} {} {} {}", array[0].0, array[1].0, array[2].0, drops.get());
    drop(array);
    println!("{}", drops.get());

    let empties = <[Empty; 2]>::try_from(vec![Empty, Empty]);
    println!("{} {}", empties.is_ok(), EMPTY_DROPS.load(Ordering::Relaxed));
    drop(empties);
    let none = <[Counted; 0]>::try_from(Vec::with_capacity(3));
    println!("{} {} {}", EMPTY_DROPS.load(Ordering::Relaxed), none.is_ok(), drops.get());

    println!("{:?} {:?}", <[String; 0]>::try_from(Vec::new()), <[u8; 0]>::try_from(vec![1]));
    println!("{:?} {:?}", <[(); 3]>::try_from(vec![(); 3]), <[u64; 0]>::try_from(Vec::with_capacity(4)));
    let wide: [u128; 300] = (0..300).collect::<Vec<_>>().try_into().unwrap();
    println!("{} {}", wide[299], wide.iter().sum::<u128>());
}
