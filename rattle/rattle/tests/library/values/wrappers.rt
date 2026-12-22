// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Debug, Formatter, Write};
use std::hint;
use std::marker::PhantomPinned;
use std::mem::{self, ManuallyDrop};
use std::ops::{Bound, ControlFlow};
use std::task::{Poll, ready};

#[derive(Clone, Debug)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

/// Shows this many entries with each helper, and then trails off.
struct Partly(usize);

impl Debug for Partly {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut named = f.debug_struct("Named");
        for index in 0..self.0 {
            named.field("at", &Some(index));
        }
        named.finish_non_exhaustive()?;

        let mut tuple = f.debug_tuple("Tuple");
        for index in 0..self.0 {
            tuple.field(&index);
        }
        tuple.finish_non_exhaustive()?;

        f.debug_list().entries(0..self.0).finish_non_exhaustive()?;
        f.debug_set().entries(0..self.0).finish_non_exhaustive()?;

        let mut map = f.debug_map();
        for index in 0..self.0 {
            map.key(&index).value(&[index]);
        }
        map.finish_non_exhaustive()
    }
}

fn doubled(poll: Poll<u8>) -> Poll<u8> {
    Poll::Ready(ready!(poll) * 2)
}

fn greet<W: Write>(mut out: W) -> fmt::Result {
    out.write_char('<')?;
    write!(out, "{}>", 1)
}

fn main() {
    let stopped = (1..10).try_fold(0, |sum, n| {
        if sum > 5 { ControlFlow::Break(n) } else { ControlFlow::Continue(sum + n) }
    });
    println!("{stopped:?} {} {:?}", stopped.is_break(), stopped.map_break(|n| n + 1).break_value());
    let finished: ControlFlow<u8> = (1..3).try_for_each(|_| ControlFlow::Continue(()));
    println!("{:?} {}", finished.map_continue(|()| 1).continue_value(), finished == ControlFlow::Break(0));

    let mut kept = ManuallyDrop::new(Loud(1));
    kept.0 += 1;
    let _leaked = kept.clone();
    let mut taken = ManuallyDrop::into_inner(kept);
    taken.clone_from(&Loud(3));
    println!("{}", mem::needs_drop::<Loud>());
    println!("{:?}", hint::select_unpredictable(hint::black_box(true), Loud(4), Loud(5)));

    for count in 0..3 {
        println!("{:?} {:#?}", Partly(count), Some(Partly(count)));
    }

    let mut outcome: Result<String, u8> = Ok(String::from("a"));
    outcome.iter_mut().for_each(|text| text.push('b'));
    println!("{:?} {:?} {:?}", outcome.as_deref(), outcome.iter().next(), Some(&mut 1).copied());
    println!("{:?} {:?}", Bound::Included(&1).cloned().map(|n| n + 1), (1..=2).into_inner());

    println!("{:?} {} {PhantomPinned:?}", doubled(Poll::Ready(2)).map(|n| n + 1), doubled(Poll::Pending).is_pending());
    println!("{:02x?}", ManuallyDrop::new(10u8));

    let mut text = String::new();
    println!("{} {text} {:?}", greet(&mut text) == Ok(()), dbg!(1 + 1, "a"));
}
