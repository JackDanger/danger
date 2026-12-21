// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Switches for a build that tests antt (`tools/cfg/second-reading.toml`). Each turns the other way
//! something on which no meaning may depend. The variable `ANTT_FLIP` names those that are on, with commas between.
//!
//! They stand here because antt-elab can name this crate, and this crate names no other. No program for users has this file, so its
//! state is global, as the kernel's switch for the plain way is.

use crate::deriv::Split;
use crate::sem::{At, Declared, ElimHead, Rule, Sem, Tm};
use crate::split::{Case, case};
use crate::state::State;
use crate::text::{Function, Unserved};
use crate::tree::Alive;
use crate::why::Made;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread::LocalKey;

/// What is turned. `tools/second-reading/README.md` says what each does.
#[derive(Clone, Copy)]
#[allow(missing_docs)]
pub enum Flip {
    Nodes,
    Share,
    Fresh,
    Cases,
    Faces,
    Waits,
    Leave,
    Alone,
    Lists,
}

const NAMES: [&str; 9] = [
    "nodes", "share", "fresh", "cases", "faces", "waits", "leave", "alone", "lists",
];

/// From `Cases` on, a flip acts inside a declaration's run, so the run can be made again [`without`] it.
const IN_A_RUN: u32 = !0 << Flip::Cases as u32;

static ACTED: [AtomicU32; NAMES.len()] = [const { AtomicU32::new(0) }; NAMES.len()];

thread_local! {
    static OFF: Cell<bool> = const { Cell::new(false) };
}

/// The flips as bits, and the number after `nodes=`.
fn asked() -> (u32, u32) {
    static ASKED: OnceLock<(u32, u32)> = OnceLock::new();
    *ASKED.get_or_init(|| {
        let all = std::env::var("ANTT_FLIP").unwrap_or_default();
        let (mut bits, mut seed) = (0, 1);
        for word in all.split(',').filter(|it| !it.is_empty()) {
            let (name, number) = word.split_once('=').unwrap_or((word, ""));
            let known = NAMES.iter().position(|it| *it == name);
            bits |= 1 << known.unwrap_or_else(|| panic!("ANTT_FLIP: no flip is called {name}"));
            seed = number.parse().unwrap_or(seed);
        }
        (bits, seed)
    })
}

fn on_now() -> u32 {
    asked().0 & if OFF.get() { !IN_A_RUN } else { !0 }
}

/// Whether `flip` is on.
pub fn on(flip: Flip) -> bool {
    on_now() & 1 << flip as u32 != 0
}

/// [`on`], and a yes is counted.
pub fn acts(flip: Flip) -> bool {
    let on = on(flip);
    ACTED[flip as usize].fetch_add(on.into(), Ordering::Relaxed);
    on
}

/// Whether a flip is on that a run can be made [`without`].
pub fn some_act_in_a_run() -> bool {
    on_now() & IN_A_RUN != 0
}

/// How often [`acts`] has said yes, for each flip that is on.
pub fn acted() -> impl Iterator<Item = (&'static str, u32)> {
    let asked = |k: &usize| asked().0 & 1 << k != 0;
    (0..NAMES.len())
        .filter(asked)
        .map(|k| (NAMES[k], ACTED[k].load(Ordering::Relaxed)))
}

/// A switch of this thread that is set until this is dropped.
pub struct Set(&'static LocalKey<Cell<bool>>, bool);

impl Set {
    /// Sets `switch` to `now`.
    pub fn new(switch: &'static LocalKey<Cell<bool>>, now: bool) -> Set {
        Set(switch, switch.replace(now))
    }
}

impl Drop for Set {
    fn drop(&mut self) {
        self.0.set(self.1);
    }
}

/// The flips that act inside a run are off until this is dropped.
pub fn off() -> Set {
    Set::new(&OFF, true)
}

/// `run`, with those [`off`].
pub fn without<R>(run: impl FnOnce() -> R) -> R {
    let _off = off();
    run()
}

/// Reverses `all` if `flip` is on.
pub fn turn<T>(flip: Flip, all: &mut [T]) {
    if all.len() > 1 && acts(flip) {
        all.reverse();
    }
}

/// [`turn`], by value.
pub fn turned<T>(flip: Flip, mut all: Vec<T>) -> Vec<T> {
    turn(flip, &mut all);
    all
}

/// With how many idle nodes the arena of surface terms number `arena` begins.
pub fn idle_nodes(arena: u32) -> u32 {
    match on(Flip::Nodes) {
        true => (arena.wrapping_add(asked().1).wrapping_mul(2654435761) >> 16) % 61,
        false => 0,
    }
}

/// Makes the methods of a split from the last to the first, if the flip is on. The motive stands in for the methods before a case: with no
/// path constructor, no method's type looks into them.
pub(crate) fn last_case_first<S: Sem>(
    s: &mut S,
    (f, st): (&Function<S::T>, &State<S::T>),
    (split, head, declared): (&Split<S::T>, &ElimHead<S::T>, &Rc<Declared<S::T>>),
    (rule, at): (Rule, At<S>),
    (alive, unserved): (&[Alive<S::T>], &Unserved),
    methods: &mut Vec<Tm<S>>,
) -> Made<S, ()> {
    let n = declared.cons.len();
    if n > 1 && !declared.path_constructors && !s.seeking() && acts(Flip::Cases) {
        let stand_ins = vec![head.motive.clone(); n];
        for con in (0..n).rev() {
            let earlier = &stand_ins[..con];
            let here = Case {
                split,
                head,
                declared,
                con,
                earlier,
                rule,
                at,
            };
            let in_the_case = st.copied(s);
            methods.push(case(s, f, in_the_case, here, alive, unserved)?);
        }
        methods.reverse();
    }
    Ok(())
}
