// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random walks that dig and fill holes.

use super::*;

/// A module of the walk: its name, the lines that stand before its declarations, and its declarations, each with its name, its type and its body.
type WalkedModule = (
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str, &'static str)],
);

/// The modules of the walk: each with the lines that stand before its declarations, and its declarations, each with its type and its body as they are when all is well. There are proofs that read
/// bodies, a path alone, a `pub use`, a data type, an axiom and what rests on it, a declaration that rests on two others, and a parent that passes on the names of one of its children.
const WALKED: [WalkedModule; 15] = [
    // (`instance la` declares an instance named `la`: [`walked_text`]. It is dug and filled like any definition, and `m1` finds it by instance search.)
    (
        "l.La",
        "from l.Ba use N, zero, suc\n\npub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n",
        &[("instance la", "Cl", "record { v = zero }")],
    ),
    (
        "l.Ma",
        "from l.Ba use N, zero\nfrom l.La use get, la\n",
        &[("m1", "N", "get"), ("m2", "Id N m1 zero", "refl")],
    ),
    (
        "l.Ba",
        "pub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub pick : N → N → N\npick a b = a\n",
        &[("b1", "N", "zero"), ("b2", "N", "suc b1")],
    ),
    (
        "l.Aa",
        "from l.Ba use N, zero, suc, b1, b2\n",
        &[("a1", "N", "b1"), ("a2", "N", "suc b2")],
    ),
    (
        "l.Ca",
        "from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        &[
            ("c1", "N", "a1"),
            ("c2", "N", "suc zero"),
            ("c3", "Id N a1 zero", "refl"),
        ],
    ),
    (
        "l.Da",
        "from l.Ba use N, zero, suc, b2\nfrom l.Ca use c1\n",
        &[("d1", "N", "c1"), ("d2", "N", "b2")],
    ),
    // (its data type is written by the walk: [`walked_text`])
    (
        "l.Ea",
        "from l.Ba use N, zero, suc\n",
        &[("e1", "N", "l.Aa.a2"), ("e2", "N", "zero")],
    ),
    (
        "l.Fa",
        "pub from l.Aa use a1, a2\nfrom l.Ba use N, zero, suc\n",
        &[("f1", "N", "a1"), ("f2", "N", "suc zero")],
    ),
    (
        "l.Ga",
        "from l.Fa use a2, f1\nfrom l.Ba use N, zero, suc\nfrom l.Ea use T, t\n",
        &[
            ("g1", "N", "a2"),
            ("g2", "N", "f1"),
            ("g3", "Id N a2 (suc (suc zero))", "refl"),
            ("g4", "T", "t zero"),
        ],
    ),
    (
        "l.Ha",
        "from l.Da use d1, d2\nfrom l.Ga use g1\nfrom l.Ba use N, zero, suc, pick\nfrom l.Ia use i2\n",
        &[
            ("h1", "N", "d1"),
            ("h2", "N", "g1"),
            ("h3", "N", "i2"),
            ("h4", "N", "pick d1 i2"),
        ],
    ),
    (
        "l.Ia",
        "from l.Ba use N, zero, suc\n\naxiom pub ax : N\n",
        &[("i1", "N", "zero"), ("i2", "N", "ax")],
    ),
    // (its lines are written by the walk)
    ("l.Pa", "", &[]),
    (
        "l.Pa.One",
        "from l.Ba use N, zero, suc\n",
        &[("a", "N", "zero")],
    ),
    (
        "l.Pa.Two",
        "from l.Ba use N, zero, suc\n",
        &[("a", "N", "suc zero")],
    ),
    (
        "l.Ka",
        "from l.Ba use N, zero, suc\n",
        &[("k1", "N", "l.Pa.a")],
    ),
];

/// The bodies that a declaration of the walk can have in place of its own: a hole, a hole with a name, a probe, a body that is refused, and two other values.
const BODIES: [&str; 6] = ["?", "?h", "{! zero !}", "N", "suc zero", "suc (suc zero)"];

/// The lines that the parent of the walk can have.
const PARENTS: [&str; 3] = [
    "pub mod One\npub mod Two\npub from l.Pa.One use *\n",
    "pub mod One\npub mod Two\npub from l.Pa.Two use *\n",
    "pub mod One\nmod Two\npub from l.Pa.One use *\n",
];

/// Where a walk stands.
struct Walked {
    /// by module and declaration: 0, its own body; else one of [`BODIES`], counted from 1
    body: Vec<Vec<usize>>,
    /// by module and declaration: its type is a hole
    open_type: Vec<Vec<bool>>,
    /// by module: how often its comment has changed
    comment: Vec<usize>,
    /// the argument of the data type's constructor is a hole
    open_data: bool,
    /// which of [`PARENTS`]
    parent: usize,
}

/// The text of the `k`th module of the walk.
fn walked_text(at: &Walked, k: usize) -> String {
    let (name, head, decls) = WALKED[k];
    let mut text = head.to_string();
    match name {
        "l.Ea" => {
            let argument = if at.open_data { "?" } else { "N" };
            text += &format!("\npub data T : Type 0 where\n  t : {argument} → T\n");
        }
        "l.Pa" => text += PARENTS[at.parent],
        _ => {}
    }
    text += "\n";
    if at.comment[k] > 0 {
        text += &format!("-- edit {}\n", at.comment[k]);
    }
    for (d, &(name, ty, body)) in decls.iter().enumerate() {
        let ty = if at.open_type[k][d] { "?" } else { ty };
        let body = match at.body[k][d] {
            0 => body,
            other => BODIES[other - 1],
        };
        let (mark, name) =
            (name.strip_prefix("instance ")).map_or(("", name), |name| ("instance ", name));
        text += &format!("{mark}abbrev pub {name} : {ty}\n{name} = {body}\n\n");
    }
    text
}

/// A WALK OF EDITS AND RUNS, made by a fixed rule. Each step digs a hole (in a body, with a name, as a probe, in a type, in a data type), fills one, fills all,
/// breaks a body, gives it another value, changes a comment or the parent's `mod` lines, or does nothing. Then it checks all the modules or some of them, in some order, under the flag or
/// without it, now and then for a caller that wants the session; mostly twice, with nothing edited between. Now and then one of the records is taken away, or both, or a checked file.
/// [`World::run_under`] holds every run to the road without the records and to a fresh run, row by row, goals and all. The test itself sees to it that the walk has runs under the flag in which a module
/// that states a hole or rests on one stands, runs in which some roots stand and some are visited, and runs in which a hole is told.
#[test]
fn a_walk_that_digs_and_fills_holes_says_what_a_fresh_run_says() {
    for layout in LAYOUTS {
        let met = walk_over_holes(818, 70, layout);
        assert!(
            met.iter().all(|&runs| runs >= 8),
            "{layout:?}: runs under the flag in which a module stood over a hole, in which some stood and some did not, in which a hole was told: {met:?}"
        );
    }
}

/// The same walk from sixteen other starts, each of two hundred steps, in both layouts.
#[test]
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing.rs, crates/antt-elab/src/judged.rs or crates/antt-elab/src/incr/reuse.rs"]
fn longer_walks_that_dig_and_fill_holes_say_what_a_fresh_run_says() {
    let starts: Vec<(u64, Layout)> = (1..=16)
        .flat_map(|start| LAYOUTS.map(|layout| (start, layout)))
        .collect();
    // (eight at a time)
    for some in starts.chunks(8) {
        std::thread::scope(|scope| {
            let walks: Vec<_> = (some.iter())
                .map(|&(start, layout)| scope.spawn(move || walk_over_holes(start, 200, layout)))
                .collect();
            for walk in walks {
                if let Err(panic) = walk.join() {
                    std::panic::resume_unwind(panic);
                }
            }
        });
    }
}

/// The walk of `steps` steps that begins at `start`. It gives the number of runs under the flag in which a module that states a hole or rests on one stood, of those in which some modules stood and some did
/// not, and of those in which a hole was told.
fn walk_over_holes(start: u64, steps: usize, layout: Layout) -> [usize; 3] {
    fn wanted_with_holes(opts: CheckOptions) -> CheckOptions {
        session_wanted(allow_holes(opts))
    }
    let mut at = Walked {
        body: WALKED
            .iter()
            .map(|(.., decls)| vec![0; decls.len()])
            .collect(),
        open_type: WALKED
            .iter()
            .map(|(.., decls)| vec![false; decls.len()])
            .collect(),
        comment: vec![0; WALKED.len()],
        open_data: false,
        parent: 0,
    };
    let every = WALKED.map(|(name, ..)| name);
    let laid: Vec<String> = (0..WALKED.len()).map(|k| walked_text(&at, k)).collect();
    let laid: Vec<(&str, &str)> = every.iter().zip(&laid).map(|(n, t)| (*n, &t[..])).collect();
    let mut w = world(&format!("walk-{start}"), layout, &laid);
    // (a generator of the plainest kind: the same walk in every run of the test)
    let mut state = start;
    let mut next = |below: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize % below
    };
    /// Says where a walk was when a comparison failed.
    struct At(
        u64,
        Layout,
        std::cell::Cell<usize>,
        std::cell::RefCell<String>,
    );
    impl Drop for At {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!(
                    "the walk over holes that begins at {}, {:?}, stopped at step {}: {}",
                    self.0,
                    self.1,
                    self.2.get(),
                    self.3.borrow()
                );
            }
        }
    }
    let place = At(start, layout, Default::default(), Default::default());
    let declared: Vec<(usize, usize)> = (WALKED.iter().enumerate())
        .flat_map(|(k, (.., decls))| (0..decls.len()).map(move |d| (k, d)))
        .collect();
    let mut met = [0; 3];
    for step in 0..steps {
        let mut what = String::from("no edit");
        if next(10) == 0 {
            for (k, d) in &declared {
                (at.body[*k][*d], at.open_type[*k][*d]) = (0, false);
            }
            at.open_data = false;
            what = "all is mended".into();
        }
        match next(100) {
            0..=44 => {
                let (k, d) = declared[next(declared.len())];
                let amiss = at.body[k][d] != 0 || at.open_type[k][d];
                if amiss && next(10) < 7 {
                    (at.body[k][d], at.open_type[k][d]) = (0, false);
                    what = format!("{}.{} is mended", every[k], WALKED[k].2[d].0);
                } else {
                    // (a plain hole half of the time; 0: the type)
                    let to = [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 5, 5, 6, 3, 4, 0][next(16)];
                    match to {
                        0 => at.open_type[k][d] = true,
                        body => at.body[k][d] = body,
                    }
                    what = format!("{}.{} gets {to}", every[k], WALKED[k].2[d].0);
                }
            }
            45..=54 => {
                let k = next(WALKED.len());
                at.comment[k] += 1;
                what = format!("a comment in {}", every[k]);
            }
            55..=59 => {
                at.open_data = !at.open_data;
                what = "the data type".into();
            }
            60..=65 => {
                at.parent = next(PARENTS.len());
                what = format!("the parent's lines {}", at.parent);
            }
            _ => {}
        }
        for (k, name) in every.iter().enumerate() {
            w.set(name, &walked_text(&at, k));
        }
        // now and then a record goes, or both; or a checked file, on both roads
        let gone = next(12);
        if gone == 0 || gone == 2 {
            let _ = std::fs::remove_file(w.record());
        }
        if gone == 1 || gone == 2 {
            let _ = std::fs::remove_file(w.record_of_the_flag());
        }
        if next(15) == 0 {
            let (name, of_the_flag) = (every[next(every.len())], next(2) == 0);
            for road in [WITH, WITHOUT] {
                let cache = if of_the_flag {
                    w.cache_of_the_flag(road)
                } else {
                    w.cache(road)
                };
                let _ = std::fs::remove_file(cache.path_of(name));
            }
            what += &format!(
                "; the checked file of {name} goes (of the flag's directory: {of_the_flag})"
            );
        }
        // two steps in three are over all the modules; the third over those that a mask picks, from some place on, round
        let (mask, from) = (
            next(1 << every.len()) | 1 << next(every.len()),
            next(every.len()),
        );
        let roots: Vec<&str> = (0..every.len())
            .map(|k| (k + from) % every.len())
            .filter(|k| step % 3 != 2 || mask & (1 << k) != 0)
            .map(|k| every[k])
            .collect();
        let under: Under = match (next(10) < 7, next(12) == 0) {
            (true, false) => allow_holes,
            (true, true) => wanted_with_holes,
            (false, false) => plainly,
            (false, true) => session_wanted,
        };
        place.2.set(step);
        // (three times in four it is run again, with nothing edited)
        for run in 0..1 + usize::from(next(4) != 0) {
            *place.3.borrow_mut() = format!(
                "{what}; record gone: {gone}; under the flag: {}; run {run}; roots {roots:?}",
                w.allows_holes(under)
            );
            let c = w.run_under(&roots, under);
            if w.allows_holes(under) {
                let standing = c.modules.iter().filter(|m| stands(how(m)));
                met[0] += usize::from(standing.clone().any(rests_on_a_hole));
                met[1] += usize::from((1..c.modules.len()).contains(&standing.count()));
                met[2] += usize::from(c.modules.iter().any(rests_on_a_hole));
            }
        }
    }
    met
}
