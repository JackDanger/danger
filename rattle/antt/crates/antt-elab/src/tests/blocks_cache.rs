// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks and the cache: the file is the unit, and a reader is held to what it asked of a block.

use crate::session::{Cache, CheckOptions, CheckedFile, MemoryModules, check_modules};

const HEAD: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";

/// Whether `Top` is accepted, and whether its file was taken.
fn checked(dir: &std::path::Path, low: &str, top: &str) -> (bool, bool) {
    let face = "pub use Low.X as Y\n";
    let low = format!("{HEAD}{low}");
    last_checked(dir, [("Low", &*low), ("Face", face), ("Top", top)])
}

fn last_checked(dir: &std::path::Path, files: [(&str, &str); 3]) -> (bool, bool) {
    let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
    let (dir, threads, top) = (dir.to_path_buf(), 0, [files[2].0.clone()]);
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads }),
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let mut files = MemoryModules(files.into_iter().collect());
        let c = check_modules(&top, &mut files, opts).expect("it opens");
        let top = c.module(&top[0]).expect("reported");
        let taken = matches!(top.checked_file, CheckedFile::Held(_));
        (c.accepted(), taken)
    })
}

#[test]
fn a_field_is_passed_on_out_of_a_block() {
    let room = super::axioms::Room::new("blocks-field");
    let low =
        "pub mod X where\n  pub record R : Type 0 where\n    pub x : N\n\npub from X use R.x\n";
    let top = "from Low use N, x\n\np : Low.X.R → N\np r = x r\n";
    let both = [(); 2].map(|()| checked(&room.0, low, top));
    assert_eq!(both, [(true, false), (true, true)]);
}

#[test]
fn a_nested_block_is_loaded_under_a_changed_reader() {
    let room = super::axioms::Room::new("blocks-nested");
    let low = |mark: &str| {
        format!("pub mod X where\n  {mark}mod Y where\n    abbrev pub g : N\n    g = z\n")
    };
    let top =
        |more: &str| format!("from Low use N, z\n\np : Path N Face.Y.Y.g z\np = λ _. z\n{more}");
    for (low, top, said) in [
        (low("pub "), top(""), (true, false)),
        (low("pub "), top("-- more\n"), (true, false)),
        (low(""), top("-- more\n"), (false, false)),
        (low(""), top(""), (false, false)),
    ] {
        assert_eq!(checked(&room.0, &low, &top), said, "{low}{top}");
    }
}

#[test]
fn a_childs_row_leads_to_a_block_that_is_not_pub() {
    let room = super::axioms::Room::new("blocks-row");
    let low = format!("pub mod Kid\n\n{HEAD}mod X where\n  abbrev pub f : N\n  f = z\n");
    for more in ["", "-- more\n"] {
        let top = format!("p : Path Low.N Low.Kid.X.f Low.z\np = λ _. Low.z\n{more}");
        let kid = ("Low.Kid", "pub mod G\nuse Low.X\n");
        let files = [("Low", &*low), kid, ("Low.Kid.G", &*top)];
        assert_eq!(last_checked(&room.0, files), (true, false), "{more}");
    }
}

fn low(mark: &str, f: &str, more: &str) -> String {
    format!(
        "pub mod X where\n  abbrev {mark}f : N\n  f = {f}\n{more}\npub mod W where\n  pub w : N\n  w = z\n"
    )
}

#[test]
fn a_reader_is_held_to_what_it_asked_of_a_block() {
    for way in ["from Low.X use f", "from Face.Y use f"] {
        let room = super::axioms::Room::new("blocks-asked");
        let top = format!("from Low use N, z\n{way}\n\np : Path N f z\np = λ _. z\n");
        let more = "  pub g : N\n  g = z\n";
        for (low, said) in [
            (low("pub ", "z", ""), (true, false)),
            (low("pub ", "z", ""), (true, true)),
            (low("pub ", "z", more), (true, true)),
            (low("", "z", more), (false, false)),
            (low("pub ", "s z", more), (false, false)),
        ] {
            assert_eq!(checked(&room.0, &low, &top), said, "{way}\n{low}");
        }
    }
}
