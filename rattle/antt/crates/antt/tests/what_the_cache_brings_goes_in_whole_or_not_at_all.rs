// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group's saved record, and a cached module's file, go into the kernel whole or not at all.
//! Where the kernel refuses a later item of one, nothing of it stays, and the group or
//! the module is elaborated instead: the check then holds, and says, what a check without the cache does.
//!
//! No byte is forged: the size of the stack is in no cache key. A text is checked on a large stack,
//! then over the same cache on a small one, where the kernel cannot follow a deeply nested type.
//! Which sizes are small enough depends on the build, so each test looks for them.

mod common;

use antt_elab::session::{CheckOptions, Checked, DeclReport, check_path};
use std::path::{Path, PathBuf};

/// `N` under `depth` applications of `W`.
fn deep(depth: usize) -> String {
    (0..depth).fold("N".to_string(), |t, _| format!("W ({t})"))
}

/// A folder of one test's own, removed when dropped.
struct Scratch(PathBuf);
impl Scratch {
    fn new(tag: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("antt-part-way-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("the folder is made");
        Scratch(dir)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("the folder is made");
    for entry in std::fs::read_dir(from).expect("the folder is read") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("its type").is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).expect("the file is copied");
        }
    }
}

/// A check of `text` as `file` under `--allow-holes` over the cache in `cache`, or without one, on a
/// thread whose stack is large. antt is told that it has `stack` bytes of it, or all of it.
fn check(file: &Path, text: &str, cache: Option<&Path>, stack: Option<usize>) -> Checked {
    let (file, text, dir) = (
        file.to_path_buf(),
        text.to_string(),
        cache.map(Path::to_path_buf),
    );
    antt_terms::with_large_stack(move |all| {
        let stack = stack.map_or(all, antt_terms::StackBudget::at_thread_entry);
        let options = CheckOptions {
            allow_holes: true,
            cache: dir.map(|dir| antt_elab::session::Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        check_path(&file, &text, options)
    })
}

/// Check `text` over copies of the cache `cold`, on stacks from 2 MiB up in steps of half a MiB, and
/// hand each check to `look` with a phrase that tells the size and with a check of the same text on
/// the same stack without the cache, as far as the first that takes from the cache what the test
/// is about (`done` says so).
fn on_small_stacks(
    scratch: &Scratch,
    (file, text, cold): (&Path, &str, &Path),
    done: &dyn Fn(&Checked) -> bool,
    look: &mut dyn FnMut(&str, &Checked, &Checked),
) {
    for half_mib in 4..128 {
        let warm = scratch.0.join(format!("warm-{half_mib}"));
        copy_dir(cold, &warm);
        let c = check(file, text, Some(&warm), Some(half_mib << 19));
        if done(&c) {
            return;
        }
        let fresh = check(file, text, None, Some(half_mib << 19));
        look(&format!("on {half_mib} half-MiB of stack"), &c, &fresh);
    }
    panic!("64 MiB of stack are still too few");
}

/// What a check came to: where it stopped, each report's name, status and what it says that it
/// depends on, of the file and of the modules it read, and the name of every item that the kernel holds,
/// with whether it has a body.
fn came_to(c: &Checked) -> impl PartialEq + std::fmt::Debug {
    let said = |d: &DeclReport| {
        let (on, holes) = (d.depends_on_unadmitted.clone(), d.depends_on_holes.clone());
        (d.name.clone(), d.status.name(), d.assumed, on, holes)
    };
    let stopped =
        |e: &Option<antt_elab::elab::error::ElabError>| e.as_ref().map(|e| e.kind.clone());
    let g = &c.globals;
    let mut held: Vec<(String, bool)> = (g.defs().iter().flatten())
        .map(|d| (d.name.to_string(), d.body.is_assumed()))
        .chain((g.datas().iter().flatten()).map(|d| (d.sorts[0].name.to_string(), false)))
        .chain((g.records().iter().flatten()).map(|r| (r.name.to_string(), false)))
        .collect();
    held.sort();
    (
        stopped(&c.stopped),
        c.decls.iter().map(said).collect::<Vec<_>>(),
        (c.modules.iter())
            .map(|m| (m.name.clone(), stopped(&m.stopped)))
            .collect::<Vec<_>>(),
        held,
    )
}

fn report<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no report of {name}"))
}

/// The kernel's definitions with no body, and those that its trust report lists, each sorted, without the built-in axioms.
fn with_no_body(c: &Checked) -> (Vec<String>, Vec<String>) {
    let mut held: Vec<String> = (c.globals.defs().iter().flatten())
        .filter(|d| d.body.is_assumed() && !antt_elab::session::BUILT_IN_AXIOMS.contains(&&*d.name))
        .map(|d| d.name.to_string())
        .collect();
    let mut told: Vec<String> = (antt_elab::session::trust_but_for_idle_axioms(&c.globals)
        .assumed
        .iter())
    .map(|name| name.to_string())
    .collect();
    held.sort();
    told.sort();
    (held, told)
}

fn both(names: &[&str]) -> (Vec<String>, Vec<String>) {
    let names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
    (names.clone(), names)
}

/// Every member of a `mutual` block with a hole is admitted with no body, so the block's record holds
/// several such items: here `f`, then `g`, whose type is deep. It is deep as a term and not as a
/// text (a numeral is as many constructors), so that there are stacks on which antt reads the text and
/// the kernel's scope pass, all that an installed item gets, cannot follow the term.
#[test]
fn a_record_that_the_kernel_refuses_part_way_leaves_nothing() {
    let scratch = Scratch::new("record");
    // (checked as module `Blocks` of the `incr` fixture library)
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/surface/libraries/incr/src/Blocks.antt")
        .canonicalize()
        .expect("Blocks.antt");
    let text = String::from(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
         abbrev P : N → Type 0\nP n = N\n\n\
         mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\n\
         abbrev mutual\n  f : E → N\n  f ez = ?\n  f (es y) = z\n  g : O → P 20000\n  g (os x) = f x\n\n\
         abbrev after : N\nafter = z\n\n\
         abbrev uses-f : N\nuses-f = f ez\n\n\
         abbrev h : N\nh = ?\n\n\
         abbrev uses-h : N\nuses-h = h\n",
    );
    let cold = scratch.0.join("cold");
    let c = check(&file, &text, Some(&cold), None);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        with_no_body(&c),
        both(&["incr.Blocks.f", "incr.Blocks.g", "incr.Blocks.h"])
    );

    let installed = |c: &Checked| {
        let of_the_block = |d: &DeclReport| d.name == "f" && d.record.word() == "installed";
        c.decls.iter().any(of_the_block)
    };
    let (mut part_way, mut refused_again) = (0, 0);
    on_small_stacks(
        &scratch,
        (&file, &text, &cold),
        &installed,
        &mut |at, c, fresh| {
            // (on the smallest stacks antt cannot read the text either, or cannot resolve its names)
            let refused = |d: &&DeclReport| {
                let why = d.record.sentence().unwrap_or_default();
                d.record.word() == "declined" && why.contains("`incr.Blocks.g`")
            };
            let Some(block) = c.decls.iter().find(refused) else {
                return;
            };
            part_way += 1;
            assert_eq!(
                format!("{:?}", came_to(c)),
                format!("{:?}", came_to(fresh)),
                "{at}"
            );
            // where the block, elaborated instead, is refused for its depth there too:
            if block.status.name() != "rejected" {
                return;
            }
            refused_again += 1;
            // `f`, which went in before `g` was refused, is not there
            assert_eq!(with_no_body(c), both(&["incr.Blocks.h"]), "{at}");
            // each list of what rests on a hole is right
            let (after, uses_f, uses_h) =
                (report(c, "after"), report(c, "uses-f"), report(c, "uses-h"));
            assert_eq!(
                (after.status.name(), after.depends_on_holes.len()),
                ("admitted", 0),
                "{at}"
            );
            assert_eq!(
                (uses_f.status.name(), &*uses_f.depends_on_unadmitted),
                ("skipped", &["f".to_string()][..]),
                "{at}"
            );
            assert_eq!(
                (uses_h.status.name(), &*uses_h.depends_on_holes),
                ("admitted", &["h".to_string()][..]),
                "{at}"
            );
        },
    );
    assert!(
        part_way > 0,
        "on no stack could antt read the text and the kernel not follow `g`'s type"
    );
    assert!(
        refused_again > 0,
        "on no such stack was the block refused when it was elaborated"
    );
}

/// An imported module's file holds all its items: here `h`, which has a hole, then `deep`. A check that
/// loads the file does not read the module's source first, so every small stack comes to this.
#[test]
fn a_modules_file_that_the_kernel_refuses_part_way_leaves_nothing() {
    let scratch = Scratch::new("module");
    let src = scratch.0.join("project/src");
    std::fs::create_dir_all(&src).expect("the project's folder");
    let write = |path: PathBuf, text: &str| common::write(path, text).expect("a file is written");
    write(
        scratch.0.join("project/antt-project.json"),
        r#"{ "name": "probe" }"#,
    );
    write(
        src.join("A.antt"),
        &format!(
            "pub data N : Type 0 where\n  z : N\n\nabbrev W : Type 0 → Type 0\nW A = A\n\n\
             abbrev pub h : N\nh = ?\n\nabbrev deep : {}\ndeep = z\n",
            deep(3000)
        ),
    );
    write(
        src.join("C.antt"),
        "pub data M : Type 0 where\n  m : M\n\nabbrev pub k : M\nk = ?\n",
    );
    let (file, text) = (
        src.join("B.antt"),
        "from probe.C use M, k\nfrom probe.A use N, h\n\n\
         abbrev pub uses-k : M\nuses-k = k\n\nabbrev pub uses-h : N\nuses-h = h\n",
    );
    write(file.clone(), text);
    let cold = scratch.0.join("cold");
    let c = check(&file, text, Some(&cold), None);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(with_no_body(&c), both(&["probe.A.h", "probe.C.k"]));
    assert_eq!(report(&c, "uses-h").depends_on_holes, ["probe.A.h"]);
    // (the control: on a large stack the cache's file of `A` is loaded)
    let loaded_whole = |c: &Checked, name: &str| {
        let m = (c.modules.iter().find(|m| m.name == name)).expect(name);
        matches!(m.origin, antt_elab::session::ModuleOrigin::Artifact { .. })
    };
    let again = scratch.0.join("again");
    copy_dir(&cold, &again);
    assert!(loaded_whole(
        &check(&file, text, Some(&again), None),
        "probe.A"
    ));

    let loaded = |c: &Checked| loaded_whole(c, "probe.A");
    let mut part_way = 0;
    on_small_stacks(
        &scratch,
        (&file, text, &cold),
        &loaded,
        &mut |at, c, fresh| {
            part_way += 1;
            // `C`'s file is loaded and `A`'s is not: `A` is elaborated from its source instead
            assert!(
                loaded_whole(c, "probe.C") && !loaded_whole(c, "probe.A"),
                "{at}"
            );
            assert_eq!(
                format!("{:?}", came_to(c)),
                format!("{:?}", came_to(fresh)),
                "{at}"
            );
        },
    );
    assert!(
        part_way > 0,
        "the kernel follows `deep`'s type on 2 MiB of stack"
    );
}
