// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The oracle for `use` leaves that nothing uses.
//!
//! THE CONTRACT: a leaf that antt calls unused can be taken off its line, and nothing moves. Not a verdict, not a kernel item's content hash,
//! not what an item mentions or what its check read (the numbers by which conversion chooses what to unfold first are among the reads), not
//! a step.
//!
//! A tree is checked without a cache. Every leaf that the check calls unused is taken off, all at once, in a copy of the tree. The copy is
//! checked, and the two runs are compared, declaration by declaration and item by item. The second run is to call nothing unused.
//!
//! NOT COMPARED: the words of goals and notes. How a name is printed goes by what the header brings, so they may write a name otherwise. Places, which
//! move with the header's lines. A module that was in the session only for a line that is gone: what the second run no longer holds.
//!
//! OVER A CACHE ([`over_a_cache`]). The line of a checked file that states the module's unused leaves counts for the module's
//! place in the unfolding order. So a tree goes through a row of states over ONE cache directory. The files that hold such leaves are edited in two
//! ways: the leaves are taken off, or `pub` is written before each unmarked line that holds one, which makes the line count. First all of them are
//! edited, then every other one, so that a module is taken from its file, list and all, while a module below or above it changes. Between two
//! edits the tree is as it was. In each
//! state the run over the cache is held to a run from nothing: in the leaves that are called unused, what else the header is warned of, each reported declaration's verdict,
//! each kernel item's hashes and mentions, and each definition's number in the unfolding order. In half of the states that run has two more
//! threads, as `Cache::threads` is under `-j 3`; the run from nothing has one.
//!
//! UNOPENED. In each state a second run goes over a copy of the cache as the state found it, with `CheckOptions::session_wanted` false, the flag
//! that `antt check DIR` sets. It leaves a file that holds unopened, and says of the module what the file's head says, the unused leaves among
//! that. It is held to the run from nothing in the same things, but that it need not hold an item: its session holds none of a module that
//! was left unopened (tests/incremental_oracle.rs holds that module by module).
//!
//! UNDER `-j`, besides: tests/walks_oracle.rs and tests/schedule_oracle.rs hold a run on threads to a run on one, in what
//! tests/common/seen.rs sees, and each module's unused leaves and its header's other warnings are among that.
//!
//! NOT COVERED: leaves one by one (all of a file's go at once).

mod common;

use antt_elab::cst::{Decl, UseDecl, UseTree};
use antt_elab::span::Span;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[path = "common/seen.rs"]
mod seen;
use seen::*;

/// `src` without the leaves of its `use` lines that stand at `unused` (`antt_elab::session::ModuleReport::unused`). A group that is left empty goes
/// with them, and so does a line. A line of which something stays is written anew on one line, and a comment that stood inside it is lost.
fn without(src: &str, unused: &[Span], stack: antt_terms::StackBudget) -> String {
    let (toks, cst) = antt_elab::parse_file(src, stack).expect("a text that was checked parses");
    let text = |t| toks.text(src, t);
    let gone = |path| {
        unused
            .iter()
            .any(|leaf| leaf.start == toks.span(path).start)
    };
    fn kept(
        line: &UseDecl,
        tree: &UseTree,
        text: &dyn Fn(antt_elab::token::TokIx) -> String,
        gone: &dyn Fn(antt_elab::token::TokIx) -> bool,
    ) -> Option<String> {
        match tree {
            UseTree::Leaf { path, .. } if gone(*path) => None,
            UseTree::Leaf {
                syntax,
                path,
                alias,
            } => Some(format!(
                "{}{}{}",
                syntax.map_or(String::new(), |word| text(word) + " "),
                text(*path),
                alias.map_or(String::new(), |(_, name)| format!(" as {}", text(name)))
            )),
            UseTree::Group { path, items, .. } => {
                let inner: Vec<String> = (items.iter())
                    .filter_map(|i| kept(line, line.item(*i), text, gone))
                    .collect();
                (!inner.is_empty())
                    .then(|| format!("from {} use {}", text(*path), inner.join(", ")))
            }
        }
    }
    // (from the last line to the first, so that the places before a cut stand)
    let mut out = src.to_string();
    let mut lines: Vec<&UseDecl> = Vec::new();
    for d in &cst.file {
        let mut d = cst.decl(*d);
        while let Decl::Marked { inner, .. } = d {
            d = cst.decl(*inner);
        }
        if let Decl::Use(line) = d {
            lines.push(line);
        }
    }
    for line in lines.into_iter().rev() {
        let leaves = line.leaves(false, false);
        if !leaves.iter().any(|leaf| gone(leaf.path)) {
            continue;
        }
        let (first, last) = line.span_tokens();
        let (start, end) = (
            toks.span(first).start as usize,
            toks.span(last).end as usize,
        );
        match kept(line, &line.tree, &|t| text(t).to_string(), &gone) {
            Some(line) => out.replace_range(start..end, &line),
            // (with the marks before the word, and the end of the line)
            None => {
                let from = src[..start].rfind('\n').map_or(0, |at| at + 1);
                let to = src[end..].find('\n').map_or(src.len(), |at| end + at + 1);
                out.replace_range(from..to, "");
            }
        }
    }
    out
}

/// `src` with `pub` before each `use` line that has no mark and holds a leaf at one of `unused`. A leaf of a `pub` line counts as used.
fn marked_pub(src: &str, unused: &[Span], stack: antt_terms::StackBudget) -> String {
    let (toks, cst) = antt_elab::parse_file(src, stack).expect("a text that was checked parses");
    let called_unused = |leaf: &antt_elab::cst::UseLeaf| {
        let at = toks.span(leaf.path).start;
        unused.iter().any(|unused| unused.start == at)
    };
    let mut out = src.to_string();
    // (from the last line to the first, so that the places before a mark stand)
    for d in cst.file.iter().rev() {
        if let Decl::Use(line) = cst.decl(*d)
            && line.leaves(false, false).iter().any(called_unused)
        {
            out.insert_str(toks.span(line.span_tokens().0).start as usize, "pub ");
        }
    }
    out
}

/// What is compared of one run over the project at `root`, and the leaves that it called unused, by file.
struct Shot {
    /// by library, module and declaration: its status and its steps
    decls: BTreeMap<String, String>,
    /// by library and kernel item: its hashes and mentions; how it came in and what its check read
    items: BTreeMap<String, String>,
    unused: Vec<(PathBuf, Vec<Span>)>,
    /// what a run over a cache shares with one from nothing. By library, module and declaration: its status and the words of its refusal
    verdicts: BTreeMap<String, String>,
    /// by library and kernel item: its hashes and mentions; by library and definition: its number in the unfolding order
    hashes: BTreeMap<String, String>,
    /// by library and module: the places of the leaves that are called unused, and what else the header is warned of
    lists: BTreeMap<String, String>,
    /// how many modules were taken from their checked files with a list that is not empty
    believed: usize,
    /// how many of those were left unopened
    believed_unopened: usize,
    /// how many modules were left unopened whose header is warned of something else than an unused leaf
    warned_unopened: usize,
}

/// How a run goes over a cache.
#[derive(Clone, Copy)]
struct Over<'a> {
    /// the cache's directory
    dir: &'a Path,
    /// as `-j` counts them
    threads: usize,
    /// `CheckOptions::session_wanted`
    session_wanted: bool,
}

/// `cache`: the cache to go over. `None`: a run from nothing, which asks for the session.
fn shot(root: &Path, stack: antt_terms::StackBudget, cache: Option<Over<'_>>) -> Shot {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
        .expect("a project file");
    let mut shot = Shot {
        decls: BTreeMap::new(),
        items: BTreeMap::new(),
        unused: Vec::new(),
        verdicts: BTreeMap::new(),
        hashes: BTreeMap::new(),
        lists: BTreeMap::new(),
        believed: 0,
        believed_unopened: 0,
        warned_unopened: 0,
    };
    for lib in own_libraries(root, &project) {
        let name = &project.libraries[lib].name;
        // (as in `antt check` with no flag, the native extensions that are enabled are those that the project file names)
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let options = antt_elab::session::CheckOptions {
            natives: antt_terms::native::NativeSet::none_of(registry),
            session_wanted: cache.is_none_or(|over| over.session_wanted),
            ..options(stack, cache.map(|over| (over.dir, over.threads)), false)
        };
        let checked = antt_elab::session::check_library(&project, lib, options).expect("a session");
        // (a check that starts over asks for the session, so a run that was not to ask would be the other run over again, in silence)
        assert!(
            checked.first_attempt.is_none(),
            "library {name}: the check started over: a file of an honest cache that it had left unopened could not be loaded when it was wanted"
        );
        internal::none(internal::in_library(&checked));
        for m in &checked.modules {
            for d in &m.decls {
                // (with the words of a refusal, which say what went wrong where a leaf was needed after all)
                let refusal = d.errors.first().map(|e| e.message.finding());
                let said = format!("{:?} {:?} {refusal:?}", d.status, d.steps);
                (shot.decls).insert(format!("{name}: {}: {}", m.name, d.name), said);
                let said = format!("{:?} {refusal:?}", d.status);
                (shot.verdicts).insert(format!("{name}: {}: {}", m.name, d.name), said);
            }
            let warned_of = format!("{:?} {:?}", m.unused, m.header_warnings);
            (shot.lists).insert(format!("{name}: {}", m.name), warned_of);
            let loaded = m.origin.taken_from_its_file().is_some();
            shot.believed += usize::from(loaded && !m.unused.is_empty());
            let unopened = matches!(&m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened());
            shot.believed_unopened += usize::from(unopened && !m.unused.is_empty());
            shot.warned_unopened += usize::from(unopened && !m.header_warnings.is_empty());
            if let Some(path) = m.path.as_ref().filter(|_| !m.unused.is_empty()) {
                // (one name for one file, by whichever project's road it was come to)
                let path = std::fs::canonicalize(path).expect("a file");
                shot.unused.push((path, m.unused.clone()));
            }
        }
        let seen = seen(name, &checked);
        for (item, said) in &seen.items {
            (shot.hashes).insert(format!("{name}: {item}"), said.clone());
        }
        for d in checked.globals.defs().iter().flatten() {
            // (its module's)
            let number = (d.unfold_rank >> 64).to_string();
            (shot.hashes).insert(format!("{name}: the number of {}", d.name), number);
        }
        for (item, said) in seen.items.into_iter().chain(seen.ledger) {
            let row = shot.items.entry(format!("{name}: {item}")).or_default();
            row.push_str(&said);
            row.push('\n');
        }
    }
    shot
}

/// Copies the folder `from` to `to`, which is not there.
fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).expect("a folder");
    for entry in std::fs::read_dir(from).expect("a folder").flatten() {
        let (path, there) = (entry.path(), to.join(entry.file_name()));
        match path.is_dir() {
            true => copy(&path, &there),
            false => drop(std::fs::copy(&path, &there).expect("copied")),
        }
    }
}

/// The oracle over `trees`, folders under antt's root, each with a project file. They are copied together, as they lie, since a project may
/// list a library of another tree. It gives how many leaves it took off, and what differed.
fn take_them_off(tag: &str, trees: &[&str]) -> (usize, Vec<String>) {
    let base =
        std::env::temp_dir().join(format!("antt-unused-oracle-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    for tree in trees {
        copy(&antt_root().join(tree), &base.join(tree));
    }
    let trees: Vec<PathBuf> = trees.iter().map(|tree| base.join(tree)).collect();
    let found = antt_terms::with_large_stack(move |stack| {
        let before: Vec<Shot> = trees.iter().map(|tree| shot(tree, stack, None)).collect();
        let (mut taken, mut differs) = (0, Vec::new());
        // (a module of one tree is met again as a dependency of another's: it is to have the same list there)
        let mut by_file: BTreeMap<&Path, &[Span]> = BTreeMap::new();
        for (path, unused) in before.iter().flat_map(|shot| &shot.unused) {
            let first = *by_file.entry(path).or_insert(unused);
            if first != unused {
                differs.push(format!(
                    "{}: {} leaves are called unused in one session and {} in another",
                    path.display(),
                    first.len(),
                    unused.len()
                ));
            }
        }
        for (path, unused) in by_file {
            let src = std::fs::read_to_string(path).expect("a text");
            std::fs::write(path, without(&src, unused, stack)).expect("written");
            taken += unused.len();
        }
        for (tree, before) in trees.iter().zip(&before).filter(|_| taken > 0) {
            let after = shot(tree, stack, None);
            for (path, unused) in &after.unused {
                differs.push(format!(
                    "{}: {} leaves are still called unused",
                    path.display(),
                    unused.len()
                ));
            }
            for (what, before, after) in [
                ("declaration", &before.decls, &after.decls),
                ("item", &before.items, &after.items),
            ] {
                for (name, said) in after {
                    match before.get(name) {
                        Some(earlier) if earlier == said => {}
                        Some(earlier) => {
                            let (a, b) = from_the_difference(earlier, said);
                            differs.push(format!(
                                "{what} {name}: with the leaves …{a}… and without …{b}…"
                            ));
                        }
                        None => differs.push(format!("{what} {name}: only without the leaves")),
                    }
                }
            }
            // (a library's own declarations are all there still)
            let lost = (before.decls.keys()).filter(|name| !after.decls.contains_key(*name));
            let own = |name: &&String| {
                let (library, rest) = name.split_once(": ").expect("a library");
                rest.starts_with(&format!("{library}."))
            };
            differs.extend(
                lost.filter(own)
                    .map(|name| format!("declaration {name}: only with the leaves")),
            );
        }
        (taken, differs)
    });
    let _ = std::fs::remove_dir_all(&base);
    found
}

/// What [`over_a_cache`] found.
struct OverACache {
    /// in how many files a line was marked
    marked: usize,
    /// how many of a run's hashes, mentions and numbers the marks on every such line moved, in a run from nothing
    moved: usize,
    /// by leg, but for the first: how many modules were taken from their checked files with a list that is not empty
    believed: Vec<(&'static str, usize)>,
    /// by leg, but for the first: how many modules the run with `session_wanted` false left unopened with such a list
    believed_unopened: Vec<(&'static str, usize)>,
    /// by leg, but for the first: how many modules that run left unopened whose header is warned of something else than an unused leaf
    warned_unopened: Vec<(&'static str, usize)>,
    differs: Vec<String>,
}

/// The oracle over a cache, over `trees` as in [`take_them_off`], each with a cache directory of its own.
fn over_a_cache(tag: &str, trees: &[&str]) -> OverACache {
    let base = std::env::temp_dir().join(format!(
        "antt-unused-oracle-cache-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&base);
    for tree in trees {
        copy(&antt_root().join(tree), &base.join(tree));
    }
    let trees: Vec<(PathBuf, PathBuf)> = (trees.iter().enumerate())
        .map(|(n, tree)| (base.join(tree), base.join(format!("cache-{n}"))))
        .collect();
    let found =
        antt_terms::with_large_stack(move |stack| {
            // (a tree in whose sessions nothing is called unused has nothing to edit)
            let (trees, as_it_is): (Vec<&(PathBuf, PathBuf)>, Vec<Shot>) = (trees.iter())
                .map(|tree| (tree, shot(&tree.0, stack, None)))
                .filter(|(_, shot)| !shot.unused.is_empty())
                .unzip();
            let by_file: BTreeMap<&Path, &[Span]> = (as_it_is.iter().flat_map(|shot| &shot.unused))
                .map(|(path, unused)| (&**path, &**unused))
                .collect();
            // each file's text: as it is, with the leaves off, with the marks
            let (plain, off, marked) = (0, 1, 2);
            let texts: Vec<(PathBuf, [String; 3])> = (by_file.into_iter())
                .map(|(path, unused)| {
                    let src = std::fs::read_to_string(path).expect("a text");
                    let without = without(&src, unused, stack);
                    let with_marks = marked_pub(&src, unused, stack);
                    (path.to_path_buf(), [src, without, with_marks])
                })
                .collect();
            let mut found = OverACache {
                marked: (texts.iter())
                    .filter(|(_, text)| text[plain] != text[marked])
                    .count(),
                moved: 0,
                believed: Vec::new(),
                believed_unopened: Vec::new(),
                warned_unopened: Vec::new(),
                differs: Vec::new(),
            };
            // A leg: its name, the text that every other file gets, beginning with the first, and the text of the rest. (A checked file is believed for
            // the very text that it was written for, and the cache holds one for each module. So a list that is not empty is believed only of a file that
            // has the text of the leg before: between two edits the tree is as it was.)
            for (nth, (leg, even, odd)) in [
                ("cold", plain, plain),
                ("warm", plain, plain),
                ("with the leaves off", off, off),
                ("with the leaves back", plain, plain),
                ("with the lines marked", marked, marked),
                ("with the marks off", plain, plain),
                ("with every other file's lines marked", marked, plain),
                ("with those marks off", plain, plain),
                ("with the other files' lines marked", plain, marked),
                ("with those marks off too", plain, plain),
                ("with every other file's leaves off", off, plain),
                ("with those leaves back", plain, plain),
                ("with the other files' leaves off", plain, off),
                ("as it was", plain, plain),
            ]
            .into_iter()
            .enumerate()
            {
                for (n, (path, text)) in texts.iter().enumerate() {
                    std::fs::write(path, &text[[even, odd][n % 2]]).expect("written");
                }
                let (mut believed, mut believed_unopened, mut warned_unopened) = (0, 0, 0);
                for ((tree, cache), as_it_is) in trees.iter().zip(&as_it_is) {
                    let edited = (even, odd) != (plain, plain);
                    let fresh = edited.then(|| shot(tree, stack, None));
                    let fresh = fresh.as_ref().unwrap_or(as_it_is);
                    // (over the cache as this state found it, before the other run brings it up to date)
                    let copied = cache.with_extension("unasked");
                    if cache.is_dir() {
                        copy(cache, &copied);
                    }
                    let unasked = shot(
                        tree,
                        stack,
                        Some(Over {
                            dir: &copied,
                            threads: 1,
                            session_wanted: false,
                        }),
                    );
                    let _ = std::fs::remove_dir_all(&copied);
                    believed_unopened += unasked.believed_unopened;
                    warned_unopened += unasked.warned_unopened;
                    let cached = shot(
                        tree,
                        stack,
                        Some(Over {
                            dir: cache,
                            // (the odd states are those in which the tree is as it was)
                            threads: [1, 3][nth / 2 % 2],
                            session_wanted: true,
                        }),
                    );
                    believed += cached.believed;
                    if (even, odd) == (marked, marked) {
                        let same = |(name, said): &(&String, &String)| {
                            as_it_is.hashes.get(*name) == Some(*said)
                        };
                        found.moved += fresh.hashes.iter().filter(|row| !same(row)).count();
                    }
                    // (a module that is loaded reports no admitted declaration, and the session holds no item of one that is left unopened)
                    const ASKED: &str = "over the cache";
                    const UNASKED: &str = "over the cache with session_wanted false";
                    for (how, what, fresh, cached, all) in [
                        (
                            ASKED,
                            "what is warned of in the header of",
                            &fresh.lists,
                            &cached.lists,
                            true,
                        ),
                        (
                            ASKED,
                            "declaration",
                            &fresh.verdicts,
                            &cached.verdicts,
                            false,
                        ),
                        (ASKED, "item", &fresh.hashes, &cached.hashes, true),
                        (
                            UNASKED,
                            "what is warned of in the header of",
                            &fresh.lists,
                            &unasked.lists,
                            true,
                        ),
                        (
                            UNASKED,
                            "declaration",
                            &fresh.verdicts,
                            &unasked.verdicts,
                            false,
                        ),
                        (UNASKED, "item", &fresh.hashes, &unasked.hashes, false),
                    ] {
                        for (name, said) in cached {
                            match fresh.get(name) {
                                Some(from_nothing) if from_nothing == said => {}
                                Some(from_nothing) => {
                                    let (a, b) = from_the_difference(from_nothing, said);
                                    found.differs.push(format!(
                                        "{leg}, {what} {name}: from nothing …{a}… and {how} …{b}…"
                                    ));
                                }
                                None => (found.differs)
                                    .push(format!("{leg}, {what} {name}: only {how}")),
                            }
                        }
                        let lost = fresh
                            .keys()
                            .filter(|name| all && !cached.contains_key(*name));
                        (found.differs).extend(lost.map(|name| {
                            format!("{leg}, {what} {name}: from nothing, and not {how}")
                        }));
                    }
                }
                if leg != "cold" {
                    found.believed.push((leg, believed));
                    found.believed_unopened.push((leg, believed_unopened));
                    found.warned_unopened.push((leg, warned_unopened));
                }
            }
            found
        });
    let _ = std::fs::remove_dir_all(&base);
    found
}

fn holds(tag: &str, trees: &[&str], at_least: usize) {
    let (taken, differs) = take_them_off(tag, trees);
    assert!(
        differs.is_empty(),
        "UNUSED-ORACLE: {} difference(s) after {taken} leaves that antt calls unused were taken off their `use` lines. Such a leaf is one that nothing leans on, and its line counts for no module's place in the unfolding order:\n{}",
        differs.len(),
        differs
            .iter()
            .take(30)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    println!("UNUSED-ORACLE: {tag}: {taken} leaves taken off, and nothing differs");
    assert!(
        taken >= at_least,
        "PREMISE: {taken} leaves were taken off, and at least {at_least} were to be: the oracle has nothing to go by"
    );
}

/// The fixture libraries, whose unused leaves stay as they are. In `unfolding`, `PickF` has a line that would raise it over `PickQ` if it counted, and
/// `PickUses` would then have another body with the line than without.
#[test]
fn a_leaf_that_is_called_unused_can_go_in_the_fixture_libraries() {
    let root = antt_root();
    let trees: Vec<String> = (fixture_libraries().iter())
        .map(|tree| {
            let under = tree.strip_prefix(&root).expect("under antt's root");
            under.display().to_string()
        })
        .collect();
    for tree in &trees {
        let tag = tree.rsplit('/').next().expect("a folder's name");
        holds(tag, &[tree], 0);
    }
    // (the premise, over all of them together)
    let trees: Vec<&str> = trees.iter().map(String::as_str).collect();
    holds("all", &trees, 20);
}

/// The fixture libraries over a cache. In `unfolding`, the mark on `PickF`'s line raises it over `PickQ`, and `PickUses` gets another body.
#[test]
fn over_a_cache_the_unused_leaves_count_as_they_do_from_nothing() {
    let root = antt_root();
    let trees: Vec<String> = (fixture_libraries().iter())
        .map(|tree| {
            let under = tree.strip_prefix(&root).expect("under antt's root");
            under.display().to_string()
        })
        .collect();
    let trees: Vec<&str> = trees.iter().map(String::as_str).collect();
    let OverACache {
        marked,
        moved,
        believed,
        believed_unopened,
        warned_unopened,
        differs,
    } = over_a_cache("all", &trees);
    assert!(
        differs.is_empty(),
        "UNUSED-ORACLE: {} difference(s) between a run over a cache and a run from nothing, after edits to `use` lines that hold leaves which antt calls unused. What a checked file states of such leaves counts for its module's place in the unfolding order:\n{}",
        differs.len(),
        differs
            .iter()
            .take(30)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    println!(
        "UNUSED-ORACLE: over a cache: lines marked in {marked} files, which moved {moved} hashes, mentions or numbers; modules taken from their files with a list that is not empty: {believed:?}; left unopened with such a list, with session_wanted false: {believed_unopened:?}; and nothing differs from a run from nothing"
    );
    assert!(
        marked >= 5 && moved > 0,
        "PREMISE: lines were marked in {marked} files (at least 5 were to be), and in a run from nothing that moved {moved} hashes, mentions or numbers in the unfolding order (some were to move): the oracle has nothing to go by"
    );
    // (where every listed file is edited, or was in the leg before, none of them is taken from its file)
    for leg in [
        "warm",
        "with every other file's lines marked",
        "with those marks off",
        "with the other files' lines marked",
        "with those marks off too",
        "with every other file's leaves off",
        "with those leaves back",
        "with the other files' leaves off",
        "as it was",
    ] {
        assert!(
            believed.iter().any(|(l, n)| *l == leg && *n > 0),
            "PREMISE: {leg}, no module was taken from its checked file with a list of unused leaves that is not empty, so no such list was believed: {believed:?}"
        );
        assert!(
            believed_unopened.iter().any(|(l, n)| *l == leg && *n > 0),
            "PREMISE: {leg}, the run with session_wanted false left no module unopened with a list of unused leaves that is not empty, so no list was taken from a file's head: {believed_unopened:?}"
        );
        assert!(
            warned_unopened.iter().any(|(l, n)| *l == leg && *n > 0),
            "PREMISE: {leg}, the run with session_wanted false left no module unopened whose header is warned of a name that a member covers (fixtures/surface/libraries/shared-names has such headers), so no such warning was taken from a file's head: {warned_unopened:?}"
        );
    }
}

/// The library and the ports. Run by hand: once their unused leaves are gone there is nothing here to go by.
#[test]
#[ignore = "minutes long, and of use only while lib and the ports hold unused leaves"]
fn a_leaf_that_is_called_unused_can_go_in_lib_and_the_ports() {
    holds(
        "ports",
        &[
            "lib",
            "lib/native",
            "lib/native-text",
            "port/cubical",
            "port/collections",
            "port/seplogic",
        ],
        0,
    );
}

#[test]
fn the_leaves_are_taken_off_as_written() {
    let src = "pub from Aa use xx, yy as zz\nuse Bb\nunfoldable from Cc use Dd.ee, Dd.ff, gg\nfrom Hh use ii,\n  jj\n\nt : Type 1\nt = Type 0\n";
    let at = |leaf: &str| {
        let start = src.find(leaf).expect("it stands in the text") as u32;
        Span {
            start,
            end: start + leaf.len() as u32,
        }
    };
    antt_terms::with_large_stack(move |stack| {
        for (unused, expected) in [
            (vec![], src.to_string()),
            (vec!["yy as zz"], src.replace("use xx, yy as zz", "use xx")),
            (vec!["Bb"], src.replace("use Bb\n", "")),
            (
                vec!["Dd.ee", "Dd.ff"],
                src.replace("use Dd.ee, Dd.ff, gg", "use gg"),
            ),
            (
                vec!["Dd.ee", "Dd.ff", "gg"],
                src.replace("unfoldable from Cc use Dd.ee, Dd.ff, gg\n", ""),
            ),
            (vec!["ii"], src.replace("use ii,\n  jj", "use jj")),
        ] {
            let places: Vec<Span> = unused.iter().map(|leaf| at(leaf)).collect();
            assert_eq!(without(src, &places, stack), expected, "{unused:?}");
        }
    });
}
