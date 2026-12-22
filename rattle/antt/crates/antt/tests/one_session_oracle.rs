// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one-session oracle.
//!
//! `antt check DIR` checks all the libraries of a project in ONE session (`antt_elab::session::check_project`).
//! THE CONTRACT: what it says of each module, and what it leaves in the cache directory, byte for byte,
//! is what a check of each library by itself says and leaves, dependencies first, each in a session of its own
//! (`check_library`), which is how `antt check DIR` worked before.
//!
//! Each tree goes through [`LEGS`], both ways, each way over a cache directory of its own. The one session is run on one
//! thread and again on four.
//!
//! These checks may leave modules unopened, and then read of a cached file its head alone. So the
//! check in one process is also held to two more: one that opens everything and reads every file whole (the same reports
//! and cache bytes), and one with no cache at all (the same verdicts and errors).
//!
//! UNDER A NATIVE EXTENSION two of the made-up trees go through the same again with `nat` enabled, and
//! two more that are made for it ([`project_with_natives`]). There a module may be left unopened as without an extension.
//! One leg changes a native value that other modules read. And once that is put back the
//! extension is taken away over the cache that was filled with it, put back, and enabled over a cache that was filled without it.
//!
//! `ANTT_BOTH_WAYS`, a list of folders with a colon between them, adds trees to those of the repository. It is for the large
//! ones, with `cargo test --release`. Such a tree is edited where it lies, and put back: its project file may list
//! libraries beside it. One that is written `nat=FOLDER` is checked with that extension enabled.
//!
//! A program of its own, not a libtest harness: its cases run one after another, each on many threads.

mod common;

#[path = "common/seen.rs"]
mod seen;

use antt_elab::session::{ModuleReport, Threads};
use antt_terms::native::{NativeRegistry, NativeSet};
use seen::*;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

type Stack = antt_terms::StackBudget;

/// [`seen::files_of`] without the records of what was judged. Such a file goes by the session's shape: which library is the session's own stands in its key, and in what a
/// line says of a module's library; and a check that opens everything makes none. So the roads of this oracle are not to leave it alike. (`schedule_oracle.rs` holds it to the same bytes
/// at every number of jobs, and antt-elab's `tests/standing.rs` in two directories.)
fn files_of(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut all = seen::files_of(dir);
    all.remove("judged");
    all.remove("judged-with-holes");
    all
}

/// By module: its verdict, its axioms and its header's warnings ([`stands`]); and, if this run elaborated it, how it stopped and every field of every
/// declaration's report but the two wall-clock counters and what says where a declaration came from.
type Said = BTreeMap<String, (String, Option<String>)>;

/// A module's verdict, the axioms that it declares as the run's list has them ([`antt_elab::session::axioms_of`]), those that it rests on, and what its header is
/// warned of beside unused leaves. A run says all four of every module, also of one that it loaded or left unopened.
fn stands(m: &ModuleReport) -> String {
    let axioms = antt_elab::session::axioms_of(std::slice::from_ref(m));
    let axioms: Vec<String> = axioms.iter().map(|a| a.whole_name()).collect();
    format!(
        "{}, axioms {axioms:?}, rests on {:?}, warned of {:?},",
        m.verdict().name(),
        m.rests_on,
        m.header_warnings
    )
}

fn said_of(m: &ModuleReport) -> (String, Option<String>) {
    let decls = m.decls.iter().map(|d| {
        let mut d = d.clone();
        (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
        (d.reused, d.record) = (false, antt_elab::session::RecordUse::NotAsked);
        format!("{d:?}")
    });
    let elaborated = m.origin.taken_from_its_file().is_none();
    let report = || {
        format!(
            "stopped {:?}\n{}",
            m.stopped,
            decls.collect::<Vec<_>>().join("\n")
        )
    };
    (stands(m) + &refusals(m), elaborated.then(report))
}

/// What a run says of a module's own refusals, also where the record of what was judged kept them.
fn refusals(m: &ModuleReport) -> String {
    (m.decls.iter())
        .filter(|d| d.blame() != antt_elab::session::Blame::Nobody && !d.assumed)
        .map(|d| format!("{REFUSED} {} {:?} {:?}", d.name, d.status, d.errors))
        .collect()
}

const REFUSED: &str = "\nrefused:";

/// Of a library: its name, the files under its source root that are no modules, each with why, and the names of the
/// modules reported for it.
type OfALibrary = (String, Vec<(PathBuf, String)>, Vec<String>);

/// What a way of checking showed: of each library, in the order checked, and of each module.
struct Shown {
    libraries: Vec<OfALibrary>,
    said: Said,
    /// by module: its verdict, its axioms and its header's warnings; and, if this run elaborated it, how it stopped and each declaration's name,
    /// status and errors. What a check over a cache has in common with one that has none ([`differs_from_fresh`])
    verdicts: Said,
}

fn verdicts_of(m: &ModuleReport) -> (String, Option<String>) {
    let decls = (m.decls.iter()).map(|d| format!("{} {:?} {:?}", d.name, d.status, d.errors));
    let elaborated = m.origin.taken_from_its_file().is_none();
    let report = || {
        format!(
            "stopped {:?}\n{}",
            m.stopped,
            decls.collect::<Vec<_>>().join("\n")
        )
    };
    (stands(m) + &refusals(m), elaborated.then(report))
}

/// How a tree is checked: on which stack, whether holes are allowed, which native extensions are enabled.
#[derive(Clone, Copy)]
struct How {
    stack: Stack,
    holes: bool,
    natives: NativeSet,
}

impl How {
    fn options(self, cache: Option<&Path>) -> antt_elab::session::CheckOptions {
        antt_elab::session::CheckOptions {
            // (as `antt check DIR` asks)
            session_wanted: false,
            natives: self.natives,
            ..options(self.stack, cache.map(|dir| (dir, 1)), self.holes)
        }
    }
}

/// Each library by itself, dependencies first. Of a module, what its OWN library's session says.
fn apart(project: &antt_elab::project::Project, how: How, cache: &Path) -> Shown {
    let (mut libraries, mut said) = (Vec::new(), Said::new());
    for lib in project.check_order() {
        let checked = antt_elab::session::check_library(project, lib, how.options(Some(cache)))
            .expect("a session");
        internal::none(internal::in_library(&checked));
        said.extend(checked.own_modules().map(|m| (m.name.clone(), said_of(m))));
        let mut names: Vec<String> = checked.modules.iter().map(|m| m.name.clone()).collect();
        names.sort();
        libraries.push((project.libraries[lib].name.clone(), checked.unusable, names));
    }
    Shown {
        libraries,
        said,
        verdicts: Said::new(),
    }
}

/// All in one session, under `opts`.
fn together(
    project: &antt_elab::project::Project,
    opts: antt_elab::session::CheckOptions,
    jobs: Option<usize>,
) -> Shown {
    let opts = antt_elab::session::CheckOptions {
        places: jobs.map(|jobs| std::sync::Arc::new(Threads::new(jobs, || None).lending()) as _),
        ..opts
    };
    let checked = antt_elab::session::check_project(project, &project.check_order(), opts)
        .expect("a session");
    assert!(checked.unlisted.is_none(), "{:?}", checked.unlisted);
    internal::none(internal::in_library(&checked.session));
    let modules = &checked.session.modules;
    let libraries = (checked.libraries.into_iter())
        .map(|part| {
            let mut names: Vec<String> =
                (part.modules.iter().map(|&at| modules[at].name.clone())).collect();
            names.sort();
            let name = project.libraries[part.library].name.clone();
            (name, part.unusable, names)
        })
        .collect();
    Shown {
        libraries,
        said: modules
            .iter()
            .map(|m| (m.name.clone(), said_of(m)))
            .collect(),
        verdicts: modules
            .iter()
            .map(|m| (m.name.clone(), verdicts_of(m)))
            .collect(),
    }
}

/// The first difference between two ways of checking, which `ways` names.
fn differ(a: &Shown, b: &Shown, ways: (&str, &str)) -> Option<String> {
    let (first, second) = ways;
    if let Some((x, y)) = (a.libraries.iter().zip(&b.libraries)).find(|(x, y)| x != y) {
        return Some(format!("of a library, {first}: {x:?}\n{second}: {y:?}"));
    }
    if !a.said.keys().eq(b.said.keys()) {
        let (x, y): (Vec<_>, Vec<_>) = (a.said.keys().collect(), b.said.keys().collect());
        return Some(format!("other modules: {x:?}\nagainst {y:?}"));
    }
    (a.said.iter().zip(b.said.values())).find_map(|((name, x), y)| {
        if x.0 != y.0 {
            return Some(format!("{name}: {} {first}; {} {second}", x.0, y.0));
        }
        // (Which modules a run elaborates is compared too: both ways go over caches that hold the same. But whether refusals are kept goes by the record.)
        let kept = x.0.contains(REFUSED) && x.1.is_none() != y.1.is_none();
        if x.1 != y.1 && !kept {
            let spell = |s: &Option<String>| s.clone().unwrap_or_else(|| "(not elaborated)".into());
            let (x, y) = (spell(&x.1), spell(&y.1));
            let (x, y) = from_the_difference(&x, &y);
            return Some(format!("{name}: {first} …{x}\n{second} …{y}"));
        }
        None
    })
}

/// The first difference between a check with no cache and one over a cache: in a module's verdict, its axioms and its header's warnings, and, of a module
/// that both elaborated, in how it stopped and in each declaration's name, status and errors. (Steps are not held: a
/// group that is installed from its record states the steps of the run that recorded it.)
fn differs_from_fresh(fresh: &Shown, cached: &Shown) -> Option<String> {
    let (fresh, cached) = (&fresh.verdicts, &cached.verdicts);
    if !fresh.keys().eq(cached.keys()) {
        return Some("other modules with no cache than over one".into());
    }
    (fresh.iter().zip(cached.values())).find_map(|((name, x), y)| match (&x.1, &y.1) {
        _ if x.0 != y.0 => Some(format!("{name}: {} with no cache; {} over one", x.0, y.0)),
        (Some(x), Some(y)) if x != y => {
            let (x, y) = from_the_difference(x, y);
            Some(format!("{name}: with no cache …{x}\nover one …{y}"))
        }
        _ => None,
    })
}

/// A project of three libraries for a run under `nat`, written under the temporary directory afresh. `base.Sums` has a
/// native sum that nothing in its own module holds to a value ([`TELLING`]); `base.Pins` and `mid.Over` do, by native
/// answers. `base.Plain` imports no extension. `mid.Over` imports the extension and `base.Sums`; `mid.Beside` reaches a
/// module that imports the extension and imports none itself. `top.All` reaches both of `mid`'s. With `wrong`, `top.Wrong` states a
/// sum that is false but in the leg "a value changed". So no run finds a cached file that holds for it: each elaborates it, and
/// first opens what it reaches. Without it a run with nothing changed opens nothing: only there does a fault show that lets
/// a file be LEFT which should not be taken.
fn project_with_natives(tag: &str, wrong: bool) -> PathBuf {
    let root =
        std::env::temp_dir().join(format!("antt-{tag}-natives-{wrong}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let nat = "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌\n";
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "top", "src": "top", "mounts": {"mid": "mid", "base": "base"}}"#
                .to_string(),
        ),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"base": "../base"}}"#.to_string(),
        ),
        (
            "base/antt-project.json",
            r#"{"name": "base", "src": "."}"#.to_string(),
        ),
        (
            "base/Sums.antt",
            format!("{nat}\nabbrev pub five : ℕᴺ\nfive = 2 +ᴺ 3\n"),
        ),
        (
            "base/Pins.antt",
            format!("{nat}from base.Sums use five\n\nabbrev pub sum : Id ℕᴺ five 5\nsum = refl\n"),
        ),
        (
            "base/Plain.antt",
            "abbrev pub p : Type 1\np = Type 0\n".to_string(),
        ),
        (
            "mid/Over.antt",
            format!(
                "{nat}from base.Sums use five\n\nabbrev pub ten : Id ℕᴺ (five +ᴺ five) 10\nten = refl\n\nabbrev pub big : Id ℕᴺ (100000 *ᴺ 100000) 10000000000\nbig = refl\n"
            ),
        ),
        (
            "mid/Beside.antt",
            "use base.Sums\nfrom base.Plain use p\n\nabbrev pub q : Type 1\nq = p\n".to_string(),
        ),
        (
            "top/All.antt",
            "use mid.Over\nfrom mid.Beside use q\n\nabbrev pub r : Type 1\nr = q\n".to_string(),
        ),
        (
            "top/Wrong.antt",
            format!("{nat}from base.Sums use five\n\nabbrev wrong : Id ℕᴺ five 6\nwrong = refl\n"),
        ),
    ] {
        if file == "top/Wrong.antt" && !wrong {
            continue;
        }
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        common::write(path, text).expect("written");
    }
    root
}

/// A project of five libraries, written under the temporary directory afresh, with the shapes that one session first
/// puts into one kernel. `one` and `two` both rest on `base` and not on each other, and each has a `Util` of its own. `top`
/// rests on all three. `solo` rests on nothing, and has a `Util` too. `two.Peek` imports `one.Util`, which `two` does not
/// declare: it is refused, though the session holds that module. In `one.Uses`, which of `a` and `b` conversion unfolds first
/// decides how many steps an implicit argument takes to solve. It is `a`, since `one` stands over `base`, though `b`'s module stands
/// higher over what it imports than `a`'s does: so a module's rank must go by its library in the one session too.
fn project_of_five(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-{tag}-five-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    for (file, text) in [
        (
            "antt-project.json",
            r#"{"name": "all", "mounts": {"top": "top", "base": "base", "one": "one", "two": "two", "solo": "solo"}}"#,
        ),
        ("src/Lib.antt", ""),
        (
            "top/antt-project.json",
            r#"{"name": "top", "src": ".", "mounts": {"one": "../one", "two": "../two", "base": "../base"}}"#,
        ),
        ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
        (
            "one/antt-project.json",
            r#"{"name": "one", "src": ".", "mounts": {"base": "../base"}}"#,
        ),
        (
            "two/antt-project.json",
            r#"{"name": "two", "src": ".", "mounts": {"base": "../base"}}"#,
        ),
        ("solo/antt-project.json", r#"{"name": "solo", "src": "."}"#),
        ("base/C.antt", "abbrev pub c : Type 1\nc = Type 0\n"),
        (
            "base/B.antt",
            "from base.C use c\n\nabbrev pub b : Type 1\nb = c\n",
        ),
        (
            "base/A.antt",
            "from base.B use b\n\nabbrev pub a : Type 1\na = b\n",
        ),
        (
            "base/Bool.antt",
            "pub data Bool : Type 0 where\n  true false : Bool\n\nabbrev pub not : Bool → Bool\nnot true = false\nnot false = true\n",
        ),
        (
            "one/Util.antt",
            "from base.Bool use Bool, true, not\n\nabbrev pub u : Bool\nu = not (not true)\n",
        ),
        (
            "one/Main.antt",
            "from base.A use a\nfrom one.Util use u\n\nabbrev pub m : Type 1\nm = a\n",
        ),
        ("two/Util.antt", "abbrev pub v : Type 2\nv = Type 1\n"),
        (
            "two/Main.antt",
            "from base.A use a\nfrom two.Util use v\n\nabbrev pub m : Type 2\nm = v\n",
        ),
        (
            "two/Peek.antt",
            "from base.Bool use Bool\nfrom one.Util use u\n\nabbrev pub p : Bool\np = u\n",
        ),
        (
            "top/T.antt",
            "from base.Bool use Bool, not\nfrom one.Util use u\nfrom two.Main use m\n\nabbrev pub t : Bool\nt = not u\n\nabbrev pub tm : Type 2\ntm = m\n",
        ),
        ("solo/Util.antt", "abbrev pub u : Type 1\nu = Type 0\n"),
        (
            "base/N.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
        ),
        (
            "base/Pad.antt",
            "from base.N use ℕ, zero\n\nabbrev pub pad : ℕ\npad = zero\n",
        ),
        (
            "base/Bee.antt",
            "from base.N use ℕ\nfrom base.Pad use pad\n\nabbrev pub b : ℕ → ℕ\nb n = n\n",
        ),
        (
            "one/Ay.antt",
            "from base.N use ℕ\n\nabbrev pub a : ℕ → ℕ\na n = n\n",
        ),
        (
            "one/Uses.antt",
            "from base.N use ℕ, zero\nfrom one.Ay use a\nfrom base.Bee use b\n\nabbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\nabbrev pub uses : ℕ\nuses = pick refl\n",
        ),
    ] {
        let path = root.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        common::write(path, text).expect("written");
    }
    root
}

/// The modules of the project at `root` that a check with no cache does not accept.
fn not_accepted(root: &Path, how: How) -> Vec<String> {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
        .expect("a project file");
    let shown = together(&project, how.options(None), None);
    (shown.said.into_iter())
        .filter(|(_, (stands, _))| !stands.starts_with("accepted,"))
        .map(|(module, _)| module)
        .collect()
}

/// Every `.antt` file under `dir`, sorted.
fn sources(dir: &Path) -> Vec<PathBuf> {
    let mut all = Vec::new();
    for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        match e.path() {
            p if p.is_dir() => all.extend(sources(&p)),
            p if p.extension().is_some_and(|x| x == "antt") => all.push(p),
            _ => {}
        }
    }
    all.sort();
    all
}

/// A copy of the tree at `from` under the temporary directory, to edit.
fn copy_of(from: &Path, n: usize) -> PathBuf {
    fn copy(from: &Path, to: &Path) {
        std::fs::create_dir_all(to).expect("a directory");
        for e in std::fs::read_dir(from).expect("a directory").flatten() {
            let (p, to) = (e.path(), to.join(e.file_name()));
            match p.is_dir() {
                true => copy(&p, &to),
                false => drop(std::fs::copy(&p, &to).expect("copied")),
            }
        }
    }
    let to = std::env::temp_dir().join(format!("antt-one-session-tree-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&to);
    copy(from, &to);
    to
}

/// From nothing; again with nothing changed; after every seventh file has got one more declaration; after those files
/// are put back; after a value that other modules read has changed ([`TELLING`]), and after it is put back; and from nothing
/// with holes allowed.
const LEGS: [&str; 7] = [
    "from nothing",
    "nothing changed",
    "after edits",
    "the edits undone",
    "a value changed",
    "the value put back",
    "from nothing, holes allowed",
];

/// In [`project_with_natives`]: a file, a text in it, and what the leg "a value changed" puts in its place. The module itself
/// stays accepted. What its readers recorded of it goes stale, and two of them become false: a run that took their cached
/// files would say yes where a run with no cache says no. (A tree that has no such file goes through that leg unchanged:
/// none of the repository's has one.)
const TELLING: (&str, &str, &str) = ("base/Sums.antt", "2 +ᴺ 3", "2 +ᴺ 4");

/// The differences that the tree at `root` shows with the extensions `natives` enabled, and how many comparisons were made.
fn both_ways(root: &Path, stack: Stack, natives: NativeSet) -> (usize, Vec<String>) {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
        .expect("a project file");
    let caches = std::env::temp_dir().join(format!("antt-one-session-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&caches);
    let edited: Vec<(PathBuf, String)> = (sources(root).into_iter().step_by(7))
        .map(|p| (p.clone(), std::fs::read_to_string(&p).expect("text")))
        .collect();
    let (mut runs, mut failures) = (0, Vec::new());
    for leg in LEGS {
        for (p, text) in &edited {
            let more = "\n\nabbrev oneMoreForTheOracle : Type 1\noneMoreForTheOracle = Type 0\n";
            let more = if leg == "after edits" { more } else { "" };
            common::write(p, format!("{text}{more}")).expect("written");
        }
        let (file, from, to) = TELLING;
        if let Ok(text) = std::fs::read_to_string(root.join(file)) {
            let text = match leg == "a value changed" {
                true => text.replace(from, to),
                false => text.replace(to, from),
            };
            common::write(root.join(file), text).expect("written");
        }
        let holes = leg == "from nothing, holes allowed";
        if holes {
            let _ = std::fs::remove_dir_all(&caches);
        }
        let how = How {
            stack,
            holes,
            natives,
        };
        let reference = apart(&project, how, &caches.join("apart"));
        let files = files_of(&caches.join("apart"));
        let mut in_one_process = None;
        for (way, jobs) in [("in one process", None), ("on threads", Some(4))] {
            let cache = caches.join(way.replace(' ', "-"));
            let shown = together(&project, how.options(Some(&cache)), jobs);
            runs += 1;
            if let Some(d) = differ(&reference, &shown, ("by itself", "in the one session"))
                .or_else(|| compare_files(&files, &files_of(&cache)))
            {
                failures.push(format!("{}, {leg}, {way}: {d}", root.display()));
            }
            in_one_process.get_or_insert(shown);
        }
        let mut held = |what: &str, difference: Option<String>| {
            runs += 1;
            failures.extend(difference.map(|d| format!("{}, {leg}, {what}: {d}", root.display())));
        };
        // a check that opens everything leaves the same bytes; one with no cache says the same
        let cache = caches.join("all-opened");
        let wanted = antt_elab::session::CheckOptions {
            session_wanted: true,
            ..how.options(Some(&cache))
        };
        let opened = together(&project, wanted, None);
        held("all opened", compare_files(&files, &files_of(&cache)));
        let shown = in_one_process.expect("the first way");
        let ways = ("with all opened", "with modules left unopened");
        held("all opened, what it says", differ(&opened, &shown, ways));
        let fresh = together(&project, how.options(None), None);
        held("with no cache", differs_from_fresh(&fresh, &shown));
        // the extension taken away, over the cache that was filled with it: as with no cache, and no module's file is
        // harmed. (A pack of records is written anew for a module that is elaborated: its keys carry the set)
        // (at the last leg before the caches are emptied: the packs of records that these runs write are their own)
        if leg == "the value put back" && !natives.is_empty() {
            let without = How {
                natives: NativeSet::none_of(natives.registry()),
                ..how
            };
            let cache = caches.join("in-one-process");
            let cached = together(&project, without.options(Some(&cache)), None);
            let fresh = together(&project, without.options(None), None);
            held("without the extension", differs_from_fresh(&fresh, &cached));
            let on_threads = caches.join("on-threads");
            let copied = together(&project, without.options(Some(&on_threads)), Some(4));
            held(
                "without the extension, on threads",
                differs_from_fresh(&fresh, &copied),
            );
            let modules_files = |mut all: BTreeMap<String, Vec<u8>>| {
                all.retain(|name, _| !name.starts_with("records/"));
                all
            };
            let before = modules_files(files.clone());
            for (what, cache) in [
                ("without the extension, the cache", &cache),
                ("without the extension, on threads, the cache", &on_threads),
            ] {
                held(
                    what,
                    compare_files(&before, &modules_files(files_of(cache))),
                );
            }
            // with it again, over that same cache; and over a cache that a run without it filled
            let with = together(&project, how.options(None), None);
            let again = together(&project, how.options(Some(&cache)), None);
            held(
                "with the extension again",
                differs_from_fresh(&with, &again),
            );
            let other = caches.join("filled-without");
            together(&project, without.options(Some(&other)), None);
            let over = together(&project, how.options(Some(&other)), None);
            held(
                "over a cache filled without it",
                differs_from_fresh(&with, &over),
            );
        }
    }
    let _ = std::fs::remove_dir_all(&caches);
    (runs, failures)
}

fn main() {
    let (runs, failures) = antt_terms::with_large_stack(|stack| {
        let errors = project_with_errors("one-session-oracle");
        let five = project_of_five("one-session-oracle");
        let natives = [true, false].map(|wrong| project_with_natives("one-session-oracle", wrong));
        let registry = NativeRegistry::new(antt_native::ALL);
        let (none, nat) = (
            NativeSet::none_of(registry),
            registry.select("nat").expect("nat"),
        );
        let mut trees = vec![
            (antt_root().join("lib"), none),
            (errors.clone(), none),
            (five.clone(), none),
        ];
        trees.extend(fixture_libraries().into_iter().map(|tree| (tree, none)));
        trees.extend([&natives[0], &natives[1], &errors, &five].map(|tree| (tree.clone(), nat)));
        let (mut runs, mut failures) = (0, Vec::new());
        // (two ways of checking agree on a refusal too: the shapes that [`project_of_five`] is for are there only if its texts are read)
        let how = How {
            stack,
            holes: false,
            natives: none,
        };
        let refused = not_accepted(&five, how);
        if refused != ["two.Peek"] {
            failures.push(format!(
                "{}: of the five libraries' modules two.Peek alone is to be refused, and these are: {refused:?}",
                five.display()
            ));
        }
        for (n, (tree, enabled)) in trees.iter().enumerate() {
            let tree = copy_of(tree, n);
            let (r, f) = both_ways(&tree, stack, *enabled);
            runs += r;
            failures.extend(f);
            let _ = std::fs::remove_dir_all(tree);
        }
        let more = std::env::var("ANTT_BOTH_WAYS").unwrap_or_default();
        // (one that begins with `nat=` is checked with that extension enabled)
        for tree in more.split(':').filter(|t| !t.is_empty()) {
            let (tree, enabled) = match tree.strip_prefix("nat=") {
                Some(tree) => (tree, nat),
                None => (tree, none),
            };
            let (r, f) = both_ways(Path::new(tree), stack, enabled);
            runs += r;
            failures.extend(f);
        }
        let _ = std::fs::remove_dir_all(errors);
        let _ = std::fs::remove_dir_all(five);
        for tree in natives {
            let _ = std::fs::remove_dir_all(tree);
        }
        (runs, failures)
    });
    if !failures.is_empty() {
        eprintln!(
            "ONE-SESSION-ORACLE: {} difference(s) from what a check of each library by itself says or leaves in the cache (the reference). What antt says of a project must not depend on its libraries being checked in one session:\n{}",
            failures.len(),
            failures.join("\n")
        );
        std::process::exit(1);
    }
    println!(
        "ONE-SESSION-ORACLE: {runs} checks of a project in one session said and left what a check of each library by itself does"
    );
}
