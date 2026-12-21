// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The walks oracle.
//!
//! With two places or more (`antt_elab::session::CheckOptions::places`; `-j N`) a library's modules are walked side by side on threads
//! (docs/parallelism.md, "Modules side by side"). THE CONTRACT is the schedule oracle's (tests/schedule_oracle.rs): what is said of a library is what
//! `check_library` says of it on one thread, whatever the schedule.
//!
//! This test goes through the library interface with places that draw from a seed ([`Drawn`]). Under an odd seed the modules' jobs are done on one thread in a drawn order, the same in
//! every run, and a walk's functions share no nodes. Under an even one they run on threads, which sleep a little as they begin, and find room or none by a draw. Under both, bodies are promised at once, and helpers come and
//! go by a draw. Each tree is checked as [`legs`] says, and everything tests/common/seen.rs sees, and the cache directory's files, are compared with one thread's. All but
//! [`Seen::ids`], which go by who did what when.
//!
//! A program of its own, not a libtest harness: its cases run one after another, each on many threads.

mod common;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

#[path = "common/seen.rs"]
mod seen;

use antt_elab::session::{CheckOptions, Places};
use seen::*;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};

/// So many places, and the seed of their draws. `None`: one thread.
type Schedule = Option<(usize, u64)>;

/// `opts` under that schedule. The cases are gone through several times, each time with other draws ([`ROUND`]).
fn under(schedule: Schedule, opts: CheckOptions) -> CheckOptions {
    let drawn = |(jobs, seed): (usize, u64)| -> Arc<dyn Places> {
        let seed = seed + ROUND.get();
        Arc::new(Drawn(seed.into(), jobs.into(), (jobs, seed)))
    };
    CheckOptions {
        places: schedule.map(drawn),
        ..opts
    }
}

/// Places by a draw: the state of the draws, how many are free, and how many there are with the seed.
struct Drawn(AtomicU64, AtomicUsize, (usize, u64));

/// How often there was room for a module beside another that was under way.
static SIDE_BY_SIDE: AtomicUsize = AtomicUsize::new(0);

/// How often a place was taken while a walk had one.
static HELPERS_CAME: AtomicUsize = AtomicUsize::new(0);

impl Drawn {
    fn one_in(&self, so_many: u64) -> bool {
        let next = |x: u64| {
            Some(
                x.wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407),
            )
        };
        let drawn = self.0.try_update(SeqCst, SeqCst, next).expect("always");
        (drawn >> 33).is_multiple_of(so_many)
    }
}

impl Places for Drawn {
    fn jobs(&self) -> usize {
        self.2.0
    }

    fn draws(&self) -> Option<u64> {
        Some(self.2.1).filter(|seed| seed % 2 == 1)
    }

    fn have_room_beside(&self, _: usize) -> bool {
        let room = !self.one_in(4);
        SIDE_BY_SIDE.fetch_add(usize::from(room), SeqCst);
        room
    }

    fn one_is_idle(&self) -> bool {
        !self.one_in(8) && self.1.load(SeqCst) > 0
    }

    fn one_is_wanted(&self) -> bool {
        if self.one_in(16) {
            std::thread::sleep(std::time::Duration::from_micros(300));
        }
        self.one_in(12)
    }

    fn take(&self) -> Option<usize> {
        if self.one_in(3) {
            std::thread::sleep(std::time::Duration::from_micros(self.0.load(SeqCst) >> 54));
        }
        let one_less = |free: usize| free.checked_sub(1);
        let taken = self.1.try_update(SeqCst, SeqCst, one_less).ok();
        let beside_a_walk = taken.is_some_and(|free| free < self.jobs());
        HELPERS_CAME.fetch_add(usize::from(beside_a_walk), SeqCst);
        taken
    }

    fn give_back(&self, _: usize) {
        self.1.fetch_add(1, SeqCst);
    }

    fn alone_for(&self) -> std::time::Duration {
        std::time::Duration::ZERO
    }
}

type Stack = antt_terms::StackBudget;

/// A leg's name, what it showed, and the cache directory's files after it.
type Leg = (&'static str, Vec<Seen>, BTreeMap<String, Vec<u8>>);

/// What a check told while it ran (`antt_elab::session::Event`): of a module that has begun its name, and of one that is done its name, its library, its
/// origin and its verdict.
type Heard = Vec<(String, Option<Said>)>;
type Said = (
    Option<String>,
    antt_elab::session::ModuleOrigin,
    antt_elab::session::Verdict,
);

thread_local! {
    /// While this is set the checks of this program want nothing of the session, as `antt check` does, so cached modules can be left unopened.
    static NO_SESSION: Cell<bool> = const { Cell::new(false) };
    /// While this is set the checks of this program have no listener. [`main`] sets it for the runs under seed 4, which every tree has: so
    /// what a check says and writes with a listener is held to what it says and writes without, over every tree.
    static NOBODY_LISTENS: Cell<bool> = const { Cell::new(false) };
    /// What is added to the seeds of the cases.
    static ROUND: Cell<u64> = const { Cell::new(0) };
    /// The step limit of the checks of this program, where it is not the default.
    static STEP_LIMIT: Cell<Option<u64>> = const { Cell::new(None) };
}

/// A listener that writes down what it hears.
fn listener() -> (
    antt_elab::session::Progress,
    std::sync::Arc<std::sync::Mutex<Heard>>,
) {
    use antt_elab::session::Event;
    let heard = std::sync::Arc::new(std::sync::Mutex::new(Heard::new()));
    let theirs = std::sync::Arc::clone(&heard);
    let progress = antt_elab::session::Progress::to(move |event| {
        theirs.lock().expect("no call panicked").push(match event {
            Event::Begun { module } => (module.to_string(), None),
            Event::Done {
                module,
                library,
                origin,
                verdict,
                ..
            } => {
                let said = (library.map(str::to_string), origin.clone(), verdict);
                (module.to_string(), Some(said))
            }
            Event::StartsOver => panic!("a check whose caller wants the session starts over"),
        })
    });
    (progress, heard)
}

/// A check of this program has a listener ([`NOBODY_LISTENS`] has the exception), and is held to what it told: that each
/// module is done is told once, with what its report says (in the order of the reports, unless `side_by_side`); and that it has begun is told at most once, before that.
fn held_to_what_was_told(
    heard: &Heard,
    checked: &antt_elab::session::LibraryChecked,
    side_by_side: bool,
) {
    let mut done: Vec<(String, Said)> = (heard.iter())
        .filter_map(|(module, said)| Some((module.clone(), said.clone()?)))
        .collect();
    if side_by_side {
        let reports = || checked.modules.iter().chain(&checked.opened_for_nothing);
        done.sort_by_key(|(module, _)| reports().position(|m| m.name == *module));
    }
    let listed = |of: &[antt_elab::session::ModuleReport]| -> Vec<(String, Said)> {
        let said = |m: &antt_elab::session::ModuleReport| {
            let said = (m.library.clone(), m.origin.clone(), m.verdict());
            (m.name.clone(), said)
        };
        of.iter().map(said).collect()
    };
    let (reported, apart) = (
        listed(&checked.modules),
        listed(&checked.opened_for_nothing),
    );
    let among = |list: &[(String, Said)]| -> Vec<(String, Said)> {
        let of_the_list = |told: &&(String, Said)| list.iter().any(|(module, _)| *module == told.0);
        done.iter().filter(of_the_list).cloned().collect()
    };
    assert_eq!(among(&reported), reported, "what was told, and the reports");
    assert_eq!(among(&apart), apart, "what was told, and the reports apart");
    assert_eq!(done.len(), reported.len() + apart.len());
    for (at, (module, said)) in heard.iter().enumerate() {
        if said.is_none() {
            let later = |(other, said): &(String, Option<Said>)| {
                (other == module).then_some(said.is_some())
            };
            let then: Vec<bool> = heard[at + 1..].iter().filter_map(later).collect();
            assert_eq!(then, [true], "after {module} had begun");
        }
    }
}

/// One check of the libraries of the project at `root`.
fn check(
    root: &Path,
    stack: Stack,
    cache: Option<&Path>,
    schedule: Schedule,
    allow_holes: bool,
) -> Vec<Seen> {
    let project = antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
        .expect("a project file");
    (own_libraries(root, &project).into_iter())
        .map(|lib| {
            let (progress, heard) = listener();
            let mut opts = antt_elab::session::CheckOptions {
                progress: (!NOBODY_LISTENS.get()).then_some(progress),
                ..options(stack, cache.map(|dir| (dir, 1)), allow_holes)
            };
            opts.session_wanted = !NO_SESSION.get();
            opts.limits.max_steps = STEP_LIMIT.get().unwrap_or(opts.limits.max_steps);
            let checked = antt_elab::session::check_library(&project, lib, under(schedule, opts));
            let checked = checked.expect("a session");
            if !NOBODY_LISTENS.get() {
                let heard = heard.lock().expect("no call panicked");
                held_to_what_was_told(&heard, &checked, schedule.is_some());
            }
            internal::none(internal::in_library(&checked));
            seen(&project.libraries[lib].name, &checked)
        })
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

/// A copy of the tree at `from` under the temporary directory, for [`legs`] to edit.
fn copy_of(from: &Path, n: usize) -> PathBuf {
    fn copy(from: &Path, to: &Path) {
        std::fs::create_dir_all(to).expect("a directory");
        for e in std::fs::read_dir(from).expect("a directory").flatten() {
            let (p, to) = (e.path(), to.join(e.file_name()));
            if p.is_dir() {
                copy(&p, &to);
            } else {
                std::fs::copy(&p, &to).expect("copied");
            }
        }
    }
    let to = std::env::temp_dir().join(format!("antt-walks-tree-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&to);
    copy(from, &to);
    to
}

/// Without a cache; cold; warm; over the same cache directory after every third file has got one more
/// declaration (so that cached modules and modules to elaborate stand mixed; the files are put back
/// afterward); and cold with holes allowed. What each showed, and the cache directory's files after it.
fn legs(root: &Path, stack: Stack, schedule: Schedule) -> Vec<Leg> {
    let dir = std::env::temp_dir().join(format!("antt-walks-oracle-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let plain = check(root, stack, None, schedule, false);
    let mut all = vec![("without a cache", plain, BTreeMap::new())];
    let edited: Vec<(PathBuf, String)> = (sources(root).into_iter().step_by(3))
        .map(|p| (p.clone(), std::fs::read_to_string(&p).expect("text")))
        .collect();
    for leg in ["cold", "warm", "after an edit", "cold, holes allowed"] {
        for (p, text) in &edited {
            let more = "\n\nabbrev oneMoreForTheOracle : Type 1\noneMoreForTheOracle = Type 0\n";
            let more = if leg == "after an edit" { more } else { "" };
            common::write(p, format!("{text}{more}")).expect("written");
        }
        if leg == "cold, holes allowed" {
            let _ = std::fs::remove_dir_all(&dir);
        }
        let seen = check(
            root,
            stack,
            Some(&dir),
            schedule,
            leg == "cold, holes allowed",
        );
        all.push((leg, seen, files_of(&dir)));
    }
    let _ = std::fs::remove_dir_all(&dir);
    all
}

/// The first difference between how the items of two checks came in, their items being the same.
fn ledgers_differ(a: &Seen, b: &Seen) -> Option<String> {
    let other = (by_name(&a.ledger).iter().zip(&by_name(&b.ledger)))
        .find(|((_, x), (_, y))| x != y)
        .map(|((name, x), (_, y))| format!("definition {name} came in as {x}, and here as {y}"));
    let only = |x: &[String], y: &[String]| x.iter().find(|n| !y.contains(n)).cloned();
    let on_trust = || only(&b.on_trust, &a.on_trust).or(only(&a.on_trust, &b.on_trust));
    other.or_else(|| {
        Some(format!(
            "only one of the runs took {} on trust",
            on_trust()?
        ))
    })
}

/// (Modules come in in another order than on one thread.)
fn by_name(list: &Named) -> Named {
    let mut sorted = list.clone();
    sorted.sort();
    sorted
}

/// `modules` without their numbers: one that enters late is numbered when it is fetched.
fn unnumbered(modules: &Named) -> Named {
    let of = |it: &str| match it.split_once(" FileId(") {
        Some((origin, rest)) => origin.to_string() + rest.trim_start_matches(char::is_numeric),
        None => it.to_string(),
    };
    (modules.iter().map(|(name, it)| (name.clone(), of(it)))).collect()
}

/// The first difference between two checks, in words.
fn differ(a: &[Seen], b: &[Seen]) -> Option<String> {
    (a.iter().zip(b)).find_map(|(a, b)| {
        let session = |s: &Seen| vec![("as a whole".to_string(), s.session.clone())];
        let rests_on = |s: &Seen| vec![("as a whole".to_string(), s.rests_on.clone())];
        first_difference("module", &unnumbered(&a.modules), &unnumbered(&b.modules))
            .or_else(|| first_difference("kernel item", &by_name(&a.items), &by_name(&b.items)))
            .or_else(|| ledgers_differ(a, b))
            .or_else(|| first_difference("the session", &session(a), &session(b)))
            .or_else(|| first_difference("what the run rests on", &rests_on(a), &rests_on(b)))
    })
}

/// Over the fixtures that are refused, cold and warm, walks say what one thread says and leave the same files.
fn refusals_are_told_alike(stack: Stack) -> Option<String> {
    let root = antt_root().join("fixtures/surface");
    let dir = std::env::temp_dir().join(format!("antt-walks-refused-{}", std::process::id()));
    let (mine, theirs) = (dir.join("alone"), dir.join("walked"));
    let failure = ["cold", "warm"].into_iter().find_map(|leg| {
        let libraries = [("reject", false), ("report", false), ("report", true)];
        libraries.into_iter().find_map(|(name, holes)| {
            let file = root.join(name).join(antt_elab::project::PROJECT_FILE);
            let project = antt_elab::project::Project::read(&file).expect("a project file");
            let lib = 0;
            let (mine, theirs) = (mine.join(holes.to_string()), theirs.join(holes.to_string()));
            let opts = |cache: &Path| options(stack, Some((cache, 1)), holes);
            let alone = antt_elab::session::check_library(&project, lib, opts(&mine));
            let theirs_under = under(Some((8, 1)), opts(&theirs));
            let said = antt_elab::session::check_library(&project, lib, theirs_under);
            let (alone, said) = (alone.expect("a session"), said.expect("a session"));
            differ(&[seen(name, &alone)], &[seen(name, &said)])
                .or_else(|| compare_files(&files_of(&mine), &files_of(&theirs)))
                .map(|d| format!("refusals, {leg}, library {name}: {d}"))
        })
    });
    let _ = std::fs::remove_dir_all(dir);
    failure
}

/// A new project of the library `t`, with the root that names its modules, in a folder of its own.
fn a_project(tag: &str, modules: &[(&str, String)]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-walks-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let project = r#"{ "name": "t" }"#;
    common::write(root.join(antt_elab::project::PROJECT_FILE), project).expect("written");
    let lines: String = (modules.iter())
        .map(|(name, _)| format!("pub mod {name}\n"))
        .collect();
    common::write(root.join("src/Lib.antt"), lines).expect("written");
    for (name, text) in modules {
        common::write(root.join(format!("src/{name}.antt")), text).expect("written");
    }
    root
}

/// Gives the module `name` of the project at `root` this text.
fn rewrite(root: &Path, name: &str, text: String) {
    common::write(root.join(format!("src/{name}.antt")), text).expect("written");
}

const NUMBERS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";

/// `v = s a`, where `a` is the `v` of the module `of`.
fn one_above(of: &str) -> String {
    format!("from t.Base use N, s\nfrom t.{of} use v as a\n\nabbrev pub v : N\nv = s a\n")
}

/// `C` and `D` have files that state more steps than the run has, and `U` has a file in part above them. Walks write these files anew as one thread does.
fn files_of_other_limits_are_written_alike(stack: Stack) -> Option<String> {
    let u = "from t.Base use N, z, s\nfrom t.C use v as c\nfrom t.D use v as d\n\nabbrev pub w : N\nw = s c\n\npub r : Id N z (s z)\nr = refl\n";
    let a = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let root = a_project(
        "other-limits",
        &[
            ("Base", NUMBERS.to_string()),
            ("A", a.to_string()),
            ("C", one_above("A")),
            ("D", one_above("A")),
            ("U", u.to_string()),
        ],
    );
    let (cache, theirs) = (root.join("cache"), root.join("cache-walked"));
    let both = |limit| {
        STEP_LIMIT.set(limit);
        let alone = check(&root, stack, Some(&cache), None, false);
        let said = check(&root, stack, Some(&theirs), Some((4, 7)), false);
        STEP_LIMIT.set(None);
        (alone, said)
    };
    both(Some(100_000));
    // (C's and D's files now state the default limit, and U's file in part does too)
    rewrite(&root, "C", format!("{}-- edited\n", one_above("A")));
    rewrite(&root, "D", format!("{}-- edited\n", one_above("A")));
    rewrite(&root, "U", format!("{u}-- edited\n"));
    both(None);
    // (A's new item moves nothing that C and D read)
    rewrite(&root, "A", format!("{a}\nabbrev pub more : N\nmore = z\n"));
    let (alone, said) = both(Some(100_000));
    let files = compare_files(&files_of(&cache), &files_of(&theirs));
    let _ = std::fs::remove_dir_all(root);
    (differ(&alone, &said).or(files)).map(|d| format!("files of other limits: {d}"))
}

/// Runs with holes allowed and without go by turns over one directory, between edits beneath the holes and above them. Walks take, make and keep the files at the modules' second places as one
/// thread does.
fn second_places_are_filled_alike(stack: Stack) -> Option<String> {
    let holed = "from t.Base use N, z\n\npub v : N\nv = ?\n\nabbrev pub g : N\ng = z\n";
    let reads = |of: &str| format!("from t.Base use N\nfrom t.{of} use v, g\n\npub w : N\nw = g\n");
    let top = "from t.Base use N\nfrom t.C use v\nfrom t.E use w\n\npub t : N\nt = v\n\npub u : N\nu = w\n";
    let root = a_project(
        "second-places",
        &[
            ("Base", NUMBERS.to_string()),
            ("A", holed.to_string()),
            ("B", holed.to_string()),
            ("C", one_above("A")),
            ("D", one_above("B")),
            ("E", reads("A")),
            ("F", reads("B")),
            ("T", top.to_string()),
        ],
    );
    let (cache, theirs) = (root.join("cache"), root.join("cache-of-walks"));
    let edits = [
        ("T", top.to_string()),
        (
            "Base",
            format!("{NUMBERS}\nabbrev pub more : N\nmore = z\n"),
        ),
        ("T", format!("{top}-- edited\n")),
        ("A", format!("{holed}-- edited\n")),
        ("A", holed.replace('?', "z")),
        ("A", holed.to_string()),
    ];
    let turns = edits.into_iter().zip([true, false].into_iter().cycle());
    let failure = turns.enumerate().find_map(|(at, ((module, text), first))| {
        rewrite(&root, module, text);
        [first, !first, first].into_iter().find_map(|holes| {
            let alone = check(&root, stack, Some(&cache), None, holes);
            let said = check(&root, stack, Some(&theirs), Some((4, 7)), holes);
            let files = compare_files(&files_of(&cache), &files_of(&theirs));
            let differs = differ(&alone, &said).or(files);
            differs.map(|d| format!("second places, edit {at}, holes allowed: {holes}: {d}"))
        })
    });
    let kept = cache.join("without-holes").join("t.C.oantt").is_file();
    let _ = std::fs::remove_dir_all(root);
    failure.or((!kept).then(|| "second places: PREMISE: C has a file there".to_string()))
}

/// `K` read a module through `R`, which no longer goes there: `K`'s file has a `saw` line for a module that `K` does not reach. Such a file is judged by what one
/// thread holds at that place of the order, so `K` waits for its turn. With that module after `K`, where one thread has no file of it yet, it is in already: it is long and edited,
/// so that it is begun first. It is kept from sight.
fn a_file_that_looked_beyond_its_reach_is_judged_in_its_turn(stack: Stack) -> Option<String> {
    let looked_at = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let k = "from t.Base use N\nfrom t.R use e\n\nabbrev pub w : N\nw = e\n";
    let passes_on = |seen: &str| format!("pub from t.{seen} use v as e\n");
    let own = "from t.Base use N, z\n\nabbrev pub e : N\ne = z\n".to_string();
    let run = |seen: &str, order: [&str; 4], edit_seen: bool| {
        let text = |name: &str| match name {
            "Base" => NUMBERS.to_string(),
            "R" => passes_on(seen),
            "K" => k.to_string(),
            _ => looked_at.to_string(),
        };
        let modules = order.map(|name| (name, text(name)));
        let root = a_project(&format!("looked-beyond-{seen}"), &modules);
        let (cache, theirs) = (root.join("cache"), root.join("cache-walked"));
        check(&root, stack, Some(&cache), None, false);
        check(&root, stack, Some(&theirs), None, false);
        rewrite(&root, "R", own.clone());
        if edit_seen {
            let long = "-- a long text\n".repeat(1000);
            rewrite(&root, seen, format!("{looked_at}{long}"));
        }
        let alone = check(&root, stack, Some(&cache), None, false);
        let said = check(&root, stack, Some(&theirs), Some((2, 7)), false);
        let files = compare_files(&files_of(&cache), &files_of(&theirs));
        let _ = std::fs::remove_dir_all(root);
        (differ(&alone, &said).or(files)).map(|d| format!("a file that looked at {seen}: {d}"))
    };
    (run("Early", ["Base", "Early", "R", "K"], false))
        .or_else(|| run("Late", ["Base", "R", "K", "Late"], true))
}

/// `H` is edited in a comment, so that what it is made into is what its file showed, and `J` stands on it, with a file that is damaged.
fn a_file_that_holds_after_all_moves_no_order(stack: Stack) -> Option<String> {
    let h = "from t.Base use N, z\n\nabbrev pub v : N\nv = z\n";
    let root = a_project(
        "holds-after-all",
        &[
            ("Base", NUMBERS.to_string()),
            ("H", h.to_string()),
            ("W", h.to_string()),
            ("J", one_above("H")),
            ("T", one_above("J")),
            ("Beside", h.to_string()),
        ],
    );
    let (one, other) = (root.join("cache-one"), root.join("cache-other"));
    check(&root, stack, Some(&one), None, false);
    check(&root, stack, Some(&other), None, false);
    rewrite(&root, "H", format!("{h}-- edited\n"));
    rewrite(&root, "Beside", format!("{h}-- edited\n"));
    for dir in [&one, &other] {
        let path = dir.join("t.J.oantt");
        let mut bytes = std::fs::read(&path).expect("J's cached file");
        let at = bytes.len() - 40;
        bytes[at] ^= 1;
        std::fs::write(&path, &bytes).expect("written");
    }
    let alone = check(&root, stack, Some(&one), None, false);
    let said = check(&root, stack, Some(&other), Some((4, 7)), false);
    let files = compare_files(&files_of(&one), &files_of(&other));
    let _ = std::fs::remove_dir_all(root);
    (differ(&alone, &said).or(files)).map(|d| format!("a file that holds after all: {d}"))
}

/// What every text of [`what_goes_past_a_promise`] stands on.
const PROMISED_OVER: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\na ≡ b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl : {a : ℕ} → a ≡ a\nrfl {a = a} = λ _. a\n\nunfoldable pub up : ℕ → ℕ\nup zero = zero\nup (suc n) = suc (up n)\n";

/// Texts in which something goes by a declaration that is promised and then refused, or by one further down.
fn what_goes_past_a_promise(stack: Stack) -> Option<String> {
    let refused = "l : (q : ℕ) → up q ≡ q\nl q = rfl\n\n";
    let binds = |mark: &str, x: &str| {
        format!(
            "{mark}w : ℕ → ℕ\nw q = go q\n  where\n    go : ({x} : ℕ) → ℕ\n    go zero = zero\n    go (suc {x}) = {x}\n    same : ({x} : ℕ) → {x} ≡ {x}\n    same {x} = rfl {{a = {x}}}\n\n"
        )
    };
    let hole = "h : ℕ\nh = ?\n\n";
    let shows = |n: &str| {
        format!(
            "f{n} : (q : ℕ) → t.A.G q\nf{n} q = rfl\n\ng{n} : ℕ\ng{n} = zero\n\nk{n} : (q : ℕ) → t.A.H q\nk{n} q = rfl\n\n"
        )
    };
    let texts = [
        ("a body's binder is spelled like a refused lemma", format!("{refused}{}", binds("", "l"))),
        ("so is an open definition's", format!("{refused}{}", binds("abbrev ", "l"))),
        ("an idle pattern is spelled like a skipped lemma", format!("{refused}more : (q : ℕ) → up q ≡ q\nmore q = l q\n\nabbrev k : ℕ → ℕ\nk more = zero\n")),
        ("a binder is spelled like a promise further down", format!("{hole}{}u : ℕ\nu = zero\n", binds("", "u"))),
        ("or like what rests on a hole further down", format!("{hole}{}abbrev u : ℕ\nu = h\n", binds("", "u"))),
        ("instances stand among promises: one is refused, one cites a refused lemma", format!("record T : Type 0 where\n  tag : ℕ\n\nrecord U : Type 0 where\n  same : up zero ≡ zero\n\nabbrev of : ⦃t : T⦄ → ℕ\nof ⦃t⦄ = t.tag\n\nby : ⦃u : U⦄ → ℕ\nby ⦃u⦄ = zero\n\nearly : ℕ\nearly = of\n\n{refused}instance bad : T\nbad = zero\n\na : ℕ\na = of\n\ninstance good : T\ngood = record {{ tag = zero }}\n\nb : ℕ\nb = of\n\ninstance over : U\nover = record {{ same = l zero }}\n\nc : ℕ\nc = by\n")),
        ("each refusal supposes its own use lines", format!("{0}{1}abbrev o : (q : ℕ) → t.A.H q\no q = rfl\n\nabbrev p : (q : ℕ) → t.A.G q\np q = let u = g1 in rfl\n\nlast : (q : ℕ) → t.A.H q\nlast q = rfl\n", shows("1"), shows("2"))),
        ("a promised body rests on an axiom, and another cites it", "from Prim.Axiom use lem\n\nl : ℕ\nl = let u = lem {0} in zero\n\nm : ℕ\nm = l\n\nabbrev o : ℕ\no = m\n".to_string()),
        ("the help loads what a later group has loaded", "l : (q : ℕ) → twice q ≡ q\nl q = rfl\n\nv : ℕ\nv = up zero\n".to_string()),
        ("bodies, a signature, a set and a line cite a refused lemma", format!("{refused}a : (q : ℕ) → up q ≡ q\na q = l q\n\nb : (q : ℕ) → up q ≡ q\nb q = go\n  where\n    go : up q ≡ q\n    go = a q\n\nfine : ℕ\nfine = suc zero\n\nc : l zero i0 ≡ fine\nc = rfl\n\nruleset S = (l, a)\n\nd : (q : ℕ) → up q ≡ q\nd q = simp S rfl\n\ne : fine ≡ suc zero\nunfolding fine l\ne = rfl\n\nf : fine ≡ suc zero\nunfolding fine\nf = rfl\n").replace(" i0", " 0")),
    ];
    let told = |c: &antt_elab::session::LibraryChecked| -> Vec<String> {
        let each = |d: &antt_elab::session::DeclReport| {
            let errors: Vec<_> = d.errors.iter().map(|e| e.words().into_owned()).collect();
            let steps = (d.steps.elaboration, d.steps.kernel);
            let rests = (&d.depends_on_holes, &d.depends_on_unadmitted, &d.record);
            format!(
                "{} {:?} {steps:?} {errors:?} {:?} {:?} {rests:?}",
                d.name, d.status, d.notes, d.auxiliary
            )
        };
        c.modules.iter().flat_map(|m| &m.decls).map(each).collect()
    };
    HELPERS_CAME.store(0, SeqCst);
    let all: Vec<String> = texts.iter().map(|(_, text)| text.clone()).collect();
    for (n, (what, text)) in texts.into_iter().enumerate() {
        let twice = "from t.Base use ℕ, up, ◌≡◌\nfrom t.Low use ◌⊕◌\n\nunfoldable pub twice : ℕ → ℕ\ntwice q = up (up q)\n\nabbrev pub G : ℕ → Type 0\nG a = (a ⊕ a) ⊕ t.Low.dbl a ≡ a\n\nabbrev pub H : ℕ → Type 0\nH a = t.Other.dbl a ≡ a\n";
        let dbl = "from t.Base use ℕ\n\npub dbl : ℕ → ℕ\ndbl n = n\n";
        let low = format!("{dbl}\ninfixl 6 ◌⊕◌\npub ◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n");
        let root = a_project(
            "promise",
            &[
                ("Base", PROMISED_OVER.into()),
                ("Low", low),
                ("Other", dbl.into()),
                ("A", twice.into()),
                ("M", String::new()),
            ],
        );
        let project =
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
                .expect("a project file");
        // (without a cache; cold; and with the modules below in the cache, from which items then come by need)
        let legs = |seed: Option<u64>, allow_holes: bool| {
            let dir = root.join("cache");
            let _ = std::fs::remove_dir_all(&dir);
            let header = "from t.Base use ℕ, zero, suc, ◌≡◌, rfl, up\nfrom t.A use twice\n\n";
            // (the last leg goes on to the next text over this one's records: what one run promised, an edit breaks or keeps)
            let next = &all[(n + 1) % all.len()];
            let legs = [
                (false, &text, ""),
                (true, &text, ""),
                (true, &text, "-- edited\n"),
                (true, next, ""),
            ];
            legs.map(|(cached, text, more)| {
                rewrite(&root, "M", format!("{header}{text}{more}"));
                if !more.is_empty() {
                    let _ = std::fs::remove_dir_all(dir.join("records"));
                }
                let opts = antt_elab::session::CheckOptions {
                    session_wanted: false,
                    ..options(stack, cached.then_some((&*dir, 1)), allow_holes)
                };
                let opts = under(seed.map(|seed| (4, seed)), opts);
                let checked = antt_elab::session::check_library(&project, 0, opts);
                let files = if cached {
                    files_of(&dir)
                } else {
                    BTreeMap::new()
                };
                (told(&checked.expect("a session")), files)
            })
        };
        for allow_holes in [false, true] {
            let alone = legs(None, allow_holes);
            for seed in 1..7 {
                for (leg, (a, b)) in alone.iter().zip(legs(Some(seed), allow_holes)).enumerate() {
                    let said =
                        (a.0.iter().zip(&b.0).find(|(a, b)| a != b)).map(|it| format!("{it:?}"));
                    if let Some(d) = said.or_else(|| compare_files(&a.1, &b.1)) {
                        return Some(format!(
                            "{what}: leg {leg}, seed {seed}, holes allowed {allow_holes}: {d}"
                        ));
                    }
                }
            }
        }
        let _ = std::fs::remove_dir_all(root);
    }
    (HELPERS_CAME.load(SeqCst) < 20).then(|| "past a promise: hardly a helper came".to_string())
}

/// `a` runs ahead of the refusal of `l`, shows `P`, to whose module no path leads, and is then skipped. What that run asked leaves no line in the checked file.
fn a_dropped_run_leaves_no_line(stack: Stack) -> Option<String> {
    let root = a_project("dropped", &[]);
    let main = "from face.S use T, Q, z\n\npub data E : Type 0 where\n  e : E\n\nabbrev both : E → E → E\nboth x _ = x\n\nl : E\nl = z\n\na : (x : T) → Q x → E\na x q = both l q\n\nb : E\nb = e\n";
    let files = [
        (
            "antt-project.json",
            r#"{"name": "t", "src": "src", "mounts": {"face": "face"}}"#,
        ),
        (
            "face/antt-project.json",
            r#"{"name": "face", "src": ".", "mounts": {"home": "../home", "mid": "../mid"}}"#,
        ),
        (
            "mid/antt-project.json",
            r#"{"name": "mid", "src": ".", "mounts": {"home": "../home"}}"#,
        ),
        ("home/antt-project.json", r#"{"name": "home", "src": "."}"#),
        ("home/Lib.antt", "pub mod A\n"),
        (
            "home/A.antt",
            "pub data T : Type 0 where\n  t0 : T\n\nunfoldable pub P : T → Type 0\nP x = T\n",
        ),
        ("mid/Lib.antt", "pub mod M\n"),
        ("mid/M.antt", "pub from home.A use P\n"),
        ("face/Lib.antt", "pub mod S\n"),
        (
            "face/S.antt",
            "pub from home.A use T\nuse home.A\n\nabbrev pub Q : T → Type 0\nQ x = A.P x\n\nabbrev pub z : T\nz = A.t0\n",
        ),
        ("src/Lib.antt", "pub mod Main\n"),
        ("src/Main.antt", main),
    ];
    for (path, text) in files {
        std::fs::create_dir_all(root.join(path).parent().expect("a folder")).expect("a folder");
        std::fs::write(root.join(path), text).expect("written");
    }
    let run = |schedule| {
        let cache = root.join("cache");
        let _ = std::fs::remove_dir_all(&cache);
        (
            check(&root, stack, Some(&cache), schedule, false),
            files_of(&cache),
        )
    };
    let alone = run(None);
    let found = (1..7).find_map(|seed| {
        let said = run(Some((4, seed)));
        differ(&alone.0, &said.0).or_else(|| compare_files(&alone.1, &said.1))
    });
    let _ = std::fs::remove_dir_all(root);
    found.map(|d| format!("a dropped run: {d}"))
}

/// A refusal names the definition with holes that it is stuck on, also where modules are walked side by side.
fn a_walk_knows_of_the_holes_before_it(stack: Stack) -> Option<String> {
    let refused = "from t.A use N, z, Is, is, h\n\nbad : Is h\nbad = is z\n";
    let a = "pub data N : Type 0 where\n  z : N\n\npub data Is : N → Type 0 where\n  is : (n : N) → Is n\n\nabbrev pub h : N\nh = ?\n";
    let modules = [("A", a), ("B", refused), ("C", refused)];
    let root = a_project(
        "holes-before",
        &modules.map(|(name, text)| (name, text.to_string())),
    );
    let alone = check(&root, stack, None, None, true);
    let said = check(&root, stack, None, Some((4, 2)), true);
    let _ = std::fs::remove_dir_all(root);
    differ(&alone, &said).map(|d| format!("holes before a walk: {d}"))
}

/// A single file: the modules that its imports reach are walked side by side, and what is said of
/// them and of the file is what one thread says.
fn a_files_imports_are_walked(stack: Stack) -> Option<String> {
    let file = antt_root().join("lib/src/Sip.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    let said = |c: antt_elab::session::Checked| -> Named {
        let spell = |decls: &[antt_elab::session::DeclReport]| -> String {
            let zeroed = decls.iter().cloned().map(|mut d| {
                (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
                format!("{d:?}")
            });
            zeroed.collect::<Vec<_>>().join("\n")
        };
        (c.modules.iter())
            .map(|m| {
                (
                    m.name.clone(),
                    format!("{:?} {:?}\n{}", m.origin, m.stopped, spell(&m.decls)),
                )
            })
            .chain([("the file".to_string(), spell(&c.decls))])
            .collect()
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    first_difference("module", &alone, &theirs).map(|d| format!("a file's imports: {d}"))
}

/// A dotted name that looks like a module's path and is none. The library is spelled like a type of the prelude, `Id`, so
/// the `Id.refl` of `B` and of `C` is that type's constructor and not the module `Id.refl`. The file uses both. Such a name loads nothing,
/// and nothing is said of `Id.refl`.
fn a_seeming_path_loads_nothing(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-idle-mention-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let seems = "abbrev pub it : (A : Type 0) → (a : A) → Id A a a\nit A a = Id.refl\n";
    let src = "use Id.B\nuse Id.C\n\nabbrev pub b : (A : Type 0) → (a : A) → Id A a a\nb = B.it\n\nabbrev pub c : (A : Type 0) → (a : A) → Id A a a\nc = C.it\n";
    for (rel, text) in [
        (antt_elab::project::PROJECT_FILE, r#"{ "name": "Id" }"#),
        ("src/refl.antt", "abbrev pub a : Type 1\na = Type 0\n"),
        ("src/B.antt", seems),
        ("src/C.antt", seems),
        ("src/D.antt", src),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let file = root.join("src/D.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    let said = |c: antt_elab::session::Checked| -> Vec<String> {
        (c.modules
            .iter()
            .map(|m| format!("{} {}", m.name, m.accepted())))
        .chain([format!("the file {}", c.accepted())])
        .collect()
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let expected = ["Id.B true", "Id.C true", "the file true"];
    (alone != expected || theirs != expected).then(|| {
        format!("a seeming path: one thread says {alone:?}, walks say {theirs:?}, and {expected:?} was to be said")
    })
}

/// Modules that only paths name enter the graph while walks are under way. `Mid` names `Far` by a path, `Far` names
/// `Further` so, and the file itself names `Also`. No `use` line reaches any of the three. What
/// is said is what one thread says, of the modules and of the file's own
/// declarations. Two more modules, `A` and `Z`, name each other by paths: the same path is refused, in the same words.
fn modules_enter_late(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-late-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let plain = |name: &str| format!("abbrev pub {name} : Type 1\n{name} = Type 0\n");
    let src = "from lib.Mid use m\nfrom lib.Side use s\nfrom lib.A use a\n\nabbrev pub t : Type 1\nt = lib.Also.also\n\nabbrev pub u : Type 1\nu = m\n";
    for (rel, text) in [
        (
            antt_elab::project::PROJECT_FILE,
            r#"{ "name": "lib" }"#.to_string(),
        ),
        (
            "src/Mid.antt",
            "abbrev pub m : Type 1\nm = lib.Far.far\n".to_string(),
        ),
        ("src/Side.antt", plain("s")),
        (
            "src/Far.antt",
            "abbrev pub far : Type 1\nfar = lib.Further.f\n".to_string(),
        ),
        ("src/Further.antt", plain("f")),
        ("src/Also.antt", plain("also")),
        (
            "src/A.antt",
            format!("{}\nabbrev pub a2 : Type 1\na2 = lib.Z.z\n", plain("a")),
        ),
        (
            "src/Z.antt",
            format!("{}\nabbrev pub z2 : Type 1\nz2 = lib.A.a\n", plain("z")),
        ),
        ("src/App.antt", src.to_string()),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let file = root.join("src/App.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    // (each module with whether it is accepted, and the words of each refusal)
    let said = |c: antt_elab::session::Checked| -> Vec<(String, String)> {
        let mut said: Vec<(String, String)> = (c.modules.iter())
            .map(|m| {
                let refusals: Vec<String> = (m.decls.iter().flat_map(|d| &d.errors))
                    .map(|e| e.message.to_string())
                    .collect();
                (m.name.clone(), format!("{} {refusals:?}", m.accepted()))
            })
            .collect();
        said.sort();
        let own: Vec<String> = (c.decls.iter())
            .map(|d| {
                let refusals: Vec<String> =
                    d.errors.iter().map(|e| e.message.to_string()).collect();
                format!("{} {:?} {refusals:?}", d.name, d.status)
            })
            .collect();
        said.push(("the file".to_string(), own.join("\n")));
        said
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((4, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let named = |module: &str| {
        alone
            .iter()
            .any(|(name, _)| *name == format!("lib.{module}"))
    };
    if let Some(missing) = ["Mid", "Far", "Further", "Also", "A", "Z"]
        .iter()
        .find(|m| !named(m))
    {
        return Some(format!(
            "modules that enter late: {missing} is not reported: {alone:?}"
        ));
    }
    // (by names it is `Z`'s path to `A` that closes the cycle)
    let refused: Vec<&str> = (alone.iter().filter(|(_, said)| said.starts_with("false")))
        .map(|(name, _)| name.as_str())
        .collect();
    if refused != ["lib.Z"] {
        return Some(format!(
            "modules that enter late: {refused:?} are refused, and lib.Z alone was to be: {alone:?}"
        ));
    }
    first_difference("module", &alone, &theirs).map(|d| format!("modules that enter late: {d}"))
}

/// A child of a module that is passed on enters the graph while walks are under way. `m` passes `p` on as `PP`, and `p` has the child `B`, which no `use` line and
/// no whole path reaches. `Mid` names it through a qualifier for the row, `Side` by a whole path through the row, and the file itself through a row behind a row.
fn a_child_behind_a_row_enters_late(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-row-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let x = "abbrev pub x : Type 1\nx = Type 0\n";
    for (rel, text) in [
        (antt_elab::project::PROJECT_FILE, r#"{ "name": "lib" }"#),
        ("src/m.antt", "pub use lib.p as PP\n"),
        ("src/p.antt", "pub mod B\npub mod C\n"),
        ("src/p/B.antt", x),
        ("src/p/C.antt", "pub use lib.q as RR\n"),
        ("src/q.antt", "pub mod D\n"),
        ("src/q/D.antt", x),
        (
            "src/Mid.antt",
            "use lib.m.PP as Q2\n\nabbrev pub mid : Type 1\nmid = Q2.B.x\n",
        ),
        ("src/Side.antt", "abbrev pub s : Type 1\ns = lib.m.PP.B.x\n"),
        (
            "src/App.antt",
            "from lib.Mid use mid\nfrom lib.Side use s\nuse lib.m\n\nabbrev pub t : Type 1\nt = m.PP.C.RR.D.x\n",
        ),
    ] {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a directory");
        common::write(path, text).expect("written");
    }
    let file = root.join("src/App.antt");
    let src = std::fs::read_to_string(&file).expect("text");
    // (each module, and the file, with whether it is accepted)
    let said = |c: antt_elab::session::Checked| -> Vec<(String, String)> {
        let mut said: Vec<(String, String)> = (c.modules.iter())
            .map(|m| (m.name.clone(), m.accepted().to_string()))
            .collect();
        said.sort();
        said.push(("the file".to_string(), c.accepted().to_string()));
        said
    };
    let alone = antt_elab::session::try_check_path(&file, &src, options(stack, None, false));
    let opts = under(Some((8, 7)), options(stack, None, false));
    let theirs = antt_elab::session::try_check_path(&file, &src, opts);
    let _ = std::fs::remove_dir_all(root);
    let (alone, theirs) = (
        said(internal::none_in(&file, alone.expect("a session"))),
        said(theirs.expect("a session")),
    );
    let expected: Vec<(String, String)> = [
        "lib.Mid", "lib.Side", "lib.m", "lib.p", "lib.p.B", "lib.p.C", "lib.q", "lib.q.D",
        "the file",
    ]
    .map(|name| (name.to_string(), "true".to_string()))
    .to_vec();
    if alone != expected {
        return Some(format!(
            "a child behind a row: one thread says {alone:?}, and {expected:?} was to be said"
        ));
    }
    first_difference("module", &alone, &theirs).map(|d| format!("a child behind a row: {d}"))
}

struct Draws(Cell<u64>);

impl Draws {
    fn draw(&self, below: u64) -> u64 {
        let mut x = self.0.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0.set(x);
        x % below
    }
}

/// `P`'s path goes through `R`, which passes `P` on: a cycle. `P` is made again in each run, for its refusal, and `R`'s file lies above it. `P` must wait for its turn, behind `A`.
fn a_path_through_a_cached_module_that_leads_back_is_left(stack: Stack) -> Option<String> {
    let d = "abbrev pub d : Type 1\nd = Type 0\n";
    let root = a_project("back", &[("R", "pub use t.P as Q\n".into())]);
    std::fs::create_dir_all(root.join("src/P")).expect("a directory");
    rewrite(&root, "P/D", String::new());
    rewrite(
        &root,
        "P",
        "pub mod D\n\nabbrev pub p : Type 1\np = t.R.Q.D.d\n".into(),
    );
    let cache = root.join("cache");
    NO_SESSION.set(true);
    check(&root, stack, Some(&cache), None, true);
    rewrite(&root, "P/D", d.into());
    rewrite(&root, "A", format!("{d}-- {}\n", "-".repeat(99)));
    let over = |schedule: Schedule| {
        let cache = copy_of(&cache, 7000);
        let said = check(&root, stack, Some(&cache), schedule, true);
        (said, files_of(&cache))
    };
    let (alone, theirs) = (over(None), over(Some((3, 1))));
    NO_SESSION.set(false);
    let _ = [copy_of(&cache, 7000), root].map(std::fs::remove_dir_all);
    let other = differ(&alone.0, &theirs.0).or_else(|| compare_files(&alone.1, &theirs.1));
    other.map(|d| format!("a path that leads back: {d}"))
}

/// The text of module `k` of a tree that is drawn from a seed. `rank` says which modules may stand on which, and is no order of names. Most texts name a lower module, by a `use` line, by a path,
/// or by several in a probe, which is read once for each. Some name a higher one, which may close a cycle. Some refuse a declaration, with a path behind the refusal.
fn drawn_text(draw: &Draws, k: usize, rank: &[usize], base: usize) -> String {
    let lower: Vec<usize> = (0..rank.len()).filter(|&j| rank[j] < rank[k]).collect();
    let path = || match (draw.draw(20), lower.len() as u64) {
        (0, _) => format!("app.M{0}.v{0}", draw.draw(rank.len() as u64)),
        (1..8, _) | (_, 0) => format!("base.B{0}.w{0}", draw.draw(base as u64)),
        (_, some) => format!("app.M{0}.v{0}", lower[draw.draw(some) as usize]),
    };
    let used: Vec<usize> = (lower.iter().copied().filter(|_| draw.draw(5) == 0)).collect();
    let mut text: String = (used.iter().map(|j| format!("from app.M{j} use v{j}\n"))).collect();
    if draw.draw(12) == 0 {
        return format!("{text}pub from base.B0 use w0 as v{k}\n");
    }
    let own = used.first().map_or("Type 0".into(), |j| format!("v{j}"));
    text += &format!("\nabbrev pub v{k} : Type 1\nv{k} = {own}\n");
    for n in 0..draw.draw(4) {
        let body = match draw.draw(16) {
            0 => format!("{{! ({} , {} , {}) !}}", path(), path(), path()),
            1 => format!("nowhere {}", path()),
            2 => format!("{} {}", path(), path()),
            _ => path(),
        };
        text += &format!("\nabbrev pub u{n} : Type 1\nu{n} = {body}\n");
    }
    text
}

/// The files of the tree of this seed: the library `app` over `base`. Then other texts for a third of `app`'s modules.
fn drawn_tree(seed: u64) -> [Vec<(String, String)>; 2] {
    let draw = Draws(Cell::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1));
    let (base, modules) = (2 + draw.draw(5) as usize, 4 + draw.draw(14) as usize);
    let mut rank: Vec<usize> = (0..modules).collect();
    (1..modules).for_each(|k| rank.swap(k, draw.draw(k as u64 + 1) as usize));
    let text = |k| {
        (
            format!("app/src/M{k}.antt"),
            drawn_text(&draw, k, &rank, base),
        )
    };
    let mut first: Vec<_> = (0..modules).map(text).collect();
    let then = (0..modules).map(text).skip(seed as usize % 3).step_by(3);
    let then = then.collect();
    first.extend((0..base).map(|k| {
        let (uses, body) = match (k.checked_sub(1), draw.draw(3)) {
            (None, _) | (_, 0) => (String::new(), "Type 0".to_string()),
            (Some(j), 1) => (String::new(), format!("base.B{j}.w{j}")),
            (Some(j), _) => (format!("from base.B{j} use w{j}\n"), format!("w{j}")),
        };
        let text = format!("{uses}\nabbrev pub w{k} : Type 1\nw{k} = {body}\n");
        (format!("base/src/B{k}.antt"), text)
    }));
    let mounts = r#"{ "name": "app", "mounts": { "base": "../base" } }"#;
    for (library, project) in [("app", mounts), ("base", r#"{ "name": "base" }"#)] {
        first.push((format!("{library}/antt-project.json"), project.into()));
    }
    [first, then]
}

/// Over drawn trees, what is said, in which order, and what is written is one thread's: with no cache, over an empty one, over one that has the lower library alone, and after an edit.
fn paths_in_drawn_trees_are_followed_as_on_one_thread(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-paths-{}", std::process::id()));
    let run = |library: &str, cache: Option<&str>, schedule: Schedule| {
        let file = root.join("app").join(antt_elab::project::PROJECT_FILE);
        let project = antt_elab::project::Project::read(&file).expect("a project file");
        let library = project.library(library).expect("one of the two");
        let cache = cache.map(|name| root.join(name));
        let mut opts = options(stack, cache.as_deref().map(|dir| (dir, 1)), false);
        opts.session_wanted = !NO_SESSION.get();
        let checked = antt_elab::session::check_library(&project, library, under(schedule, opts));
        let checked = checked.expect("a session");
        let mut said = seen("app", &checked);
        // (A module that enters late is numbered when it is fetched. And with no session what is said of a cached file can differ.)
        for (_, it) in &mut said.modules {
            let (origin, rest) = it.split_once(" FileId(").expect("its number");
            let kinds = [" Held(", " PassedOver("].map(|kind| origin.find(kind));
            let cut = kinds
                .into_iter()
                .flatten()
                .min()
                .filter(|_| NO_SESSION.get());
            let origin = &origin[..cut.unwrap_or(origin.len())];
            *it = origin.to_string() + rest.trim_start_matches(char::is_numeric);
        }
        if NO_SESSION.get() {
            said = but_for_the_session(said);
        }
        let apart = checked.opened_for_nothing.iter().map(|m| &*m.name);
        said.session += &apart.collect::<Vec<_>>().join(" ");
        (
            [said],
            cache.map_or_else(BTreeMap::new, |dir| files_of(&dir)),
        )
    };
    let first = 37 + 4 * ROUND.get();
    let found = (first..first + 4).find_map(|seed| {
        let [first, then] = drawn_tree(seed);
        NO_SESSION.set(seed % 2 == 0);
        let write = |files: &[(String, String)]| {
            for (rel, text) in files {
                std::fs::create_dir_all(root.join(rel).parent().expect("a folder")).expect("made");
                common::write(root.join(rel), text).expect("written");
            }
        };
        let legs = |schedule: Schedule| {
            let _ = std::fs::remove_dir_all(&root);
            write(&first);
            let mut all = vec![
                run("app", None, schedule),
                run("app", Some("empty"), schedule),
            ];
            run("base", Some("lower"), None);
            all.push(run("app", Some("lower"), schedule));
            write(&then);
            all.push(run("app", Some("lower"), schedule));
            all
        };
        let alone = legs(None);
        [(2, 2), (8, 1), (3, 3), (4, 4)].into_iter().find_map(|it| {
            let other = (alone.iter().zip(&legs(Some(it))))
                .find_map(|(a, b)| differ(&a.0, &b.0).or_else(|| compare_files(&a.1, &b.1)));
            other.map(|d| format!("paths, tree {seed}, schedule {it:?}: {d}"))
        })
    });
    NO_SESSION.set(false);
    let _ = std::fs::remove_dir_all(root);
    found
}

/// `A` and `B` name, by paths, the two sides of a cycle of `use` lines. The same line fails, whichever is read first.
fn a_cycle_of_use_lines_is_cut_alike_from_either_side(stack: Stack) -> Option<String> {
    let is = |uses: &str, x: &str, body: &str| {
        format!("{uses}\nabbrev pub {x} : Type 1\n{x} = {body}\n")
    };
    let texts = [
        ("E", is("from t.A use a\nfrom t.B use b\n", "e", "a")),
        ("P", is("", "p", "Type 0")),
        ("A", is("from t.P use p\n", "a", "t.X.x")),
        ("B", is("", "b", "t.Y.y")),
        ("X", is("from t.Y use y\n", "x", "y")),
        ("Y", is("from t.X use x\n", "y", "x")),
    ];
    let (root, src) = (a_project("use-cycle", &texts), &texts[0].1);
    let said = |schedule: Schedule| -> Named {
        let opts = under(schedule, options(stack, None, false));
        let c = antt_elab::session::try_check_path(&root.join("src/E.antt"), src, opts);
        let errors = |m: &antt_elab::session::ModuleReport| {
            let errors = Vec::from_iter(m.decls.iter().map(|d| &d.errors));
            (m.name.clone(), format!("{:?} {errors:?}", m.stopped))
        };
        c.expect("a session").modules.iter().map(errors).collect()
    };
    let alone = said(None);
    let mut schedules = [3, 8]
        .into_iter()
        .flat_map(|jobs| (1..9).map(move |seed| (jobs, seed)));
    let found = schedules.find_map(|it| first_difference("module", &alone, &said(Some(it))));
    let _ = std::fs::remove_dir_all(&root);
    found.map(|d| format!("a cycle of use lines: {d}"))
}

/// A module that stops has no file, and what stands on it goes by the second places beneath it all the same. `C12` reaches a hole and, once `C13` is a module, `M1` through it: its own file then goes to its second place, and the file at its first place stays, as on one thread. (`C13` has no file to judge, so it begins before `M1`'s file is in.)
fn a_module_that_stops_tells_of_the_second_places_beneath_it(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-stops-{}", std::process::id()));
    let (first, then) = (
        [
            ("app/src/Lib.antt", "pub mod M11\n"),
            ("app/src/M11.antt", "pub mod C12\n"),
            ("base/src/Lib.antt", "pub mod M0\npub mod M1\n"),
            (
                "base/src/M0.antt",
                "abbrev pub u3 : Type 1\nu3 = {! (base.M4.v4 , package.M1.C2.v2 , base.M1.C3.v3) !}\n",
            ),
            ("base/src/M1/C2.antt", "pub mod F2\n"),
            ("app/src/M11/C13.antt", ""),
        ],
        [
            ("app/src/Lib.antt", "pub mod M11\n"),
            ("app/src/M11.antt", "pub mod C12\npub mod C13\n"),
            ("base/src/Lib.antt", "pub mod M1\n"),
            ("base/src/M0.antt", ""),
            ("base/src/M1/C2.antt", ""),
            (
                "app/src/M11/C13.antt",
                "from base.M1 use v1\nfrom base.M4.C6 use v6\n",
            ),
        ],
    );
    let lay = |files: &[(&str, &str)]| {
        for (rel, text) in files {
            let path = root.join(rel);
            std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a directory");
            common::write(path, text).expect("written");
        }
    };
    let over = |cache: &str, schedule: Schedule| {
        let _ = std::fs::remove_dir_all(&root);
        lay(&[
            (
                "app/antt-project.json",
                r#"{ "name": "app", "mounts": { "base": "../base" } }"#,
            ),
            ("base/antt-project.json", r#"{ "name": "base" }"#),
            (
                "app/src/M11/C12.antt",
                "abbrev pub u0 : Type 1\nu0 = base.M0.v0\n\nabbrev pub u3 : Type 1\nu3 = app.M11.C13.v13\n",
            ),
            ("base/src/M1.antt", "pub u4 : Type 1\nu4 = base.M4.C6.v6\n"),
        ]);
        lay(&first);
        let cache =
            std::env::temp_dir().join(format!("antt-walks-stops-{cache}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cache);
        let run = |holes: bool| {
            let file = root.join("app").join(antt_elab::project::PROJECT_FILE);
            let project = antt_elab::project::Project::read(&file).expect("a project file");
            let all: Vec<usize> = (0..project.libraries.len()).collect();
            let opts = antt_elab::session::CheckOptions {
                session_wanted: false,
                ..options(stack, Some((&cache, 1)), holes)
            };
            let checked = antt_elab::session::check_project(&project, &all, under(schedule, opts));
            let checked = checked.expect("a session").session;
            let said = but_for_the_session(seen("app", &checked));
            vec![said]
        };
        run(true);
        run(false);
        lay(&then);
        let said = run(false);
        let files = files_of(&cache);
        let _ = std::fs::remove_dir_all(&cache);
        (said, files)
    };
    let alone = over("alone", None);
    let found = [2usize, 3, 4, 8]
        .into_iter()
        .flat_map(|jobs| (1..13u64).map(move |seed| (jobs, seed)))
        .find_map(|it| {
            let theirs = over("walked", Some(it));
            (differ(&alone.0, &theirs.0).or_else(|| compare_files(&alone.1, &theirs.1)))
                .map(|d| format!("a module that stops, {it:?}: {d}"))
        });
    let premise = alone
        .1
        .keys()
        .any(|name| name.contains("without-holes") && name.contains("C12"));
    let _ = std::fs::remove_dir_all(root);
    found.or((!premise)
        .then(|| "a module that stops: PREMISE: C12 has a file at its second place".to_string()))
}

/// A kept file says by itself which of the seeming paths of its text are paths, and where it does not hold the walk decides anew. Here the tree has
/// moved under `Q.B.x`: a data type `B` has gone, and a module `B` has come. `App` is stale through its import alone, and other modules are stale
/// beside it. What stands above `App` goes by its edges.
fn a_kept_file_whose_paths_have_moved(stack: Stack) -> Option<String> {
    let root = std::env::temp_dir().join(format!("antt-walks-moved-paths-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src/A")).expect("a directory");
    let side = |n: u32| format!("abbrev pub s : Type {}\ns = Type {n}\n", n + 1);
    for (rel, text) in [
        (
            antt_elab::project::PROJECT_FILE,
            r#"{ "name": "top" }"#.to_string(),
        ),
        (
            "src/A.antt",
            "pub data B : Type 0 where\n  x : B\n\nabbrev pub TB : Type 0\nTB = B\n".to_string(),
        ),
        (
            "src/App.antt",
            "use top.A as Q\n\nabbrev pub t : Q.TB\nt = Q.B.x\n".to_string(),
        ),
        (
            "src/Over.antt",
            "from top.App use t\nfrom top.A use TB\n\nabbrev pub o : TB\no = t\n".to_string(),
        ),
        (
            "src/Top.antt",
            "from top.Over use o\nfrom top.A use TB\n\nabbrev pub p : TB\np = o\n".to_string(),
        ),
        ("src/Side1.antt", side(0)),
        ("src/Side2.antt", side(0)),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let (cache, theirs) = (root.join("cache"), root.join("cache-walked"));
    check(&root, stack, Some(&cache), None, false);
    check(&root, stack, Some(&theirs), None, false);
    for (rel, text) in [
        (
            "src/A.antt",
            "pub data D : Type 0 where\n  d : D\n\nabbrev pub TB : Type 0\nTB = D\n".to_string(),
        ),
        (
            "src/A/B.antt",
            "from top.A use D, d\n\nabbrev pub x : D\nx = d\n".to_string(),
        ),
        ("src/Side1.antt", side(1)),
        ("src/Side2.antt", side(1)),
    ] {
        common::write(root.join(rel), text).expect("written");
    }
    let alone = check(&root, stack, Some(&cache), None, false);
    let said = check(&root, stack, Some(&theirs), Some((4, 7)), false);
    let files = compare_files(&files_of(&cache), &files_of(&theirs));
    let _ = std::fs::remove_dir_all(root);
    (differ(&alone, &said).or(files)).map(|d| format!("a kept file whose paths have moved: {d}"))
}

/// `the T e`: `e`, checked against the type `T`. The toy gives it to `Toy.Built`.
struct ToyThe;

impl antt_elab::tactic::Tactic for ToyThe {
    fn runs(&self) -> Option<antt_elab::tactic::Runs> {
        antt_elab::tactic::Runs::asking(&[&[true]])
    }
    fn answer(
        &self,
        tc: &mut antt_elab::tactic::on_values::Tc<'_, '_>,
        given: antt_elab::tactic::on_values::Given,
    ) -> antt_elab::tactic::on_values::Res<antt_elab::tactic::on_values::Made> {
        let [ty, of] =
            [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
        tc.dropped(given.subjects[0].text, given.subjects[0].term, of);
        Ok(antt_elab::tactic::on_values::Made {
            term: tc.rest(given.rests[0], Some(ty)),
            ty: Some(ty),
        })
    }
    fn shapes(&self) -> &'static [antt_elab::tactic::Shape] {
        use antt_elab::tactic::{Mode, Place, Shape};
        &[Shape {
            places: &[Place::Term, Place::Term],
            mode: Mode::Synth,
            shown: "T e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`, checked against the type `T`"
    }
}

/// A plug-in as a host registers one. Two texts stand side by side over a third. One module exports syntax. It fills five
/// modules with groups: one with two declarations at one place, which it also gives a tactic; one like it, which no `use` line names; one like it with a
/// refused record, whose field has a definition's name and place; one on which it gives up; and one in which it panics.
#[derive(Default)]
struct Toy {
    /// the modules on which [`Toy::fill`] gave up: state of the plug-in's own, which its host reads after a check
    gave_up: std::sync::Mutex<Vec<String>>,
}

const TOY_NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

/// The text for places of the modules that the toy fills.
const TOY_FOREIGN: &str = "fn two() -> nat { 2 }";

/// Where `what` stands in [`TOY_FOREIGN`].
fn toy_place(what: &str) -> antt_elab::span::Span {
    let at = TOY_FOREIGN.find(what).expect("in the text");
    antt_elab::span::Span::new(at, at + what.len())
}

/// `suc (suc zero)`, placed at `at`.
fn toy_two(
    g: &mut antt_elab::build::Group<'_>,
    [zero, suc]: [antt_elab::ast::GlobalId; 2],
    at: antt_elab::span::Span,
) -> antt_elab::build::Node {
    let mut counted = g.constructor_ref(vec![zero], at);
    for _ in 0..2 {
        let suc = g.constructor_ref(vec![suc], at);
        counted = g.app(suc, antt_elab::build::Argument::Explicit(counted), at);
    }
    counted
}

/// The texts of the toy's modules that it does not build.
fn toy_texts() -> [(String, String); 4] {
    let side = |name: &str| {
        format!(
            "from Toy.Nat use ℕ, zero, suc, ◌+◌\n\nabbrev pub {name} : ℕ\n{name} = suc zero + suc (suc zero)\n"
        )
    };
    [
        ("Toy.Nat", TOY_NAT.to_string()),
        ("Toy.Left", side("left")),
        ("Toy.Right", side("right")),
        ("Toy.Syntax", "from Toy.Nat use ℕ\n".to_string()),
    ]
    .map(|(name, text)| (name.to_string(), text))
}

impl antt_elab::plugin::Plugin for Toy {
    fn root(&self) -> &str {
        "Toy"
    }
    fn describe(&self) -> String {
        "the walks oracle's toy".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(
            [
                "Toy.Nat",
                "Toy.Left",
                "Toy.Right",
                "Toy.Syntax",
                "Toy.Built",
                "Toy.Late",
                "Toy.Twin",
                "Toy.Stops",
                "Toy.Panics",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<antt_elab::plugin::PluginModule, String> {
        let built = match name {
            // (texts, which the resolver behind the toy has: [`toy_texts`])
            "Toy.Nat" | "Toy.Left" | "Toy.Right" | "Toy.Syntax" => None,
            "Toy.Built" | "Toy.Late" | "Toy.Twin" | "Toy.Stops" | "Toy.Panics" => {
                Some(antt_elab::plugin::BuiltModule {
                    stretches: vec![antt_elab::plugin::Stretch::at_the_margin(
                        TOY_FOREIGN,
                        antt_elab::span::Handle(0),
                    )],
                    uses: Vec::new(),
                    imports: vec![antt_elab::plugin::BuiltImport {
                        module: "Toy.Nat".into(),
                        at: antt_elab::span::Handle(1).into(),
                    }],
                    ..antt_elab::plugin::BuiltModule::default()
                })
            }
            _ => return Err(format!("no module {name}")),
        };
        Ok(antt_elab::plugin::PluginModule {
            built,
            syntax: match name {
                "Toy.Syntax" => vec!["⟦◌⟧".into()],
                _ => Vec::new(),
            },
            identity: "1".into(),
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, name: &str) -> Vec<antt_elab::plugin::NamedTactic> {
        match name {
            "Toy.Built" => vec![antt_elab::plugin::NamedTactic {
                name: "the".into(),
                code: std::sync::Arc::new(ToyThe),
            }],
            _ => Vec::new(),
        }
    }
    fn build(
        &self,
        at: &antt_elab::plugin::Bracket<'_>,
        cx: &mut antt_elab::plugin::Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        let ids = ["zero", "suc"].map(|name| cx.export("Toy.Nat", &nm(name))[0]);
        Ok(toy_two(cx.group(), ids, at.whole))
    }
    fn format(
        &self,
        at: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        Ok(at.text().to_string())
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: antt_elab::plugin::Filling<'_, 't>,
        mut names: antt_elab::names::NameTable<'_, 't>,
    ) -> Result<(), antt_elab::plugin::Refusal> {
        let nat = m.import("Toy.Nat").expect("stated").as_ref();
        let nat = std::sync::Arc::clone(nat.expect("loaded"));
        let id = |name: &str| nat.named(name)[0].global;
        // (both names are given at one place, as a generator's are)
        for declared in ["two", "twice"] {
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id("ℕ"), toy_place("nat"));
            let body = toy_two(&mut g, [id("zero"), id("suc")], toy_place("2"));
            g.clause(
                antt_elab::build::Lhs::Alias,
                body,
                Vec::new(),
                toy_place("2"),
            );
            let declared = names.given(&nm(declared), "the toy", toy_place("two"))?;
            m.submit(&names, &g.function(declared, ty)?);
            match name {
                "Toy.Stops" => {
                    self.gave_up
                        .lock()
                        .expect("no panic under it")
                        .push(name.to_string());
                    let why = "the toy gives up here";
                    return Err(antt_elab::plugin::Refusal::new(toy_place("fn"), why));
                }
                "Toy.Panics" => panic!("the toy panics here"),
                _ => {}
            }
        }
        if name == "Toy.Twin" {
            use antt_elab::build::{Level, Var};
            let (mut g, at) = (m.builder().group(&[], &[]), toy_place("two"));
            let field = Var::given(&mut names, &nm("two"), "the toy", at)?;
            let no_type = g.constructor_ref(vec![id("zero")], at);
            g.field_decl(field, no_type, None);
            let (record, sort) = (
                names.given(&nm("R"), "the toy", at)?,
                g.universe(Level::num(0), at),
            );
            m.submit(&names, &g.record(record, Vec::new(), sort)?);
        }
        Ok(())
    }
}

/// Fills eight modules, each over the text `Nat`, whose table it asks for only then.
struct Asks;

const ASKS: [&str; 8] = [
    "Asks.A", "Asks.B", "Asks.C", "Asks.D", "Asks.E", "Asks.F", "Asks.G", "Asks.H",
];

impl antt_elab::plugin::Plugin for Asks {
    fn root(&self) -> &str {
        "Asks"
    }
    fn describe(&self) -> String {
        "it asks late".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(ASKS, name))
    }
    fn module(&self, _: &str) -> Result<antt_elab::plugin::PluginModule, String> {
        use antt_elab::plugin::{BuiltImport, BuiltModule, PluginModule, Stretch};
        let (text, at) = (antt_elab::span::Handle(0), antt_elab::span::Handle(1));
        let built = BuiltModule {
            stretches: vec![Stretch::at_the_margin(TOY_FOREIGN, text)],
            imports: vec![BuiltImport {
                module: "Nat".into(),
                at: at.into(),
            }],
            ..BuiltModule::default()
        };
        Ok(PluginModule {
            built: Some(built),
            syntax: Vec::new(),
            identity: "1".into(),
            keeps_its_imports: false,
        })
    }
    fn build(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::plugin::Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
    fn format(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: antt_elab::plugin::Filling<'_, 't>,
        mut names: antt_elab::names::NameTable<'_, 't>,
    ) -> Result<(), antt_elab::plugin::Refusal> {
        std::thread::sleep(std::time::Duration::from_millis(1));
        let [nat, zero, suc] = ["ℕ", "zero", "suc"].map(|it| m.named("Nat", &nm(it))[0].global);
        let mut g = m.builder().group(&[], &[]);
        let ty = g.global(nat, toy_place("nat"));
        let body = toy_two(&mut g, [zero, suc], toy_place("2"));
        g.clause(
            antt_elab::build::Lhs::Alias,
            body,
            Vec::new(),
            toy_place("2"),
        );
        let declared = names.given(&nm("two"), "it", toy_place("two"))?;
        m.submit(&names, &g.function(declared, ty)?);
        Ok(())
    }
}

/// A cached text stays shut until a plug-in asks for its table. Another walk may have opened it by then, or the loop, for `S`.
fn a_shut_text_is_had_whoever_opened_it(stack: Stack) -> Option<String> {
    use antt_elab::plugin::{Plugin, Plugins, WithPlugins};
    let run = |schedule: Schedule| {
        let dir = std::env::temp_dir().join(format!("antt-walks-shut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // (three texts come first, so that walks are on threads while `Nat` is shut)
        let all = Vec::from_iter(["P", "Q", "R"].into_iter().chain(ASKS).chain(["S"]));
        let said = [&["Nat"][..], &all].map(|roots| {
            let files = ["Nat", "P", "Q", "R"].map(|it| (it.to_string(), TOY_NAT.to_string()));
            let uses = "from Nat use ℕ, zero\n\nabbrev pub s : ℕ\ns = zero\n";
            let files = files.into_iter().chain([("S".into(), uses.into())]);
            let files = antt_elab::session::MemoryModules(antt_elab::hash::Map::from_iter(files));
            let plugins = Plugins::new(vec![Arc::new(Asks) as Arc<dyn Plugin>]);
            let mut resolve = WithPlugins::new(Box::new(files), plugins.expect("one plug-in"))
                .expect("each root is a library");
            let mut opts = options(stack, Some((&dir, 1)), false);
            opts.session_wanted = false;
            let roots = Vec::from_iter(roots.iter().map(|it| it.to_string()));
            let opts = under(schedule, opts);
            let checked = antt_elab::session::check_modules(&roots, &mut resolve, opts);
            let checked = checked.expect("a session");
            assert!(checked.modules.iter().all(|m| m.verdict().builds()));
            assert!(checked.first_attempt.is_none());
            but_for_the_session(seen("asks", &checked))
        });
        let files = files_of(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        (Vec::from(said), files)
    };
    let alone = run(None);
    (1..7).find_map(|seed| {
        let said = run(Some((4, seed)));
        let d = differ(&alone.0, &said.0).or_else(|| compare_files(&alone.1, &said.1))?;
        Some(format!("a shut text, seed {seed}: {d}"))
    })
}

/// A library of texts under a plug-in's root; with none, one that is not at hand.
struct Shelf(&'static str, Vec<&'static str>);

impl antt_elab::plugin::Plugin for Shelf {
    fn root(&self) -> &str {
        self.0
    }
    fn describe(&self) -> String {
        format!("the shelf {}", self.0)
    }
    fn at_hand(&self) -> bool {
        !self.1.is_empty()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        let all = self.1.iter().copied();
        (self.at_hand()).then(|| antt_elab::session::Child::among(all, name))
    }
    fn module(&self, name: &str) -> Result<antt_elab::plugin::PluginModule, String> {
        match self.1.contains(&name) {
            true => Ok(antt_elab::plugin::PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            false => Err(format!("no module {name}")),
        }
    }
    fn build(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::plugin::Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
    fn format(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
}

/// Three steps of a build, each carrying for the next, the last with nothing of the first: side by side they say and write what one thread does.
fn steps_over_parts_are_walked(stack: Stack) -> Option<String> {
    use antt_elab::plugin::{Plugin, Plugins, WithPlugins};
    use antt_elab::session::{AcceptedAxioms, Below, Own, check_modules};
    let path = "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n";
    let nat = format!("pub data N : Type 0 where\n  z : N\n  s : N → N\n\n{path}");
    let uses = "from Bb.Top use N, z, s, Path, shut, wide, same, Rules\n\n";
    // (enough for several threads to write its part)
    let many = (1..100).map(|k| {
        let below = k - 1;
        format!("pub record R{k} : Type 0 where\n  f : R{below}\n\npub data D{k} : Type 0 where\n  c{k} : R{k} → D{below} → D{k}\n\nabbrev pub n{k} : N\nn{k} = s n{below}\n\n")
    });
    let many = format!(
        "from Aa.Nat use N, z, s\n\npub record R0 : Type 0 where\n  f : N\n\npub data D0 : Type 0 where\n  c0 : D0\n\nabbrev pub n0 : N\nn0 = z\n\n{}",
        String::from_iter(many)
    );
    let texts = [
        ("Aa.Nat", nat),
        ("Aa.Many", many),
        ("Aa.Lit", "from Prim.Native.Nat use ℕ\n\nabbrev pub seven : ℕ\nseven = 7\n".into()),
        ("Bb.Lit", "pub from Aa.Lit use seven\n".into()),
        ("Bb.Many", "pub from Aa.Many use D99, n99\n".into()),
        ("Cc.Many", "from Bb.Many use D99, n99\nfrom Bb.Top use N\n\npub far : D99 → N\nfar _ = n99\n".into()),
        ("Aa.Low", "from Aa.Nat use N, z\n\naxiom pub given : N\n\npub low : N\nlow = given\n".into()),
        ("Aa.Top", "from Aa.Nat use N, z, s, Path\nfrom Aa.Low use low\n\npub shut : N\nshut = low\n\nunfoldable pub wide : N\nwide = s z\n\npub same : Path N wide (s z)\nunfolding wide\nsame = λ _. s z\n\npub ruleset Rules = (same)\n".into()),
        ("Bb.Top", "pub from Aa.Nat use N, z, s, Path\npub from Aa.Top use shut, same, Rules\nunfoldable pub from Aa.Top use wide\n".into()),
        ("Bb.Side", "from Aa.Nat use N\n\nabbrev pub side : N\nside = Aa.Low.low\n".into()),
        ("Cc.One", format!("{uses}pub one : N\none = shut\n")),
        ("Cc.Two", format!("{uses}pub two : Path N wide (s z)\nunfolding wide\ntwo = λ _. s z\n")),
        ("Cc.Three", format!("{uses}pub three : Path N (s wide) (s (s z))\nthree = simp Rules\n")),
        ("Cc.Four", format!("{uses}from Cc.One use one\n\npub four : N\nfour = Bb.Side.side\n\npub five : N\nfive = one\n")),
        ("Cc.Ill", format!("{uses}pub ill : Path N shut z\nill = λ _. z\n")),
    ];
    let of = |root: &str| -> Vec<&'static str> {
        (texts.iter().map(|(name, _)| *name))
            .filter(|name| name.starts_with(root))
            .collect()
    };
    let build = |tag: &str, schedule: Schedule| {
        let room = format!("antt-walks-parts-{tag}-{}", std::process::id());
        let room = std::env::temp_dir().join(room);
        let _ = std::fs::remove_dir_all(&room);
        let steps = [
            ("Aa", None),
            ("Bb", Some("Aa")),
            ("Cc", Some("Bb")),
            ("Cc", Some("Bb")),
        ];
        let said = steps.map(|(own, over)| {
            let shelves = ["Aa", "Bb", "Cc"].map(|root| {
                let handed = root == own || Some(root) == over;
                let shelf = Shelf(root, if handed { of(root) } else { Vec::new() });
                Arc::new(shelf) as Arc<dyn Plugin>
            });
            let handed = texts.iter().filter(|(name, _)| {
                name.starts_with(own) || over.is_some_and(|over| name.starts_with(over))
            });
            let files = handed.map(|(name, text)| (name.to_string(), text.clone()));
            let files = antt_elab::session::MemoryModules(antt_elab::hash::Map::from_iter(files));
            let plugins = Plugins::new(shelves.into()).expect("roots apart");
            let mut resolve = WithPlugins::new(Box::new(files), plugins).expect("libraries");
            let mut opts = options(stack, Some((&room.join(own), 1)), false);
            opts.session_wanted = false;
            let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            opts.natives = natives.select("nat").expect("a known extension");
            opts.axioms = AcceptedAxioms::Only(vec!["Aa.Low.given".into()]);
            opts.carry = Some(Own {
                under: vec![format!("{own}.")],
                ..Own::default()
            });
            opts.cache_below = (over.iter())
                .map(|over| Below {
                    dir: room.join(over),
                    modules: Default::default(),
                    under: vec![format!("{over}.")],
                    archive: None,
                })
                .collect();
            let roots: Vec<String> = of(own).iter().map(|name| name.to_string()).collect();
            let checked = check_modules(&roots, &mut resolve, under(schedule, opts));
            let checked = checked.expect("a session");
            let refused = checked.modules.iter().filter(|m| !m.verdict().builds());
            let refused: Vec<&str> = refused.map(|m| m.name.as_str()).collect();
            let wanted: &[&str] = if own == "Cc" { &["Cc.Ill"] } else { &[] };
            let errors = (checked.modules.iter().flat_map(|m| &m.decls)).flat_map(|d| &d.errors);
            let errors: Vec<_> = errors.map(|e| e.words()).collect();
            assert_eq!(refused, wanted, "{tag}, {own}: {errors:?}");
            assert!(
                matches!(checked.carried, Some(Ok(_))),
                "{tag}, {own}: {:?}",
                checked.carried
            );
            assert!(
                checked.first_attempt.is_none() || tag == "failing",
                "{tag}, {own}"
            );
            but_for_the_session(seen(own, &checked))
        });
        let files = files_of(&room);
        let _ = std::fs::remove_dir_all(&room);
        (Vec::from(said), files)
    };
    let alone = build("alone", None);
    [(1, 4), (2, 2), (3, 8)]
        .into_iter()
        .find_map(|(seed, jobs)| {
            let said = build("walked", Some((jobs, seed)));
            let d = differ(&alone.0, &said.0).or_else(|| compare_files(&alone.1, &said.1))?;
            Some(format!("steps over parts, {jobs} places, seed {seed}: {d}"))
        })
}

/// `M1` to `M3` read `A` through `B` alone, so `A`'s long list of what it shows is let go before they are walked.
fn a_list_that_was_let_go_is_read_again(stack: Stack) -> Option<String> {
    use antt_elab::session::{Below, MemoryModules, check_modules};
    let one = |n: &str| format!("\nabbrev pub {n} : N\n{n} = x\n");
    let many: String = (0..200).map(|n| one(&format!("y{n}"))).collect();
    let a = "pub data N : Type 0 where\n  z : N\n\nabbrev pub x : N\nx = z\n";
    let m = |n: &str| format!("from B use N, x\n{}", one(n));
    let top = "from M1 use m1\nfrom M2 use m2\nfrom M3 use m3\nfrom B use N\n\nabbrev pub t : N\nt = m1\n";
    let texts = [
        ("A", format!("{a}{many}")),
        ("B", "pub from A use N, x\n".to_string()),
        ("M1", m("m1")),
        ("M2", m("m2")),
        ("M3", m("m3")),
        ("Top", top.to_string()),
    ];
    let texts = texts.map(|(name, text)| (name.to_string(), text));
    let modules = || MemoryModules(antt_elab::hash::Map::from_iter(texts.iter().cloned()));
    let roots = ["Top".to_string()];
    let build = |tag: &str, schedule: Schedule| {
        let room = format!("antt-walks-lists-{tag}-{}", std::process::id());
        let room = std::env::temp_dir().join(room);
        let _ = std::fs::remove_dir_all(&room);
        let (lower, own) = (room.join("lower"), room.join("own"));
        let fill = options(stack, Some((&lower, 1)), false);
        check_modules(&["B".to_string()], &mut modules(), fill).expect("a session");
        let mut opts = options(stack, Some((&own, 1)), false);
        opts.session_wanted = false;
        opts.cache_below = vec![Below {
            dir: lower,
            modules: Default::default(),
            under: vec![String::new()],
            archive: None,
        }];
        let checked = check_modules(&roots, &mut modules(), under(schedule, opts));
        let said = but_for_the_session(seen("", &checked.expect("a session")));
        let files = files_of(&own);
        let _ = std::fs::remove_dir_all(&room);
        (vec![said], files)
    };
    let alone = build("alone", None);
    [(1, 4), (2, 2), (3, 8)]
        .into_iter()
        .find_map(|(seed, jobs)| {
            let said = build("walked", Some((jobs, seed)));
            let differs = differ(&alone.0, &said.0).or_else(|| compare_files(&alone.1, &said.1));
            differs.map(|it| format!("a list let go, {jobs} places, seed {seed}: {it}"))
        })
}

/// What one of the host's checks is run with.
#[derive(Clone, Copy)]
struct ToyLeg {
    name: &'static str,
    /// over the leg's own cache directory, emptied first if `cold`
    cache: bool,
    cold: bool,
    allow_holes: bool,
    /// with the checked files of `A`, `B` and what they reach in a directory below the cache, and the session not wanted
    below: bool,
    /// `Toy.Late` is a root too, and the session is not wanted: so the check goes by the record of what was judged
    record: bool,
}

/// A host's call, with its own resolver and a plug-in in it: what is said is what one thread says,
/// the cache directory's files are the same byte for byte, and so is what the plug-in noted. Then a plug-in that panics: the same panic.
///
/// `H` names `Toy.Late`, which the plug-in fills, by a path alone. So that module enters the graph late, at `H`'s turn, while the others
/// are under way ([`modules_enter_late`] has that for files).
fn a_plugins_modules_are_walked(stack: Stack) -> Option<String> {
    use antt_elab::plugin::{Plugin, Plugins, WithPlugins};
    let host = [
        (
            "A",
            "from Toy.Nat use ℕ, suc\nfrom Toy.Left use left\nfrom Toy.Syntax use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = suc ⟦anything⟧\n\nabbrev pub a' : ℕ\na' = left\n",
        ),
        (
            "B",
            "from Toy.Nat use ℕ, suc\nfrom Toy.Right use right\nfrom Toy.Built use two, twice\n\nabbrev pub b : ℕ\nb = suc two\n\nabbrev pub b' : ℕ\nb' = right\n\npub one-place : Id ℕ two twice\none-place = refl\n",
        ),
        (
            "C",
            "from Toy.Nat use ℕ, ◌+◌\nfrom A use a\nfrom B use b\n\npub same : Id ℕ a b\nsame = refl\n\nabbrev pub c : ℕ\nc = a + b\n",
        ),
        // (a refused declaration)
        (
            "D",
            "from Toy.Nat use ℕ\nfrom Toy.Built use two\n\nabbrev pub d : ℕ\nd = two two\n",
        ),
        // (an import on which the plug-in gave up)
        (
            "E",
            "from Toy.Nat use ℕ\nfrom Toy.Stops use two\n\nabbrev pub e : ℕ\ne = two\n",
        ),
        ("F", "from Toy.Nat use ℕ\n\nabbrev pub f : ℕ\nf = ?\n"),
        // (a call of the tactic that the plug-in gives a module: the module's file holds no row of it, so whoever loads the file
        // has entered the tactic first)
        (
            "G",
            "from Toy.Nat use ℕ, zero\nfrom Toy.Built use the\n\nabbrev pub g : ℕ\ng = the ℕ zero\n",
        ),
        (
            "H",
            "from Toy.Nat use ℕ, suc\n\nabbrev pub h : ℕ\nh = suc Toy.Late.two\n",
        ),
        (
            "I",
            "from Toy.Nat use ℕ\nfrom Toy.Late use twice\n\nabbrev pub i : ℕ\ni = twice\n",
        ),
        (
            "J",
            "from Toy.Nat use ℕ\nfrom Toy.Twin use two\n\nabbrev pub j : ℕ\nj = two\n",
        ),
        (
            "P",
            "from Toy.Nat use ℕ\nfrom Toy.Panics use two\n\nabbrev pub p : ℕ\np = two\n",
        ),
    ];
    let dir = |tag: &str| {
        let dir = format!("antt-walks-plugin-{tag}-{}", std::process::id());
        let dir = std::env::temp_dir().join(dir);
        let _ = std::fs::remove_dir_all(&dir);
        dir
    };
    let (ours, theirs, beneath) = (dir("alone"), dir("walked"), dir("below"));
    // what a check showed, and what the host then reads from its plug-in
    let run = |roots: &[&str], leg: ToyLeg, cache: &Path, schedule: Schedule| {
        let roots = roots.iter().chain(leg.record.then_some(&"Toy.Late"));
        let roots: Vec<String> = roots.map(|name| name.to_string()).collect();
        let files = host.map(|(name, text)| (name.to_string(), text.to_string()));
        let files = files.into_iter().chain(toy_texts());
        let files = antt_elab::session::MemoryModules(antt_elab::hash::Map::from_iter(files));
        let toy = Arc::new(Toy::default());
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]);
        let mut resolve = WithPlugins::new(Box::new(files), plugins.expect("one plug-in"))
            .expect("each root is a library");
        let mut opts = options(stack, leg.cache.then_some((cache, 1)), leg.allow_holes);
        opts.session_wanted &= !leg.below && !leg.record;
        if leg.below {
            opts.cache_below = vec![antt_elab::session::Below {
                dir: beneath.clone(),
                modules: Default::default(),
                under: vec![String::new()],
                archive: None,
            }];
        }
        let checked =
            antt_elab::session::check_modules(&roots, &mut resolve, under(schedule, opts));
        let checked = checked.expect("a session");
        // (with its readers' files gone, the module is not read before it is needed)
        if leg.record && !leg.cold {
            use antt_elab::artifact::Validity::{Loaded, StandsAsJudged};
            let how = &checked.module("Toy.Late").expect("a root").checked_file;
            let unread = matches!(
                how,
                antt_elab::session::CheckedFile::Held(Loaded { reads: 0 } | StandsAsJudged)
            );
            assert!(unread && checked.first_attempt.is_none(), "{how:?}");
        }
        let seen = seen("the host's", &checked);
        let seen = match leg.below || leg.record {
            true => but_for_the_session(seen),
            false => seen,
        };
        let mut gave_up = toy.gave_up.lock().expect("no panic under it").clone();
        gave_up.sort();
        (vec![seen], gave_up)
    };
    let leg = |name, cache, cold, allow_holes, below| ToyLeg {
        name,
        cache,
        cold,
        allow_holes,
        below,
        record: false,
    };
    let over_the_record = |name, cold, allow_holes| ToyLeg {
        record: true,
        ..leg(name, true, cold, allow_holes, false)
    };
    run(
        &["A", "B"],
        leg("", true, true, false, false),
        &beneath,
        None,
    );
    let legs = [
        leg("without a cache", false, false, false, false),
        leg("cold", true, true, false, false),
        leg("warm", true, false, false, false),
        leg("cold, holes allowed", true, true, true, false),
        leg(
            "over a directory below, the session not wanted",
            true,
            true,
            false,
            true,
        ),
        over_the_record("cold, the session not wanted", true, false),
        over_the_record("over the record, some files gone", false, false),
        over_the_record("the same, holes allowed", false, true),
        over_the_record("the same, over that run's record", false, true),
    ];
    let all = ["A", "B", "C", "D", "E", "F", "G", "H", "I", "J"];
    let mut found = None;
    for (seed, jobs) in [(1, 4), (2, 2), (3, 8), (4, 8)] {
        for leg in legs {
            if leg.cold {
                let _ = (
                    std::fs::remove_dir_all(&ours),
                    std::fs::remove_dir_all(&theirs),
                );
            }
            if leg.record && !leg.cold {
                for gone in ["A.oantt", "G.oantt", "H.oantt", "I.oantt"] {
                    for dir in [&ours, &theirs] {
                        std::fs::remove_file(dir.join(gone)).expect("it was written");
                    }
                }
            }
            let alone = run(&all, leg, &ours, None);
            let said = run(&all, leg, &theirs, Some((jobs, seed)));
            // (the path is read, and the module that it leads to is filled: else the two roads would agree on a refusal)
            if !leg.below && !leg.record {
                let held = |item: &str| alone.0[0].items.iter().any(|(name, _)| name == item);
                let wanting = ["definition H.h", "definition Toy.Late.two"];
                if let Some(wanting) = wanting.iter().find(|item| !held(item)) {
                    found = found.or(Some(format!(
                        "a plug-in's modules, {}: one thread holds no {wanting}",
                        leg.name
                    )));
                }
            }
            let files = || compare_files(&files_of(&ours), &files_of(&theirs));
            let plugin = || {
                let told = format!(
                    "the plug-in gave up on {:?}, and here on {:?}",
                    alone.1, said.1
                );
                (alone.1 != said.1).then_some(told)
            };
            found = found.or_else(|| {
                let d = (differ(&alone.0, &said.0).or_else(plugin))
                    .or_else(|| leg.cache.then(files).flatten())?;
                Some(format!(
                    "a plug-in's modules, {}, {jobs} places, seed {seed}: {d}",
                    leg.name
                ))
            });
        }
    }
    // a panic of the plug-in's own comes out of the call on either road
    let panics = |schedule: Schedule| {
        let plain = leg("", false, false, false, false);
        let run = std::panic::AssertUnwindSafe(|| run(&["A", "P"], plain, &ours, schedule));
        let payload = std::panic::catch_unwind(run).err()?;
        payload.downcast_ref::<&str>().map(|said| said.to_string())
    };
    let (alone, said) = (panics(None), panics(Some((4, 1))));
    if alone.is_none() || alone != said {
        found = found.or(Some(format!(
            "a plug-in that panics: one thread ends with {alone:?}, walks with {said:?}"
        )));
    }
    for dir in [&ours, &theirs, &beneath] {
        let _ = std::fs::remove_dir_all(dir);
    }
    found
}

/// A plug-in that fills a chain of modules. Each has `w`, which stands by itself, and `v`, which is the `v` of the module below, down to [`CHAIN_STOPS`]. It states no `use` line,
/// so a module's opening brings no other with it, and the modules that nothing needs stay shut.
struct Chain;

const CHAIN: [&str; 7] = [
    "Chain.M0", "Chain.M1", "Chain.M2", "Chain.M3", "Chain.M4", "Chain.M5", "Chain.M6",
];

/// Whose `v` goes no further down.
const CHAIN_STOPS: &str = "Chain.M2";

fn below_in_the_chain(name: &str) -> Option<&'static str> {
    let at = CHAIN.iter().position(|module| *module == name)?;
    at.checked_sub(1).map(|below| CHAIN[below])
}

impl antt_elab::plugin::Plugin for Chain {
    fn root(&self) -> &str {
        "Chain"
    }
    fn describe(&self) -> String {
        "the walks oracle's chain".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        let all = std::iter::once("Chain.Nat").chain(CHAIN);
        Some(antt_elab::session::Child::among(all, name))
    }
    fn module(&self, name: &str) -> Result<antt_elab::plugin::PluginModule, String> {
        let import = |module: &str| antt_elab::plugin::BuiltImport {
            module: module.into(),
            at: antt_elab::span::Handle(1).into(),
        };
        // (the naturals are a text, which the resolver behind the plug-in has)
        let built = (name != "Chain.Nat").then(|| antt_elab::plugin::BuiltModule {
            stretches: vec![antt_elab::plugin::Stretch::at_the_margin(
                TOY_FOREIGN,
                antt_elab::span::Handle(0),
            )],
            uses: Vec::new(),
            imports: (std::iter::once("Chain.Nat").chain(below_in_the_chain(name)))
                .map(import)
                .collect(),
            ..antt_elab::plugin::BuiltModule::default()
        });
        Ok(antt_elab::plugin::PluginModule {
            built,
            syntax: Vec::new(),
            identity: "1".into(),
            keeps_its_imports: false,
        })
    }
    fn build(
        &self,
        at: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::plugin::Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        Err(antt_elab::plugin::Refusal::new(at.whole, "no syntax"))
    }
    fn format(
        &self,
        at: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        Err(antt_elab::plugin::Refusal::new(at.whole, "no syntax"))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: antt_elab::plugin::Filling<'_, 't>,
        mut names: antt_elab::names::NameTable<'_, 't>,
    ) -> Result<(), antt_elab::plugin::Refusal> {
        let mut table = |module: &str| {
            let held = m.import(module).expect("stated").as_ref();
            std::sync::Arc::clone(held.expect("loaded"))
        };
        let nat = table("Chain.Nat");
        let below = (below_in_the_chain(name).filter(|_| name != CHAIN_STOPS)).map(table);
        let id = |name: &str| nat.named(name)[0].global;
        for declared in ["w", "v"] {
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(id("ℕ"), toy_place("nat"));
            let body = match (&below, declared) {
                (Some(below), "v") => g.global(below.named("v")[0].global, toy_place("2")),
                _ => toy_two(&mut g, [id("zero"), id("suc")], toy_place("2")),
            };
            g.clause(
                antt_elab::build::Lhs::Alias,
                body,
                Vec::new(),
                toy_place("2"),
            );
            let declared = names.given(&nm(declared), "the chain", toy_place("two"))?;
            m.submit(&names, &g.function(declared, ty)?);
        }
        Ok(())
    }
}

/// Walks begin while filled modules wait to be opened. Over a warm cache, with the session not wanted, `A` cites only what stands by itself in the top of the chain,
/// and `B` what goes down it, so the walk of `B` opens modules that were left shut. `C` stands above both. What is said, and the files, are those of one
/// thread, and the checked files those of a run that opens all. (A run that opens all says other counts of reads of what it loads.)
fn filled_modules_that_wait_are_opened_by_walks(stack: Stack) -> Option<String> {
    use antt_elab::plugin::{Plugin, Plugins, WithPlugins};
    use antt_elab::session::CheckedFile;
    const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    const A: &str =
        "from Chain.Nat use ℕ, suc\nfrom Chain.M6 use w\n\nabbrev pub a : ℕ\na = suc w\n";
    const B: &str = "from Chain.Nat use ℕ, zero, suc\nfrom Chain.M6 use v\n\npub same : Id ℕ v (suc (suc zero))\nsame = refl\n";
    const C: &str =
        "from Chain.Nat use ℕ\nfrom A use a\nfrom B use same\n\nabbrev pub c : ℕ\nc = a\n";
    let dir = |tag: &str| {
        let dir = format!("antt-walks-chain-{tag}-{}", std::process::id());
        let dir = std::env::temp_dir().join(dir);
        let _ = std::fs::remove_dir_all(&dir);
        dir
    };
    let (ours, theirs, whole) = (dir("alone"), dir("walked"), dir("whole"));
    let roots: Vec<String> = ["A", "B", "C"].map(String::from).to_vec();
    // what a check showed, and how many modules it left shut
    let run = |a: &str, b: &str, cache: &Path, session: bool, schedule: Schedule| {
        let texts = [("Chain.Nat", NAT), ("A", a), ("B", b), ("C", C)];
        let files = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let files = antt_elab::session::MemoryModules(antt_elab::hash::Map::from_iter(files));
        let plugin = Arc::new(Chain) as Arc<dyn Plugin>;
        let plugins = Plugins::new(vec![plugin]).expect("one plug-in");
        let mut resolve =
            WithPlugins::new(Box::new(files), plugins).expect("each root is a library");
        let opts = antt_elab::session::CheckOptions {
            session_wanted: session,
            ..options(stack, Some((cache, 1)), false)
        };
        let checked =
            antt_elab::session::check_modules(&roots, &mut resolve, under(schedule, opts));
        let checked = checked.expect("a session");
        let shut = |m: &&antt_elab::session::ModuleReport| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened());
        let left_shut = checked.modules.iter().filter(shut).count();
        (
            vec![but_for_the_session(seen("the host's", &checked))],
            left_shut,
        )
    };
    let (a, b) = (
        A.replace("a = suc w", "a = suc (suc w)"),
        format!("{B}\nabbrev pub b : ℕ\nb = v\n"),
    );
    let mut found = None;
    let mut left_shut = 0;
    for (seed, jobs) in [(1, 4), (2, 2), (3, 8), (4, 8)] {
        for cache in [&ours, &theirs, &whole] {
            let _ = std::fs::remove_dir_all(cache);
            run(A, B, cache, true, None);
        }
        let alone = run(&a, &b, &ours, false, None);
        let said = run(&a, &b, &theirs, false, Some((jobs, seed)));
        run(&a, &b, &whole, true, None);
        left_shut += alone.1;
        // (only a run that may leave modules unopened keeps a record of what was judged)
        let checked_files = |dir: &Path| {
            let mut files = files_of(dir);
            files.retain(|name, _| name.ends_with(".oantt"));
            files
        };
        found = found.or_else(|| {
            let d = (differ(&alone.0, &said.0))
                .or_else(|| compare_files(&files_of(&ours), &files_of(&theirs)))
                .or_else(|| compare_files(&checked_files(&ours), &checked_files(&whole)))?;
            Some(format!(
                "filled modules that wait, {jobs} places, seed {seed}: {d}"
            ))
        });
    }
    for dir in [&ours, &theirs, &whole] {
        let _ = std::fs::remove_dir_all(dir);
    }
    // (so that it cannot pass by having no module that waits)
    found.or_else(|| (left_shut == 0).then(|| "filled modules that wait: none is left shut".into()))
}

/// A plug-in that fills four modules which import nothing. Two of its fills unwind, the one that stands first in the order the later.
struct Unwinds;

const UNWINDS: [&str; 4] = ["Two.M0", "Two.M1", "Two.M2", "Two.M3"];

impl antt_elab::plugin::Plugin for Unwinds {
    fn root(&self) -> &str {
        "Two"
    }
    fn describe(&self) -> String {
        "two that unwind".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(UNWINDS, name))
    }
    fn module(&self, _: &str) -> Result<antt_elab::plugin::PluginModule, String> {
        Ok(antt_elab::plugin::PluginModule {
            built: Some(Default::default()),
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::plugin::Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
    fn format(
        &self,
        _: &antt_elab::plugin::Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it has no syntax")
    }
    fn fill<'t>(
        &self,
        name: &str,
        _: antt_elab::plugin::Filling<'_, 't>,
        _: antt_elab::names::NameTable<'_, 't>,
    ) -> Result<(), antt_elab::plugin::Refusal> {
        if name == "Two.M1" {
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        match name {
            "Two.M1" | "Two.M3" => std::panic::resume_unwind(Box::new(name.to_string())),
            _ => Ok(()),
        }
    }
}

/// Of two fills that unwind, what comes out of the call is that of the module which stands first, also behind texts on a cycle.
fn the_first_unwinding_in_the_order_comes_out(stack: Stack) -> Option<String> {
    use antt_elab::plugin::{Plugin, Plugins, WithPlugins};
    let run = |schedule: Schedule| {
        let cycle = [
            ("A", "pub a : Type 1\na = B.b\n"),
            ("B", "pub b : Type 1\nb = A.a\n"),
        ];
        let cycle = cycle.map(|(name, text)| (name.to_string(), text.to_string()));
        let files = antt_elab::session::MemoryModules(cycle.into_iter().collect());
        let plugins = Plugins::new(vec![Arc::new(Unwinds) as Arc<dyn Plugin>]).expect("one");
        let mut resolve = WithPlugins::new(Box::new(files), plugins).expect("a library");
        let roots = Vec::from_iter(["A", "B"].into_iter().chain(UNWINDS).map(String::from));
        let opts = options(stack, None, false);
        let check = std::panic::AssertUnwindSafe(|| {
            _ = antt_elab::session::check_modules(&roots, &mut resolve, under(schedule, opts));
        });
        let payload = std::panic::catch_unwind(check).err()?;
        payload.downcast_ref::<String>().cloned()
    };
    let said = [None, Some((4, 1)), Some((4, 2)), Some((8, 4))].map(run);
    (said.iter().any(|it| it.as_deref() != Some("Two.M1")))
        .then(|| format!("two fills unwind, and out come {said:?}"))
}

fn main() {
    let (runs, failures) = antt_terms::with_large_stack(|stack| {
        let root = antt_root();
        let errors = project_with_errors("walks-oracle");
        let mut trees = vec![root.join("lib"), root.join("port/cubical"), errors.clone()];
        trees.extend(fixture_libraries());
        let (mut runs, mut failures) = (0, Vec::new());
        for (n, tree) in trees.iter().enumerate() {
            // (the one large tree under two of the five, to keep the test short)
            let every = if tree.ends_with("port/cubical") { 3 } else { 1 };
            let tree = &copy_of(tree, n);
            let alone = legs(tree, stack, None);
            // (the verdict and the list of axioms are those of the run without a cache, cold and warm)
            for leg in &alone[1..3] {
                for (a, b) in alone[0].1.iter().zip(&leg.1) {
                    if a.rests_on != b.rests_on {
                        failures.push(format!(
                            "{}, library {}, in one thread: without a cache {}; {}, {}",
                            tree.display(),
                            a.library,
                            a.rests_on,
                            leg.0,
                            b.rests_on
                        ));
                    }
                }
            }
            let schedules = [(1, 5), (2, 2), (3, 16), (4, 8), (6, 3)];
            for (seed, jobs) in schedules.into_iter().step_by(every) {
                NOBODY_LISTENS.set(seed == 4);
                let theirs = legs(tree, stack, Some((jobs, seed)));
                NOBODY_LISTENS.set(false);
                for (a, b) in alone.iter().zip(theirs) {
                    runs += 1;
                    if let Some(d) = differ(&a.1, &b.1).or_else(|| compare_files(&a.2, &b.2)) {
                        failures.push(format!(
                            "{}, {}, {jobs} places, seed {seed}: {d}",
                            tree.display(),
                            a.0,
                        ));
                    }
                }
            }
            let _ = std::fs::remove_dir_all(tree);
        }
        if SIDE_BY_SIDE.load(SeqCst) < 1000 {
            failures.push("hardly a module began beside another".to_string());
        }
        let _ = std::fs::remove_dir_all(errors);
        failures.extend(what_goes_past_a_promise(stack));
        for round in 0..6 {
            ROUND.set(round);
            for case in [
                refusals_are_told_alike,
                a_dropped_run_leaves_no_line,
                a_walk_knows_of_the_holes_before_it,
                a_files_imports_are_walked,
                a_seeming_path_loads_nothing,
                modules_enter_late,
                a_child_behind_a_row_enters_late,
                a_path_through_a_cached_module_that_leads_back_is_left,
                paths_in_drawn_trees_are_followed_as_on_one_thread,
                a_cycle_of_use_lines_is_cut_alike_from_either_side,
                a_module_that_stops_tells_of_the_second_places_beneath_it,
                a_kept_file_whose_paths_have_moved,
                a_plugins_modules_are_walked,
                a_shut_text_is_had_whoever_opened_it,
                steps_over_parts_are_walked,
                a_list_that_was_let_go_is_read_again,
                filled_modules_that_wait_are_opened_by_walks,
                files_of_other_limits_are_written_alike,
                second_places_are_filled_alike,
                a_file_that_looked_beyond_its_reach_is_judged_in_its_turn,
                a_file_that_holds_after_all_moves_no_order,
                the_first_unwinding_in_the_order_comes_out,
            ] {
                failures.extend(case(stack).map(|why| format!("round {round}: {why}")));
            }
        }
        (runs, failures)
    });
    if !failures.is_empty() {
        eprintln!(
            "WALKS-ORACLE: {} difference(s) from what one thread says (the reference). What antt says of a library must not depend on who does the work when (docs/parallelism.md, \"Modules side by side\"):\n{}",
            failures.len(),
            failures.join("\n")
        );
        std::process::exit(1);
    }
    println!("WALKS-ORACLE: {runs} runs side by side said what one thread says");
}
