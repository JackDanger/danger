// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of what was judged UNDER `--allow-holes` (docs/packaging.md §4.3a), under the command itself: `antt check DIR --allow-holes` and `antt report DIR --allow-holes`
//! over one cache directory, run after run and edit after edit. A module that states a hole or rests on one stands as judged there, unopened, its rows kept on its line. So the kernel of such a run
//! holds nothing of it, and all that the command says of holes, of axioms and of what is assumed has to come from the rows.
//!
//! What is held: over a project with holes, axioms and a native extension above, in and below one another, the command says of them what a run with `--no-cache` says: with every module
//! standing, with some standing, and after each kind of edit. Of `antt report`: the verdict, the exit status, `"axioms"`, `"trust"."assumed"`, the extensions, the sums, and of each module, in order,
//! its verdict, its counts and every row. Of `antt check`: the exit status, and every printed line that speaks of a hole, an axiom, an assumption or an extension.
//! (`antt report DIR` shows no `depends_on_holes`, only what rests on a refused body: what rests on which hole is held at the API, in antt-elab's `tests/standing/with_holes.rs`.)

mod common;

use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::process::Command;

/// A project in a folder of its own, with its cache directories in it, removed on drop.
struct Project(std::path::PathBuf);

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Project {
    fn new(tag: &str, files: &[(&str, &str)]) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-with-holes-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        // (not the axiom that the last edit adds)
        let project = r#"{"native-extensions": ["nat"], "axioms": ["l.Ax.given", "l.UH.axUH", "l.NT.axNT", "Prim.Axiom.lem"], "name": "l"}"#;
        std::fs::write(dir.join("antt-project.json"), project).expect("a file");
        let p = Project(dir);
        for (module, text) in files {
            p.write(module, text);
        }
        p
    }

    fn write(&self, module: &str, text: &str) {
        std::fs::write(self.0.join("src").join(format!("{module}.antt")), text).expect("a file");
    }

    /// `antt <sub> . -j 1 --allow-holes`, over the cache directory `cache` of the project, or with `--no-cache`: the exit status, stdout, stderr.
    fn antt(&self, sub: &str, cache: Option<&str>) -> (Option<i32>, String, String) {
        let mut command = Command::new(common::antt_program());
        command
            .args([sub, ".", "-j", "1", "--allow-holes"])
            .current_dir(&self.0)
            .env_remove("ANTT_CACHE_DEBUG");
        match cache {
            Some(cache) => command.env("ANTT_CACHE_DIR", self.0.join(cache)),
            None => command.arg("--no-cache"),
        };
        let out = command.output().expect("antt runs");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (out.status.code(), text(&out.stdout), text(&out.stderr))
    }

    /// What the two commands say ([`Said`]). Each has a cache directory of its own, so that each meets every state of the record: the one that ran first would else leave the other nothing to visit.
    fn says(&self, cached: bool) -> Said {
        let (status, stdout, stderr) = self.antt("report", cached.then_some("cache-of-report"));
        let doc: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("no JSON ({e}), status {status:?}:\n{stdout}\n{stderr}"));
        let (checked, stdout, stderr) = self.antt("check", cached.then_some("cache-of-check"));
        Said {
            statuses: (status, checked),
            report: told_by(&doc),
            lines: (stdout.lines().chain(stderr.lines()))
                .map(however_it_came)
                .filter(|line| speaks_of_trust(line))
                .collect(),
            found: (doc["modules"].as_array().expect("modules").iter())
                .map(|m| (word(&m["name"]), word(&m["checked_file"]["found"])))
                .collect(),
        }
    }
}

fn word(v: &Value) -> String {
    v.as_str().unwrap_or_default().to_string()
}

/// What `antt report` and `antt check` say of a project under the flag.
struct Said {
    /// the exit statuses of the two commands
    statuses: (Option<i32>, Option<i32>),
    /// [`told_by`]
    report: Value,
    /// the lines of `antt check`, of both streams, that speak of a hole, an axiom, an assumption or an extension, each without what says how its module came
    lines: Vec<String>,
    /// by module: what `antt report` made of its checked file. It is not compared: a test reads off it which modules stood.
    found: BTreeMap<String, String>,
}

/// Of a project's report: all that it says of verdicts, holes, axioms, what is assumed and extensions, and nothing of how a module came into the run or how long that took.
fn told_by(doc: &Value) -> Value {
    let modules: Vec<Value> = (doc["modules"].as_array().expect("modules").iter())
        .map(|m| {
            json!({
                "name": m["name"],
                "verdict": m["verdict"],
                "axioms_not_accepted": m["axioms_not_accepted"],
                "holes": m["holes"],
                "counts": m["counts"],
                "stopped": m["stopped"],
                "unused_use": m["unused_use"],
                "declaration_reports": m["declaration_reports"],
                "over_refused_bodies": m["over_refused_bodies"],
            })
        })
        .collect();
    json!({
        "verdict": doc["verdict"],
        "exit_status": doc["exit_status"],
        "axioms": doc["axioms"],
        "axioms_not_accepted": doc["axioms_not_accepted"],
        "assumed": doc["trust"]["assumed"],
        "native_extensions": doc["trust"]["native_extensions"],
        "native_extensions_by_the_project_file": doc["trust"]["native_extensions_by_the_project_file"],
        "admitted": doc["sums"]["admitted"],
        "not_admitted": doc["sums"]["not_admitted"],
        "modules_with_errors": doc["sums"]["modules_with_errors"],
        "libraries": (doc["libraries"].as_array().expect("libraries").iter())
            .map(|l| [&l["sums"]["modules_with_holes"], &l["sums"]["admitted_by_signature"]])
            .collect::<Vec<_>>(),
        "modules": modules,
    })
}

fn speaks_of_trust(line: &str) -> bool {
    let line = line.to_lowercase();
    [
        "hole",
        "axiom",
        "assum",
        "native",
        "extension",
        "refused definition",
    ]
    .iter()
    .any(|word| line.contains(word))
}

/// A line of `antt check DIR` without what says how a module came into the run, and how long that took.
///
/// A module's own line: of one that was elaborated it counts what was rejected and what has holes also where that is none, and ends in the seconds; of one that was taken from the cache it says
/// so at its end. The library's line is a row of clauses. Of the modules it says in brackets how many were taken from the cache; some clauses speak of the cache alone; and the clause on native
/// code goes on to say in how many of this run's own checks it answered.
fn however_it_came(line: &str) -> String {
    let mut line = line
        .replace(", 0 rejected", "")
        .replace(", 0 with holes", "");
    for from in [" (unchanged since it was last checked", ", in "] {
        if let Some(at) = line.find(from) {
            line.truncate(at);
        }
    }
    // "(3 with holes; 7 unchanged, loaded from the cache (elaboration taken from it))" is "(3 with holes)"; with no hole there is no bracket
    if let Some(at) = line.find(" unchanged, loaded from the cache") {
        let begins = line[..at].rfind([';', '(']).expect("it stands in brackets");
        let ends = at + line[at..].find("))").expect("the brackets close") + 2;
        let (closes, begins) = match line.as_bytes()[begins] {
            b';' => (")", begins),
            _ => ("", begins - 1),
        };
        line.replace_range(begins..ends, closes);
    }
    let of_the_cache_alone = |clause: &&str| {
        [
            "(--no-cache checks everything)",
            " installed from their records",
            " taken from the cache import an extension's module themselves",
        ]
        .iter()
        .any(|words| clause.contains(words))
    };
    (line
        .split("; ")
        .filter(|clause| !of_the_cache_alone(clause)))
    .map(|clause| match clause.split_once("): it answered in ") {
        Some((who_enabled_it, _)) => format!("{who_enabled_it})"),
        None => clause.to_string(),
    })
    .collect::<Vec<_>>()
    .join("; ")
}

#[track_caller]
fn hold(at: &str, cached: &Said, from_nothing: &Said) {
    assert_eq!(
        cached.statuses, from_nothing.statuses,
        "{at}: the exit statuses"
    );
    for key in from_nothing.report.as_object().expect("an object").keys() {
        assert_eq!(
            cached.report[key], from_nothing.report[key],
            "{at}: `antt report`'s {key}, over the cache, and with no cache"
        );
    }
    assert_eq!(
        cached.lines, from_nothing.lines,
        "{at}: the lines of `antt check`, over the cache, and with no cache"
    );
}

const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const AX: &str = "from l.N use N\n\naxiom pub given : N\n";
/// A hole, over an axiom.
const H: &str =
    "from l.N use N, z\nfrom l.Ax use given\n\npub h : N\nh = ?\n\npub g : N\ng = given\n";
/// An axiom, in a module that rests on the hole; and what rests on an axiom that is built in, of which no module has a row.
const UH: &str = "from Prim.Axiom use Lem, lem\nfrom l.N use N\nfrom l.H use h\n\naxiom pub axUH : N\n\npub uh : N\nuh = h\n\npub em : Lem {0}\nem = lem\n";
/// A hole whose type rests on the hole two modules down, over that axiom.
const TOP: &str = "from l.N use N\nfrom l.UH use uh, axUH\n\npub t : N\nt = uh\n\npub t2 : N\nt2 = axUH\n\npub th : Id N uh uh\nth = ?\n";
/// What a native extension answers.
const NB: &str = "from Prim.Native.Nat use ℕ, ◌^◌\n\npub b : Id ℕ (2 ^ 10) 1024\nb = refl\n";
/// The same, and a hole.
const NH: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NB use b\n\npub p : Id ℕ (2 ^ 11) 2048\np = refl\n\npub nh : ℕ\nnh = ?\n";
/// The same, an axiom, and what rests on that hole.
const NT: &str = "from Prim.Native.Nat use ℕ, ◌^◌\nfrom l.NH use nh\n\naxiom pub axNT : ℕ\n\npub q : ℕ\nq = nh\n\npub r : Id ℕ (2 ^ 5) 32\nr = refl\n";
/// It reaches no hole, no axiom and no extension.
const CLEAN: &str = "from l.N use N, z\n\npub c : N\nc = z\n";

const FILES: [(&str, &str); 10] = [
    (
        "Lib",
        "pub mod N\npub mod Ax\npub mod H\npub mod UH\npub mod Top\npub mod NB\npub mod NH\npub mod NT\npub mod Clean\n",
    ),
    ("N", N),
    ("Ax", AX),
    ("H", H),
    ("UH", UH),
    ("Top", TOP),
    ("NB", NB),
    ("NH", NH),
    ("NT", NT),
    ("Clean", CLEAN),
];

/// THE COMMAND SAYS OF HOLES, AXIOMS AND WHAT IS ASSUMED WHAT A RUN WITH NO CACHE SAYS: from nothing; with everything standing; and after each kind of edit, in the first run, in which some
/// modules stand and some are visited, and in the second, in which all stand again. The edits: a comment in the low modules, in the middle ones, in the top ones; a hole dug; a hole filled; an axiom
/// added.
#[test]
fn the_command_says_of_holes_axioms_and_what_is_assumed_what_a_run_with_no_cache_says() {
    let p = Project::new("said", &FILES);
    // (at the end, so that no place moves)
    let commented = |text: &str| format!("{text}-- a comment\n");
    let standing = |said: &Said| {
        (said.found.values())
            .filter(|found| *found == "stands-as-judged")
            .count()
    };
    let from_nothing = p.says(false);
    assert_eq!(from_nothing.report["verdict"], "accepted:with-holes");
    assert_eq!(
        from_nothing.report["assumed"],
        json!([
            "l.H.h",
            "l.NH.nh",
            "l.Top.th",
            "Prim.Axiom.lem",
            "l.Ax.given",
            "l.NT.axNT",
            "l.UH.axUH"
        ]),
        "PREMISE"
    );
    assert_eq!(
        from_nothing.report["axioms"],
        json!(["Prim.Axiom.lem", "l.Ax.given", "l.NT.axNT", "l.UH.axUH"]),
        "PREMISE"
    );
    assert_eq!(
        from_nothing.report["native_extensions"],
        json!(["nat"]),
        "PREMISE"
    );
    assert!(
        !from_nothing.lines.is_empty(),
        "PREMISE: `antt check` speaks of them"
    );
    hold("into an empty cache", &p.says(true), &from_nothing);
    let second = p.says(true);
    assert_eq!(standing(&second), FILES.len(), "{:?}", second.found);
    hold("with everything standing", &second, &from_nothing);
    let edits: [(&str, &[(&str, String)]); 6] = [
        (
            "a comment low",
            &[("Ax", commented(AX)), ("NB", commented(NB))],
        ),
        (
            "a comment in the middle",
            &[("UH", commented(UH)), ("NH", commented(NH))],
        ),
        (
            "a comment at the top",
            &[("Top", commented(TOP)), ("NT", commented(NT))],
        ),
        ("a hole dug", &[("Clean", CLEAN.replace("c = z", "c = ?"))]),
        ("a hole filled", &[("H", H.replace("h = ?", "h = z"))]),
        (
            "an axiom added",
            &[(
                "Clean",
                format!("{}\naxiom pub axC : N\n", CLEAN.replace("c = z", "c = ?")),
            )],
        ),
    ];
    let mut before = from_nothing;
    for (what, files) in edits {
        for (module, text) in files {
            p.write(module, text);
        }
        let from_nothing = p.says(false);
        let moved = from_nothing.report != before.report;
        assert_eq!(
            moved,
            !what.starts_with("a comment"),
            "PREMISE, {what}: what a run says moves"
        );
        let first = p.says(true);
        assert!(
            (1..FILES.len()).contains(&standing(&first)),
            "PREMISE, {what}: some stand and some are visited: {:?}",
            first.found
        );
        hold(
            &format!("{what}, with some standing"),
            &first,
            &from_nothing,
        );
        let second = p.says(true);
        assert_eq!(standing(&second), FILES.len(), "{what}: {:?}", second.found);
        hold(
            &format!("{what}, with everything standing"),
            &second,
            &from_nothing,
        );
        before = from_nothing;
    }
}

/// A MODULE WITH A HOLE AND A SKIP stands on its file in part, and is counted as a run with no cache counts it: among the modules with errors alone.
#[test]
fn a_module_with_a_hole_beside_a_skip_is_counted_as_a_run_with_no_cache_counts_it() {
    let files = [
        ("Lib", "pub mod N\npub mod Bad\npub mod Both\n"),
        ("N", N),
        ("Bad", "from l.N use N\n\npub bad : N N\nbad = N\n"),
        (
            "Both",
            "from l.N use N\nfrom l.Bad use bad\n\npub x : N\nx = bad\n\npub h : N\nh = ?\n",
        ),
    ];
    let p = Project::new("both", &files);
    let from_nothing = p.says(false);
    hold("into an empty cache", &p.says(true), &from_nothing);
    let second = p.says(true);
    assert_eq!(second.found["l.Both"], "stands-as-judged");
    hold("standing", &second, &from_nothing);
}

/// A module that rests on a hole or on a refused body is not simply accepted, and its entry and a line of `antt check` name what rests on the refused body, with or without the cache.
#[test]
fn an_entry_tells_what_rests_on_a_refused_body() {
    let files = [
        ("Lib", "pub mod N\npub mod H\npub mod U\npub mod W\n"),
        ("N", N),
        ("H", ""),
        (
            "U",
            "from l.N use N, z\nfrom l.H use h\n\npub x : N\nx = h\n\npub y : N\ny = z\n",
        ),
        ("W", "from l.N use N\nfrom l.U use y\n\npub w : N\nw = y\n"),
    ];
    let p = Project::new("refused", &files);
    for (body, of_the_user, over) in [
        ("N", "accepted:with-holes", json!([["x", ["l.H.h"]]])),
        ("_", "accepted:with-holes", json!([["x", ["l.H.h"]]])),
        ("?", "accepted:with-holes", json!([])),
        ("z", "accepted", json!([])),
    ] {
        p.write(
            "H",
            &format!("from l.N use N, z\n\npub h : N\nh = {body}\n\npub k : N\nk = z\n"),
        );
        let from_nothing = p.says(false);
        let entry = |name: &str| {
            let modules = from_nothing.report["modules"].as_array().expect("modules");
            (modules.iter().find(|m| m["name"] == name)).expect("an entry")
        };
        let told: Vec<Value> = (entry("l.U")["over_refused_bodies"].as_array().iter())
            .flat_map(|rows| rows.iter())
            .map(|d| json!([d["name"], d["depends_on_refused"]]))
            .collect();
        assert_eq!(entry("l.U")["verdict"], of_the_user, "{body}");
        assert_eq!(json!(told), over, "{body}");
        assert_eq!(entry("l.W")["verdict"], "accepted", "{body}");
        let named = |line: &String| line.ends_with("not proved yet: x (on l.H.h)");
        let said = |what: &dyn Fn(&String) -> bool| from_nothing.lines.iter().any(what);
        assert_eq!(said(&named), over != json!([]), "{body}");
        let despite = |line: &String| line.contains("1 usable by signature despite undetermined");
        assert_eq!(said(&despite), body == "_", "{body}");
        for run in ["after the edit", "standing"] {
            hold(&format!("{body}, {run}"), &p.says(true), &from_nothing);
        }
    }
}

/// What the kernel read for an `unfold … in` counts where the form's constant does not stay: in a sketch, and in a try that was dropped. After an edit two definitions below what the form
/// unfolds, each of these is refused over the cache as it is from nothing.
#[test]
fn what_was_read_for_a_form_that_did_not_stay_holds_the_record() {
    const A: &str = "\
pub data N : Type 0 where
  z : N
  s : N → N

abbrev pub w : N
w = z

abbrev pub w2 : N
w2 = s w

unfoldable pub x : N
x = s w2

pub u0 : Path N x (s (s z)) × N
u0 = (unfold x in λ _. s (s z), ?)
";
    const B: &str = "\
from l.A use N, z, s, x

pub u : Path N x (s (s z)) × N
u = (unfold x in λ _. s (s z), ?)

pub v : N → N
v n = let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in ?

pub c : N → N
c z = ?
c (s n) = g n
  where
    g : N → N
    g m = let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in m

pub r : (n : N) → Path N n n → Path N n n
r n p = first_of (rw (let e : Path N x (s (s z)) = unfold x in λ _. s (s z) in e), assumption)

data No : Type 0 where

id : N → N
id n = n

same : (n : N) → Path N (id n) n
unfolding id
same n = λ i. n

k : Path N x (s (s z)) → No → (n : N) → Path N (id n) n
k e b n = same n

row : (n : N) → Path N (id n) n
row n = first_of (rw (k (unfold x in λ _. s (s z)) search), simp same)
";
    let p = Project::new(
        "forms",
        &[("Lib", "pub mod A\npub mod B\n"), ("A", A), ("B", B)],
    );
    let before = p.says(true);
    assert_eq!(before.statuses, (Some(0), Some(0)));
    p.write("A", &A.replace("w = z", "w = s z"));
    let from_nothing = p.says(false);
    assert_eq!(from_nothing.statuses, (Some(1), Some(1)));
    hold("after the edit", &p.says(true), &from_nothing);
}
