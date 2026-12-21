// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt report DIR`: a project's check as one JSON document (docs/tooling.md, "A project's check as JSON"). It is held here to what
//! is EXPECTED of each project, to what `antt check DIR` says of the same project in words, and module by module to `antt report FILE`. The projects take
//! each road on which the exit status is set and that a text can take ([`ROADS_NOT_TAKEN`] names the others).

mod common;

use serde_json::{Value, json};
use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const USES_A: &str = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
/// (items at column 5, and then a line at column 3)
const LAYOUT_ERROR: &str = "pub data ℕ : Type 0 where\n    zero : ℕ\n  suc : ℕ → ℕ\n";
const WRONG: &str = "abbrev wrong : Type 0\nwrong = Type 0\n";
const HOLED: &str = "from l.A use ℕ\n\nabbrev pub h : ℕ\nh = ?\n";
const AN_AXIOM: &str = "from l.A use ℕ\n\naxiom pub a : ℕ\n";
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
/// [`ONE_LIBRARY`], which accepts [`AN_AXIOM`] in the modules where the tests put it.
const OVER_AN_AXIOM: &str = r#"{"name": "l", "axioms": ["l.D.a", "l.X.a"]}"#;
const APP_OVER_BASE: &str = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
const USES_BASE: &str = "use base.A\n\nabbrev pub x : Type 1\nx = Type 0\n";

/// The verdicts that no project here draws. `out-of-stack` and `memory-limit` go through the one arm of `lib.rs`'s `tally` that `step-limit` and
/// `out-of-memory` go through, which are drawn (`cli_out_of_room.rs` and `cli_memory_limit.rs` draw the two for `antt check`).
const ROADS_NOT_TAKEN: [&str; 2] = ["out-of-stack", "memory-limit"];

/// A project in a folder of its own, removed on drop.
struct Project(std::path::PathBuf);

/// What a run of antt said.
struct Said {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Said {
    #[track_caller]
    fn doc(&self) -> Value {
        serde_json::from_str(&self.stdout)
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{}\n{}", self.stdout, self.stderr))
    }
}

impl Project {
    fn new(tag: &str, project: &str) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-report-project-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        common::lay_project(&dir, project);
        Project(dir)
    }

    /// Writes `files`. These tests' kit then lays each library's root, with a `mod` line for each file. A path that begins with `+` is written after
    /// that, so no `mod` line names it; one that ends in `/` is a folder.
    fn write(&self, files: &[(&str, &str)]) {
        let (loose, named): (Vec<_>, Vec<_>) =
            files.iter().partition(|(file, _)| file.starts_with('+'));
        for (file, text) in named {
            let path = self.0.join(file);
            std::fs::create_dir_all(path.parent().expect("in the folder")).expect("a directory");
            common::write(path, text).expect("a file");
        }
        for (file, text) in loose {
            match file[1..].strip_suffix('/') {
                Some(folder) => std::fs::create_dir_all(self.0.join(folder)).expect("a folder"),
                None => {
                    let path = self.0.join(&file[1..]);
                    std::fs::create_dir_all(path.parent().expect("in the folder"))
                        .expect("a folder");
                    std::fs::write(path, text).expect("a file")
                }
            }
        }
    }

    fn antt(&self, args: &[&str]) -> Said {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        Said {
            code: out.status.code(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A project, the arguments behind `check` or `report`, and what is to come of them.
struct Case<'a> {
    tag: &'a str,
    project: &'a str,
    files: &'a [(&'a str, &'a str)],
    args: &'a [&'a str],
    status: i32,
    verdict: &'a str,
    /// the document's `sums`: libraries, modules, admitted, not_admitted; then modules_with_errors, modules_stopped_early,
    /// modules_with_errors_among_dependencies, files_that_are_no_modules, libraries_unchecked
    sums: [u64; 9],
    /// each library's name and its `not_checked`
    libraries: &'a [(&'a str, Value)],
}

const SUMS: [&str; 9] = [
    "libraries",
    "modules",
    "admitted",
    "not_admitted",
    "modules_with_errors",
    "modules_stopped_early",
    "modules_with_errors_among_dependencies",
    "files_that_are_no_modules",
    "libraries_unchecked",
];

/// (Each library has one module more than is written: its root, which these tests' kit lays.)
fn cases() -> Vec<Case<'static>> {
    const PLAIN: &[&str] = &["--no-cache", "-j", "1", "."];
    const WITH_AN_EMPTY_ONE: &str = r#"{"name": "none", "src": "none", "mounts": {"l": "src"}}"#;
    const THREE: &str = r#"{"name": "last", "src": "last", "mounts": {"l": "src", "odd": "odd"}}"#;
    let l = || -> &'static [(&'static str, Value)] { Box::leak(Box::new([("l", Value::Null)])) };
    let named = |all: Vec<(&'static str, Value)>| -> &'static [(&'static str, Value)] {
        Box::leak(all.into_boxed_slice())
    };
    vec![
        Case {
            tag: "in-order",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            args: PLAIN,
            status: 0,
            verdict: "accepted",
            sums: [1, 3, 2, 0, 0, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-layout-error",
            project: ONE_LIBRARY,
            files: &[
                ("src/A.antt", LAYOUT_ERROR),
                ("src/B.antt", USES_A),
                ("src/C.antt", NAT),
            ],
            args: PLAIN,
            status: 1,
            verdict: "rejected:user",
            sums: [1, 4, 1, 0, 2, 2, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-rejected-declaration",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", WRONG)],
            args: PLAIN,
            status: 1,
            verdict: "rejected:user",
            sums: [1, 3, 1, 1, 1, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-hole-without-the-flag",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", HOLED)],
            args: PLAIN,
            status: 1,
            verdict: "rejected:user",
            sums: [1, 3, 1, 1, 1, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-hole-under-the-flag",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", HOLED)],
            args: &["--no-cache", "-j", "1", "--allow-holes", "."],
            status: 0,
            verdict: "accepted:with-holes",
            sums: [1, 3, 1, 0, 0, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "an-axiom",
            project: r#"{"name": "l", "axioms": ["l.B.a"]}"#,
            files: &[("src/A.antt", NAT), ("src/B.antt", AN_AXIOM)],
            args: PLAIN,
            status: 0,
            verdict: "accepted:with-axioms",
            sums: [1, 3, 1, 0, 0, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-step-limit",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            args: &["--no-cache", "-j", "1", "--step-limit", "1", "."],
            status: 3,
            verdict: "step-limit",
            // (its two modules at the limit are counted apart: `modules_at_a_limit`, below)
            sums: [1, 3, 0, 2, 0, 0, 0, 0, 0],
            libraries: l(),
        },
        Case {
            tag: "a-library-with-no-module",
            project: WITH_AN_EMPTY_ONE,
            files: &[("src/A.antt", NAT), ("none/readme.txt", "nothing here")],
            args: PLAIN,
            status: 2,
            verdict: "no-module",
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 1],
            libraries: named(vec![("l", Value::Null), ("none", json!("no-module"))]),
        },
        Case {
            tag: "a-source-root-that-is-not-there",
            project: WITH_AN_EMPTY_ONE,
            files: &[("src/A.antt", NAT)],
            args: PLAIN,
            status: 2,
            verdict: "no-module",
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 1],
            libraries: named(vec![("l", Value::Null), ("none", json!("no-source-root"))]),
        },
        // (a folder that is named like a module: the listing refuses the source root)
        Case {
            tag: "a-library-that-cannot-be-listed",
            project: THREE,
            files: &[
                ("src/A.antt", NAT),
                ("odd/A.antt", NAT),
                ("+odd/Folder.antt/", ""),
                ("last/A.antt", NAT),
            ],
            args: PLAIN,
            status: 2,
            verdict: "no-module",
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 0],
            libraries: named(vec![
                ("l", Value::Null),
                ("odd", json!("not-listed")),
                ("last", json!("not-reached")),
            ]),
        },
        Case {
            tag: "a-file-that-no-mod-line-names",
            project: ONE_LIBRARY,
            files: &[("src/A.antt", NAT), ("+src/Orphan.antt", NAT)],
            args: PLAIN,
            status: 1,
            verdict: "no-module",
            sums: [1, 2, 1, 0, 0, 0, 0, 1, 0],
            libraries: l(),
        },
        Case {
            tag: "an-error-in-a-dependency",
            project: APP_OVER_BASE,
            files: &[("base/A.antt", WRONG), ("app/Main.antt", USES_BASE)],
            args: &["--no-cache", "-j", "1", "app"],
            status: 1,
            verdict: "rejected:user",
            // (every declaration of the library that was asked for is admitted)
            sums: [1, 2, 1, 0, 0, 0, 1, 0, 0],
            libraries: named(vec![("app", Value::Null)]),
        },
        // (a dependency's module that only met a limit does not make the status 1)
        Case {
            tag: "a-limit-in-a-dependency",
            project: APP_OVER_BASE,
            files: &[("base/A.antt", NAT), ("app/Main.antt", "use base.A\n")],
            args: &["--no-cache", "-j", "1", "--step-limit", "1", "app"],
            status: 3,
            verdict: "step-limit",
            // (counted apart: `modules_at_a_limit_among_dependencies`, below)
            sums: [1, 2, 0, 0, 0, 0, 0, 0, 0],
            libraries: named(vec![("app", Value::Null)]),
        },
        Case {
            tag: "two-libraries",
            project: APP_OVER_BASE,
            files: &[("base/A.antt", NAT), ("app/Main.antt", USES_BASE)],
            args: PLAIN,
            status: 0,
            verdict: "accepted",
            sums: [2, 4, 2, 0, 0, 0, 0, 0, 0],
            libraries: named(vec![("base", Value::Null), ("app", Value::Null)]),
        },
    ]
}

fn with<'a>(cmd: &'a str, args: &[&'a str]) -> Vec<&'a str> {
    std::iter::once(cmd).chain(args.iter().copied()).collect()
}

/// Each project gives the status, the verdict and the sums that are expected of it; and the document's numbers are those of `antt check DIR`'s lines.
#[test]
fn the_document_says_what_is_expected_and_what_the_check_says() {
    // (PREMISE: the table draws these verdicts. `rejected:elaborator-bug` and `out-of-memory` have tests of their own below, and [`ROADS_NOT_TAKEN`] names two more.)
    let drawn: Vec<&str> = cases().iter().map(|c| c.verdict).collect();
    for verdict in [
        "rejected:user",
        "step-limit",
        "accepted:with-holes",
        "accepted:with-axioms",
        "no-module",
    ] {
        assert!(drawn.contains(&verdict), "no project draws {verdict}");
    }
    assert!(ROADS_NOT_TAKEN.iter().all(|v| !drawn.contains(v)));
    for case in cases() {
        let tag = case.tag;
        let p = Project::new(tag, case.project);
        p.write(case.files);
        let (check, report) = (
            p.antt(&with("check", case.args)),
            p.antt(&with("report", case.args)),
        );
        let doc = report.doc();
        let shown = format!("{tag}:\n{}\n{}", check.stderr, report.stdout);
        // what is expected
        assert_eq!(report.code, Some(case.status), "{shown}");
        assert_eq!(doc["exit_status"], json!(case.status), "{shown}");
        assert_eq!(doc["verdict"], json!(case.verdict), "{shown}");
        for (key, n) in SUMS.iter().zip(case.sums) {
            assert_eq!(doc["sums"][key], json!(n), "{key}: {shown}");
        }
        let libraries: Vec<(&str, Value)> = (doc["libraries"].as_array().expect("a list").iter())
            .map(|l| {
                (
                    l["name"].as_str().expect("a name"),
                    l["not_checked"].clone(),
                )
            })
            .collect();
        assert_eq!(libraries, case.libraries, "{shown}");
        // what the check says
        assert_eq!(check.code, report.code, "{shown}");
        let last = check
            .stderr
            .lines()
            .rev()
            .find(|l| l.contains(" checked together: "));
        // (where a library cannot be listed the check's words end at it)
        assert_eq!(
            last.is_none(),
            tag == "a-library-that-cannot-be-listed",
            "{shown}"
        );
        for (needle, key) in [
            (" module(s)", "modules"),
            (" declaration(s) admitted", "admitted"),
            (" not,", "not_admitted"),
        ] {
            if let Some((_, counts)) = last.and_then(|l| l.split_once(" checked together: ")) {
                assert_eq!(
                    json!(common::num_before(counts, needle)),
                    doc["sums"][key],
                    "{key}: {shown}"
                );
            }
        }
        for library in doc["libraries"].as_array().expect("a list") {
            let (name, sums) = (library["name"].as_str().expect("a name"), &library["sums"]);
            assert_eq!(sums.is_null(), !library["not_checked"].is_null(), "{shown}");
            if sums.is_null() {
                continue;
            }
            let line = common::lib_summary(&check.stderr, name);
            let said = json!([
                line.modules,
                line.loaded,
                line.admitted,
                line.rejected,
                line.deps,
                line.deps_loaded
            ]);
            let given = json!([
                sums["modules"],
                sums["modules_loaded"],
                sums["admitted"],
                sums["not_admitted"],
                sums["dependencies"]["modules"],
                sums["dependencies"]["loaded"]
            ]);
            assert_eq!(said, given, "{name}: {shown}");
        }
        // each module once, and each library's modules among them
        let names: Vec<&str> = (doc["modules"].as_array().expect("a list").iter())
            .map(|m| m["name"].as_str().expect("a name"))
            .collect();
        let mut once = names.clone();
        once.sort();
        once.dedup();
        assert_eq!(once.len(), names.len(), "{shown}");
        for library in doc["libraries"].as_array().expect("a list") {
            let (own, reached) = (
                list(&library["own_modules"]),
                list(&library["reached_modules"]),
            );
            for m in own.iter().chain(reached) {
                assert!(names.contains(&m.as_str().expect("a name")), "{m}: {shown}");
            }
            for (m, is_own) in own
                .iter()
                .map(|m| (m, true))
                .chain(reached.iter().map(|m| (m, false)))
            {
                let of = &module(&doc, m.as_str().expect("a name"))["library"];
                assert_eq!(*of == library["name"], is_own, "{m}: {shown}");
            }
            if !library["sums"].is_null() {
                assert_eq!(library["sums"]["modules"], json!(own.len()), "{shown}");
                assert_eq!(
                    library["sums"]["dependencies"]["modules"],
                    json!(reached.len()),
                    "{shown}"
                );
            }
        }
    }
}

/// What the cases above do not pin: the words of a library that could not be listed, the files that are no modules, the axioms, the holes, the limits,
/// and which library was asked for.
#[test]
fn what_else_the_document_says() {
    let of = |tag: &str| {
        let case = cases().into_iter().find(|c| c.tag == tag).expect("a case");
        let p = Project::new(&format!("else-{tag}"), case.project);
        p.write(case.files);
        p.antt(&with("report", case.args)).doc()
    };
    let odd = of("a-library-that-cannot-be-listed");
    let why = odd["libraries"][1]["why"].as_str().expect("why");
    assert!(why.contains("`Folder.antt` is a folder"), "{why}");
    assert_eq!(odd["only"], Value::Null);
    let orphan = of("a-file-that-no-mod-line-names");
    let no_modules = orphan["libraries"][0]["files_that_are_no_modules"]
        .as_array()
        .expect("a list");
    assert_eq!(no_modules.len(), 1, "{orphan}");
    assert!(
        no_modules[0]["file"]
            .as_str()
            .expect("a file")
            .ends_with("Orphan.antt"),
        "{orphan}"
    );
    assert!(
        !no_modules[0]["why"].as_str().expect("why").is_empty(),
        "{orphan}"
    );
    let axiom = of("an-axiom");
    assert_eq!(axiom["axioms"], json!(["l.B.a"]));
    assert_eq!(axiom["trust"]["clean"], json!(false));
    assert_eq!(module(&axiom, "l.B")["counts"]["axioms"], json!(1));
    let in_order = of("in-order");
    assert!(in_order.get("axioms").is_none(), "{in_order}");
    assert_eq!(in_order["trust"]["clean"], json!(true));
    assert_eq!(in_order["trust"]["on_trust_by_module"], json!([]));
    assert!(in_order["trust"].get("limits").is_none(), "{in_order}");
    assert_eq!(in_order["cache_write_failure"], Value::Null);
    assert_eq!(in_order["caught"], json!([]));
    assert_eq!(in_order["started_over"], json!(false));
    // (the run's limits are said whether or not they are the defaults)
    let limits = &in_order["limits"];
    assert_eq!(
        (&limits["steps"], &limits["memory_bytes"]),
        (&json!(50_000_000), &json!(8u64 << 30)),
        "{limits}"
    );
    assert_eq!(
        limits["parts_of_very_large_terms"],
        json!(32 * 50_000_000u64),
        "{limits}"
    );
    assert!(
        limits["arena_nodes"].as_u64().is_some_and(|n| n > 0),
        "{limits}"
    );
    assert!(
        limits["process_memory_bytes"]
            .as_u64()
            .is_some_and(|n| n > 0),
        "{limits}"
    );
    // (and how full the arena is: four tables; the nodes' room is the limit's, and so is each run table's)
    let arena = in_order["arena"].as_object().expect("an object");
    assert_eq!(arena.len(), 4, "{arena:?}");
    for table in ["nodes", "args", "fields", "level_args"] {
        assert_eq!(arena[table]["room"], limits["arena_nodes"], "{table}");
        let entries = arena[table]["entries"].as_u64().expect("a number");
        assert!(entries > 0 && entries < 1 << 20, "{table}: {entries}");
    }
    let b = module(&in_order, "l.B");
    assert_eq!(
        (&b["came"], &b["leads_to"]),
        (&json!("elaborated"), &json!(["l.A"])),
        "{b}"
    );
    assert_eq!(
        b["checked_file"],
        json!({"found": "not-found", "read_at": null, "wrote": "nothing", "file_written": false, "in_part": false, "over_a_file_in_part": false}),
        "{b}"
    );
    assert_eq!(
        module(&of("a-layout-error"), "l.A")["came"],
        json!("stopped-before-any-declaration")
    );
    let holed = of("a-hole-under-the-flag");
    assert_eq!(
        holed["libraries"][0]["sums"]["admitted_by_signature"],
        json!(1)
    );
    assert_eq!(
        holed["libraries"][0]["sums"]["modules_with_holes"],
        json!(1)
    );
    let counts = &module(&holed, "l.B")["counts"];
    assert_eq!(
        (&counts["with_holes"], &counts["admitted_by_signature"]),
        (&json!(1), &json!(1))
    );
    assert_eq!(
        module(&holed, "l.B")["holes"],
        json!({"declarations": 1, "goals": 1})
    );
    let limited = of("a-step-limit");
    assert_eq!(limited["trust"]["limits"]["steps"], json!(1));
    assert_eq!(limited["limits"]["steps"], json!(1));
    // (a module that met a limit is counted apart from those with errors, for the run and for its library)
    for sums in [&limited["sums"], &limited["libraries"][0]["sums"]] {
        assert_eq!(
            (&sums["modules_with_errors"], &sums["modules_at_a_limit"]),
            (&json!(0), &json!(2)),
            "{sums}"
        );
    }
    assert_eq!(
        of("a-limit-in-a-dependency")["sums"]["modules_at_a_limit_among_dependencies"],
        json!(1)
    );
    let dependency = of("an-error-in-a-dependency");
    assert_eq!(dependency["only"], json!("app"));
    assert_eq!(
        dependency["libraries"][0]["sums"]["dependencies"]["not_admitted_in_full"],
        json!(1)
    );
    assert_eq!(module(&dependency, "base.A")["library"], json!("base"));
    assert_eq!(
        module(&dependency, "base.A")["counts"]["rejected"],
        json!(1)
    );
}

fn list(v: &Value) -> &Vec<Value> {
    v.as_array().unwrap_or_else(|| panic!("no list: {v}"))
}

#[track_caller]
fn module<'d>(doc: &'d Value, name: &str) -> &'d Value {
    (doc["modules"].as_array().expect("a list").iter())
        .find(|m| m["name"] == name)
        .unwrap_or_else(|| panic!("no module {name} in {doc}"))
}

/// `v` without the keys `keys`, at any depth.
fn without(keys: &[&str], v: &Value) -> Value {
    match v {
        Value::Object(o) => (o.iter())
            .filter(|(k, _)| !keys.contains(&k.as_str()))
            .map(|(k, v)| (k.clone(), without(keys, v)))
            .collect::<serde_json::Map<_, _>>()
            .into(),
        Value::Array(a) => a.iter().map(|v| without(keys, v)).collect(),
        v => v.clone(),
    }
}

/// The kinds of note that `antt report FILE` names.
const THE_EIGHT: [&str; 8] = [
    "internal",
    "large-solution",
    "probe-not-judged",
    "implicit-binders",
    "label",
    "variable-like-a-constructor",
    "waiting-term",
    "waited-for",
];

/// An entry of a project's report, with its notes as a file's report has them: no `warning`, and a `kind` for ten kinds alone.
fn as_a_files_report_tells(entry: &Value) -> Value {
    let mut entry = entry.clone();
    for d in entry["declaration_reports"].as_array_mut().expect("a list") {
        for note in d["notes"].as_array_mut().expect("a list") {
            let note = note.as_object_mut().expect("a note");
            note.remove("warning");
            if !THE_EIGHT.contains(&note["kind"].as_str().expect("every note has its kind")) {
                note.remove("kind");
            }
        }
    }
    entry
}

/// Module by module: a module's `counts` are its own report's declarations counted by status, and its entry is the entry that a file which imports it has for
/// it, with more keys. (How a file is named hangs on how antt was called; a file's report names a library only where it is another than the
/// file's.)
#[test]
fn each_module_is_told_as_its_own_report_and_its_importers_tell_it() {
    let p = Project::new("by-module", OVER_AN_AXIOM);
    p.write(&[
        ("src/A.antt", NAT),
        ("src/B.antt", USES_A),
        ("src/C.antt", HOLED),
        ("src/D.antt", AN_AXIOM),
        ("src/E.antt", "from l.A use ℕ, zero\nfrom l.B use z\n\nabbrev pub ok : ℕ\nok = z\n\nabbrev bad : ℕ ℕ\nbad = Type 0\n\nabbrev after : ℕ\nafter = bad\n"),
        (
            "src/F.antt",
            "from l.A use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n",
        ),
        // (a warning: `zero` is imported as `z0` alone, so the nested `zero` binds a variable)
        (
            "src/G.antt",
            "from l.A use ℕ, suc\nfrom l.A use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
        ),
        // (a note of a kind that a file's report does not name: an idle name on an `unfolding` line)
        (
            "src/H.antt",
            "pub data 𝔹 : Type 0 where\n  tt : 𝔹\n  ff : 𝔹\n\nabbrev idle : Type 1\nidle = Type 0\n\npub 𝔹-isSet : IsSet 𝔹\nunfolding idle\n𝔹-isSet = hlevel\n",
        ),
        (
            "src/I.antt",
            "from l.G use p\nfrom l.H use 𝔹\nfrom l.A use ℕ, zero\n\nabbrev pub r : ℕ\nr = p zero\n\nabbrev pub b : Type 0\nb = 𝔹\n",
        ),
    ]);
    let flags = ["--no-cache", "--allow-holes"];
    let doc = p
        .antt(&["report", flags[0], flags[1], "-j", "1", "."])
        .doc();
    let (mut files, mut imports, mut led_to) = (0, 0, Vec::new());
    for m in doc["modules"].as_array().expect("a list") {
        let file = m["file"].as_str().expect("a file");
        let own = p.antt(&["report", flags[0], flags[1], file]).doc();
        assert_eq!(own["module"], m["name"], "{file}");
        let decls = own["declarations"].as_array().expect("a list");
        let count = |statuses: &[&str]| {
            let is_one = |d: &&Value| {
                d["kind"] != "none" && statuses.contains(&d["status"].as_str().expect("a status"))
            };
            decls.iter().filter(is_one).count()
        };
        let expected = json!({
            "admitted": count(&["admitted"]),
            "rejected": count(&["rejected", "skipped"]),
            "with_holes": count(&["has-holes"]),
            "admitted_by_signature": decls.iter().filter(|d| d["status"] == "has-holes" && d["assumed"] == true).count(),
            "undetermined": count(&["unsolved"]),
            "axioms": count(&["axiom"]),
            "errors_outside": decls.iter().filter(|d| d["kind"] == "none").count(),
        });
        assert_eq!(m["counts"], expected, "{file}");
        assert_eq!(m["holes"], own["holes"], "{file}");
        assert_eq!(
            (&m["kernel_items"], &m["opened"]),
            (&Value::Null, &json!(true)),
            "{file}"
        );
        let steps = |of: &dyn Fn(&Value) -> &Value| -> Vec<u64> {
            decls
                .iter()
                .map(|d| of(&d["steps"]).as_u64().expect("a number"))
                .collect()
        };
        let expected = json!({
            "elaboration": steps(&|s| &s["elaboration"]).iter().sum::<u64>(),
            "kernel": steps(&|s| &s["kernel"]).iter().sum::<u64>(),
            "generated": steps(&|s| &s["generated"]).iter().sum::<u64>(),
            "largest_task": {
                "elaboration": steps(&|s| &s["largest_task"]["elaboration"]).into_iter().max().unwrap_or(0),
                "kernel": steps(&|s| &s["largest_task"]["kernel"]).into_iter().max().unwrap_or(0),
            },
        });
        assert_eq!(m["steps"], expected, "{file}");
        // (what it leads to is what its own report's run read)
        let mut leads_to: Vec<&str> = list(&m["leads_to"])
            .iter()
            .map(|l| l.as_str().expect("a name"))
            .collect();
        leads_to.sort();
        for led in &leads_to {
            assert!(
                list(&own["modules"]).iter().any(|i| i["name"] == *led),
                "{file}: {led}"
            );
        }
        led_to.push((
            m["name"].as_str().expect("a name").to_string(),
            leads_to.join(" "),
        ));
        files += 1;
        for import in own["modules"].as_array().expect("a list") {
            let told = module(&doc, import["name"].as_str().expect("a name"));
            let more = [
                "counts",
                "kernel_items",
                "opened",
                "came",
                "checked_file",
                "leads_to",
                "steps",
                "library",
                "file",
            ];
            assert_eq!(
                without(&more, &as_a_files_report_tells(told)),
                without(&more, import),
                "{file}"
            );
            imports += 1;
        }
    }
    // (PREMISE: the comparison had something to compare, of each kind)
    assert_eq!((files, imports), (10, 10), "{doc}");
    let sum = |key: &str| -> u64 {
        (doc["modules"].as_array().expect("a list").iter())
            .map(|m| m["counts"][key].as_u64().expect("a number"))
            .sum()
    };
    assert_eq!(
        [sum("rejected"), sum("with_holes"), sum("axioms")],
        [2, 1, 1],
        "{doc}"
    );
    assert!(sum("admitted") >= 8, "{doc}");
    led_to.retain(|(module, _)| ["l.A", "l.B", "l.E"].contains(&module.as_str()));
    led_to.sort();
    let expected = [("l.A", ""), ("l.B", "l.A"), ("l.E", "l.A l.B")]
        .map(|(m, l)| (m.to_string(), l.to_string()));
    assert_eq!(led_to, expected);
    // (PREMISE: a note of a kind that a file's report does not name was among what was compared)
    let kinds: Vec<&str> = (list(&doc["modules"]).iter())
        .flat_map(|m| list(&m["declaration_reports"]))
        .flat_map(|d| list(&d["notes"]))
        .map(|n| n["kind"].as_str().expect("every note has its kind"))
        .collect();
    assert_eq!(kinds, ["variable-like-a-constructor", "unfolds-nothing"]);
    let warning = &module(&doc, "l.G")["declaration_reports"][0]["notes"][0];
    assert_eq!(warning["warning"], json!(true), "{warning}");
    let noted = list(&module(&doc, "l.H")["declaration_reports"]).last();
    let idle = &noted.expect("a report")["notes"][0];
    assert!(
        idle["message"].is_string() && idle.get("warning").is_none(),
        "{idle}"
    );
}

/// Over a cache that a check has filled: what came from it is told, module by module and in sum, and as `antt check DIR` tells it.
#[test]
fn what_came_from_the_cache_is_told() {
    let p = Project::new("warm", ONE_LIBRARY);
    p.write(&[
        ("src/A.antt", NAT),
        ("src/B.antt", USES_A),
        ("src/C.antt", NAT),
    ]);
    let cold = p.antt(&["report", "-j", "1", "."]).doc();
    assert_eq!(
        cold["libraries"][0]["sums"]["modules_loaded"],
        json!(0),
        "{cold}"
    );
    assert_eq!(cold["trust"]["clean"], json!(true), "{cold}");
    assert_eq!(
        module(&cold, "l.A")["checked_file"],
        json!({"found": "not-found", "read_at": null, "wrote": "a-checked-file", "file_written": true, "in_part": false, "over_a_file_in_part": false}),
        "{cold}"
    );
    // (unchanged: every module is left unopened)
    let (check, warm) = (
        p.antt(&["check", "-j", "1", "."]),
        p.antt(&["report", "-j", "1", "."]).doc(),
    );
    let sums = &warm["libraries"][0]["sums"];
    assert_eq!(
        common::lib_summary(&check.stderr, "l").loaded,
        4,
        "{}",
        check.stderr
    );
    assert_eq!(
        (&sums["modules_loaded"], &sums["modules_unopened"]),
        (&json!(4), &json!(4)),
        "{warm}"
    );
    assert_eq!(
        sums["admitted"], cold["libraries"][0]["sums"]["admitted"],
        "{warm}"
    );
    assert_eq!(warm["trust"]["clean"], json!(false), "{warm}");
    assert_eq!(
        warm["trust"]["elaboration_from_cache"]
            .as_array()
            .map(Vec::len),
        Some(5),
        "{warm}"
    );
    let a = module(&warm, "l.A");
    assert_eq!(
        (&a["origin"], &a["opened"]),
        (&json!("loaded from the cache"), &json!(false)),
        "{warm}"
    );
    assert_eq!(a["counts"]["admitted"], json!(1), "{warm}");
    assert_eq!(
        (&a["came"], &a["steps"]),
        (&json!("loaded"), &Value::Null),
        "{warm}"
    );
    // (nothing has moved since it was judged, so it is not even visited)
    assert_eq!(
        (&a["checked_file"]["found"], &a["checked_file"]["wrote"]),
        (&json!("stands-as-judged"), &json!("nothing")),
        "{warm}"
    );
    assert!(a["checked_file"].get("reads_asked").is_none(), "{warm}");
    // (the file that it names says the same of itself)
    for m in list(&warm["modules"]) {
        let file = m["checked_file"]["read_at"].as_str().expect("a file");
        let line: Value =
            serde_json::from_str(&p.antt(&["print", "--json", file]).stdout).expect("JSON");
        assert_eq!(
            (&line["module"], &line["items"], &line["declarations"]),
            (&m["name"], &m["kernel_items"], &m["counts"]["admitted"]),
            "{file}"
        );
    }
    let items = |doc: &Value| -> u64 {
        (doc["modules"].as_array().expect("a list").iter())
            .filter_map(|m| m["kernel_items"].as_u64())
            .sum()
    };
    assert!(items(&warm) > 0, "{warm}");
    assert_eq!(json!(items(&warm)), sums["kernel_items_unopened"], "{warm}");
    assert_eq!(
        common::summary_num(&check.stderr, " item(s) (--no-cache checks everything)") as u64,
        items(&warm),
        "{}",
        check.stderr
    );
    // an edit above: what it needs is opened, and its items come in on trust, each told with its module
    p.write(&[(
        "src/B.antt",
        &format!("{USES_A}\nabbrev pub w : ℕ\nw = zero\n"),
    )]);
    let edited = p.antt(&["report", "-j", "1", "."]).doc();
    let sums = &edited["libraries"][0]["sums"];
    assert_eq!(module(&edited, "l.A")["opened"], json!(true), "{edited}");
    // (its unchanged declaration is installed from its record, the new one is elaborated)
    let b = module(&edited, "l.B");
    assert_eq!(
        (&b["came"], &b["reused_declarations"]),
        (&json!("partly-installed"), &json!(1)),
        "{edited}"
    );
    assert_eq!(
        (
            &sums["installed_declarations"],
            &sums["installed_in_modules"]
        ),
        (&json!(1), &json!(1)),
        "{edited}"
    );
    assert_eq!(
        module(&edited, "l.B")["checked_file"]["found"],
        json!("passed-over"),
        "{edited}"
    );
    assert!(
        !module(&edited, "l.B")["checked_file"]["why"]
            .as_str()
            .expect("why")
            .is_empty(),
        "{edited}"
    );
    // a module that is refused gets a checked file in part
    p.write(&[("src/C.antt", WRONG)]);
    let refused = p.antt(&["report", "-j", "1", "."]).doc();
    let c = &module(&refused, "l.C")["checked_file"];
    assert_eq!(c["wrote"], json!("a-checked-file-in-part"), "{c}");
    assert_eq!(c["wrote_why"], Value::Null, "{c}");
    // one that can have no such file gets a mark in place of a file, and why is said. (Behind the name that the scope check refuses stands a whole path, so antt's two readings of the
    // module's names differ.)
    p.write(&[(
        "src/C.antt",
        "abbrev wrong : Type 0\nwrong = nowhere l.A.zero\n",
    )]);
    let refused = p.antt(&["report", "-j", "1", "."]).doc();
    let c = &module(&refused, "l.C")["checked_file"];
    assert_eq!(c["wrote"], json!("a-source-only-mark"), "{c}");
    assert!(!c["wrote_why"].as_str().expect("why").is_empty(), "{c}");
    let by_module = edited["trust"]["on_trust_by_module"]
        .as_array()
        .expect("a list");
    // (all of the module that was loaded, and the one item of the declaration that was installed)
    let loaded = &module(&edited, "l.A")["kernel_items"];
    assert_eq!(
        *by_module,
        [
            json!({"module": "l.A", "items": loaded}),
            json!({"module": "l.B", "items": 1})
        ],
        "{edited}"
    );
    assert_eq!(*loaded, sums["kernel_items_on_trust"], "{edited}");
    assert!(loaded.as_u64().is_some_and(|n| n > 0), "{edited}");
}

/// What a module's text declares is listed however the module came, and whatever became of it.
#[test]
fn what_a_text_declares_is_listed_with_a_cache_and_without() {
    let p = Project::new("declared", APP_OVER_BASE);
    let forms = "from base.A use ℕ, zero, suc\n\nrecord R : Type 0 where\n  f : ℕ\n\nabbrev r : R\nr = record { f = zero }\n\nopen r use f\n\n\
        mutual\n  ev : ℕ → ℕ\n  ev zero = zero\n  ev (suc n) = od n\n\n  od : ℕ → ℕ\n  od zero = zero\n  od (suc n) = ev n\n\n\
        mod _ (n : ℕ) where\n  infixl 6 ◌⊕◌\n  abbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\n  a ⊕ b = h\n    where\n      h : ℕ\n      h = n\n\n\
        abbrev «in» : ℕ\n«in» = f\n\nruleset S = r\n";
    p.write(&[
        ("base/A.antt", NAT),
        ("app/Forms.antt", forms),
        (
            "app/Line.antt",
            "mod Line (A : Type 0) where\n\nabbrev B : Type 0\nB = A\n",
        ),
        ("app/Wrong.antt", WRONG),
        (
            "app/Stops.antt",
            "use base.Nowhere\n\nabbrev T : Type 1\nT = Type 0\n",
        ),
        ("app/Unread.antt", LAYOUT_ERROR),
        ("app/Bytes.antt", ""),
        ("app/Empty.antt", ""),
        (
            "app/Guest.antt",
            "from base.A use syntax ⟦◌⟧\n\nx : Type 1\nx = ⟦ y ⟧\n",
        ),
    ]);
    std::fs::write(p.0.join("app/Bytes.antt"), [0xff]).expect("a file");
    let mut expected = json!({
        "app": [],
        "app.Forms": ["R", "r", "ev", "od", "◌⊕◌", "in", "S"],
        "app.Line": ["B"],
        "app.Wrong": ["wrong"],
        "app.Stops": ["T"],
        "app.Unread": null,
        "app.Bytes": null,
        "app.Empty": [],
        "app.Guest": null,
        "base": [],
        "base.A": ["ℕ", "ℕ.zero", "ℕ.suc"],
    });
    for came in ["elaborated", "loaded"] {
        let doc = p.antt(&["report", "--declared", "."]).doc();
        let forms = module(&doc, "app.Forms");
        assert_eq!(
            (&forms["verdict"], &forms["came"]),
            (&json!("accepted"), &json!(came)),
            "{forms}"
        );
        assert_eq!(doc["declared"], expected, "{came}");
    }
    // (asked for one library: the other's modules are only reached)
    (expected.as_object_mut().expect("a map")).retain(|name, _| name.starts_with("app"));
    let doc = p.antt(&["report", "--declared", "app"]).doc();
    assert_eq!(doc["declared"], expected);
    assert!(p.antt(&["report", "."]).doc().get("declared").is_none());
}

/// A header with a syntax error that is nested deeper than the stack can follow costs the module its verdict, not the run its document.
#[test]
fn a_header_too_deep_to_read_leaves_a_document() {
    let p = Project::new("deep", ONE_LIBRARY);
    let (open, close) = ("(".repeat(1_000_000), ")".repeat(1_000_000));
    let deep = format!("from l.A {open}x{close} use B use \t\n");
    p.write(&[("src/A.antt", NAT), ("src/S.antt", &deep)]);
    let said = p.antt(&["report", "--declared", "."]);
    assert!(matches!(said.code, Some(1 | 3)), "{}", said.stderr);
    assert_eq!(said.doc()["declared"].get("l.S"), Some(&Value::Null));
}

const BY_THE_JOBS: [&str; 2] = ["seconds", "arena"];

/// The document does not hang on `-j`, but for the seconds and for how full the arena is.
#[test]
fn the_document_is_the_same_for_every_number_of_jobs() {
    let p = Project::new("jobs", APP_OVER_BASE);
    p.write(&[
        ("base/A.antt", NAT),
        ("base/B.antt", WRONG),
        ("app/Main.antt", USES_BASE),
    ]);
    let at = |jobs: &str| {
        let said = p.antt(&["report", "--no-cache", "-j", jobs, "."]);
        (said.code, without(&BY_THE_JOBS, &said.doc()))
    };
    let one = at("1");
    assert_eq!(one.0, Some(1));
    assert_eq!(one, at("3"));
    // (and with none given, as `antt check DIR` takes it)
    let said = p.antt(&["report", "--no-cache", "."]);
    assert_eq!(one, (said.code, without(&BY_THE_JOBS, &said.doc())));
}

/// Where no check can begin there is no document: why is said on standard error, in `antt check DIR`'s words and with its status. The project file itself can
/// be named, as for `antt check`.
#[test]
fn where_nothing_is_checked_there_is_no_document() {
    let p = Project::new("nothing", r#"{"mounts": {}}"#);
    std::fs::create_dir_all(p.0.join("plain")).expect("a folder");
    let broken = Project::new("broken", "{");
    for (p, dir) in [
        (&p, "."),
        (&p, "plain"),
        (&broken, "."),
        (&p, "antt-project.json"),
    ] {
        let (check, report) = (
            p.antt(&["check", "--no-cache", dir]),
            p.antt(&["report", "--no-cache", dir]),
        );
        assert_eq!(
            (report.code, report.stdout.as_str()),
            (Some(2), ""),
            "{dir}: {}",
            report.stderr
        );
        assert_eq!(
            (check.code, &check.stderr),
            (report.code, &report.stderr),
            "{dir}"
        );
        assert!(!report.stderr.is_empty(), "{dir}");
    }
    let named = Project::new("named", ONE_LIBRARY);
    named.write(&[("src/A.antt", NAT)]);
    let doc = named
        .antt(&["report", "--no-cache", "antt-project.json"])
        .doc();
    assert_eq!(
        (&doc["verdict"], &doc["sums"]["modules"]),
        (&json!("accepted"), &json!(2)),
        "{doc}"
    );
}

/// Where the cache has the modules' records and their checked files are gone, the unchanged declarations are installed on trust, on whichever thread.
#[test]
fn what_a_walk_took_from_records_is_on_trust() {
    let p = Project::new("ledger", ONE_LIBRARY);
    p.write(&[
        ("src/A.antt", NAT),
        (
            "src/Z.antt",
            "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n",
        ),
        (
            "src/B.antt",
            "from l.A use ℕ\n\nabbrev pub b : Type 0\nb = ℕ\n",
        ),
    ]);
    let at = |jobs: &str| {
        let _ = std::fs::remove_dir_all(p.0.join("cache"));
        assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
        for file in std::fs::read_dir(p.0.join("cache"))
            .expect("the cache")
            .flatten()
        {
            if file.path().is_file() {
                std::fs::remove_file(file.path()).expect("removed");
            }
        }
        p.antt(&["report", "-j", jobs, "."]).doc()
    };
    let (one, four) = (at("1"), at("4"));
    let on_trust = |doc: &Value| -> Vec<String> {
        (list(&doc["trust"]["on_trust_by_module"]).iter())
            .map(|m| m["module"].as_str().expect("a name").to_string())
            .collect()
    };
    assert_eq!(on_trust(&one), ["l.A", "l.B", "l.Z"], "{one}");
    let but = ["seconds", "arena"];
    assert_eq!(without(&but, &one), without(&but, &four));
    let fresh = p.antt(&["report", "--no-cache", "-j", "4", "."]).doc();
    assert_eq!(fresh["trust"]["clean"], true, "{fresh}");
}

/// A module none of whose declarations has an error of its own: it waits on another module's.
#[test]
fn a_module_that_only_waits_is_counted_so() {
    let p = Project::new("waits", ONE_LIBRARY);
    p.write(&[
        (
            "src/A.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub wrong : ℕ\nwrong = Type 0\n",
        ),
        (
            "src/B.antt",
            "from l.A use ℕ, wrong\n\nabbrev pub x : ℕ\nx = wrong\n",
        ),
    ]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "."]);
    let doc = said.doc();
    let sums = &doc["libraries"][0]["sums"];
    assert_eq!(said.code, Some(1), "{doc}");
    assert_eq!(
        (&sums["modules_with_errors"], &sums["modules_only_waiting"]),
        (&json!(2), &json!(1)),
        "{doc}"
    );
}

/// The holes of a dependency's module, on which the library that was asked for rests.
#[test]
fn the_holes_of_a_dependency_are_counted() {
    let p = Project::new("dep-holes", APP_OVER_BASE);
    p.write(&[
        (
            "base/A.antt",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub h : ℕ\nh = ?\n",
        ),
        (
            "app/Main.antt",
            "from base.A use ℕ, h\n\nabbrev pub x : ℕ\nx = h\n",
        ),
    ]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "--allow-holes", "app"]);
    let doc = said.doc();
    assert_eq!(said.code, Some(0), "{doc}");
    assert_eq!(
        doc["libraries"][0]["sums"]["dependencies"]["with_holes"],
        json!(1),
        "{doc}"
    );
}

/// A declaration with an implicit argument that nothing determines is not admitted, and is in the sum of those.
#[test]
fn an_undetermined_implicit_is_not_admitted() {
    let p = Project::new("undetermined", ONE_LIBRARY);
    p.write(&[
        ("src/A.antt", NAT),
        ("src/B.antt", "from l.A use ℕ, zero\n\nabbrev k : (X : Type 0) → ℕ → ℕ\nk X n = n\n\nabbrev pub t : ℕ\nt = k _ zero\n"),
    ]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "."]);
    let doc = said.doc();
    assert_eq!(said.code, Some(1), "{doc}");
    assert_eq!(
        module(&doc, "l.B")["counts"]["undetermined"],
        json!(1),
        "{doc}"
    );
    assert_eq!(
        doc["libraries"][0]["sums"]["not_admitted"],
        json!(1),
        "{doc}"
    );
}

/// The interface line of the checked file `path` changed by `change`, and the file sealed again, as whoever can write the cache directory can.
fn forge_the_interface(path: &str, change: &dyn Fn(&mut Value)) {
    let bytes = std::fs::read(path).expect("a checked file");
    let start = b"\n--@ interface ";
    let at = bytes
        .windows(start.len())
        .position(|w| w == start)
        .expect("the line")
        + start.len();
    let end = at
        + bytes[at..]
            .iter()
            .position(|&b| b == b'\n')
            .expect("its end");
    let mut interface: Value = serde_json::from_slice(&bytes[at..end]).expect("JSON");
    change(&mut interface);
    let forged = [
        &bytes[..at],
        interface.to_string().as_bytes(),
        &bytes[end..],
    ]
    .concat();
    std::fs::write(
        path,
        antt_elab::artifact::resealed(&forged).expect("a file with a body"),
    )
    .expect("written");
}

/// A checked file that was left unopened, and cannot be loaded when an edit above it wants it: the check starts over, and ends in an internal error of antt's, which
/// is no fault of the user's texts: status 3.
#[test]
fn a_file_that_cannot_be_loaded_when_it_is_wanted() {
    let p = Project::new("started-over", ONE_LIBRARY);
    p.write(&[("src/A.antt", NAT), ("src/B.antt", USES_A)]);
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
    let warm = p.antt(&["report", "-j", "1", "."]).doc();
    assert_eq!(warm["started_over"], json!(false), "{warm}");
    let file = module(&warm, "l.A")["checked_file"]["read_at"]
        .as_str()
        .expect("a file");
    forge_the_interface(file, &|interface| {
        for global in interface["globals"].as_array_mut().expect("a list") {
            if global["name"] == "zero" {
                global["kernel"]["con"] = 7.into();
            }
        }
    });
    p.write(&[(
        "src/B.antt",
        &format!("{USES_A}\nabbrev pub w : ℕ\nw = zero\n"),
    )]);
    let (check, said) = (
        p.antt(&["check", "--no-cache", "-j", "1", "."]),
        p.antt(&["report", "-j", "1", "."]),
    );
    let doc = said.doc();
    // (PREMISE: the texts are in order)
    assert_eq!(check.code, Some(0), "{}", check.stderr);
    assert_eq!(
        (said.code, &doc["verdict"]),
        (Some(3), &json!("rejected:elaborator-bug")),
        "{doc}"
    );
    assert_eq!(doc["started_over"], json!(true), "{doc}");
    let sums = &doc["libraries"][0]["sums"];
    assert_eq!(
        (
            &sums["modules_with_errors"],
            &sums["modules_with_only_internal_errors"]
        ),
        (&json!(2), &json!(2)),
        "{doc}"
    );
}

/// A cache that cannot be written: the verdict stands, and the document says that nothing was saved, of the run and of each module.
#[test]
fn a_cache_that_cannot_be_written_is_told() {
    let p = Project::new("unwritable", ONE_LIBRARY);
    p.write(&[("src/A.antt", NAT)]);
    std::fs::write(p.0.join("cache"), "a file where the folder should be").expect("a file");
    let said = p.antt(&["report", "-j", "1", "."]);
    let doc = said.doc();
    assert_eq!(said.code, Some(0), "{doc}");
    assert!(
        doc["cache_write_failure"]
            .as_str()
            .is_some_and(|why| !why.is_empty()),
        "{doc}"
    );
    let file = &module(&doc, "l.A")["checked_file"];
    assert_eq!(file["wrote"], json!("could-not-write"), "{doc}");
    assert!(
        file["wrote_why"]
            .as_str()
            .is_some_and(|why| !why.is_empty()),
        "{doc}"
    );
}

const FAR_AND_NEAR: [(&str, &str); 5] = [
    (
        "+base/Lib.antt",
        "pub mod Far\npub mod Near\n\npub r : Type 1\nr = Type 0\n",
    ),
    ("+base/Near.antt", "pub data N : Type 0 where\n  z : N\n"),
    // (the data type is loaded when the module is opened; `far` only if it is asked for)
    (
        "+base/Far.antt",
        "from base.Near use N, z\n\npub data F : Type 0 where\n  f : F\n\npub far : N\nfar = z\n",
    ),
    ("+app/Lib.antt", "pub mod App\n"),
    // (the signature is refused, so the path in the body, for which `base.Far` was opened, is never read)
    (
        "+app/App.antt",
        "from base use r\n\ncited : no-such-name\ncited = base.Far.far\n",
    ),
];

/// Modules that the run opened and then did not need: they have no entry and no part in the verdict, and are told apart, since items of theirs may be in the kernel's tables.
#[test]
fn what_was_opened_for_nothing_is_told_apart() {
    let p = Project::new("for-nothing", APP_OVER_BASE);
    p.write(&FAR_AND_NEAR);
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(1));
    let said = p.antt(&["report", "-j", "1", "app"]);
    let doc = said.doc();
    assert_eq!(said.code, Some(1), "{doc}");
    let mut apart: Vec<&str> = list(&doc["trust"]["opened_for_nothing"])
        .iter()
        .map(|m| m.as_str().expect("a name"))
        .collect();
    apart.sort();
    assert_eq!(apart, ["base.Far", "base.Near"], "{doc}");
    assert!(
        list(&doc["modules"])
            .iter()
            .all(|m| !apart.contains(&m["name"].as_str().expect("a name"))),
        "{doc}"
    );
    let on_trust: Vec<&Value> = list(&doc["trust"]["on_trust_by_module"])
        .iter()
        .map(|m| &m["module"])
        .collect();
    // (nothing of `base.Near` was needed)
    assert_eq!(on_trust, [&json!("base.Far")], "{doc}");
}

/// THE ONE CLAUSE OF `antt check DIR` THAT MOVES. With an extension enabled, a library's line says ", and the items admitted on trust had
/// no check in it" if some item of its modules came in on trust. Whose an item is was guessed by cutting its name at dots: the longest beginning that is a reported
/// module's name. Here the only items on trust are those of `base.Far`, which was opened for nothing and is no reported module, and `app` reaches
/// `base`, the root above it, elaborated afresh after an edit: the cut took them for `base`'s, and the clause was said. By the module that was noted as each item
/// came in it is not.
#[test]
fn the_clause_on_items_on_trust_goes_by_the_module_that_was_noted() {
    let with_an_extension = APP_OVER_BASE.replacen('{', r#"{"native-extensions": ["nat"], "#, 1);
    let p = Project::new("noted", &with_an_extension);
    p.write(&FAR_AND_NEAR);
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(1));
    p.write(&[(
        "+base/Lib.antt",
        &FAR_AND_NEAR[0].1.replace("r = Type 0", "r = Type  0"),
    )]);
    let check = p.antt(&["check", "-j", "1", "app"]);
    // (the cache in the same state for the second command: the first has written `base`'s file anew)
    p.write(&[(
        "+base/Lib.antt",
        &FAR_AND_NEAR[0].1.replace("r = Type 0", "r =  Type 0"),
    )]);
    let doc = p.antt(&["report", "-j", "1", "app"]).doc();
    let line = check
        .stderr
        .lines()
        .find(|l| l.contains(": library `app`: "))
        .expect("the library's line");
    // (the clause on native code is the line's last, and ends where ", and the items admitted on trust had no check in it" stood)
    let (_, clause) = line
        .split_once("; native code enabled (nat: ")
        .expect("the clause");
    assert!(
        clause.ends_with("): it answered in none of the checks by which this session admitted an item of this library or of what it reaches"),
        "{line}"
    );
    // (PREMISE: items did come in on trust, all of them `base.Far`'s, and `base` is reported and was elaborated)
    let on_trust: Vec<&Value> = list(&doc["trust"]["on_trust_by_module"])
        .iter()
        .map(|m| &m["module"])
        .collect();
    assert_eq!(on_trust, [&json!("base.Far")], "{doc}");
    assert_eq!(module(&doc, "base")["came"], json!("elaborated"), "{doc}");
}

/// With an extension enabled: which modules came from the cache and name an extension's module themselves, who enabled it, and that the session warns of nothing
/// in it.
#[test]
fn what_came_from_the_cache_with_native_code_is_told() {
    let p = Project::new("natives", r#"{"native-extensions": ["nat"], "name": "l"}"#);
    p.write(&[(
        "src/A.antt",
        "from Prim.Native.Nat use ℕ, ◌+◌\n\nabbrev pub s : Id ℕ (2 + 3) 5\ns = refl\n",
    )]);
    let check = p.antt(&["check", "-j", "1", "."]);
    assert_eq!(check.code, Some(0));
    assert!(!check.stdout.contains("warning"), "{}", check.stdout);
    let said = p.antt(&["report", "-j", "1", "."]);
    let doc = said.doc();
    assert_eq!(said.code, Some(0), "{doc}");
    assert_eq!(doc["trust"]["native_warnings"], json!([]), "{doc}");
    assert_eq!(doc["trust"]["cached_with_natives"], json!(["l.A"]), "{doc}");
    assert_eq!(
        doc["trust"]["native_extensions_by_the_project_file"],
        json!(["nat"]),
        "{doc}"
    );
    // a file's report says so of its imports, also where they go round in a cycle and the file is checked a second time
    for cycle in ["", "use l.C\n"] {
        let text = format!("from l.A use s\n{cycle}");
        p.write(&[("src/B.antt", &text), ("src/C.antt", "use l.B\n")]);
        let doc = p.antt(&["report", "src/B.antt"]).doc();
        assert_eq!(doc["trust"]["cached_with_natives"], json!(["l.A"]), "{doc}");
    }
}

/// Numbers that the other tests know only to be there: how many reads a held file was asked, and the limits as they were given, also in a run that finds no module and so
/// opens no session.
#[test]
fn the_reads_that_were_asked_and_the_limits_that_were_given() {
    let p = Project::new("numbers", ONE_LIBRARY);
    p.write(&[("src/A.antt", NAT), ("src/B.antt", USES_A)]);
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
    // (with the record of what was judged gone every module is visited, and its file is judged by its reads)
    std::fs::remove_file(p.0.join("cache").join("judged")).expect("the record");
    let warm = p.antt(&["report", "-j", "1", "."]).doc();
    assert_eq!(
        module(&warm, "l.B")["checked_file"]["found"],
        json!("held"),
        "{warm}"
    );
    assert!(
        module(&warm, "l.B")["checked_file"]["reads_asked"]
            .as_u64()
            .is_some_and(|n| n > 0),
        "{warm}"
    );
    let given = [
        "--no-cache",
        "--step-limit",
        "7",
        "--memory-limit",
        "1GiB",
        "--arena-nodes",
        "100000",
        "--process-memory",
        "20GiB",
    ];
    let bare = Project::new("no-source-root", ONE_LIBRARY);
    for (p, status) in [(&p, 3), (&bare, 2)] {
        let said = p.antt(&[&["report"][..], &given[..], &["."][..]].concat());
        assert_eq!(said.code, Some(status), "{}", said.stdout);
        let expected = json!({"steps": 7, "parts_of_very_large_terms": 224, "memory_bytes": 1u64 << 30, "arena_nodes": 100000, "process_memory_bytes": 20u64 << 30});
        assert_eq!(said.doc()["limits"], expected);
    }
}

/// A term arena that is too small for a text: `out-of-memory`, status 3.
#[test]
fn an_arena_that_fills_is_out_of_memory() {
    let mut text = NAT.to_string();
    for d in 0..2_000 {
        text += &format!(
            "\nabbrev g{d} : ℕ → ℕ → ℕ\ng{d} zero y{d} = y{d}\ng{d} (suc n{d}) z{d} = z{d}\n"
        );
    }
    let p = Project::new("arena", ONE_LIBRARY);
    p.write(&[("src/Fine.antt", &text)]);
    let said = p.antt(&[
        "report",
        "--no-cache",
        "-j",
        "1",
        "--arena-nodes",
        "65536",
        ".",
    ]);
    let doc = said.doc();
    assert_eq!(
        (said.code, &doc["verdict"]),
        (Some(3), &json!("out-of-memory")),
        "{}",
        doc["sums"]
    );
    assert_eq!(
        doc["libraries"][0]["sums"]["modules_at_a_limit"],
        json!(1),
        "{}",
        doc["sums"]
    );
}

/// Two small things that a run says. Of a path that is not there and does not end in `.antt`, `antt report -j N` says what `antt report` says, and speaks of no
/// FILE that takes no `-j`. A report that cannot be written is called a report.
#[test]
fn what_is_said_of_a_path_that_is_not_there_and_of_a_full_disk() {
    let p = Project::new("said", ONE_LIBRARY);
    p.write(&[("src/A.antt", NAT)]);
    let (with, without) = (
        p.antt(&["report", "-j", "2", "nowhere"]),
        p.antt(&["report", "nowhere"]),
    );
    assert_eq!((with.code, &with.stderr), (without.code, &without.stderr));
    assert!(
        with.code == Some(2) && with.stderr.contains("nowhere") && !with.stderr.contains("-j"),
        "{}",
        with.stderr
    );
    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
        let out = Command::new(common::antt_program())
            .current_dir(&p.0)
            .args(["report", "--no-cache", "."])
            .stdout(full)
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{said}");
        assert!(
            said.contains("antt: the report could not be written to standard output: "),
            "{said}"
        );
    }
}

/// How an entry of `modules` tells a module with an axiom, and under `--allow-holes` one with a hole, in a file's report and in a project's.
/// Whether the module passed is its `verdict`, and no key `accepted` stands beside that and says false. `kernel_checked` is false with no
/// cache in play: it says that this run's kernel checked and admitted ALL the module's declarations, and an axiom or a hole that stands in is not admitted.
#[test]
fn a_module_with_an_axiom_or_a_hole_is_told_by_its_verdict() {
    let p = Project::new("by-its-verdict", OVER_AN_AXIOM);
    p.write(&[
        ("src/A.antt", NAT),
        ("src/X.antt", AN_AXIOM),
        ("src/H.antt", HOLED),
        (
            "src/Top.antt",
            "from l.A use ℕ\nfrom l.X use a\nfrom l.H use h\n\nabbrev pub x : ℕ\nx = a\n\nabbrev pub y : ℕ\ny = h\n",
        ),
    ]);
    for path in ["src/Top.antt", "."] {
        let said = p.antt(&["report", "--no-cache", "--allow-holes", path]);
        assert_eq!(said.code, Some(0), "{path}: {}", said.stderr);
        let doc = said.doc();
        assert_eq!(doc["verdict"], "accepted:with-holes", "{path}");
        for (name, verdict, kernel_checked) in [
            ("l.A", "accepted", true),
            ("l.X", "accepted:with-axioms", false),
            ("l.H", "accepted:with-holes", false),
        ] {
            let m = module(&doc, name);
            assert_eq!(m["verdict"], verdict, "{path}: {m}");
            assert_eq!(m["kernel_checked"], kernel_checked, "{path}: {m}");
            assert_eq!(m["elaborated_this_run"], true, "{path}: {m}");
            assert!(m.get("accepted").is_none(), "{path}: {m}");
        }
    }
}
