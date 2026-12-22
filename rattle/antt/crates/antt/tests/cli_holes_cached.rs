// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A library with HOLES is served from the cache under `--allow-holes`: a module
//! all of whose declarations are admitted or stand in by their signatures gets a checked artifact
//! that states its holes, a holed declaration gets a record, and the modules above cache too.
//! What a warm run prints and reports is what a run from source does. A run WITHOUT the flag
//! uses nothing of it and leaves the files alone. No assumption comes in unreported.
//!
//! A check of a DIRECTORY under the flag goes by the records of what was judged: from the second run on a module that reaches nothing that has changed stands, unopened, and its
//! file is not looked at. So the tests here that check the directory more than once run on both roads ([`Rig::on`]): with the records; and behind them, where every module is visited and its
//! file is judged and loaded, which is what those tests were written for. (`cli_with_holes.rs` holds what the command says where modules stand.)

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// `Base` has a hole; `Mid`, without one, rests on it; `Top` has two holes and an admitted lemma.
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev pub plus-zero : (n : ℕ) → Id ℕ (plus n zero) n\nplus-zero n = ?\n";
const MID: &str = "from t.Base use ℕ, zero, plus, plus-zero\n\nabbrev pub twice : (n : ℕ) → Id ℕ (plus (plus n zero) zero) (plus n zero)\ntwice n = plus-zero (plus n zero)\n";
const TOP: &str = "from t.Base use ℕ, zero, suc, plus\nfrom t.Mid use twice\n\nabbrev pub one : ℕ\none = suc zero\n\nabbrev pub first : (n : ℕ) → Id ℕ (plus zero n) n\nfirst n = ?\n\nabbrev pub second : (n : ℕ) → Id ℕ (plus one n) (suc n)\nsecond n = ?here\n";

fn fresh(tag: &str) -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("antt-holes-cached-{tag}-{}", common::unique()))
}

struct Rig {
    project: PathBuf,
    cache: PathBuf,
    /// the records of what was judged are removed before each run
    behind_the_records: bool,
}

impl Rig {
    fn new(tag: &str) -> Rig {
        Rig::on(tag, false)
    }

    /// `behind_the_records`: both records of what was judged are removed from the cache directory before each run, so that every module is visited.
    fn on(tag: &str, behind_the_records: bool) -> Rig {
        let rig = Rig {
            project: fresh(&format!("{tag}-project")),
            cache: fresh(&format!("{tag}-cache")),
            behind_the_records,
        };
        std::fs::create_dir_all(rig.project.join("src")).expect("mkdir");
        common::write(rig.project.join("antt-project.json"), r#"{"name":"t"}"#).expect("written");
        for (name, text) in [("Base", BASE), ("Mid", MID), ("Top", TOP)] {
            rig.write(name, text);
        }
        rig
    }

    fn write(&self, module: &str, text: &str) {
        common::write(self.project.join(format!("src/{module}.antt")), text).expect("written");
    }

    fn forget_the_records(&self) {
        for record in ["judged", "judged-with-holes"] {
            let _ = std::fs::remove_file(self.cache.join(record));
        }
    }

    fn antt(&self, args: &[&str]) -> Output {
        if self.behind_the_records {
            self.forget_the_records();
        }
        Command::new(common::antt_program())
            .current_dir(&self.project)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .args(args)
            .output()
            .expect("antt runs")
    }

    /// Every file of the cache directory with its bytes; `artifacts`: the checked artifacts at the modules' first places only.
    fn files(&self, artifacts: bool) -> Vec<(PathBuf, Vec<u8>)> {
        let mut todo = vec![self.cache.clone()];
        let mut out = Vec::new();
        while let Some(d) = todo.pop() {
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() {
                    todo.push(p);
                } else if !artifacts
                    // (not a record pack, nor a record of what was judged, which a check of a directory makes)
                    || (d == self.cache && p.to_string_lossy().ends_with(".oantt"))
                {
                    out.push((p.clone(), std::fs::read(&p).expect("read")));
                }
            }
        }
        out.sort();
        out
    }

    fn artifact_of(&self, module: &str) -> PathBuf {
        (self.files(true).into_iter().map(|(p, _)| p))
            .find(|p| {
                p.file_name()
                    .is_some_and(|n| n.to_string_lossy() == format!("t.{module}.oantt"))
            })
            .unwrap_or_else(|| panic!("no artifact of {module}"))
    }
}

impl Drop for Rig {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.project);
        let _ = std::fs::remove_dir_all(&self.cache);
    }
}

fn text(out: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// stderr without the summary lines, which say how each module came in.
fn sans_summaries(err: &str) -> String {
    (err.lines()
        .filter(|l| !l.contains("declaration(s) admitted")))
    .collect::<Vec<_>>()
    .join("\n")
}

/// A report as data, without what says how things came in or how long they took.
fn report(out: &Output) -> serde_json::Value {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(o) => {
                for k in [
                    "origin",
                    "elaborated_this_run",
                    "reused",
                    "reused_declarations",
                    "kernel_checked",
                    "counters",
                    "elaboration_from_cache",
                    "on_trust",
                    "on_trust_elsewhere",
                    "clean",
                    // (no record holds it)
                    "block_parameters",
                ] {
                    o.remove(k);
                }
                o.values_mut().for_each(strip);
            }
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let mut v = serde_json::from_slice(&out.stdout).expect("one JSON document");
    strip(&mut v);
    v
}

/// Where two reports differ: the paths, each with both values.
fn differences(a: &serde_json::Value, b: &serde_json::Value) -> Vec<String> {
    fn walk(a: &serde_json::Value, b: &serde_json::Value, at: &str, out: &mut Vec<String>) {
        use serde_json::Value::{Array, Object};
        match (a, b) {
            (Object(x), Object(y)) => {
                for k in x.keys().chain(y.keys().filter(|k| !x.contains_key(*k))) {
                    let null = serde_json::Value::Null;
                    let (p, q) = (x.get(k).unwrap_or(&null), y.get(k).unwrap_or(&null));
                    walk(p, q, &format!("{at}.{k}"), out);
                }
            }
            (Array(x), Array(y)) if x.len() == y.len() => {
                for (i, (p, q)) in x.iter().zip(y).enumerate() {
                    walk(p, q, &format!("{at}[{i}]"), out);
                }
            }
            _ if a == b => {}
            _ => out.push(format!("{at}: {a} / {b}")),
        }
    }
    let mut out = Vec::new();
    walk(a, b, "", &mut out);
    out
}

/// The artifact at `path` with each header line put through `change` and its head and digest lines made again,
/// as whoever can write the cache directory can.
fn with_header_lines(path: &Path, change: &dyn Fn(&str) -> String) {
    let bytes = std::fs::read(path).expect("the artifact");
    let (mut out, mut pos) = (Vec::new(), 0);
    while bytes[pos..].starts_with(b"--@ ") {
        let end = pos
            + bytes[pos..]
                .iter()
                .position(|&b| b == b'\n')
                .expect("a line")
            + 1;
        let line = std::str::from_utf8(&bytes[pos..end]).expect("text");
        if line.starts_with("--@ body ") {
            break;
        }
        pos = end;
        out.extend(change(line).into_bytes());
    }
    out.extend_from_slice(&bytes[pos..]);
    let out = antt_elab::artifact::resealed(&out).expect("a body line");
    common::write(path, out).expect("written");
}

#[test]
fn a_tree_of_holes_is_served_from_the_cache_and_says_what_a_run_from_source_says() {
    for behind_the_records in [false, true] {
        served(Rig::on("served", behind_the_records));
    }
}

/// The test above, on one of the two roads.
fn served(rig: Rig) {
    let flags = |cmd: &'static str, rest: &[&'static str]| -> Vec<&'static str> {
        [&[cmd, "--allow-holes"][..], rest].concat()
    };
    // the directory: cold, then every module loaded, the same counts
    let cold = text(&rig.antt(&flags("check", &["."]))).1;
    let out = rig.antt(&flags("check", &["."]));
    let warm = text(&out).1;
    assert_eq!(out.status.code(), Some(0), "{warm}");
    // (four modules: the three and the root)
    let counts = "4 module(s) (2 with holes";
    let totals = "4 declaration(s) admitted, 3 with holes admitted by their signatures (--allow-holes), 0 not";
    assert!(cold.contains(counts) && cold.contains(totals), "{cold}");
    assert!(
        warm.contains("4 module(s) (2 with holes; 4 unchanged, loaded from the cache")
            && warm.contains(totals),
        "{warm}"
    );
    // (loaded or elaborated, the goals are counted and not shown, and the library's line says how to see them)
    let pointer = "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file";
    assert!(
        cold.contains(pointer) && warm.contains(pointer),
        "{cold}{warm}"
    );
    // the file: its imports loaded, and its own groups installed, holes and all, once their goals have been worked out
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let first = text(&rig.antt(&flags("check", &["src/Top.antt"]))).1;
    assert!(first.contains(", 1 of 3 declaration group(s)"), "{first}");
    let out = rig.antt(&flags("check", &["src/Top.antt"]));
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), from_source.status.code(), "{stderr}");
    assert_eq!(stdout, text(&from_source).0);
    assert!(
        stdout.contains("?here") || stdout.contains("second/?0"),
        "{stdout}"
    );
    assert_eq!(
        sans_summaries(&stderr),
        sans_summaries(&text(&from_source).1)
    );
    assert!(
        stderr.contains(": 2 of 2 imported module(s)")
            && !stderr.contains("not cacheable")
            && stderr.contains(", 3 of 3 declaration group(s) of this file"),
        "{stderr}"
    );
    // the report: the same data, the same assumptions by name
    let from_source = rig.antt(&["report", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let out = rig.antt(&flags("report", &["src/Top.antt"]));
    assert_eq!(differences(&report(&out), &report(&from_source)), [""; 0]);
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["verdict"], "accepted:with-holes");
    assert_eq!(
        v["trust"]["assumed"],
        serde_json::json!(["t.Base.plus-zero", "t.Top.first", "t.Top.second"])
    );
    assert_eq!(v["trust"]["clean"], false);
}

/// A hole two modules down is named by what rests on it, from source and from the cache alike, and
/// not by what does not.
#[test]
fn a_hole_two_modules_down_is_named_from_the_cache_too() {
    let rig = Rig::new("removes");
    rig.write(
        "Top",
        "from t.Base use ℕ, zero, plus\nfrom t.Mid use twice\n\nabbrev pub at-zero : Id ℕ (plus (plus zero zero) zero) (plus zero zero)\nat-zero = twice zero\n\nabbrev pub clean : ℕ\nclean = plus zero zero\n",
    );
    // from source; into an empty cache; out of it
    for (cache, reused) in [(&["--no-cache"][..], false), (&[], false), (&[], true)] {
        let out = rig.antt(&[&["report", "--allow-holes"], cache, &["src/Top.antt"]].concat());
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let rests_on = |k: usize| v["declarations"][k]["depends_on_holes"].clone();
        assert_eq!(v["declarations"][0]["status"], "admitted", "{cache:?}");
        assert_eq!(v["declarations"][0]["reused"], reused, "{cache:?}");
        assert_eq!(
            rests_on(0),
            serde_json::json!(["t.Base.plus-zero"]),
            "{cache:?}"
        );
        assert_eq!(rests_on(1), serde_json::json!([]), "{cache:?}");
    }
}

/// What the record lists as resting on a hole in `P` is of `P`'s items alone. `A` brings `P` before its child. So one process begins `P`, finds the path, and meanwhile checks the
/// child, whose names begin with `P`'s.
#[test]
fn the_record_does_not_list_a_childs_hole_for_its_parent() {
    let rig = Rig::new("child");
    std::fs::create_dir_all(rig.project.join("src/P")).expect("mkdir");
    let v = "abbrev pub v : Type 1\nv = ";
    rig.write("P/C", &format!("{v}Type 0\n\npub h : Type 1\nh = ?\n"));
    rig.write("P", &format!("pub mod C\n\n{v}t.P.C.v\n"));
    rig.write("A", &format!("from t.P use v as p\n\n{v}p\n"));
    rig.antt(&["check", "--allow-holes", "-j", "1", "."]);
    let record = std::fs::read(rig.cache.join("judged-with-holes")).expect("written");
    let listed = record.windows(9).filter(|it| it == b"t.P.C.h\":").count();
    assert_eq!(listed, 1);
}

/// A cached module that rests on a hole is loaded, so that it can be told so; one that cannot rest on it is left unopened. A module may have TWO TURNS: `K` is
/// edited, and now names by a path a module that has not had its turn, so it waits for that one. What of `K` rests on the hole is asked after each of its turns, and not after the
/// first alone, when nothing of it was in the kernel: else `T`, whose file stands, would be left, and a host would read "no holes" of `up`. So would `U`, which rests on the hole
/// through a data type of `K`.
#[test]
fn what_stands_above_a_module_that_waited_for_another_is_still_loaded_for_the_hole_beneath() {
    // (It is of the road behind the records: where nothing is edited the modules would else stand, and none would be loaded or left.)
    let rig = Rig::on("waits", true);
    for gone in ["Base", "Mid", "Top"] {
        std::fs::remove_file(rig.project.join(format!("src/{gone}.antt"))).expect("removed");
    }
    let k = "from t.A use N\nfrom t.H use h\n\npub k : N\nk = h\n\npub data D : Type 0 where\n  mk : Id N h h → D\n";
    for (name, text) in [
        (
            "Lib",
            "pub mod A\npub mod H\npub mod K\npub mod T\npub mod U\npub mod C\npub mod Z\n",
        ),
        ("A", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        (
            "H",
            "from t.A use N, z\n\npub h : N\nh = ?\n\npub idle : N\nidle = z\n",
        ),
        ("K", k),
        (
            "T",
            "from t.A use N\nfrom t.K use k\n\npub up : N\nup = k\n",
        ),
        ("U", "from t.K use D\n\npub u : D → D\nu d = d\n"),
        (
            "C",
            "from t.A use N\nfrom t.H use idle\n\npub c : N\nc = idle\n",
        ),
        ("Z", "from t.A use N, z\n\npub q : N\nq = z\n"),
    ] {
        rig.write(name, text);
    }
    let said_of_the_cache = || {
        rig.forget_the_records();
        let out = Command::new(common::antt_program())
            .current_dir(&rig.project)
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DEBUG", "1")
            .args(["check", "--allow-holes", "-j", "1", "."])
            .output()
            .expect("antt runs");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let of = |said: &str, module: &str| -> Vec<String> {
        let begins = format!("antt: cache: t.{module}: ");
        (said.lines().filter(|line| line.starts_with(&begins)))
            .map(|line| line[begins.len()..].to_string())
            .collect()
    };
    let loaded = |said: &str, module: &str| {
        (of(said, module).iter()).any(|line| line.starts_with("loaded ("))
    };
    said_of_the_cache();
    // (nothing edited: what rests on the hole is loaded, what cannot is left)
    let warm = said_of_the_cache();
    assert!(
        loaded(&warm, "K") && loaded(&warm, "T") && loaded(&warm, "U"),
        "{warm}"
    );
    assert!(!loaded(&warm, "C") && !loaded(&warm, "Z"), "{warm}");
    rig.write("K", &format!("{k}\npub k2 : N\nk2 = t.Z.q\n"));
    let edited = said_of_the_cache();
    let elaborated = (of(&edited, "K").iter()).any(|line| line.starts_with("elaborating"));
    assert!(elaborated, "PREMISE: {edited}");
    assert!(loaded(&edited, "T") && loaded(&edited, "U"), "{edited}");
    assert!(!loaded(&edited, "C"), "{edited}");
}

/// `ANTT_CACHE_DEBUG` says at the end of a check how the session's terms came in (docs/packaging.md): how many modules were loaded whole and how many opened by need, and HOW MANY
/// ITEMS entered on each road, with the nodes that they took. The line's counts are held to the lines that the same run prints of each module.
/// - Under `--allow-holes`, nothing edited, the records of what was judged removed: `Base` states a hole, and `Mid` and `Top` rest on one or state one: all three are loaded whole.
/// - With no hole, and `Top` edited: the two others are opened by need, and not all of `Base` enters.
/// - With a chain of modules edited and `-j 2`: it is printed once.
#[test]
fn the_cache_says_how_the_sessions_terms_came_in() {
    let rig = Rig::new("roads");
    common::write(
        rig.project.join("src/Lib.antt"),
        "pub mod Base\npub mod Mid\npub mod Side\npub mod Top\n",
    )
    .expect("written");
    rig.write(
        "Side",
        "from t.Base use ℕ, zero\n\npub side : ℕ\nside = zero\n",
    );
    let numbers = |line: &str| -> Vec<usize> {
        (line.split(|c: char| !c.is_ascii_digit()))
            .filter(|word| !word.is_empty())
            .map(|word| word.parse().expect("a number"))
            .collect()
    };
    // the line's twelve numbers and what follows them; and the same counts made of the run's lines on each module: loaded whole (modules, items), opened by need (modules,
    // items at the openings, items that the files hold)
    let all_told = |flags: &[&str]| -> (Vec<usize>, String, [usize; 5]) {
        let out = Command::new(common::antt_program())
            .current_dir(&rig.project)
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DEBUG", "1")
            .args([&["check"], flags, &["."]].concat())
            .output()
            .expect("antt runs");
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let lines: Vec<&str> = (said.lines())
            .filter_map(|line| line.strip_prefix("antt: cache: all told: "))
            .collect();
        assert_eq!(lines.len(), 1, "{said}");
        let at = lines[0].find("; arena: ").expect("the arena") + "; arena: ".len();
        let end = lines[0][at..].find(" nodes").expect("its nodes") + at + " nodes".len();
        let (counts, rest) = lines[0].split_at(end);
        let mut by_module = [0; 5];
        for line in said.lines().filter(|line| line.contains(": loaded (")) {
            let of = numbers(&line[line.find(": loaded (").expect("found")..]);
            match line.ends_with("kernel items, admitted on trust)") {
                true => (by_module[0], by_module[1]) = (by_module[0] + 1, by_module[1] + of[0]),
                false => {
                    by_module[2] += 1;
                    by_module[3] += of[0];
                    by_module[4] += of[1];
                }
            }
        }
        (numbers(counts), rest.to_string(), by_module)
    };
    all_told(&["--allow-holes", "-j", "1"]);
    rig.forget_the_records();
    let (told, rest, by_module) = all_told(&["--allow-holes", "-j", "1"]);
    assert_eq!(told.len(), 12, "{told:?}");
    assert_eq!((told[0], told[1]), (by_module[0], by_module[1]), "{told:?}");
    assert_eq!(told[0], 3, "{told:?}");
    assert!(
        told[1] > 0 && told[2] > 0 && told[2] <= told[11],
        "{told:?}"
    );
    assert_eq!(rest, "");
    // no hole any more
    rig.write(
        "Base",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub idle : ℕ\nidle = plus zero zero\n",
    );
    rig.write(
        "Mid",
        "from t.Base use ℕ, zero\n\npub mid : ℕ\nmid = zero\n",
    );
    let top = "from t.Base use ℕ, zero, suc\nfrom t.Mid use mid\n\npub one : ℕ\none = suc mid\n";
    rig.write("Top", top);
    all_told(&["-j", "1"]);
    rig.write("Top", &format!("{top}\npub two : ℕ\ntwo = suc one\n"));
    let (told, rest, by_module) = all_told(&["-j", "1"]);
    let [
        whole,
        _,
        _,
        by_need,
        held,
        entered,
        at_openings,
        nodes,
        nodes_at_openings,
        _bodies_left,
        _bodies_given,
        arena,
    ] = told[..]
    else {
        panic!("ten numbers: {told:?}")
    };
    assert_eq!((whole, by_need), (0, 2), "{told:?}");
    assert_eq!(
        (by_need, at_openings),
        (by_module[2], by_module[3]),
        "{told:?}"
    );
    assert!(
        held > 0 && at_openings > 0 && entered >= at_openings,
        "{told:?}"
    );
    // (`plus` and `idle` stay out)
    assert!(entered < by_module[4], "{told:?} {by_module:?}");
    assert!(
        nodes_at_openings > 0 && nodes >= nodes_at_openings && nodes < arena,
        "{told:?}"
    );
    assert_eq!(rest, "");
    // `Mid` is made first, for which `Base` is opened by need; then `Side` and `Top`, neither above the other, with two jobs: so a copy is made after something was opened
    rig.write(
        "Side",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc mid\n",
    );
    all_told(&["-j", "1"]);
    rig.write(
        "Mid",
        "from t.Base use ℕ, zero, suc\n\npub mid : ℕ\nmid = suc zero\n",
    );
    rig.write(
        "Side",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc (suc mid)\n",
    );
    rig.write(
        "Top",
        &format!("{top}\npub three : ℕ\nthree = suc (suc one)\n"),
    );
    // (without their files: so small an edit would get no copies)
    for module in ["Side", "Top"] {
        std::fs::remove_file(rig.cache.join(format!("t.{module}.oantt"))).expect("removed");
    }
    let (told, rest, by_module) = all_told(&["-j", "2"]);
    assert_eq!(rest, "");
    // (it goes on by need: `idle` still stays out)
    assert_eq!(told[3], 1, "{told:?}");
    assert!(told[5] >= told[6] && told[6] > 0, "{told:?}");
    assert!(by_module[4] > told[5], "{told:?} {by_module:?}");
}

/// One hole filled: that declaration is elaborated, the file's other hole is installed with its goal.
#[test]
fn filling_one_hole_elaborates_that_declaration_alone() {
    let rig = Rig::new("filled");
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    rig.write("Top", &TOP.replace("first n = ?", "first n = refl"));
    let out = rig.antt(&flags);
    let (stdout, stderr) = text(&out);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(
        stderr.contains("2 declaration(s) admitted, 0 rejected, 1 with holes")
            && stderr.contains(", 2 of 3 declaration group(s) of this file"),
        "{stderr}"
    );
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(stdout, text(&from_source).0);
}

/// A check of the folder only counts goals, and leaves nothing that a check of the file shows in their place.
#[test]
fn a_files_goals_are_whole_after_a_check_of_the_folder() {
    let rig = Rig::new("counted");
    assert_eq!(
        rig.antt(&["check", "--allow-holes", "."]).status.code(),
        Some(0)
    );
    let file = std::fs::read(rig.artifact_of("Top")).expect("written");
    assert!(String::from_utf8_lossy(&file).contains("\"counted\":true"));
    let after = rig.antt(&["check", "--allow-holes", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(text(&after).0, text(&from_source).0);
}

/// The constant of the `unfold … in` is read by `cc`, and is not admitted beside a hole or a refusal.
#[test]
fn a_sketch_that_reads_the_constant_of_an_unfold_in_is_cached() {
    let rig = Rig::new("unfold-in");
    let with = |shut: &str| {
        format!(
            "from t.Base use ℕ, zero, suc\n\nshut : Type 0\nshut = {shut}\n\np : ℕ × ℕ\n\
             p = let x : ℕ = unfold shut in (let y : shut = zero in y) in let q : Path ℕ x x = cc in (zero, ?)\n"
        )
    };
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    rig.write("Top", &with("ℕ"));
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    let (_, again) = text(&rig.antt(&flags));
    assert!(again.contains(", 2 of 2 declaration group(s)"), "{again}");
    rig.write("Top", &with("ℕ × ℕ"));
    assert_eq!(rig.antt(&flags).status.code(), Some(1));
    let refused = "(let u : Path ℕ zero (suc zero) = cc in zero)";
    rig.write("Top", &with("ℕ").replace('?', refused));
    let [first, again] = [(); 2].map(|()| text(&rig.antt(&["check", "src/Top.antt"])));
    assert_eq!(first.0, again.0);
    let kept = again.1.contains(", 2 of 2 declaration group(s)");
    assert!(kept && again.1.contains("1 rejected"), "{}", again.1);
}

/// A goal shows its type's normal form, which goes through bodies the declaration's elaboration never
/// opened. They are reads of its record all the same: when such a body changes, the goal is
/// computed again.
#[test]
fn a_goals_normal_form_follows_a_body_it_went_through() {
    let rig = Rig::new("normal");
    let base = |two: &str| format!("{BASE}\nabbrev pub two : ℕ\ntwo = {two}\n");
    rig.write("Base", &base("suc (suc zero)"));
    rig.write(
        "Top",
        "from t.Base use ℕ, two\n\nabbrev pub same : Id ℕ two two\nsame = ?h\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    let two = "ℕ 2 2";
    assert!(first.contains(two), "{first}");
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("suc zero"));
    let after = text(&rig.antt(&flags)).0;
    assert!(!after.contains(two), "{after}");
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// How a goal spells a constructor depends on which other data types have one of that name. That
/// is a read of its record too: a second `suc` declared in the import changes the goal's text.
#[test]
fn a_goals_text_follows_how_a_constructor_is_spelled() {
    let rig = Rig::new("spelled");
    let base = |more: &str| {
        format!("{BASE}\nabbrev pub T : Type 0\nT = (n : ℕ) → Id ℕ n (suc n) → Id ℕ n n\n{more}")
    };
    rig.write("Base", &base(""));
    rig.write(
        "Top",
        "from t.Base use T\n\nabbrev pub lem : T\nlem = λ n p. ?\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("\npub data M : Type 0 where\n  suc : M\n"));
    let after = text(&rig.antt(&flags)).0;
    assert_ne!(after, first);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// A goal writes a type of paths as `Path`, and as `Prim.Path` where the bare word means something else. The header brings a library's own `Path`, which
/// reads as the prelude's. A declaration of that name comes above the goal: it is refused, since the header has the name, and to a reader it hides the
/// word all the same, so the goal has the longer word. Then the declaration goes. While it stands the header gives no way to write the word for one item.
/// That is a read of the goal's record, so the record made beside the declaration is not taken for the mended text.
#[test]
fn a_goals_word_for_a_type_of_paths_follows_a_refused_declaration_of_that_name() {
    let rig = Rig::new("path");
    rig.write(
        "Base",
        "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n",
    );
    let top = |more: &str| {
        format!(
            "from t.Base use Path\n\ndata T : Type 0 where\n  l : T\n\nabbrev Eq : T → T → Type 0\nEq a b = Path T a b\n\n\
             {more}g : (a b : T) → Eq a b\ng a b = ?\n"
        )
    };
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let from_source = ["check", "--allow-holes", "--no-cache", "src/Top.antt"];
    rig.write("Top", &top(""));
    let first = text(&rig.antt(&flags)).0;
    assert!(first.contains("(unfolded: Path T a b)"), "{first}");
    rig.write("Top", &top("pub Path : Type 1\nPath = Type 0\n\n"));
    let beside = text(&rig.antt(&flags)).0;
    assert!(beside.contains("(unfolded: Prim.Path T a b)"), "{beside}");
    assert_eq!(beside, text(&rig.antt(&from_source)).0);
    rig.write("Top", &top(""));
    let after = rig.antt(&flags);
    assert_eq!(text(&after).0, first);
    assert_eq!(text(&after).0, text(&rig.antt(&from_source)).0);
    let reports = |more: &[&str]| {
        let all = [
            &["report", "--allow-holes"][..],
            more,
            &["src/Top.antt"][..],
        ]
        .concat();
        report(&rig.antt(&all))
    };
    let differ = differences(&reports(&[]), &reports(&["--no-cache"]));
    assert!(differ.is_empty(), "{differ:#?}");
}

/// Three more things that take the bare word `Path` from the header's item, and give it back when they go, with no line of the goal's declaration
/// touched and nothing above it declared. Each row: the header, what stands below the goal before, and the same two after. The text goes there and back
/// twice over one cache, and after each step a run over the cache says what a run from source says.
/// - `open`: a line below the goal brings a field `Path`. The text is accepted: such a line may hide what a `use` line brings.
/// - `below`: a declaration of the name below the goal, refused, with an `open` line between, at which the groups above are admitted before the
///   declaration is looked at.
/// - `qualifier`: the header's line turns from `from t.Base use Path` into `use t.Base as Path`.
#[test]
fn a_goals_word_for_a_type_of_paths_follows_whatever_takes_the_word_from_the_header() {
    const ITEM: &str = "from t.Base use Path\nfrom t.Mid use R, r\n";
    const OTHER: &str = "open r use Z as Zed\n\n";
    let rows = [
        ("open", ITEM, "", ITEM, "open r use Path\n"),
        (
            "below",
            ITEM,
            OTHER,
            ITEM,
            "open r use Z as Zed\n\npub Path : Type 1\nPath = Type 0\n",
        ),
        (
            "qualifier",
            ITEM,
            "",
            "use t.Base as Path\nfrom t.Mid use R, r\n",
            "",
        ),
    ];
    for (name, header, below, other_header, other_below) in rows {
        let rig = Rig::new(&format!("path-{name}"));
        rig.write(
            "Base",
            "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n",
        );
        rig.write(
            "Mid",
            "pub record R : Type 2 where\n  pub Path : Type 1\n  pub Z : Type 1\n\nabbrev pub r : R\nr = record { Path = Type 0 ; Z = Type 0 }\n",
        );
        let top = |header: &str, below: &str| {
            format!(
                "{header}\ndata T : Type 0 where\n  l : T\n\nabbrev Eq : T → T → Type 0\nEq a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                 g : (a b : T) → Eq a b\ng a b = ?\n\n{below}"
            )
        };
        let (plain, taken) = (top(header, below), top(other_header, other_below));
        for (step, (text_now, word)) in [
            (&plain, "(unfolded: Path T a b)"),
            (&taken, "(unfolded: Prim.Path T a b)"),
            (&plain, "(unfolded: Path T a b)"),
            (&taken, "(unfolded: Prim.Path T a b)"),
            (&plain, "(unfolded: Path T a b)"),
        ]
        .into_iter()
        .enumerate()
        {
            rig.write("Top", text_now);
            let cached = text(&rig.antt(&["check", "--allow-holes", "src/Top.antt"])).0;
            let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
            assert!(
                text(&from_source).0.contains(word),
                "{name}, step {step}: {}",
                text(&from_source).0
            );
            assert_eq!(cached, text(&from_source).0, "{name}, step {step}");
        }
    }
}

/// A call that has fired on one argument and waits on another is shown as it stands written, with the argument that has been used up. How a constructor
/// in that argument is spelled is a read of the goal's record too, though the normal form's term no longer holds it.
#[test]
fn a_goals_text_follows_how_a_constructor_in_a_written_call_is_spelled() {
    let rig = Rig::new("written-call");
    let base = |more: &str| {
        format!(
            "{BASE}\npub data O : Type 0 where\n  none : O\n  some : ℕ → O\n\nabbrev pub pick : O → ℕ → ℕ\npick none zero = zero\npick none (suc m) = m\npick (some k) zero = k\npick (some k) (suc m) = m\n\nabbrev pub wrap : ℕ → ℕ → ℕ\nwrap k m = pick (some k) m\n{more}"
        )
    };
    rig.write("Base", &base(""));
    rig.write(
        "Top",
        "from t.Base use ℕ, wrap\n\nabbrev pub lem : (k m : ℕ) → Id ℕ (wrap k m) m\nlem k m = ?\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    assert!(first.contains("pick (some k) m"), "{first}");
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("\npub data M : Type 0 where\n  some : M\n"));
    let after = text(&rig.antt(&flags)).0;
    assert_ne!(after, first);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// The call that a fired clause leaves in a nested match is read off the eliminator's closure, by a term of the function's body. The function stands in
/// an imported module, whose terms are made from its text in the first run and read from the cache in the second: the goal reads alike.
#[test]
fn a_call_that_is_read_off_a_closure_reads_alike_from_the_cache() {
    let rig = Rig::new("closure");
    rig.write(
        "Base",
        &format!(
            "{BASE}\npub data Z : Type 0 where\n  pos : ℕ → Z\n  neg : ℕ → Z\n\nabbrev pub add : Z → ℕ → ℕ\nadd (pos zero) m = m\nadd (pos (suc n)) m = suc (add (pos n) m)\nadd (neg n) m = m\n\nabbrev pub twice : Z → ℕ → ℕ\ntwice (pos zero) m = m\ntwice (pos (suc n)) m = suc (suc (twice (pos n) m))\ntwice (neg n) m = m\n"
        ),
    );
    rig.write(
        "Top",
        "from t.Base use ℕ, suc, pos, add, twice\n\nabbrev pub lem : (n m : ℕ) → Id ℕ (add (pos (suc n)) m) m\nlem n m = ?\n\nabbrev pub lem2 : (n m : ℕ) → Id ℕ (twice (pos (suc n)) m) m\nlem2 n m = ?\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    assert!(first.contains("suc (add (pos n) m)"), "{first}");
    // (a second function whose motives read as the first one's do)
    assert!(first.contains("suc (suc (twice (pos n) m))"), "{first}");
    assert_eq!(text(&rig.antt(&flags)).0, first);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(first, text(&from_source).0);
}

/// A goal shows a closed number in digits while its type is shaped like the natural numbers. That shape is a read of
/// the goal's record too, though `Top` names neither `ℕ` nor a constructor of it: when `ℕ` gains a constructor, the goal
/// is made again and writes the constructors out.
#[test]
fn a_goals_number_goes_by_the_shape_of_its_declaration() {
    let rig = Rig::new("shape");
    let base = |third: &str| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n{third}\n\
             abbrev pub Same : Type 0\nSame = Id ℕ (suc (suc zero)) (suc (suc zero))\n"
        )
    };
    rig.write("Base", &base(""));
    rig.write(
        "Top",
        "from t.Base use Same\n\nabbrev pub same : Same\nsame = ?h\n",
    );
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let first = text(&rig.antt(&flags)).0;
    assert!(first.contains("ℕ 2 2"), "{first}");
    assert_eq!(text(&rig.antt(&flags)).0, first);
    rig.write("Base", &base("  other : ℕ\n"));
    let after = text(&rig.antt(&flags)).0;
    assert!(!after.contains("ℕ 2 2") && after.contains("suc"), "{after}");
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(after, text(&from_source).0);
}

/// A `mutual` block with a hole in one member is cached whole (every member stands in by its
/// signature), and a loaded module's notes and holes come in file order, as an elaborated one's do.
#[test]
fn a_mutual_block_with_a_hole_is_cached_and_a_loaded_modules_reports_are_in_file_order() {
    for behind_the_records in [false, true] {
        order(Rig::on("order", behind_the_records));
    }
}

/// The test above, on one of the two roads.
fn order(rig: Rig) {
    rig.write(
        "Base",
        &format!(
            "{BASE}\nmutual\n  data Tree : Type 0 where\n    node : Forest → Tree\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\nabbrev mutual\n  size : Tree → ℕ\n  size (node f) = suc (sizes f)\n\n  sizes : Forest → ℕ\n  sizes nil = zero\n  sizes (cons t f) = ?\n\ndata B : Type 0 where\n  t : B\n  f : B\n\nabbrev idle : Type 1\nidle = Type 0\n\nB-isSet : IsSet B\nunfolding idle\nB-isSet = hlevel\n\nabbrev last : ℕ\nlast = ?\n"
        ),
    );
    for target in [".", "src/Top.antt"] {
        let flags = ["--allow-holes", target];
        let cold = rig.antt(&[&["check"][..], &flags].concat());
        assert_eq!(cold.status.code(), Some(0), "{:?}", text(&cold));
        let warm = rig.antt(&[&["check"][..], &flags].concat());
        let from_source = rig.antt(&[&["check", "--no-cache"][..], &flags].concat());
        assert_eq!(text(&warm).0, text(&from_source).0, "{target}");
        assert_eq!(
            sans_summaries(&text(&warm).1),
            sans_summaries(&text(&from_source).1),
            "{target}"
        );
        assert!(
            !text(&warm).1.contains("not cacheable"),
            "{}",
            text(&warm).1
        );
    }
    let warm = text(&rig.antt(&["check", "--allow-holes", "."])).1;
    assert!(
        warm.contains("4 unchanged, loaded from the cache"),
        "{warm}"
    );
    let out = rig.antt(&["report", "--allow-holes", "src/Top.antt"]);
    let from_source = rig.antt(&["report", "--allow-holes", "--no-cache", "src/Top.antt"]);
    assert_eq!(differences(&report(&out), &report(&from_source)), [""; 0]);
}

/// A DEPENDENCY library's module with a hole, loaded into the dependent's session, where its names
/// are spelled with the library's: the directory check, the file check and the report say what
/// they say from source, the notes of its admitted declarations included.
#[test]
fn a_dependency_librarys_holed_module_is_loaded_and_reported_as_from_source() {
    for behind_the_records in [false, true] {
        dependency(Rig::on("dependency", behind_the_records));
    }
}

/// The test above, on one of the two roads.
fn dependency(rig: Rig) {
    common::lay_project(
        &rig.project,
        r#"{"name":"app","src":"app","mounts":{"t":"src"}}"#,
    );
    rig.write(
        "Base",
        &format!(
            "data B : Type 0 where\n  t : B\n  f : B\n\nabbrev idle : Type 1\nidle = Type 0\n\nB-isSet : IsSet B\nunfolding idle\nB-isSet = hlevel\n\n{BASE}"
        ),
    );
    std::fs::create_dir_all(rig.project.join("app")).expect("mkdir");
    common::write(
        rig.project.join("app/App.antt"),
        "from t.Base use ℕ, zero, plus, plus-zero\n\nabbrev pub uses : Id ℕ (plus zero zero) zero\nuses = plus-zero zero\n",
    )
    .expect("written");
    for (cmd, target) in [
        ("check", "."),
        ("check", "app/App.antt"),
        ("report", "app/App.antt"),
    ] {
        let cold = rig.antt(&[cmd, "--allow-holes", target]);
        assert_eq!(cold.status.code(), Some(0), "{:?}", text(&cold));
        let warm = rig.antt(&[cmd, "--allow-holes", target]);
        let from_source = rig.antt(&[cmd, "--allow-holes", "--no-cache", target]);
        if cmd == "report" {
            assert_eq!(differences(&report(&warm), &report(&from_source)), [""; 0]);
            let v: serde_json::Value = serde_json::from_slice(&warm.stdout).unwrap();
            assert_eq!(
                v["trust"]["assumed"],
                serde_json::json!(["t.Base.plus-zero"])
            );
            assert_eq!(
                v["declarations"][0]["depends_on_holes"],
                serde_json::json!(["t.Base.plus-zero"])
            );
        } else {
            let told = match target {
                "." => text(&warm).0.contains("note: `idle` is an `abbrev`"),
                _ => text(&warm).1.contains("note: 1 note(s) or warning(s) in 1"),
            };
            assert!(told, "{target}: {:?}", text(&warm));
            assert_eq!(text(&warm).0, text(&from_source).0, "{target}");
            assert_eq!(
                sans_summaries(&text(&warm).1),
                sans_summaries(&text(&from_source).1),
                "{target}"
            );
        }
    }
}

/// A run without `--allow-holes` takes nothing from a file with holes or from one above it, says what
/// a run from source says, and leaves every checked artifact as it was; the next run under the
/// flag is as warm as before.
#[test]
fn a_run_without_the_flag_uses_nothing_holed_and_leaves_the_files_alone() {
    for behind_the_records in [false, true] {
        unflagged(Rig::on("unflagged", behind_the_records));
    }
}

/// The test above, on one of the two roads.
fn unflagged(rig: Rig) {
    assert_eq!(
        rig.antt(&["check", "--allow-holes", "."]).status.code(),
        Some(0)
    );
    let before = rig.files(true);
    assert_eq!(before.len(), 4, "{before:?}");
    for args in [&["check", "."][..], &["check", "src/Top.antt"]] {
        let out = rig.antt(args);
        let from_source =
            rig.antt(&[&[args[0], "--no-cache"][..], &args[args.len() - 1..]].concat());
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(text(&out).0, text(&from_source).0, "{args:?}");
        assert_eq!(
            sans_summaries(&text(&out).1),
            sans_summaries(&text(&from_source).1),
            "{args:?}"
        );
        // (In the first run none of the three is loaded whole; groups without holes may come from their records. The
        // root is loaded: it has no hole and imports nothing, since a `mod` line loads nothing. Its own line and
        // the summary's count say so. The second run takes `Mid` from the file that the first has made.)
        let err = text(&out).1;
        let mut loaded = err.lines().filter(|l| l.contains("loaded from the cache"));
        assert!(
            loaded.all(|l| l.starts_with("./src/Lib.antt: ")
                || l.contains("; 1 unchanged, loaded from the cache"))
                && err.contains(" 1 of 2 imported module(s)") == (args[1] != ".")
                && !err.contains(" 2 of 2 imported module(s)"),
            "{args:?}: {err}"
        );
        assert!(
            rig.files(true) == before,
            "{args:?} changed a checked artifact"
        );
    }
    let v: serde_json::Value =
        serde_json::from_slice(&rig.antt(&["report", "src/Top.antt"]).stdout).unwrap();
    assert_eq!(v["trust"]["assumed"], serde_json::json!([]));
    // not even its list of imports: forged, it changes nothing for such a run, and stays
    let top = rig.artifact_of("Top");
    with_header_lines(&top, &|line| {
        if line.starts_with("--@ imports-written ") {
            "--@ imports-written Nowhere\n".to_string()
        } else {
            line.to_string()
        }
    });
    let forged = std::fs::read(&top).unwrap();
    let out = rig.antt(&["check", "."]);
    let from_source = rig.antt(&["check", "--no-cache", "."]);
    assert_eq!(text(&out).0, text(&from_source).0);
    assert_eq!(
        sans_summaries(&text(&out).1),
        sans_summaries(&text(&from_source).1)
    );
    assert!(std::fs::read(&top).unwrap() == forged);
    common::write(&top, &before.iter().find(|(p, _)| *p == top).unwrap().1).unwrap();
    let warm = text(&rig.antt(&["check", "--allow-holes", "."])).1;
    assert!(
        warm.contains("4 unchanged, loaded from the cache"),
        "{warm}"
    );
}

/// A holes line emptied, with the digest made again, brings no assumption into the kernel unreported: the reader
/// refuses an item with no body that its file does not report, under the flag and without it. `Top` needs that item
/// here, so the verdict and the named assumptions are those of a run from source.
#[test]
fn a_forged_holes_line_brings_no_assumption_in_unreported() {
    for (flag, code, assumed) in [
        (
            &["--allow-holes"][..],
            0,
            serde_json::json!(["t.Base.plus-zero", "t.Top.first", "t.Top.second"]),
        ),
        (&[][..], 1, serde_json::json!([])),
    ] {
        let rig = Rig::new("forged");
        let rests = "abbrev pub rests : Id ℕ (plus (plus one zero) zero) (plus one zero)\nrests = twice one\n";
        rig.write("Top", &format!("{TOP}\n{rests}"));
        assert_eq!(
            rig.antt(&["check", "--allow-holes", "."]).status.code(),
            Some(0)
        );
        with_header_lines(&rig.artifact_of("Base"), &|line| {
            if line.starts_with("--@ holes ") {
                "--@ holes []\n".to_string()
            } else {
                line.to_string()
            }
        });
        let out = rig.antt(&[&["report"][..], flag, &["src/Top.antt"]].concat());
        let from_source =
            rig.antt(&[&["report", "--no-cache"][..], flag, &["src/Top.antt"]].concat());
        assert_eq!(out.status.code(), Some(code), "{flag:?}");
        assert_eq!(
            differences(&report(&out), &report(&from_source)),
            [""; 0],
            "{flag:?}"
        );
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["trust"]["assumed"], assumed, "{flag:?}");
    }
}

#[test]
fn a_reused_goal_keeps_a_record_whose_fields_are_not_listed() {
    let rig = Rig::new("unlisted-fields");
    let text = "record Df (A : Type 0) : Type 0 where\n  value : A\n\nget : (A : Type 0) ⦃d : Df A⦄ → A\nget A ⦃d⦄ = ?\n";
    rig.write("Get", text);
    let run = || {
        let out = rig.antt(&["report", "--allow-holes", "src/Get.antt"]);
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
        doc["declarations"][1].clone()
    };
    let (cold, warm) = (run(), run());
    assert_eq!([&cold["reused"], &warm["reused"]], [false, true], "{warm}");
    assert_eq!(cold["goals"][0]["records"][0]["variable"], "d", "{cold}");
    assert_eq!(cold["goals"], warm["goals"]);
}

/// `x`'s term waits for a hole, so a metavariable stands for it, and the goal further on shows that.
const WAITS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idf : {A : Type 0} → A → A\nidf x = x\n\nabbrev pub p : ℕ\np = let x : ℕ = idf {A = ?} (suc zero) in ?\n";

/// A declaration that is installed from the cache shows the `?N` that it showed, so it must still say
/// what that stands for, and where what it waits for is (s7 §7.2, a note of the kind `waiting-term` and
/// one of the kind `waited-for`). The other tests of those notes run without the cache,
/// and would not see one that a record dropped.
#[test]
fn a_reused_declaration_still_says_what_its_metavariable_stands_for() {
    let rig = Rig::new("waiting-term");
    rig.write("Waits", WAITS);
    let run = || {
        let out = rig.antt(&["report", "--allow-holes", "src/Waits.antt"]);
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
        let p = (doc["declarations"].as_array().expect("declarations").iter())
            .find(|d| d["name"] == "p")
            .expect("p")
            .clone();
        let notes: Vec<serde_json::Value> = (p["notes"].as_array().expect("notes").iter())
            .filter(|n| n["kind"] == "waiting-term" || n["kind"] == "waited-for")
            .cloned()
            .collect();
        (p, notes)
    };
    let ((cold, said), (warm, said_again)) = (run(), run());
    assert_eq!(cold["reused"], false, "{cold}");
    assert_eq!(warm["reused"], true, "{warm}");
    assert_eq!(said.len(), 2, "{cold}");
    let words = said[0]["message"].as_str().expect("a message");
    let (n, rest) = words
        .split_once(" stands for ")
        .expect("the note's first words");
    assert!(
        rest.starts_with(
            &format!("`idf {{A = ?}} (suc zero)`, which waits: fill the hole (another note on {n} marks the place). Until then ")
        ),
        "{words}"
    );
    // which hole: the second note stands at it
    assert_eq!(said[1]["message"], format!("{n} waits for this hole."));
    assert_eq!(said[1]["span"]["start"], serde_json::json!([9, 26]));
    assert!(
        warm["goals"].to_string().contains(n),
        "the goals no longer show {n}: {warm}"
    );
    assert_eq!(said, said_again);
    // Two lines are put in above. The notes' spans move with the declaration; their WORDS count no
    // line and no column, so they are as true as they were, installed or not.
    rig.write("Waits", &format!("-- a line\n-- and another\n{WAITS}"));
    let (moved, said_below) = run();
    assert_eq!(said_below.len(), 2, "{moved}");
    let line = |n: &serde_json::Value| n["span"]["start"][0].as_u64().expect("a line");
    for (below, above) in said_below.iter().zip(&said) {
        assert_eq!(below["message"], above["message"]);
        assert_eq!(line(below), line(above) + 2);
    }
    // (else this would not be trying what it is for: words that a record carried to another place)
    assert_eq!(moved["reused"], true, "{moved}");
}

/// A module that is only IMPORTED has its goals counted, not shown. So the notes that explain nothing
/// but what its goals show are left out too, in the text and in the report
/// (`DeclReport::notes_without_goals`): cold, and from the cache.
#[test]
fn an_imported_module_s_notes_on_what_its_goals_show_are_left_out_with_the_goals() {
    let rig = Rig::new("waiting-term-imported");
    rig.write("Waits", WAITS);
    rig.write(
        "Above",
        "from t.Waits use ℕ, p\n\nabbrev pub q : ℕ\nq = p\n",
    );
    for run in ["cold", "warm"] {
        let (out, err) = text(&rig.antt(&["check", "--allow-holes", "src/Above.antt"]));
        assert!(
            [&out, &err]
                .iter()
                .all(|said| !said.contains(" stands for ") && !said.contains(" waits for ")),
            "{run}: {out}{err}"
        );
        let doc = rig.antt(&["report", "--allow-holes", "src/Above.antt"]);
        let doc: serde_json::Value = serde_json::from_slice(&doc.stdout).expect("a report");
        let p = (doc["modules"].as_array().expect("modules").iter())
            .find(|m| m["name"] == "t.Waits")
            .and_then(|m| m["declaration_reports"].as_array())
            .and_then(|ds| ds.iter().find(|d| d["name"] == "p"))
            .unwrap_or_else(|| panic!("{run}: no report of `p`: {doc}"));
        assert_eq!(p["goal_count"], 2, "{run}: {p}");
        assert_eq!(p["notes"], serde_json::json!([]), "{run}: {p}");
    }
    // (last, so that the first round above finds nothing in the cache) the module's own check has them
    let own = text(&rig.antt(&["check", "--allow-holes", "src/Waits.antt"]));
    assert!(
        own.0.contains(" stands for `idf {A = ?} (suc zero)`"),
        "{own:?}"
    );
}

/// So is the note on a goal's implicit binders: it speaks of "this goal". The module's own check has it, cold and from the cache.
#[test]
fn an_imported_module_s_note_on_a_goals_implicit_binders_is_left_out_with_the_goal() {
    let rig = Rig::new("implicit-binders-imported");
    rig.write(
        "Sketch",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev pub g : (n : ℕ) → {m : ℕ} → P m → ℕ\ng = ?\n",
    );
    rig.write(
        "Above",
        "from t.Sketch use ℕ, zero, g\n\nabbrev pub q : ℕ\nq = zero\n",
    );
    let words = "is the signature's implicit argument";
    for run in ["cold", "warm"] {
        let checked = rig.antt(&["check", "--allow-holes", "src/Above.antt"]);
        let (out, err) = text(&checked);
        // (the import is read: a run that refused the `use` line would not print the words either)
        assert_eq!(checked.status.code(), Some(0), "{run}: {out}{err}");
        assert!(
            !out.contains(words) && !err.contains(words),
            "{run}: {out}{err}"
        );
    }
    for run in ["first", "again"] {
        let (out, err) = text(&rig.antt(&["check", "--allow-holes", "src/Sketch.antt"]));
        assert!(
            out.contains(words) || err.contains(words),
            "{run}: {out}{err}"
        );
    }
}

/// A sketch whose recursion is on its second argument, with a call that passes something else, `id (g k)`, at the first, is recorded like any other:
/// the second run takes every group from the cache, and says what the first said.
#[test]
fn a_sketch_that_recurses_on_its_second_argument_is_served_from_the_cache() {
    let rig = Rig::new("sides");
    rig.write(
        "Sides",
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id : {A : Type 0} → A → A
id a = a

abbrev h : ℕ → ℕ
h zero = zero
h (suc n) = n

abbrev g : ℕ → ℕ
g n = h n

abbrev x : ℕ → ℕ → ℕ
x zero zero = zero
x zero (suc k) = x (id (g k)) k
x (suc m) zero = ?xp
x (suc m) (suc k) = x m k
",
    );
    let run = || text(&rig.antt(&["check", "--allow-holes", "src/Sides.antt"]));
    let (cold, warm) = (run(), run());
    for (out, err) in [&cold, &warm] {
        assert!(out.contains("goal ?xp in `x`"), "{out}{err}");
        assert!(
            !out.contains("NotStructural")
                && !err.contains("bug in antt")
                && !out.contains("internal"),
            "{out}{err}"
        );
    }
    assert!(
        warm.1.contains("5 of 5 declaration group(s) of this file"),
        "{}",
        warm.1
    );
    assert_eq!(
        (&cold.0, sans_summaries(&cold.1)),
        (&warm.0, sans_summaries(&warm.1))
    );
}

/// A goal writes a type of paths by an operator only while the file can write that. The text goes there and back over one cache: the header brings the
/// operator or not, an `open` line below the goal takes its name, the library gives it another body.
#[test]
fn a_goals_operator_for_a_type_of_paths_follows_the_header_and_the_library() {
    const PATH: &str = "(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]";
    let rig = Rig::new("operator");
    let base = |body: &str| {
        format!(
            "infix 4 ◌≡◌\nabbrev pub ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n◌≡◌ {{A = A}} a b = {body}\n\n\
             pub data T : Type 0 where\n  l : T\n\nabbrev pub Eq : T → T → Type 0\nEq a b = a ≡ b\n\n\
             pub record R : Type 1 where\n  pub ◌≡◌ : T → T → Type 0\n\nabbrev pub r : R\nr = record {{ ◌≡◌ = λ a b. T }}\n"
        )
    };
    let top = |more: &str, below: &str| {
        format!("from t.Base use T, Eq, r{more}\n\ng : (a b : T) → Eq a b\ng a b = ?\n\n{below}")
    };
    let turned = PATH
        .replace("↦ a", "↦ x")
        .replace("↦ b", "↦ a")
        .replace("↦ x", "↦ b");
    let by_it = (PATH, top(", ◌≡◌", ""), "(unfolded: a ≡ b)");
    for other in [
        (PATH, top("", ""), "(unfolded: Path T a b)"),
        (
            PATH,
            top(", ◌≡◌", "open r use ◌≡◌\n"),
            "(unfolded: Path T a b)",
        ),
        (&*turned, top(", ◌≡◌", ""), "(unfolded: Path T b a)"),
    ] {
        for (body, text_now, word) in [&by_it, &other, &by_it] {
            rig.write("Base", &base(body));
            rig.write("Top", text_now);
            let cached = text(&rig.antt(&["check", "--allow-holes", "src/Top.antt"])).0;
            let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
            assert!(cached.contains(word), "{cached}");
            assert_eq!(cached, text(&from_source).0);
        }
    }
}
