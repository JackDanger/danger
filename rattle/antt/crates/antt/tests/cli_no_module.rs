// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A file that is no module of a library is not checked (docs/packaging.md §2.2): nothing of it
//! is elaborated, one error of kind `NoModule` stands at its top, and the exit status is 2. The five cases, the fifth
//! being a file that no `mod` line names, through the commands that check a file; and the recipe
//! that makes a scratch file a module.

mod common;

use std::path::PathBuf;
use std::process::Command;

/// Well typed, so that a check that elaborated it would accept it.
const TEXT: &str = "data U : Type 0 where\n  u : U\n";

/// A fresh directory, removed on drop.
struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .join(format!("antt-no-module-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        Dir(dir)
    }

    fn write(&self, file: &str, text: &str) {
        std::fs::write(self.0.join(file), text).expect("a file");
    }

    /// `antt <args>` in the directory: its exit status, what it printed, what it said.
    fn antt(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(common::antt_program())
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    /// `file` is refused by every command that checks a file, with the one error, whose message holds `why`.
    fn is_no_module(&self, file: &str, why: &str) {
        let top = format!("{file}:1:1: NoModule: ");
        let (code, out, err) = self.antt(&["check", "--no-cache", file]);
        assert_eq!(code, Some(2), "{out}{err}");
        assert!(out.starts_with(&top) && out.contains(why), "{out}");
        // (a long error goes on in indented lines)
        let errors = out.lines().filter(|line| !line.starts_with("  "));
        assert_eq!(errors.count(), 1, "one error:\n{out}");
        let summary = format!(
            "{file}: 0 declaration(s) admitted, 0 rejected, 0 with holes; nothing of it was checked\n"
        );
        assert_eq!(err, summary);
        for ask in ["nf", "type"] {
            let (code, out, err) = self.antt(&[ask, "--no-cache", file, "u"]);
            assert_eq!((code, out.as_str()), (Some(2), ""), "{ask}: {err}");
            assert!(
                err.starts_with(&top) && err.lines().count() == 1,
                "{ask}: {err}"
            );
        }
        let (code, out, err) = self.antt(&["report", "--no-cache", file]);
        assert_eq!(code, Some(2), "{err}");
        let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
        assert_eq!(report["verdict"], "no-module");
        assert_eq!(report["module"], serde_json::Value::Null);
        assert_eq!(report["declarations"], serde_json::json!([]));
        assert_eq!(report["stopped"]["kind"], "NoModule");
        let said = report["stopped"]["message"].as_str().expect("a message");
        assert!(said.contains(why), "{said}");
        // the editor's questions: the analysis could not begin
        let at = format!("{file}:1:1");
        for ask in [
            &["info", "--json", "--no-cache", file][..],
            &["info", "--json", "--no-cache", &at],
            &["tokens", "--no-cache", file],
        ] {
            let (code, out, err) = self.antt(ask);
            assert_eq!(code, Some(2), "{ask:?}: {out}{err}");
            assert!(
                err.starts_with("antt: ") && err.contains(why),
                "{ask:?}: {err}"
            );
            let answer: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
            // (asked of a whole file, `info` lists its blanks, and says what stopped it)
            let said = match ask[..2] == ["info", "--json"] && ask[3] == file {
                true => &answer["fillings"]["stopped"],
                false => &answer["refused"],
            };
            let said = said.as_str().unwrap_or_else(|| panic!("{ask:?}: {out}"));
            assert!(said.contains(why), "{ask:?}: {said}");
        }
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const ONE_LIBRARY: &str = r#"{"name": "l"}"#;

/// (The temporary folder must itself stand under no project file: the first assertion would fail if it did.)
#[test]
fn a_file_with_no_project_file_above_it_is_not_checked_and_is_told_the_recipe() {
    let dir = Dir::new("none");
    dir.write("A.antt", TEXT);
    dir.is_no_module("A.antt", "A.antt has no project file");
    // the recipe, as the message gives it
    let (_, out, _) = dir.antt(&["check", "--no-cache", "A.antt"]);
    let recipe = r#"{"name": "scratch", "src": "."}"#;
    assert!(
        out.contains("call it `Lib.antt`") && out.contains(recipe),
        "{out}"
    );
    dir.write("Lib.antt", TEXT);
    dir.write("antt-project.json", recipe);
    let (code, _, err) = dir.antt(&["check", "--no-cache", "Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    assert!(err.contains("Lib.antt: 1 declaration(s) admitted"), "{err}");
    let (code, out, err) = dir.antt(&["report", "--no-cache", "Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    assert_eq!(report["module"], "scratch");
}

/// A file of `mod` and `use` lines alone is told how many of its modules the check left unread.
#[test]
fn a_file_of_mod_lines_says_what_was_not_checked() {
    let dir = Dir::new("children");
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.write("src/A.antt", &format!("pub {TEXT}"));
    dir.write("src/B.antt", "b : nothing\n");
    dir.write("src/Lib.antt", "mod A\npub mod B\npub from A use U\n");
    let (code, _, err) = dir.antt(&["check", "--no-cache", "src/Lib.antt"]);
    assert_eq!(code, Some(0), "{err}");
    assert!(err.contains("note: 1 module(s) that its `mod`"), "{err}");
}

/// The fifth case: a file in a library's `src` to which no chain of `mod` lines leads from the root. The refusal gives the
/// line to add, and the module whose header wants it.
#[test]
fn a_file_that_no_mod_line_names_is_not_checked() {
    let dir = Dir::new("unlisted");
    dir.write("src/A.antt", TEXT);
    dir.write("antt-project.json", ONE_LIBRARY);
    // (the library has no root file yet)
    dir.is_no_module("src/A.antt", "no `mod` line names this file");
    dir.is_no_module(
        "src/A.antt",
        "it wants `mod A` (or `pub mod A`) in the header of module `l`",
    );
    dir.write("src/Lib.antt", "mod A;\n");
    dir.is_no_module("src/A.antt", "the header of module `l`");
    dir.is_no_module("src/A.antt", "1:6: Parse: `;` cannot continue");
    dir.write("src/Lib.antt", "");
    let add = "add `mod A` (or `pub mod A`) to the header of module `l`";
    dir.is_no_module("src/A.antt", add);
    dir.write("src/Lib.antt", "mod A\n");
    let (code, out, err) = dir.antt(&["report", "--no-cache", "src/A.antt"]);
    assert_eq!(code, Some(0), "{err}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    assert_eq!(report["module"], "l.A");
}

/// The text is not read for faults of its own: one that does not parse, or does not even lex, is told the same.
#[test]
fn what_the_text_holds_makes_no_difference() {
    let dir = Dir::new("text");
    for text in ["", "f : → →\n", "f : \u{202E}U\n", "use Nowhere\n"] {
        dir.write("A.antt", text);
        dir.is_no_module("A.antt", "A.antt has no project file");
    }
}

#[test]
fn a_file_beside_a_project_file_that_cannot_be_read_is_not_checked() {
    let dir = Dir::new("broken");
    dir.write("A.antt", TEXT);
    dir.write("antt-project.json", "{ not json");
    let why = "A.antt was not checked: ";
    dir.is_no_module("A.antt", why);
    dir.is_no_module("A.antt", "antt-project.json: not valid JSON");
}

/// So was this one.
#[test]
fn a_file_in_none_of_its_projects_libraries_is_not_checked() {
    let dir = Dir::new("outside");
    dir.write("A.antt", TEXT);
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.is_no_module(
        "A.antt",
        "lies in none of its libraries' `src/` directories",
    );
    // (in the library, named by the root, it is a module)
    dir.write("src/A.antt", TEXT);
    dir.write("src/Lib.antt", "mod A\n");
    let (code, _, err) = dir.antt(&["check", "--no-cache", "src/A.antt"]);
    assert_eq!(code, Some(0), "{err}");
}

#[test]
fn a_file_whose_place_gives_it_no_usable_name_is_not_checked() {
    let dir = Dir::new("prim");
    dir.write("src/Prim.antt", TEXT);
    dir.write("antt-project.json", ONE_LIBRARY);
    dir.is_no_module("src/Prim.antt", "which is not a usable module name");
    dir.write("src/l.antt", TEXT);
    let (_, out, _) = dir.antt(&["check", "--no-cache", "src/l.antt"]);
    assert_eq!(out.matches("rename or move the file").count(), 1, "{out}");

    dir.write("src/Vec.old.antt", TEXT);
    let why = "lies under library `l`'s `src/`, but its path there is no module name";
    dir.is_no_module("src/Vec.old.antt", why);
}

/// A file reached through a link to a folder is the module that it is in the real folder.
#[cfg(unix)]
#[test]
fn a_file_reached_through_a_link_to_its_folder_is_the_same_module() {
    let dir = Dir::new("link");
    std::fs::create_dir_all(dir.0.join("p/src")).expect("a directory");
    dir.write("p/src/A.antt", TEXT);
    dir.write("p/src/Lib.antt", "mod A\n");
    dir.write("p/antt-project.json", ONE_LIBRARY);
    std::os::unix::fs::symlink(dir.0.join("p/src"), dir.0.join("alias")).expect("a link");
    let (code, out, err) = dir.antt(&["report", "--no-cache", "alias/A.antt"]);
    assert_eq!(code, Some(0), "{err}");
    let report: serde_json::Value = serde_json::from_str(&out).expect("one JSON document");
    assert_eq!(report["module"], "l.A");
}

/// A folder that the rest of a path leaves again by a `..` does not stand above it: the one that the command runs in.
#[test]
fn a_path_that_goes_up_and_down_again_is_not_governed_by_the_folder_it_left() {
    let dir = Dir::new("up");
    for folder in ["p", "lone"] {
        std::fs::create_dir_all(dir.0.join(folder)).expect("a directory");
    }
    dir.write("p/antt-project.json", r#"{"name": "p", "src": "."}"#);
    dir.write("lone/A.antt", TEXT);
    let inside = Dir(dir.0.join("p"));
    inside.is_no_module("../lone/A.antt", "../lone/A.antt has no project file");
    #[expect(clippy::mem_forget, reason = "`dir` removes this folder with the rest")]
    std::mem::forget(inside);
}

/// Whatever bears the project file's name is the project file: it is not passed over for one further up.
#[cfg(unix)]
#[test]
fn a_project_file_that_is_no_regular_file_cannot_be_read() {
    let dir = Dir::new("no-file");
    dir.write("antt-project.json", r#"{"name": "outer", "src": "."}"#);
    for inner in ["folder", "dangling", "pipe"] {
        std::fs::create_dir_all(dir.0.join(inner)).expect("a directory");
        dir.write(&format!("{inner}/A.antt"), TEXT);
    }
    // (to read a pipe would wait for ever)
    let made = Command::new("mkfifo")
        .arg(dir.0.join("pipe/antt-project.json"))
        .status()
        .expect("mkfifo runs");
    assert!(made.success());
    std::fs::create_dir_all(dir.0.join("folder/antt-project.json")).expect("a directory");
    let nowhere = dir.0.join("nowhere");
    std::os::unix::fs::symlink(nowhere, dir.0.join("dangling/antt-project.json")).expect("a link");
    for inner in ["folder", "dangling", "pipe"] {
        let why = "antt-project.json: cannot read the project file: ";
        dir.is_no_module(&format!("{inner}/A.antt"), why);
    }
}

/// `antt fmt` reads the text alone.
#[test]
fn fmt_asks_for_no_project_file() {
    let dir = Dir::new("text-alone");
    dir.write("A.antt", TEXT);
    let (code, _, err) = dir.antt(&["fmt", "--check", "A.antt"]);
    assert_eq!(code, Some(0), "{err}");
}
