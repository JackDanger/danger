// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a project names its libraries, which of them see which, and what a check covers.

use std::path::PathBuf;

use antt_facade::Error;
use antt_facade::Files;
use antt_facade::Module;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Term;

const FIRST_FILE: u32 = 10;

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

fn natural() -> Term {
    Term::global(path("Prim.Native.Nat"), "ℕ")
}

/// Each is a name and a text. Their location ids count from `FIRST_FILE`.
fn files(list: &[(&str, &str)]) -> Files {
    let mut files = Files::default();
    for ((name, text), location_id) in list.iter().zip(FIRST_FILE..) {
        files.add(name, text, location_id);
    }
    files
}

fn library(text: &str) -> Files {
    files(&[("Lib.antt", text)])
}

fn number(name: &str, value: u32) -> String {
    format!("from Prim.Native.Nat use ℕ\nabbrev pub {name} : ℕ\n{name} = {value}\n")
}

/// A path that belongs to this test.
fn own_folder(name: &str) -> PathBuf {
    let (process, thread) = (std::process::id(), std::thread::current().id());
    let test = format!("antt-libraries-{process}-{thread:?}");
    std::env::temp_dir().join(test).join(name)
}

/// Writes a library of one file, and adds it as a folder.
fn add_folder(project: &mut Project, name: &str, text: &str) {
    let folder = own_folder(name);
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("Lib.antt"), text).unwrap();
    project.add_folder(name, folder.to_str().unwrap());
}

fn report(project: Project) -> Report {
    antt_facade::check(project, own_folder("cache").to_str().unwrap(), 2)
}

fn check(project: Project) -> Result<(), Error> {
    let report = report(project);
    if report.is_accepted() {
        return Ok(());
    }
    Err(report.error(0))
}

#[track_caller]
fn assert_refused(project: Project, words: &str) {
    let error = check(project).unwrap_err();
    assert!(error.message().contains(words), "{error:?}");
}

#[test]
fn a_path_has_no_dash() {
    let mut project = Project::default();
    project.add_files(&path("A-B"), library(""));
    assert_refused(project, "may not contain");
}

#[test]
fn a_folder_hides_no_library() {
    for folder in ["A", "Prim", "A-B"] {
        let mut project = Project::default();
        add_folder(&mut project, folder, "");
        project.add_files(&path("A.B"), library(""));
        assert_refused(project, "can't be named");
    }
}

#[test]
fn the_library_with_the_longest_path_has_the_module() {
    let mut module = Module::default();
    let cited = Term::global(path("A.B"), "inner");
    module.define("it", natural(), cited, false, 0);

    let mut project = Project::default();
    project.add_files(&path("A"), library(""));
    project.add_files(&path("A.B"), library(&number("inner", 0)));
    project.add_module(&path("Own"), module);
    check(project).unwrap();
}

#[test]
fn a_folder_imports_only_earlier_ones() {
    let with_order = |names: [&str; 2]| {
        let mut project = Project::default();
        for name in names {
            match name {
                "Low" => add_folder(&mut project, name, &number("low", 0)),
                _ => add_folder(&mut project, name, "pub from Low use low\n"),
            }
        }
        project.add_files(&path("User"), library("pub from High use low\n"));
        project
    };

    check(with_order(["Low", "High"])).unwrap();
    assert_refused(with_order(["High", "Low"]), "cannot import");
}

#[test]
fn the_last_check_gets_a_folders_records_from_its_cache() {
    let cache = |step| own_folder(step).to_str().unwrap().to_string();
    let with_folder = || {
        let mut project = Project::default();
        add_folder(&mut project, "Low", &number("low", 0));
        project
    };

    let mut whole = with_folder();
    whole.check_whole("Low");
    assert!(antt_facade::check(whole, &cache("whole"), 2).is_accepted());

    let mut exporting = with_folder();
    exporting.add_cache(&cache("whole"));
    exporting.add_files(&path("Middle"), library("pub from Low use low\n"));
    exporting.export(&path("Middle"));
    let exported = antt_facade::check(exporting, &cache("exporting"), 2);

    let mut last = with_folder();
    last.add_cache(&cache("whole"));
    last.add_interface(exported.interface());
    last.add_files(&path("User"), library("pub from Middle use low\n"));
    check(last).unwrap();
}

#[test]
fn a_file_that_nothing_imports_is_checked() {
    let with_body = |body| {
        let text = format!("same : Type 0 → Type 0\nsame it = {body}\n");
        let mut project = Project::default();
        let list = [("Lib.antt", "mod Inner\n"), ("Inner.antt", &text)];
        project.add_files(&path("A"), files(&list));
        check(project)
    };

    with_body("it").unwrap();
    let error = with_body("?").unwrap_err();
    assert_eq!(error.location_id(), FIRST_FILE + 1, "{error:?}");
}

#[test]
fn an_opaque_body_is_hidden() {
    let is_seen = |opaque| {
        let mut module = Module::default();
        module.define("it", natural(), Term::Number(0), opaque, 0);

        let file = "from Own use it\nfrom Prim.Native.Nat use ℕ\nholds : Id ℕ it 0\nholds = refl\n";
        let mut project = Project::default();
        project.add_module(&path("Own"), module);
        project.add_files(&path("User"), library(file));
        check(project).is_ok()
    };

    assert!(is_seen(false));
    assert!(!is_seen(true));
}

#[test]
fn a_fingerprint_covers_the_module_of_an_item() {
    let fingerprint = |ty, body| {
        let [ty, body] = [ty, body].map(|module| Term::global(path(module), "it"));
        let mut module = Module::default();
        module.define("own", ty, body, false, 0);
        module.fingerprint().word(0)
    };

    assert_ne!(fingerprint("A", "B"), fingerprint("B", "A"));
}

const LISTS: &str = "pub from Prim.Native.Nat use ℕ, suc, zero

pub data List (A : Type 0) : Type 0 where
  end : List A
  more : A → List A → List A

pub data Option (A : Type 0) : Type 0 where
  none : Option A
  some : A → Option A
";

#[test]
fn only_bytes_are_computed() {
    let computed = |text| {
        let mut module = Module::default();
        module.open(path("Lists"));
        let ty = Term::snippet("Option (List ℕ)", 0, 0, "");
        module.define("it", ty, Term::snippet(text, 0, 1, ""), false, 2);

        let mut project = Project::default();
        project.add_files(&path("Lists"), library(LISTS));
        project.add_module(&path("Own"), module);
        project.compute(&path("Own"), "it");

        let report = report(project);
        assert!(report.is_accepted(), "{:?}", report.error(0));
        report.computed(0).to_vec()
    };

    let bytes = "some (more 0 (more 255 (more (suc 6) (more (suc zero) end))))";
    assert_eq!(computed(bytes), [0, 255, 7, 1]);
    for text in ["none", "some (more 1 (more 256 end))", "some (more (suc 255) end)"] {
        assert!(computed(text).is_empty(), "{text}");
    }
}
