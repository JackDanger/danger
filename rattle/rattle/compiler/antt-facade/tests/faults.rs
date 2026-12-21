// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Faults of the facade that would change what a term means, or leave a stale result.

use antt_facade::Fields;
use antt_facade::Files;
use antt_facade::Level;
use antt_facade::Module;
use antt_facade::Packer;
use antt_facade::Path;
use antt_facade::Project;
use antt_facade::Report;
use antt_facade::Signature;
use antt_facade::Term;

const LOGIC: &str = "from Prim.Native.Nat use ℕ, ◌+◌
pub data Two : Type 0 where
  left : Two
  right : Two
pub data Bytes : Type 0 where
  end : Bytes
  more : ℕ → Bytes → Bytes
pub data Found : Type 0 where
  nothing : Found
  found : Bytes → Found
abbrev pub Same : ℕ → ℕ → Type 0
Same a b = Id ℕ a b
pub same : {a : ℕ} → Same a a
same = refl
abbrev pub one : ℕ
one = 1
";

fn path(name: &str) -> Path {
    let mut path = Path::default();
    name.split('.').for_each(|part| path.push(part));
    path
}

fn global(module: &str, item: &str) -> Term {
    Term::global(path(module), item)
}

fn natural() -> Term {
    global("Prim.Native.Nat", "ℕ")
}

fn applied(head: Term, arguments: impl IntoIterator<Item = Term>) -> Term {
    arguments.into_iter().fold(head, Term::apply)
}

fn add_file(project: &mut Project, library: &str, text: &str) {
    let mut files = Files::default();
    files.add("Lib.antt", text, 1000);
    project.add_files(&path(library), files);
}

/// The module is `Own`, between the logic and an author's file.
fn project_of(module: Module, file: &str) -> Project {
    let mut project = Project::default();
    add_file(&mut project, "Logic", LOGIC);
    add_file(&mut project, "Other", "from Prim.Native.Nat use ℕ\nabbrev pub one : ℕ\none = 2\n");
    project.add_module(&path("Own"), module);
    add_file(&mut project, "User", file);
    project
}

/// A test's checks share a cache.
fn check(project: Project, test: &str) -> Report {
    let cache = std::env::temp_dir().join(format!("antt-facade-{}-faults-{test}", std::process::id()));
    antt_facade::check(project, cache.to_str().unwrap(), 2)
}

fn fingerprint(define: impl FnOnce(&mut Module)) -> u64 {
    let mut module = Module::default();
    define(&mut module);
    module.fingerprint().word(0)
}

#[test]
fn a_fingerprint_has_each_part_of_a_definition() {
    let sum = |last| applied(natural(), [Term::Number(2), Term::Number(1), Term::Number(last)]);
    let text = |text, column, id, level| Term::snippet(text, column, id, level);
    let both = |first, second| Term::pair(text("a", 0, first, ""), text("b", 0, second, ""));
    let plain = |ty: Term, body: Term| fingerprint(|it| it.define("x", ty, body, false, 0));
    let all = [
        plain(natural(), sum(1)),
        plain(natural(), sum(2)),
        plain(natural(), sum(3)),
        plain(sum(1), natural()),
        plain(sum(2), natural()),
        plain(natural(), text("1", 0, 5, "")),
        plain(natural(), text("2", 0, 5, "")),
        plain(natural(), text("1", 1, 5, "")),
        plain(natural(), text("1", 0, 5, "l")),
        plain(natural(), both(5, 6)),
        plain(natural(), both(6, 5)),
        fingerprint(|it| it.define("y", natural(), sum(1), false, 0)),
        fingerprint(|it| it.define("x", natural(), sum(1), true, 0)),
        fingerprint(|it| {
            let mut signature = Signature::above(Level::number(0));
            signature.allow_empty();
            it.set_signature(signature);
            it.define("x", natural(), sum(1), false, 0);
            it.set_signature(Signature::above(Level::number(0)));
        }),
    ];
    let distinct = std::collections::BTreeSet::from(all);
    assert_eq!(distinct.len(), all.len(), "{all:?}");
}

/// So many nodes don't fit the narrower indices.
#[test]
fn a_term_with_many_nodes_has_its_value() {
    for count in [300, 70_000] {
        let mut level = Vec::from_iter((0..count).map(Term::Number));
        while level.len() > 1 {
            let mut rest = level.into_iter();
            let mut next = Vec::new();
            while let Some(first) = rest.next() {
                next.push(match rest.next() {
                    Some(second) => applied(global("Prim.Native.Nat", "◌+◌"), [first, second]),
                    None => first,
                });
            }
            level = next;
        }
        let expected = Term::Number(count * (count - 1) / 2);
        let mut module = Module::default();
        let claim = applied(global("Logic", "Same"), [level.remove(0), expected]);
        module.define("sum", claim, global("Logic", "same"), true, 0);
        assert!(check(project_of(module, ""), "many").is_accepted(), "{count}");
    }
}

#[test]
fn a_sent_word_keeps_its_last_character() {
    let whole = fingerprint(|it| it.define("x", Term::variable("a'"), Term::variable("a"), false, 0));
    let sent = fingerprint(|it| {
        let mut terms = Packer::of(it);
        for name in ["a'", "a"] {
            terms.variable(name);
            terms.finish();
        }
        it.define_sent("x", &mut terms, false, 0);
    });
    assert_eq!(whole, sent);
}

#[test]
fn cases_import_the_module_of_their_constructors() {
    let mut cases = Fields::default();
    cases.push("left", Term::Number(0));
    cases.push("right", Term::Number(1));
    let mut types = Module::default();
    types.define("T", Term::Universe(0), Term::pi("_", global("Logic", "Two"), natural()), false, 0);
    let mut module = Module::default();
    module.define("f", global("Types", "T"), Term::cases(path("Logic"), cases), false, 0);

    let mut project = Project::default();
    add_file(&mut project, "Logic", LOGIC);
    project.add_module(&path("Types"), types);
    project.add_module(&path("Own"), module);
    assert!(check(project, "cases").is_accepted());
}

#[test]
fn a_level_has_its_name_in_one_text() {
    let is_accepted = |second| {
        let mut module = Module::default();
        module.take_level();
        let text = |id, level| Term::snippet("Type l", 0, id, level);
        let both = Term::pi("_", text(1, "l"), text(2, second));
        module.define("T", Term::UniverseAboveLevel(1), both, false, 0);
        check(project_of(module, ""), "level").is_accepted()
    };
    assert!(is_accepted("l"));
    assert!(!is_accepted(""));
}

#[test]
fn only_bytes_are_computed() {
    let computed = |number| {
        let mut module = Module::default();
        let list = applied(global("Logic", "more"), [Term::Number(number), global("Logic", "end")]);
        let code = Term::apply(global("Logic", "found"), list);
        module.define("code", global("Logic", "Found"), code, false, 0);
        let mut project = project_of(module, "");
        project.compute(&path("Own"), "code");
        check(project, "bytes").computed(0).to_vec()
    };
    assert_eq!(computed(255), [255]);
    assert!(computed(256).is_empty());
}

/// The module is divided, so its root has only lines that pass items on.
#[test]
fn an_edit_of_what_is_passed_on_is_seen() {
    let is_accepted = |from, kept: &str| {
        let mut module = Module::default();
        module.pass_on(path(from), "one");
        for index in 0..256 {
            module.define(&format!("n{index}"), natural(), Term::Number(1), false, index);
        }
        module.define(kept, natural(), Term::Number(1), false, 0);
        let file = "from Logic use Same, same\nfrom Own use kept, one\nx : Same one kept\nx = same\n";
        check(project_of(module, file), "passed").is_accepted()
    };
    assert!(is_accepted("Logic", "kept"));
    assert!(!is_accepted("Other", "kept"));
    assert!(is_accepted("Logic", "kept"));
    assert!(!is_accepted("Logic", "gone"));
}

#[test]
fn a_divided_module_passes_on_only_what_there_is() {
    let mut module = Module::default();
    module.pass_on(path("Logic"), "absent");
    for index in 0..256 {
        module.define(&format!("n{index}"), natural(), Term::Number(1), false, index);
    }
    assert!(!check(project_of(module, ""), "absent").is_accepted());
}

/// One definition moves to a piece for its level, and the other stays.
#[test]
fn an_edit_of_what_an_exported_module_keeps_is_seen() {
    let is_accepted = |number| {
        let mut module = Module::default();
        module.take_level();
        let claim = applied(global("Logic", "Same"), [Term::Number(number), Term::Number(1)]);
        module.define("kept", claim, global("Logic", "same"), true, 0);
        module.set_signature(Signature::above(Level::number(1)));
        module.define("moved", natural(), Term::Number(0), false, 1);
        let mut project = project_of(module, "");
        project.export(&path("Own"));
        check(project, "kept").is_accepted()
    };
    assert!(is_accepted(1));
    assert!(!is_accepted(2));
}

#[test]
fn the_logics_level_has_the_number_zero() {
    let is_accepted = |number| {
        let mut level = Level::blank();
        level.raise_to_logic(0);
        let mut module = Module::default();
        module.take_level();
        let claim = applied(global("Logic", "Same"), [Term::LevelNumber(level), Term::Number(number)]);
        module.define("it", claim, global("Logic", "same"), true, 0);
        check(project_of(module, ""), "zero").is_accepted()
    };
    assert!(is_accepted(0));
    assert!(!is_accepted(1));
}

/// From 256 values on, it is checked in layers.
fn exported_module(count: u32, wrong: &[u32]) -> Module {
    let mut module = Module::default();
    for index in 0..count {
        let (value, ty) = (format!("value{index}-it"), format!("type{index}-it"));
        let body = if wrong.contains(&index) { global("Logic", "Two") } else { natural() };
        module.define(&value, global("Crate.Own", &ty), Term::Number(index.into()), false, index);
        module.define(&ty, Term::Universe(0), body, wrong.contains(&index), index);
    }
    module
}

fn check_exported(count: u32, wrong: &[u32]) -> Report {
    let mut project = Project::default();
    add_file(&mut project, "Logic", LOGIC);
    project.add_module(&path("Crate.Own"), exported_module(count, wrong));
    project.export(&path("Crate.Own"));
    check(project, &format!("exported-{count}-{}", wrong.len()))
}

#[test]
fn errors_in_layers_read_as_in_the_whole_module() {
    let words = |count| {
        let report = check_exported(count, &[3, 50]);
        Vec::from_iter((0..report.error_count()).map(|it| report.error(it).message().to_string()))
    };
    assert_eq!(words(600).len(), 2);
    assert_eq!(words(600), words(60));
}

#[test]
fn a_text_finds_each_item_of_a_layered_module() {
    let below = check_exported(600, &[]);
    for (text, is_imported) in [("Own.value8-it", false), ("it", true)] {
        let mut module = Module::default();
        let cited = |item| global("Crate.Own", item);
        module.define("cited", cited("type7-it"), cited("value7-it"), false, 0);
        module.define("written", natural(), Term::snippet(text, 0, 1, ""), false, 2);
        if is_imported {
            module.import_line(1, "from Crate.Own use value8-it as it", "", 3);
        } else {
            module.use_module(path("Crate.Own"));
        }
        let mut project = Project::default();
        project.add_interface(below.interface());
        project.add_module(&path("Upper"), module);
        assert!(check(project, "finds").is_accepted(), "{text}");
    }
}

fn exported(count: u32) -> Vec<u8> {
    let numbers = (0..count).map(|it| format!("abbrev pub n{it} : ℕ\nn{it} = 7\n"));
    let mut project = Project::default();
    add_file(&mut project, "A", &format!("from Prim.Native.Nat use ℕ\n{}", String::from_iter(numbers)));
    project.export(&path("A"));
    check(project, &format!("exported-{count}")).interface().to_vec()
}

/// Whether a check that imports nothing of it takes the stored interface.
fn is_taken(records: &[u8], rest: &[u8], checksum: &[u8], test: &str) -> bool {
    let file = std::env::temp_dir().join(format!("antt-facade-{}-faults-{test}.stored", std::process::id()));
    std::fs::write(&file, rest).unwrap();
    let mut project = Project::default();
    project.add_stored_interface(records, file.to_str().unwrap(), 0, rest.len() as u64, checksum, true, false);
    add_file(&mut project, "B", "");
    check(project, test).is_accepted()
}

#[test]
fn damage_is_found_where_nothing_is_read() {
    let interface = exported(2000);
    let (records, rest) = interface.split_at(antt_facade::records_length(&interface));
    assert!(rest.len() > 1 << 18 && is_taken(records, rest, &rest[..16], "unread"));

    let mut damaged = rest.to_vec();
    damaged[rest.len() / 2] ^= 1;
    assert!(!is_taken(records, &damaged, &rest[..16], "unread"));
}

#[test]
fn an_interface_and_its_records_are_whole() {
    let interface = exported(1);
    let (records, rest) = interface.split_at(antt_facade::records_length(&interface));
    assert!(is_taken(records, rest, &rest[..16], "whole"));
    assert!(!is_taken(&records[..records.len() - 1], rest, &rest[..16], "whole"));
    assert!(!is_taken(&[records, b"junk\n"].concat(), rest, &rest[..16], "whole"));

    // The last 32 bytes are its hash.
    let (before, hash) = rest.split_at(rest.len() - 32);
    for kept in 32..before.len() {
        assert!(!is_taken(records, &[&before[..kept], hash].concat(), &rest[..16], "whole"), "{kept}");
    }
}

fn folder(name: &str, files: &[(&str, &str)]) -> String {
    let folder = std::env::temp_dir().join(format!("antt-facade-{}-faults-{name}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
    }
    folder.to_str().unwrap().to_string()
}

#[test]
fn a_renamed_file_is_another_text() {
    let logic = folder("renamed", &[("Lib.antt", "pub mod Child\n"), ("Child.antt", "")]);
    let with_logic = || {
        let mut project = Project::default();
        project.add_folder("Logic", &logic);
        project
    };
    let mut whole = with_logic();
    whole.check_whole("Logic");
    assert!(check(whole, "checked").is_accepted());

    let is_accepted = |step| {
        let mut project = with_logic();
        project.add_cache(&folder("checked", &[]));
        add_file(&mut project, "User", "from Logic.Child use\n");
        check(project, step).is_accepted()
    };
    assert!(is_accepted("before"));
    std::fs::rename(format!("{logic}/Child.antt"), format!("{logic}/Chile.antt")).unwrap();
    assert!(!is_accepted("after"));
}
