//! `use` takes params, variants, specs, codes and helpers from another `.dg` file, which may stand in
//! a folder above this one, and `m::NAME` names an item of a used module.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};

struct Project(PathBuf);

struct Run {
    code: i32,
    text: String,
}

impl Project {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-use-{label}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(path.join("app/sub")).unwrap();
        // The lookup of a module stops at the folder that holds the repository.
        fs::create_dir(path.join(".git")).unwrap();
        Self(path)
    }

    fn file(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn run(&self, file: &str, args: &[&str]) -> Run {
        let path = self.0.join(file);
        let out = start::danger()
            .current_dir(path.parent().unwrap())
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .arg(args[0])
            .arg(path.file_name().unwrap())
            .args(&args[1..])
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        Run { code: out.status.code().unwrap(), text }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A sequential counter with its param, variants, codes and helpers, and tests of its own.
const TABLE: &str = r#"
param ROWS: u64 = 2;
variant strict;
variant never_run;
const STEP: u64 = 1;
codes Rs: u64 { OK = 0, FULL = 1 }
fn grow(x: u64) -> u64 { x + STEP }
fn status(x: u64) -> u64 { if x < ROWS { RS_OK } else { RS_FULL } }
spec Count {
    var n: u64 = 0;
    action add() when n < ROWS && !(strict && n == 1) && !(never_run && n == 7) { n = grow(n); }
    invariant bounded: n <= ROWS;
}
shared hidden: u64 = 0;
proc own { store hidden = 1; }
expect [] spec Count => pass;
expect [] => pass;
"#;

/// Refines the spec of a file one folder up. `table::` names its helpers and codes; the param is set
/// here, the variant is selected here, and a constant of this file shares a name with one of table's.
const MODEL: &str = r#"
use table::Count;
const STEP: u64 = 5;
shared c: Mutex<u64> = 0;
proc w[i in 0..3] {
    lock x = c { if table::status(*x) == table::RS_OK { *x = table::grow(*x); } }
}
#[linearizable(w => add)]
refines Count { n: *c }
invariant local_step: STEP == 5 && table::STEP == 1;
invariant top: *c < 3;
model { ROWS = 3; }
expect [] => violates top;
expect [table::strict] => violates Count;
"#;

#[test]
fn a_spec_its_params_and_variants_come_from_a_folder_above() {
    let p = Project::new("spec");
    p.file("app/table.dg", TABLE);
    p.file("app/sub/model.dg", MODEL);
    let run = p.run("app/sub/model.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
    // The param is the importer's 3, so a third add is allowed: `top` breaks, not `Count`.
    assert!(run.text.contains("default       coarse  violates top"), "{}", run.text);
    assert!(run.text.contains("+strict       coarse  violates Count"), "{}", run.text);
    assert!(run.text.contains("spec Count            pass"), "{}", run.text);
    // The variant is the importer's to select by name, as table's own expects select it.
    let check = p.run("app/sub/model.dg", &["check", "--variant", "strict", "--brief"]);
    assert_eq!(check.code, 1, "{}", check.text);
    assert!(check.text.contains("\"verdict\":\"violates Count\""), "{}", check.text);
    // table's processes, shared state and expects stay in table.dg.
    let hidden = p.run("app/sub/model.dg", &["check", "--brief"]);
    assert!(!hidden.text.contains("hidden") && !hidden.text.contains("own"), "{}", hidden.text);
}

#[test]
fn an_imported_variant_that_an_expect_names_is_run_here() {
    let p = Project::new("accept");
    p.file("app/table.dg", TABLE);
    // `never_run` comes with the spec. Unnamed, it is accepted (the first test); named, it runs.
    let explicit = MODEL.replace("expect [table::strict] => violates Count;", "expect [table::strict] => violates Count;\nexpect [never_run] => violates top;");
    p.file("app/sub/model.dg", &explicit);
    let run = p.run("app/sub/model.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
    assert!(run.text.contains("+never_run"), "{}", run.text);
}

#[test]
fn a_clash_of_a_param_is_refused_and_a_missing_name_is_named() {
    let p = Project::new("clash");
    p.file("app/table.dg", TABLE);
    p.file("app/sub/model.dg", &format!("param ROWS: u64 = 9;\n{MODEL}"));
    let run = p.run("app/sub/model.dg", &["check"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("need its param `ROWS`, and this file has another `ROWS`"), "{}", run.text);
    p.file("app/sub/model.dg", &MODEL.replace("table::grow", "table::shrink"));
    let run = p.run("app/sub/model.dg", &["check"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("declares no function, constant, type, param, variant, spec or record `shrink`"), "{}", run.text);
}

#[test]
fn a_nested_path_names_a_file_in_a_folder() {
    let p = Project::new("nested");
    fs::create_dir_all(p.0.join("app/lib")).unwrap();
    p.file("app/lib/table.dg", TABLE);
    p.file("app/sub/model.dg", &MODEL.replace("use table::Count;", "use lib::table::Count;"));
    let run = p.run("app/sub/model.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
    // Beyond the repository's folder nothing is looked up: the `use` stays, and Rust refuses it.
    let q = Project::new("outside");
    q.file("table.dg", TABLE);
    fs::create_dir_all(q.0.join("app/sub/.git")).unwrap();
    q.file("app/sub/model.dg", MODEL);
    let run = q.run("app/sub/model.dg", &["check"]);
    assert_ne!(run.code, 0, "{}", run.text);
}

#[test]
fn a_mod_sees_the_params_variants_and_shapes_of_its_file() {
    let p = Project::new("mod");
    p.file("app/m.dg", r#"
param ROWS: u64 = 2;
variant bump;
shape WIDE: u64 = 2 prod 1000;
mod helpers {
    pub fn cap(x: u64) -> u64 { if bump { x + 1 } else if x < ROWS { x } else { WIDE } }
}
shared c: u64 = 0;
proc p { store c = helpers::cap(2); }
invariant small: c <= 2;
expect [] => pass;
expect [bump] => violates small;
"#);
    let run = p.run("app/m.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
    // A mod that imports one of them itself keeps its own `use`.
    p.file("app/m.dg", &fs::read_to_string(p.0.join("app/m.dg")).unwrap().replace("mod helpers {", "mod helpers {\n    use super::ROWS;"));
    let run = p.run("app/m.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
}

#[test]
fn aliases_rename_single_items_and_specs_and_refuse_clashes() {
    let p = Project::new("alias");
    p.file("app/table.dg", TABLE);
    p.file(
        "app/sub/model.dg",
        r#"
use table::Count as C;
use table::{grow as bump, STEP as INC,};
shared c: Mutex<u64> = 0;
proc w[i in 0..3] {
    lock x = c { if *x < 3 { *x = bump(*x); } }
}
#[linearizable(w => add)]
refines C { n: *c }
invariant inc_val: INC == 1;
invariant top: *c < 3;
model { ROWS = 3; }
expect [] spec C => pass;
expect [] => violates top;
"#,
    );
    let run = p.run("app/sub/model.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);

    p.file(
        "app/sub/clash.dg",
        r#"
use table::grow as bump;
fn bump(x: u64) -> u64 { x }
shared c: u64 = 0;
proc w { store c = bump(1); }
"#,
    );
    let clash = p.run("app/sub/clash.dg", &["check"]);
    assert_eq!(clash.code, 4, "{}", clash.text);
    assert!(clash.text.contains("alias `bump` clashes"), "{}", clash.text);

    p.file(
        "app/sub/dup_alias.dg",
        r#"
use table::{grow as f, status as f};
shared c: u64 = 0;
proc w { store c = f(1); }
"#,
    );
    let dup = p.run("app/sub/dup_alias.dg", &["check"]);
    assert_eq!(dup.code, 4, "{}", dup.text);
    assert!(dup.text.contains("duplicate alias `f`"), "{}", dup.text);
}

#[test]
fn pub_controls_visibility_and_warns_on_private_helper_needed_by_pub() {
    let p = Project::new("pub");
    p.file(
        "app/libmod.dg",
        r#"
pub param LIMIT: u64 = 2;
pub variant off;
pub codes St: u64 { OK = 0, FULL = 1 }
pub record Tag packs u64 { st: u1 of St }
const INTERNAL: u64 = 1;
fn secret(x: u64) -> u64 { x + 99 }
pub fn api(x: u64) -> u64 { if off { x } else { x + INTERNAL } }
pub spec Gate {
    var v: u64 = 0;
    action step() when v < LIMIT { v = api(v); }
    invariant ok: v <= LIMIT;
}
"#,
    );
    p.file(
        "app/sub/ok.dg",
        r#"
use libmod::{api, Gate, LIMIT, off, ST_OK, tag_pack};
shared c: u64 = 1;
proc w { store c = api(0); }
invariant is_one: c == 1 && tag_pack(ST_OK) == ST_OK && LIMIT == 2;
expect [] => pass;
expect [off] => violates is_one;
"#,
    );
    let ok = p.run("app/sub/ok.dg", &["test"]);
    assert_eq!(ok.code, 0, "{}", ok.text);
    assert!(!ok.text.contains("is private"), "{}", ok.text);

    p.file(
        "app/sub/priv_err.dg",
        r#"
use libmod::secret;
shared c: u64 = 0;
proc w { store c = secret(0); }
"#,
    );
    let err = p.run("app/sub/priv_err.dg", &["check"]);
    assert_eq!(err.code, 4, "{}", err.text);
    assert!(err.text.contains("`secret`") && err.text.contains("is private"), "{}", err.text);

    p.file(
        "app/sub/priv_warn.dg",
        r#"
use libmod::INTERNAL;
shared c: u64 = 1;
proc w { store c = INTERNAL; }
invariant is_one: c == 1;
expect [] => pass;
"#,
    );
    let warn = p.run("app/sub/priv_warn.dg", &["check"]);
    assert_eq!(warn.code, 0, "{}", warn.text);
    assert!(warn.text.contains("warning:") && warn.text.contains("`INTERNAL`") && warn.text.contains("is private"), "{}", warn.text);

    p.file(
        "app/sub/star.dg",
        r#"
use libmod::*;
shared c: u64 = 1;
proc w { store c = api(0); }
invariant is_one: c == 1;
expect [] => pass;
"#,
    );
    let star = p.run("app/sub/star.dg", &["check"]);
    assert_eq!(star.code, 0, "{}", star.text);
    assert!(!star.text.contains("secret"), "{}", star.text);
    p.file(
        "app/sub/star_priv.dg",
        r#"
use libmod::*;
shared c: u64 = 0;
proc w { store c = secret(0); }
"#,
    );
    let star_priv = p.run("app/sub/star_priv.dg", &["check"]);
    assert_ne!(star_priv.code, 0, "{}", star_priv.text);
}

#[test]
fn diamond_imports_emit_one_copy_even_when_one_branch_renames() {
    let p = Project::new("diamond");
    p.file(
        "app/common.dg",
        r#"
pub const K: u64 = 7;
pub fn add_k(x: u64) -> u64 { x + K }
"#,
    );
    p.file(
        "app/a.dg",
        r#"
use common::{K, add_k};
const K: u64 = 100;
pub fn from_a(x: u64) -> u64 { add_k(x) + K }
"#,
    );
    p.file(
        "app/b.dg",
        r#"
use common::{K, add_k};
pub fn from_b(x: u64) -> u64 { add_k(x) + K }
"#,
    );
    p.file(
        "app/sub/main.dg",
        r#"
use a::from_a;
use b::from_b;
shared c: u64 = 0;
proc w { store c = from_a(1) + from_b(2); }
invariant sum_ok: c == 108 + 16 || c == 0;
expect [] => pass;
"#,
    );
    let emitted = p.run("app/sub/main.dg", &["emit", "--functions"]);
    assert_eq!(emitted.code, 0, "{}", emitted.text);
    assert_eq!(emitted.text.matches("fn add_k (").count(), 1, "{}", emitted.text);
    assert_eq!(emitted.text.matches("= 7 ;").count(), 1, "{}", emitted.text);
    let run = p.run("app/sub/main.dg", &["test"]);
    assert_eq!(run.code, 0, "{}", run.text);
}

#[test]
fn imported_predicate_expands_for_check_and_prove() {
    let p = Project::new("predicate");
    p.file(
        "app/preds.dg",
        r#"
pub predicate busy(p): worker[p].at("label step1") || worker[p].at("label step2");
"#,
    );
    p.file(
        "app/sub/main.dg",
        r#"
use preds::busy;
shared x: u64 = 0;
proc worker[p in 0..2] {
    label step1;
    store x = 1;
    label step2;
    store x = 1;
}
invariant quiet: forall p in 0..2 { !busy(p) || x <= 1 };
expect [] => pass;
"#,
    );
    let check = p.run("app/sub/main.dg", &["check"]);
    assert_eq!(check.code, 0, "{}", check.text);
    if start::live_z3() {
        let prove = p.run("app/sub/main.dg", &["prove"]);
        assert_eq!(prove.code, 0, "{}", prove.text);
    }
}
