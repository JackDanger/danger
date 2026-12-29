//! `danger lint`: bounds that a model wrote at its own small size instead of naming its shape.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/shape").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let Output { status, stdout, stderr } = start::prover().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

/// `(line, function, rule)` of every finding in the JSON answer.
fn findings(json: &str) -> Vec<(u32, String, String)> {
    json.split("{\"line\":")
        .skip(1)
        .map(|f| {
            let line = f.split(',').next().unwrap().parse().unwrap();
            let field = |k: &str| f.split(&format!("\"{k}\":\"")).nth(1).unwrap().split('"').next().unwrap().to_owned();
            (line, field("function"), field("rule"))
        })
        .collect()
}

fn lint(file: &str, prod: bool) -> (i32, String) {
    let file = fixture(file);
    let shape = fixture("shape_prod.dg");
    let mut args = vec!["lint", file.to_str().unwrap(), "--json"];
    if prod {
        args.extend(["--prod", shape.to_str().unwrap()]);
    }
    run(&args)
}

#[test]
fn five_of_the_six_bugs_are_found_where_they_are() {
    let (code, text) = lint("bugs.dg", true);
    assert_eq!(code, 1, "{text}");
    let found = findings(&text);
    let at = |f: &str, r: &str| found.iter().filter(|(_, g, s)| g == f && s == r).map(|(l, _, _)| *l).collect::<Vec<_>>();
    assert_eq!(at("gc_floor_slots", "literal-bound"), [18], "{text}");
    assert_eq!(at("cover_settled", "literal-bound"), [25], "{text}");
    assert_eq!(at("cover_fetch", "literal-bound"), [32], "{text}");
    assert_eq!(at("detach_refs", "literal-cap"), [40], "{text}");
    assert_eq!(at("gc_free", "sentinel"), [46], "{text}");
    // Bug 6 reads an error as absence, which no declaration says: the lint does not see it.
    assert!(found.iter().all(|(_, f, _)| f != "ins_absent"), "{text}");
    assert!(text.contains("\"name\":\"SL\",\"model\":6,\"prod\":95"), "{text}");
}

#[test]
fn the_fixed_bounds_pass() {
    let (code, text) = lint("fixed.dg", true);
    assert_eq!(code, 0, "{text}");
    assert!(findings(&text).is_empty(), "{text}");
}

#[test]
fn without_the_production_values_only_the_declared_shape_is_known() {
    // NR is declared with `shape`; SL, NX and CMAX are plain constants until --prod sizes them.
    let (code, text) = lint("bugs.dg", false);
    assert_eq!(code, 1, "{text}");
    let found = findings(&text);
    assert!(found.iter().any(|(l, _, _)| *l == 18), "{text}");
    assert!(found.iter().all(|(_, _, r)| r != "literal-cap"), "{text}");
    let (code, text) = lint("fixed.dg", false);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_program_with_no_shape_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lint");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("plain.dg");
    std::fs::write(&file, "const N: u64 = 3;\nfn f(a: [u64; 8]) -> u64 { let mut s: u64 = 0; for i in 0..3usize { s = s + a[i]; } s }\n").unwrap();
    let (code, text) = run(&["lint", file.to_str().unwrap()]);
    assert_ne!(code, 0, "{text}");
    assert_ne!(code, 1, "{text}");
    assert!(text.contains("declares no shape parameter"), "{text}");
}

#[test]
fn a_shape_is_the_constant_at_its_model_size_when_checked() {
    let file = fixture("counter.dg");
    let (code, text) = run(&["check", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("RESULT: PASS"), "{text}");
}

/// A file in the test's own directory.
fn written(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lint");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, text).unwrap();
    file
}

#[test]
fn a_not_shape_mark_suppresses_its_sites_and_says_how_many() {
    // NX is 8 in the model: MAXA (a retry cap) and TRIES equal it, and so does the literal 8.
    let file = written(
        "marked.dg",
        "shape NX: u64 = 8 prod 64;\n\
         #[not_shape] const MAXA: u64 = 8;\n\
         const TRIES: u64 = 8;\n\
         #[not_shape] const UNUSED: u64 = 8;\n\
         fn again(n: u64) -> bool { n < MAXA }\n\
         fn retry(n: u64) -> bool { n < TRIES }\n\
         fn code(c: u64) -> bool { c >= 8 } // not_shape\n\
         fn plain(c: u64) -> bool { c == 1 } // not_shape\n",
    );
    let (code, text) = run(&["lint", file.to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    // The unannotated constant is still found; the marked constant and the marked line are not.
    assert!(text.contains(":6: literal-bound in `retry`"), "{text}");
    assert!(!text.contains("in `again`") && !text.contains("in `code`"), "{text}");
    assert!(text.contains("1 finding; 2 suppressed as not_shape (1 by `#[not_shape]` constants, 1 by `// not_shape` lines)"), "{text}");
    // A mark that suppresses nothing is a warning, and does not fail the lint by itself.
    assert!(text.contains(":4: warning: `#[not_shape]` on `UNUSED` suppresses nothing"), "{text}");
    assert!(text.contains(":8: warning: `// not_shape` suppresses nothing"), "{text}");
    let (_, json) = run(&["lint", file.to_str().unwrap(), "--json"]);
    assert!(json.contains("\"suppressed\":2,\"warnings\":[{\"at\":4,"), "{json}");
    assert_eq!(findings(&json).len(), 1, "{json}");
}

#[test]
fn not_shape_is_refused_on_a_shape_and_on_anything_but_a_const() {
    let file = written("marked_shape.dg", "shape NX: u64 = 8 prod 64;\n#[not_shape] const W: u64 = NX * 2;\nfn f(n: u64) -> bool { n < W }\n");
    let (code, text) = run(&["lint", file.to_str().unwrap()]);
    assert!(code > 1 && text.contains("`W` is `#[not_shape]`, and production makes it 128"), "{text}");
    let file = written("marked_fn.dg", "shape NX: u64 = 8 prod 64;\n#[not_shape] fn f(n: u64) -> bool { n < 3 }\n");
    let (code, text) = run(&["lint", file.to_str().unwrap()]);
    assert!(code > 1 && text.contains("`#[not_shape]` marks a `const`"), "{text}");
}

/// `(line, rule)` of every finding in a text answer.
fn lines_found(text: &str) -> Vec<(u32, String)> {
    text.lines()
        .filter_map(|l| {
            let (_, rest) = l.split_once(".dg:")?;
            let (line, rest) = rest.split_once(": ")?;
            Some((line.parse().ok()?, rest.split(' ').next()?.to_owned()))
        })
        .collect()
}

/// Every comparison form, with the literal on either side, reads as the same bound.
const FORMS: [&str; 10] = ["x < 3", "x <= 2", "x > 2", "x >= 3", "3 > x", "2 < x", "3 <= x", "2 >= x", "(3 > x)", "x < 3 as u64"];

#[test]
fn every_comparison_form_and_order_is_a_bound() {
    let mut source = String::from("shape NR: u64 = 3 prod 64;\n");
    for (i, form) in FORMS.iter().enumerate() {
        source.push_str(&format!("fn f{i}(x: u64) -> bool {{ {form} }}\n"));
    }
    // The same forms at a size that is no shape's, and arithmetic on the literal, are no bound.
    for (i, form) in ["x < 9", "x >= 9", "9 > x", "x < 3 + x", "x + 3 > x", "x == 3", "x != 3"].iter().enumerate() {
        source.push_str(&format!("fn g{i}(x: u64) -> bool {{ {form} }}\n"));
    }
    let (code, text) = run(&["lint", written("forms.dg", &source).to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    let want: Vec<(u32, String)> = (0..FORMS.len() as u32).map(|i| (i + 2, "literal-bound".to_owned())).collect();
    assert_eq!(lines_found(&text), want, "{text}");
}

#[test]
fn every_comparison_form_is_suppressed_by_a_mark() {
    let mut source = String::from("shape NR: u64 = 3 prod 64;\n#[not_shape] const C: u64 = 3;\n#[not_shape] const D: u64 = 2;\n");
    for (i, form) in FORMS.iter().enumerate() {
        source.push_str(&format!("fn f{i}(x: u64) -> bool {{ {form} }} // not_shape\n"));
        let by_const = form.replace('3', "C").replace('2', "D");
        source.push_str(&format!("fn g{i}(x: u64) -> bool {{ {by_const} }}\n"));
    }
    let (code, text) = run(&["lint", written("forms_marked.dg", &source).to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let n = FORMS.len();
    assert!(text.contains(&format!("0 findings; {} suppressed as not_shape ({n} by `#[not_shape]` constants, {n} by `// not_shape` lines)", 2 * n)), "{text}");
    assert!(!text.contains("warning"), "{text}");
}

#[test]
fn a_counter_is_capped_by_every_comparison_form() {
    let mut source = String::from("shape NX: u64 = 8 prod 64;\n");
    let caps = ["k < 4", "k <= 3", "k >= 4", "k > 3", "4 > k", "3 < k", "k == 4", "k != 4"];
    for (i, cap) in caps.iter().enumerate() {
        source.push_str(&format!("fn f{i}() -> u64 {{ let mut k: u64 = 0; for i in 0..NX {{ if {cap} {{ k += 1; }} }} k }}\n"));
    }
    // The loop's own variable picks some of its steps; a cap at production's size holds them all.
    source.push_str("fn g0() -> u64 { let mut k: u64 = 0; for i in 0..NX { if i >= 4 { k += 1; } } k }\n");
    source.push_str("fn g1() -> u64 { let mut k: u64 = 0; for i in 0..NX { if 64 > k { k += 1; } } k }\n");
    source.push_str("fn g2() -> u64 { let mut k: u64 = 0; for i in 0..NX { if k >= 4 { k += 1; } } k } // not_shape\n");
    let (code, text) = run(&["lint", written("caps.dg", &source).to_str().unwrap()]);
    assert_eq!(code, 1, "{text}");
    let want: Vec<(u32, String)> = (0..caps.len() as u32).map(|i| (i + 2, "literal-cap".to_owned())).collect();
    assert_eq!(lines_found(&text), want, "{text}");
    assert!(text.contains("1 suppressed as not_shape"), "{text}");
}

#[test]
fn a_strict_bound_names_the_constant_at_its_own_value() {
    // `s > ONE` stops at 2 = NH: the message gives ONE's value (1), then the bound it stops at.
    let file = written(
        "strict_const.dg",
        "shape NH: u64 = 2 prod 64;\nconst ONE: u64 = 1;\nfn f(s: u64) -> bool { s > ONE }\nfn g(s: u64) -> bool { s > 1 }\n",
    );
    let (_, text) = run(&["lint", file.to_str().unwrap()]);
    assert!(text.contains("the bound `ONE` (1, so the comparison stops at 2)"), "{text}");
    assert!(text.contains("the bound 1, so the comparison stops at 2"), "{text}");
    assert!(!text.contains("`ONE` (2)"), "{text}");
}
