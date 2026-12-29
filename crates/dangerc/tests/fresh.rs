//! `fresh NAME: T in PLACES;` and `fresh!(NAME, EXPR)`: a handle that aliases a live or held one
//! breaks `panic`, for each of five reuse bugs of a real protocol.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/fresh").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let Output { status, stdout, stderr } = start::prover().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

#[test]
fn each_reuse_bug_breaks_panic_and_each_fix_passes() {
    let file = fixture("reuse.dg");
    let path = file.to_str().unwrap();
    let cases = [
        ("ObjectKey", "key_by_x", "Key"),
        ("StatementId", "counter_resets", "Stmt"),
        ("Tombstone", "tomb_seven", "Tomb"),
        ("SnapshotPut", "put_over_held", "Obj"),
        ("MutationId", "glue_max", "Mut"),
    ];
    std::thread::scope(|scope| {
        let handles: Vec<_> = cases
            .into_iter()
            .map(|(spec, bug, pool)| {
                scope.spawn(move || {
                    let (code, text) = run(&["check", path, "--spec", spec, "--json"]);
                    assert_eq!(code, 0, "{spec}: {text}");
                    let (code, text) = run(&["check", path, "--spec", spec, "--variant", bug, "--json"]);
                    assert_eq!(code, 1, "{spec} {bug}: {text}");
                    assert!(text.contains(&format!("`{pool}` handle is still live or held")), "{spec} {bug}: {text}");
                    assert!(text.contains(r#""id":"panic","kind":"panic""#), "{spec} {bug}: {text}");
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    });
    let (code, text) = run(&["test", path, "--brief"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("\"failed\":0"), "{text}");
}

#[test]
fn a_snapshot_is_a_place_too() {
    // Without the snapshot in the pool, the PUT over a held key is not seen: the place matters.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fresh");
    std::fs::create_dir_all(&dir).unwrap();
    let copy = dir.join("no_snap.dg");
    let source = std::fs::read_to_string(fixture("reuse.dg")).unwrap().replace("fresh Obj: u64 in objs, snap except 0;", "fresh Obj: u64 in objs except 0;");
    std::fs::write(&copy, source).unwrap();
    let (code, text) = run(&["check", copy.to_str().unwrap(), "--spec", "SnapshotPut", "--variant", "put_over_held"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_pool_that_names_no_place_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fresh");
    std::fs::create_dir_all(&dir).unwrap();
    for (name, source, says) in [
        ("nowhere.dg", "spec S { var a: u64 = 0; fresh K: u64 in b; action t() when a == 0 { a = fresh!(K, 1); } invariant i: a < 2; }\n", "no variable `b`"),
        ("unnamed.dg", "spec S { var a: u64 = 0; action t() when a == 0 { a = fresh!(K, 1); } invariant i: a < 2; }\n", "names no `fresh K` pool"),
    ] {
        let file = dir.join(name);
        std::fs::write(&file, source).unwrap();
        let (code, text) = run(&["check", file.to_str().unwrap(), "--spec", "S"]);
        assert_eq!(code, 4, "{name}: {text}");
        assert!(text.contains(says), "{name}: {text}");
    }
}
