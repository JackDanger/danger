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

#[test]
fn handle_type_discovers_snapshot_without_naming_places() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fresh");
    std::fs::create_dir_all(&dir).unwrap();
    let bad = dir.join("handle_snap_bad.dg");
    let src = r#"
fresh Obj: u64 except 0;
spec S {
    var objs: [Handle<Obj>; 2] = [0; 2];
    var snap: Option<Handle<Obj>> = None;
    action run() when objs[0] == 0 && snap.is_none() {
        objs[0] = fresh!(Obj, 1);
        snap = Some(objs[0]);
        objs[0] = 0;
        objs[1] = fresh!(Obj, 1);
    }
    invariant ok: true;
}
"#;
    std::fs::write(&bad, src).unwrap();
    let (code, text) = run(&["check", bad.to_str().unwrap(), "--spec", "S", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`Obj` handle is still live or held"), "{text}");

    let good = dir.join("handle_snap_good.dg");
    std::fs::write(&good, src.replace("fresh!(Obj, 1);\n    }", "fresh!(Obj, 2);\n    }")).unwrap();
    let (code, text) = run(&["check", good.to_str().unwrap(), "--spec", "S", "--json"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn shared_atomic_place_needs_no_load() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fresh");
    std::fs::create_dir_all(&dir).unwrap();
    let bad = dir.join("shared_bad.dg");
    let src = r#"
shared cur: u64 = 0;
fresh Key: u64 in cur except 0;
proc p {
    let a: u64 = fresh!(Key, 1);
    store cur = a;
    let b: u64 = fresh!(Key, 1);
    store cur = b;
}
invariant ok: cur <= 2;
"#;
    std::fs::write(&bad, src).unwrap();
    let (code, text) = run(&["check", bad.to_str().unwrap(), "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`Key` handle is still live or held"), "{text}");

    let good = dir.join("shared_good.dg");
    std::fs::write(&good, src.replace("let b: u64 = fresh!(Key, 1);", "let b: u64 = fresh!(Key, 2);")).unwrap();
    let (code, text) = run(&["check", good.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn handle_type_tracks_in_flight_mailbox_messages() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fresh");
    std::fs::create_dir_all(&dir).unwrap();
    let bad = dir.join("msg_bad.dg");
    let src = r#"
fresh Key: u64 except 0;
enum Msg { Put { k: Handle<Key> } }
proc sender {
    send to worker: Msg::Put { k: fresh!(Key, 1) };
    send to worker: Msg::Put { k: fresh!(Key, 1) };
}
proc worker mailbox<Msg> {
    receive { Msg::Put { k } => { let _ = k; } }
    receive { Msg::Put { k } => { let _ = k; } }
}
invariant ok: true;
"#;
    std::fs::write(&bad, src).unwrap();
    let (code, text) = run(&["check", bad.to_str().unwrap(), "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`Key` handle is still live or held"), "{text}");

    let good = dir.join("msg_good.dg");
    std::fs::write(&good, src.replace(";\n    send to worker: Msg::Put { k: fresh!(Key, 1) };", ";\n    send to worker: Msg::Put { k: fresh!(Key, 2) };")).unwrap();
    let (code, text) = run(&["check", good.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{text}");
}
