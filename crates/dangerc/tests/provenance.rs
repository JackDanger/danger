//! What a run of danger says for itself: which build emitted a file, one verdict per run that no
//! output of the program can imitate, and params that a native file can hold.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)
}

fn run(args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::prover().args(args).envs(env.iter().copied()).output().expect("danger runs");
    (status.code().unwrap_or(-1), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

fn sha256(path: &Path) -> String {
    let out = Command::new("sha256sum")
        .arg(path)
        .output()
        .or_else(|_| Command::new("shasum").args(["-a", "256"]).arg(path).output())
        .expect("sha256sum or shasum runs");
    assert!(out.status.success(), "sha256 failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).split_whitespace().next().unwrap().to_owned()
}

fn scratch(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("provenance").join(test);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn an_emitted_file_names_the_binary_and_the_input_it_came_from() {
    let binary = sha256(Path::new(env!("CARGO_BIN_EXE_danger")));
    for (file, args) in [("provenance/params.dg", vec!["--functions"]), ("records/slot_record.dg", vec!["--records", "cpp"]), ("records/slot_record.dg", vec!["--records", "rust"])] {
        let input = fixture(file);
        let mut all = vec!["emit", input.to_str().unwrap()];
        all.extend(args);
        let (code, text, err) = run(&all, &[]);
        assert_eq!(code, 0, "{text}{err}");
        let stamp = text.lines().nth(1).unwrap();
        assert!(stamp.starts_with("// Danger "), "{stamp}");
        assert!(stamp.contains(&format!("binary sha256 {binary}")), "{stamp}");
        assert!(stamp.contains(&format!("sha256 {}", sha256(&input))), "{stamp}");
        let (_, digest, _) = run(&["digest", input.to_str().unwrap()], &[]);
        let semantic = digest.split_whitespace().next().unwrap();
        assert!(stamp.ends_with(&format!("; semantic sha256 {semantic}")), "{stamp}\n{digest}");
    }
}

#[test]
fn a_comment_changes_the_bytes_and_not_the_semantic_digest() {
    let dir = scratch("digest");
    let (a, b, c) = (dir.join("a.dg"), dir.join("b.dg"), dir.join("c.dg"));
    std::fs::write(&a, "// v1
const N: u64 = 3;
fn f() -> u64 { N }
").unwrap();
    std::fs::write(&b, "/* v2: the bound */
const N: u64 =
    3; // three

fn f() -> u64 {
    N
}
").unwrap();
    std::fs::write(&c, "const N: u64 = 4;
fn f() -> u64 { N }
").unwrap();
    let (code, text, err) = run(&["digest", a.to_str().unwrap(), b.to_str().unwrap(), c.to_str().unwrap(), "--json"], &[]);
    assert_eq!(code, 0, "{text}{err}");
    let semantic: Vec<&str> = text.split("\"semantic\":\"").skip(1).map(|s| s.split('"').next().unwrap()).collect();
    let bytes: Vec<&str> = text.split("\"bytes\":\"").skip(1).map(|s| s.split('"').next().unwrap()).collect();
    assert_eq!(semantic[0], semantic[1], "{text}");
    assert_ne!(semantic[0], semantic[2], "{text}");
    assert_ne!(bytes[0], bytes[1], "{text}");
    assert_eq!(bytes[0], sha256(&a));
}

#[test]
fn a_param_that_no_constant_can_hold_is_refused_where_it_stands() {
    let dir = scratch("impure");
    for (name, value, word) in [
        ("find", "[1u64, 2].iter().find(|x| **x > 1).copied().unwrap_or(0)", "the method `iter`"),
        ("collect", "(0..3u64).collect::<Vec<u64>>().len() as u64", "the method `collect`"),
        ("plain", "half(4)", "`half`, a function that is not a `const fn`"),
        ("macro", "vec![1u64].len() as u64", "the macro `vec!`"),
    ] {
        let file = dir.join(format!("{name}.dg"));
        std::fs::write(&file, format!("fn half(v: u64) -> u64 {{ v / 2 }}\nparam N: u64 = {value};\nfn f() -> u64 {{ N }}\n")).unwrap();
        let (code, text, err) = run(&["emit", file.to_str().unwrap(), "--functions"], &[]);
        assert_eq!(code, 4, "{name}: {text}{err}");
        assert!(err.contains(&format!("param `N` is built with {word}")), "{name}: {err}");
    }
    // Constant functions, shifts and `len` are what a constant may hold.
    let (code, text, err) = run(&["emit", fixture("provenance/params.dg").to_str().unwrap(), "--functions"], &[]);
    assert_eq!(code, 0, "{text}{err}");
    assert!(text.contains("pub const WIDTH: u64 = twice"), "{text}");
}

#[test]
fn what_a_model_prints_is_never_read_as_an_answer() {
    let file = fixture("provenance/prints.dg");
    let (code, text, err) = run(&["check", file.to_str().unwrap(), "--json"], &[]);
    assert_eq!(code, 1, "{text}{err}");
    assert!(!text.contains("\"vacuous\""), "{text}");
    assert!(text.contains("\"covered\":[],\"uncovered\":[\"goal\"]"), "{text}");
    assert!(!text.contains("\"untriggered\""), "{text}");
    // The checker's stdout, which the report keeps, has none of the printed lines.
    let stdout = text.split("\"stdout\":").nth(1).and_then(|s| s.split("\"stderr\":").next()).unwrap_or("");
    assert!(text.split("\"stderr\":").nth(1).is_some_and(|e| e.contains("written raw")), "{text}");
    assert!(!stdout.contains("RESULT: PASS") && !stdout.contains("fake") && !stdout.contains("`none`") && !stdout.contains("VACUOUS"), "{text}");
    let (code, text, err) = run(&["check", file.to_str().unwrap(), "--verdict"], &[]);
    assert_eq!(code, 1, "{text}{err}");
    assert!(text.starts_with("{\"version\":1,\"verdict\":\"violated\",\"exit_code\":1"), "{text}");
    assert_eq!(text.lines().count(), 1, "{text}");
}

#[test]
fn each_verdict_has_an_exit_code_of_its_own() {
    let file = fixture("vacuity/gates.dg");
    let dir = scratch("verdicts");
    let copy = dir.join("gates.dg");
    std::fs::copy(&file, &copy).unwrap();
    let copy = copy.to_str().unwrap();
    let (code, text, err) = run(&["check", copy, "--spec", "Alloc", "--model", "small", "--verdict"], &[]);
    assert_eq!(code, 0, "{text}{err}");
    assert!(text.contains("\"verdict\":\"pass\""), "{text}");
    let (code, text, err) = run(&["check", copy, "--spec", "Alloc", "--model", "small", "--variant", "no_cas", "--verdict"], &[]);
    assert_eq!(code, 1, "{text}{err}");
    // A proof with no work to spend says so with 6, where without --verdict it exits 3.
    let (code, text, err) = run(&["prove", copy, "--spec", "Alloc", "--fresh", "--verdict"], &[("DANGER_PROVE_WORK", "1")]);
    assert_eq!(code, 6, "{text}{err}");
    assert!(text.contains("\"verdict\":\"work_limit\""), "{text}");
    let (code, text, err) = run(&["check", copy, "--spec", "Alloc", "--verdict", "--gates"], &[]);
    assert_eq!(code, 4, "{text}{err}");
}
