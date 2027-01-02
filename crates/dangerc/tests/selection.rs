//! Every way to run `prove` and `check` keeps the selection it is given: the `--variant`, the `--spec`
//! and the `--model`. `prove --cases`, and a spec that splits, once proved the base program whatever
//! `--variant` said, so a variant that breaks a claim came back proved. Each program here has a
//! selection that breaks a claim, and no flag may prove it or let `check` pass it.

#[path = "support/start.rs"]
mod start;

use std::path::PathBuf;

/// A spec whose variant breaks `small`, one that proves it by cases, and one that only a model breaks.
const SPECS: &str = "param K: u64 = 1;
model big { K = 2; }
variant bad;
spec Life {
    var x: u64 = 0;
    action up() when x < 1 || (bad && x < 2) { x += 1; }
    invariant small: x <= 1;
    lemma pos: x <= 1;
}
spec Split {
    var z: u64 = 0;
    var w: u64 = 0;
    action up() when z < 1 || (bad && z < 2) { z += 1; }
    action flip() when w < 2 split on w in 0..2 { w = 1 - w; }
    invariant small: z <= 1;
    invariant two: w < 2;
}
spec Wide {
    var y: u64 = 0;
    action up() when y < K { y += 1; }
    invariant small: y <= 1;
}
";

/// Processes whose variant loses an update.
const PROCS: &str = "variant torn;
shared c: u8 = 0;
proc w[i in 0..2] {
    if torn { let v = load c; store c = v + 1; } else { fetch c += 1; }
}
invariant total: !(forall p in w { p.done() }) || c == 2;
invariant bounded: c <= 2;
";

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        start::needs_z3();
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("selection-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
        std::fs::write(dir.join("s.dg"), SPECS).unwrap();
        std::fs::write(dir.join("p.dg"), PROCS).unwrap();
        Dir(dir)
    }

    fn run(&self, command: &str, file: &str, args: &[&str]) -> (i32, String) {
        let out = start::prover().current_dir(&self.0).args([command, file]).args(args).arg("--json").output().unwrap();
        (out.status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        for name in ["s.dg", "p.dg", "Cargo.toml", "s.Life.proof", "s.Split.proof", "s.Wide.proof", "p.proof"] {
            let _ = std::fs::remove_file(self.0.join(name));
        }
    }
}

/// The ways to run `prove` on one selection.
const PROVES: [&[&str]; 4] = [&[], &["--fresh"], &["--cases"], &["--fresh", "--cases"]];

/// The ways to run `check` on one selection.
const CHECKS: [&[&str]; 7] = [&[], &["--prove"], &["--explorer", "local"], &["--every-failure"], &["--no-liveness"], &["--max-states", "1000"], &["--fine"]];

/// `prove` with each of `PROVES`, and with `--only claim`, never says `claim` is proved under
/// `selection`, and `check` with each of `CHECKS` breaks it; `base` proves and passes with each.
fn kept(dir: &Dir, file: &str, base: &[&str], selection: &[&str], claim: &str) {
    let only = ["--only", claim];
    let only_cases = [&only[..], &["--cases"]].concat();
    let proves = PROVES.iter().copied().chain([&only[..], &only_cases[..]]).map(<[&str]>::to_vec);
    for flags in proves {
        let skip_cases = file == "p.dg" && flags.contains(&"--cases");
        let (code, text) = dir.run("prove", file, &[base, &flags].concat());
        assert!(skip_cases || code == 0, "prove {file} {base:?} {flags:?} is the proved base\n{text}");
        let (code, text) = dir.run("prove", file, &[selection, &flags].concat());
        assert!(code == 1 || code == 2 || (skip_cases && code == 4), "prove {file} {selection:?} {flags:?} must not prove `{claim}`: exit {code}\n{text}");
        assert!(!text.contains("\"status\":\"settled\""), "prove {file} {selection:?} {flags:?}\n{text}");
    }
    for flags in CHECKS {
        let (code, text) = dir.run("check", file, &[base, flags].concat());
        assert_eq!(code, 0, "check {file} {base:?} {flags:?}\n{text}");
        let (code, text) = dir.run("check", file, &[selection, flags].concat());
        assert_eq!(code, 1, "check {file} {selection:?} {flags:?}\n{text}");
        assert!(text.contains(&format!("\"verdict\":\"violates {claim}\"")), "check {file} {selection:?} {flags:?}\n{text}");
    }
}

#[test]
fn prove_by_cases_keeps_the_variant() {
    let dir = Dir::new("cases");
    kept(&dir, "s.dg", &["--spec", "Life"], &["--spec", "Life", "--variant", "bad"], "small");
    // Plain prove and check agree with the proof by cases: the variant breaks the claim, by a real run.
    let (_, plain) = dir.run("prove", "s.dg", &["--spec", "Life", "--variant", "bad", "--fresh"]);
    assert!(plain.contains("a run reaches a state that violates it"), "{plain}");
}

#[test]
fn a_spec_that_splits_keeps_the_variant() {
    let dir = Dir::new("split");
    kept(&dir, "s.dg", &["--spec", "Split"], &["--spec", "Split", "--variant", "bad"], "small");
}

#[test]
fn prove_and_check_keep_the_model_of_a_spec() {
    let dir = Dir::new("model");
    // `prove` takes every value of `K`, so the base is not proved either; the model's own values are
    // the ones its run uses.
    let (code, text) = dir.run("prove", "s.dg", &["--spec", "Wide", "--model", "big", "--fresh"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("a run reaches a state that violates it") && !text.contains("other values of the params"), "{text}");
    for flags in PROVES {
        let (code, text) = dir.run("prove", "s.dg", &[&["--spec", "Wide", "--model", "big"], flags].concat());
        assert!(code == 1 || code == 2, "{flags:?}: {text}");
    }
    for flags in CHECKS {
        let (code, text) = dir.run("check", "s.dg", &[&["--spec", "Wide"], flags].concat());
        // With `--prove` the base is undecided: the proof covers every `K`, and `K = 4` breaks it.
        assert!(code == 0 || flags == ["--prove"] && code == 2, "check --spec Wide {flags:?}\n{text}");
        let (code, text) = dir.run("check", "s.dg", &[&["--spec", "Wide", "--model", "big"], flags].concat());
        assert_eq!(code, 1, "check --spec Wide --model big {flags:?}\n{text}");
    }
}

#[test]
fn prove_and_check_keep_the_spec() {
    let dir = Dir::new("spec");
    // `Wide` alone breaks `small` under `big`; `Life` and `Split` prove it there.
    for spec in ["Life", "Split"] {
        let (code, text) = dir.run("prove", "s.dg", &["--spec", spec, "--model", "big", "--fresh"]);
        assert_eq!(code, 0, "{spec}: {text}");
        let (code, text) = dir.run("check", "s.dg", &["--spec", spec, "--model", "big", "--prove"]);
        assert_eq!(code, 0, "{spec}: {text}");
    }
    let (code, text) = dir.run("prove", "s.dg", &["--model", "big"]);
    assert_eq!(code, 4, "three specs and none chosen: {text}");
}

#[test]
fn prove_and_check_keep_the_variant_of_processes() {
    let dir = Dir::new("procs");
    kept(&dir, "p.dg", &[], &["--variant", "torn"], "total");
    // A proof saved for the base is not one for the variant.
    let (code, text) = dir.run("prove", "p.dg", &["--variant", "torn", "--check"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("no saved proof for this selection"), "{text}");
}

#[test]
fn a_lemma_proved_without_the_variant_is_not_assumed_with_it() {
    let dir = Dir::new("assume");
    // F6.10: a proof under --only rests on the claims it assumed, so it is not recorded on its
    // own; the record of proved claims fills from the whole file's proof.
    let (code, text) = dir.run("prove", "s.dg", &["--spec", "Life", "--only", "pos", "--fresh"]);
    assert!(code == 2 && text.contains("`pos` is proved only given"), "{text}");
    let (code, text) = dir.run("prove", "s.dg", &["--spec", "Life", "--fresh"]);
    assert_eq!(code, 0, "{text}");
    for cases in [&[][..], &["--cases"]] {
        let (code, text) = dir.run("prove", "s.dg", &[&["--spec", "Life", "--variant", "bad", "--only", "small", "--assume", "pos"], cases].concat());
        assert_eq!(code, 4, "{text}");
        assert!(text.contains("--variant bad` first"), "{text}");
        let (code, text) = dir.run("prove", "s.dg", &[&["--spec", "Life", "--only", "small", "--assume", "pos"], cases].concat());
        assert_eq!(code, 0, "{text}");
    }
}
