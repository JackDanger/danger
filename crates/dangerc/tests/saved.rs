//! `danger prove` and the file of facts it keeps, through the real command and a real Z3.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const PETERSON: &str = include_str!("../../../examples/peterson.dg");
const TWICE: &str = "shared n: u32 = 0;
proc p[i in 0..2] {
    fetch n += 1;
    label up;
}
invariant two: n <= 2;
expect [] => pass;
";

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str, source: &str) -> Dir {
        assert!(
            Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
            "install z3 and put it on PATH: without it this test checks nothing"
        );
        let dir = std::env::temp_dir().join(format!("danger-saved-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("m.dg"), source).unwrap();
        fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
        Dir(dir)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn proof(&self) -> Option<String> {
        fs::read_to_string(self.0.join("m.proof")).ok()
    }

    fn run(&self, command: &str, args: &[&str]) -> (i32, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&self.0).args([command, "m.dg"]).args(args).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    }

    fn prove(&self, args: &[&str], code: i32) -> String {
        let (got, text) = self.run("prove", args);
        assert_eq!(got, code, "danger prove {args:?}\n{text}");
        text
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        for name in ["m.dg", "m.proof", "Cargo.toml"] {
            let _ = fs::remove_file(self.0.join(name));
        }
        let _ = fs::remove_dir(&self.0);
    }
}

#[test]
fn a_proof_is_saved_rechecked_and_kept_current() {
    let dir = Dir::new("peterson", PETERSON);
    assert!(dir.prove(&["--check"], 2).contains("next: danger prove m.dg"));
    assert_eq!(dir.proof(), None);
    let first = dir.prove(&[], 0);
    assert!(first.contains("wrote m.proof") && first.contains("  + mutual_exclusion: "), "{first}");
    let saved = dir.proof().unwrap();
    assert!(saved.matches("    fact ").count() <= 8, "{saved}");
    assert!(!saved.contains("pass") && !saved.contains("true;"), "{saved}");
    assert!(dir.prove(&["--check"], 0).contains("m.proof is current"));
    assert!(dir.prove(&[], 0).contains("m.proof is unchanged"));
    assert_eq!(dir.proof().unwrap(), saved);

    let unrelated = PETERSON.replacen("shared", "shared spare: u32 = 7;\nshared", 1);
    dir.write("m.dg", &unrelated);
    assert!(dir.prove(&["--check"], 0).contains("current"));

    let lines: Vec<&str> = saved.lines().collect();
    let cut = lines.iter().rposition(|l| l.contains("fact ")).unwrap();
    let fewer: Vec<&str> = lines.iter().enumerate().filter(|(k, _)| *k != cut).map(|(_, l)| *l).collect();
    dir.write("m.proof", &fewer.join("\n"));
    assert!(dir.prove(&["--check"], 2).contains("no longer proves"));
    let extra = saved.replacen("    fact ", "    fact turn == 0;\n    fact ", 1);
    dir.write("m.proof", &extra);
    assert!(dir.prove(&["--check"], 2).contains("this fact no longer holds: turn == 0"));
    dir.write("m.proof", &format!("{saved}\nproof gone {{ }}\n"));
    assert!(dir.prove(&["--check"], 2).contains("`gone`"));
    dir.write("m.proof", &saved.replacen("    fact ", "    claim ", 1));
    dir.prove(&["--check"], 2);
}

#[test]
fn a_check_reads_the_file_and_never_writes_it() {
    let dir = Dir::new("check", TWICE);
    dir.run("check", &["--prove"]);
    assert_eq!(dir.proof(), None);
    dir.prove(&[], 0);
    let (code, text) = dir.run("check", &["--prove"]);
    assert_eq!(code, 0, "{text}");
    assert!(!text.contains("m.proof"), "a current file needs no word\n{text}");
    let (_, text) = dir.run("check", &["--prove", "--json"]);
    assert!(text.contains("saved helper facts proved again"), "{text}");
    for damage in ["proof two { fact n == 0; }", "\u{0}\"", "proof two { fact forall }"] {
        dir.write("m.proof", damage);
        let (code, text) = dir.run("check", &["--prove"]);
        assert_eq!(code, 0, "{text}");
        assert!(text.contains("m.proof"), "{text}");
        assert_eq!(dir.proof().unwrap(), damage);
    }
    dir.write("m.dg", &TWICE.replace("n <= 2", "n <= 1").replace("pass", "violates two"));
    dir.write("m.proof", "proof two { fact n <= 1; fact false; }");
    let (code, text) = dir.run("check", &["--prove"]);
    assert_ne!(code, 0, "{text}");
    let broken = dir.prove(&[], 1);
    assert!(broken.contains("a run reaches a state that violates it") && broken.contains("p[0]"), "{broken}");
}

#[test]
fn a_suggested_fact_gets_one_of_five_answers() {
    let dir = Dir::new("try", &TWICE.replace("n <= 2;", "n != 7;").replace("fetch n += 1;", "loop { fetch n += 2; }").replace("    label up;\n", ""));
    let stuck = dir.prove(&[], 2);
    let line = stuck.lines().find(|l| l.contains("danger prove m.dg --try '")).unwrap();
    let offered = line.split_once("--try '").unwrap().1.trim_end_matches('\'');
    let offered = dir.prove(&["--try", offered], 2);
    assert!(offered.contains("not_inductive: it may be true") && offered.contains("stuck at the step of"), "{offered}");
    let wrong = dir.prove(&["--try", "n < 4"], 2);
    assert!(wrong.contains("false: this run contradicts it") && wrong.contains("n == 4"), "{wrong}");
    let idle = dir.prove(&["--try", "n >= 0"], 2);
    assert!(idle.contains("insufficient: ") && idle.contains("next: "), "{idle}");
    assert!(dir.prove(&["--try", "missing == 1"], 2).contains("refused: "));
    assert!(dir.prove(&["--try", "n == "], 4).contains("--try 'n == '"));
    assert_eq!(dir.proof(), None);
    let json = dir.prove(&["--json", "--try", "n % 2 == 0"], 0);
    assert!(json.contains("\"result\":\"completes\"") && json.contains("\"status\":\"settled\"") && json.contains("\"wrote\":\"m.proof\""), "{json}");
    assert!(dir.proof().unwrap().contains("fact n % 2 == 0;"));
    let again = dir.prove(&["--try", "n >= 0"], 0);
    assert!(again.contains("does not need it") && again.contains("unchanged"), "{again}");
}

#[test]
fn each_selection_of_variants_keeps_its_own_facts() {
    let source = TWICE.replacen("proc", "variant twice;\nproc", 1).replace("    label up;", "    if twice { fetch n += 0; }\n    label up;");
    let dir = Dir::new("variants", &source);
    dir.prove(&["--variant", "twice"], 0);
    assert!(dir.proof().unwrap().contains("proof [twice] two {"));
    dir.prove(&["--check"], 2);
    dir.prove(&[], 0);
    dir.prove(&["--check"], 0);
    dir.prove(&["--check", "--variant", "twice"], 0);
    dir.prove(&["--variant", "nothing"], 4);
}

#[test]
fn a_proof_without_helper_facts_needs_no_file() {
    let dir = Dir::new("scalar", "shared n: u8 = 0;\nproc p[i in 0..2] { fetch n += 2; }\ninvariant even: (n & 1) == 0;\n");
    dir.prove(&["--check"], 0);
    dir.write("m.proof", "proof even { fact n == 0; }");
    dir.prove(&["--check"], 2);
    assert!(dir.prove(&[], 0).contains("removed m.proof"));
    assert_eq!(dir.proof(), None);
    dir.write("m.dg", "shared n: u8 = 0;\nproc p { store n = 1; }\n");
    assert!(dir.prove(&[], 4).contains("no invariant"));
}

#[test]
fn the_proofs_beside_the_examples_are_current() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let all: Vec<PathBuf> = fs::read_dir(examples).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "proof")).collect();
    assert!(!all.is_empty());
    for proof in all {
        let model = proof.with_extension("dg");
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).arg("prove").arg(&model).arg("--check").output().unwrap();
        assert!(out.status.success(), "run `danger prove {}`\n{}", model.display(), String::from_utf8_lossy(&out.stdout));
    }
}
