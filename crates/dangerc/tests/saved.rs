//! `danger prove` and the file of facts it keeps, through the real command and a real Z3.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

const PETERSON: &str = include_str!("../../../examples/peterson.dg");
const TICKET: &str = "param N: usize = 8;
model { N = 2; }
shared next: u32 = 0;
shared serving: u32 = 0;
proc worker[i in 0..N] {
    loop {
        let mine: u32 = fetch next += 1;
        load serving until |now| now == mine;
        label critical;
        fetch serving += 1;
    }
}
invariant exclusion: forall a in 0..N { forall b in 0..N { a == b || !(worker[a].at(critical) && worker[b].at(critical)) } };
";
const LAG: &str = "shared a: u8 = 0;
shared b: u8 = 0;
proc p { loop { fetch a += 1; label mid; fetch b += 1; } }
invariant lag: b <= a;
";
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
            Command::new("z3")
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success()),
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
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&self.0)
            .args([command, "m.dg"])
            .args(args)
            .output()
            .unwrap();
        (
            out.status.code().unwrap(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            ),
        )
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
    assert!(dir
        .prove(&["--check"], 2)
        .contains("next: danger prove m.dg"));
    assert_eq!(dir.proof(), None);
    let first = dir.prove(&[], 0);
    assert!(
        first.contains("wrote m.proof") && first.contains("  + mutual_exclusion: "),
        "{first}"
    );
    let saved = dir.proof().unwrap();
    assert!(saved.matches("    fact ").count() <= 8, "{saved}");
    assert!(
        !saved.contains("pass") && !saved.contains("true;"),
        "{saved}"
    );
    assert!(dir.prove(&["--check"], 0).contains("m.proof is current"));
    assert!(dir.prove(&[], 0).contains("m.proof is unchanged"));
    assert_eq!(dir.proof().unwrap(), saved);

    let unrelated = PETERSON.replacen("shared", "shared spare: u32 = 7;\nshared", 1);
    dir.write("m.dg", &unrelated);
    assert!(dir.prove(&["--check"], 0).contains("current"));

    let lines: Vec<&str> = saved.lines().collect();
    let cut = lines.iter().rposition(|l| l.contains("fact ")).unwrap();
    let fewer: Vec<&str> = lines
        .iter()
        .enumerate()
        .filter(|(k, _)| *k != cut)
        .map(|(_, l)| *l)
        .collect();
    dir.write("m.proof", &fewer.join("\n"));
    assert!(dir.prove(&["--check"], 2).contains("no longer proves"));
    let extra = saved.replacen("    fact ", "    fact turn == 0;\n    fact ", 1);
    dir.write("m.proof", &extra);
    assert!(dir
        .prove(&["--check"], 2)
        .contains("this fact no longer holds: turn == 0"));
    dir.write("m.proof", &format!("{saved}\nproof gone {{ }}\n"));
    assert!(dir.prove(&["--check"], 2).contains("`gone`"));
    dir.write("m.proof", &saved.replacen("    fact ", "    claim ", 1));
    dir.prove(&["--check"], 2);
}

/// The counters of a ticket lock wrap, and it still excludes for as many processes as they can count.
#[test]
fn a_proof_that_outlives_an_overflow_settles_its_claim() {
    let dir = Dir::new("ticket", TICKET);
    let first = dir.prove(&[], 0);
    assert!(
        first.contains("wrote m.proof")
            && first.contains("every claim is proved")
            && first.contains("where N <= 4294967296"),
        "{first}"
    );
    assert!(!dir.proof().unwrap().contains("given "), "{first}");
    let current = dir.prove(&["--check"], 0);
    assert!(
        current.contains("m.proof is current") && !current.contains("open: "),
        "{current}"
    );
    assert!(dir.prove(&[], 0).contains("m.proof is unchanged"));
}

/// These counters keep their order only up to the first overflow. That leaves the claim open, and the
/// saved proof can be current all the same.
#[test]
fn a_proof_up_to_an_overflow_is_saved_and_settles_nothing() {
    let dir = Dir::new("lag", LAG);
    let first = dir.prove(&[], 2);
    assert!(
        first.contains("wrote m.proof") && first.contains("  + lag: given overflow"),
        "{first}"
    );
    assert!(
        first.contains("open: `lag` is proved given `overflow`")
            && first.contains("next: danger check m.dg --prove"),
        "{first}"
    );
    assert!(!first.contains("every claim is proved"), "{first}");
    let saved = dir.proof().unwrap();
    assert!(
        !saved.contains("hold ") && saved.matches("    fact ").count() <= 12,
        "{saved}"
    );
    assert!(dir.prove(&[], 2).contains("m.proof is unchanged"));
    let current = dir.prove(&["--check"], 0);
    assert!(
        current.contains("m.proof is current") && current.contains("open: `lag`"),
        "{current}"
    );
    let json = dir.prove(&["--check", "--json"], 0);
    for part in [
        "\"status\":\"undecided\"",
        "\"exit_code\":0",
        "\"saved\":\"current\"",
        "\"open\":[{\"claim\":\"lag\",\"given\":[\"overflow\"]",
    ] {
        assert!(json.contains(part), "{part}\n{json}");
    }
    dir.write("m.proof", &saved.replace("    given overflow;\n", ""));
    let silent = dir.prove(&["--check"], 2);
    assert!(
        silent.contains("rests on nothing, and now it rests on `overflow`"),
        "{silent}"
    );
    dir.write(
        "m.proof",
        &saved.replace("given overflow;", "given overflow; given panic;"),
    );
    assert!(dir
        .prove(&["--check"], 2)
        .contains("rests on `overflow` and `panic`, and now it rests on `overflow`"));
    dir.write("m.proof", &saved);
    dir.write(
        "m.dg",
        &format!("{LAG}\ninvariant ahead: a >= b || a < b;\n"),
    );
    assert!(dir.prove(&["--check"], 2).contains("no proof of `ahead`"));
}

#[test]
fn a_check_reads_the_file_and_never_writes_it() {
    let dir = Dir::new("check", TWICE);
    dir.run("check", &["--prove"]);
    assert_eq!(dir.proof(), None);
    dir.prove(&[], 0);
    let (code, text) = dir.run("check", &["--prove"]);
    assert_eq!(code, 0, "{text}");
    assert!(
        !text.contains("m.proof"),
        "a current file needs no word\n{text}"
    );
    let (_, text) = dir.run("check", &["--prove", "--json"]);
    assert!(text.contains("saved helper facts proved again"), "{text}");
    for damage in [
        "proof two { fact n == 0; }",
        "\u{0}\"",
        "proof two { fact forall }",
    ] {
        dir.write("m.proof", damage);
        let (code, text) = dir.run("check", &["--prove"]);
        assert_eq!(code, 0, "{text}");
        assert!(text.contains("m.proof"), "{text}");
        assert_eq!(dir.proof().unwrap(), damage);
    }
    dir.write(
        "m.dg",
        &TWICE
            .replace("n <= 2", "n <= 1")
            .replace("pass", "violates two"),
    );
    dir.write("m.proof", "proof two { fact n <= 1; fact false; }");
    let (code, text) = dir.run("check", &["--prove"]);
    assert_ne!(code, 0, "{text}");
    let broken = dir.prove(&[], 1);
    assert!(
        broken.contains("a run reaches a state that violates it") && broken.contains("p[0]"),
        "{broken}"
    );
}

#[test]
fn a_suggested_fact_gets_one_word_for_an_answer() {
    let dir = Dir::new(
        "try",
        &TWICE
            .replace("n <= 2;", "n != 7;")
            .replace("fetch n += 1;", "loop { fetch n += 2; }")
            .replace("    label up;\n", ""),
    );
    let stuck = dir.prove(&[], 2);
    assert!(
        stuck.contains("next: no simple fact rules the step out") && stuck.contains("--try 'FACT'"),
        "{stuck}"
    );
    let escaped = dir.prove(&["--try", "n != 5"], 2);
    assert!(
        escaped.contains("not_inductive: it may be true")
            && escaped.contains("stuck at the step of"),
        "{escaped}"
    );
    assert!(
        escaped.contains("next: danger prove m.dg --try 'n != 5' --try '"),
        "{escaped}"
    );
    let wrong = dir.prove(&["--try", "n < 4"], 2);
    assert!(
        wrong.contains("false: this run contradicts it") && wrong.contains("n == 4"),
        "{wrong}"
    );
    let idle = dir.prove(&["--try", "n >= 0"], 2);
    assert!(
        idle.contains("insufficient: ") && idle.contains("next: "),
        "{idle}"
    );
    assert!(dir
        .prove(&["--try", "missing == 1"], 2)
        .contains("refused: "));
    assert!(dir.prove(&["--try", "n == "], 4).contains("--try 'n == '"));
    assert_eq!(dir.proof(), None);
    let json = dir.prove(&["--json", "--try", "n % 2 == 0"], 0);
    assert!(
        json.contains("\"result\":\"completes\"")
            && json.contains("\"status\":\"settled\"")
            && json.contains("\"wrote\":\"m.proof\""),
        "{json}"
    );
    assert!(dir.proof().unwrap().contains("fact n % 2 == 0;"));
    let again = dir.prove(&["--try", "n >= 0"], 0);
    assert!(
        again.contains("does not need it") && again.contains("unchanged"),
        "{again}"
    );
    dir.write("m.dg", "param N: u64 = 8;\nmodel { N = 2; }\nshared n: u64 = N;\nproc p { store n = 0; }\ninvariant small: n <= N;\n");
    let far = dir.prove(&["--try", "n < 1000"], 0);
    assert!(
        far.contains("not_confirmed: it may be true") && far.contains("is too large to run"),
        "{far}"
    );
}

#[test]
fn each_selection_of_variants_keeps_its_own_facts() {
    let source = TWICE.replacen("proc", "variant twice;\nproc", 1).replace(
        "    label up;",
        "    if twice { fetch n += 0; }\n    label up;",
    );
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
    let dir = Dir::new(
        "scalar",
        "shared n: u8 = 0;\nproc p[i in 0..2] { fetch n += 2; }\ninvariant even: (n & 1) == 0;\n",
    );
    dir.prove(&["--check"], 0);
    dir.write("m.proof", "proof even { fact n == 0; }");
    dir.prove(&["--check"], 2);
    assert!(dir.prove(&[], 0).contains("removed m.proof"));
    assert_eq!(dir.proof(), None);
    dir.write("m.dg", "shared n: u8 = 0;\nproc p { store n = 1; }\n");
    assert!(dir.prove(&[], 4).contains("no invariant"));
}

const RELAY: &str = "#[derive(Clone, Copy)]
enum Msg { Ask { n: u8 }, Answer { n: u8 } }
proc server daemon mailbox<Msg> {
    loop { receive { Msg::Ask { n } => { send to client: Msg::Answer { n }; } Msg::Answer { .. } => {} } }
}
proc client mailbox<Msg> {
    send to server: Msg::Ask { n: 3 };
    receive { Msg::Answer { .. } => {} Msg::Ask { .. } => {} }
}
invariant same: forall Msg::Answer { n } in sent { n == 3 };
";

#[test]
fn facts_about_messages_are_saved_and_checked_against_the_program() {
    let dir = Dir::new("relay", RELAY);
    let first = dir.prove(&[], 0);
    let saved = dir.proof().unwrap_or_else(|| panic!("{first}"));
    assert!(
        saved.contains("forall Msg::Ask {") && saved.contains(" in sent {"),
        "{saved}"
    );
    assert!(dir.prove(&["--check"], 0).contains("m.proof is current"));
    dir.write(
        "m.proof",
        &saved.replacen(
            "    fact ",
            "    fact sent(Msg::Lost from client to server);\n    fact ",
            1,
        ),
    );
    assert!(dir
        .prove(&["--check"], 2)
        .contains("`Msg` has no variant `Lost`"));
    dir.write("m.proof", &saved.replace("== 3", "== 4"));
    assert!(!dir.prove(&["--check"], 2).contains("is current"));
}

#[test]
fn a_tried_fact_about_messages_needs_a_claim_about_messages() {
    let silent = RELAY.replace("forall Msg::Answer { n } in sent { n == 3 }", "true");
    let dir = Dir::new("tried", &silent);
    let fact = "forall Msg::Ask { n } in sent { n == 3 }";
    let text = dir.prove(&["--try", fact], 3);
    assert!(
        text.contains(&format!("next: state it in the file: lemma NAME: {fact};")),
        "{text}"
    );
    dir.write("m.dg", RELAY);
    let text = dir.prove(&["--try", fact], 0);
    assert!(text.contains("completes"), "{text}");
}

#[test]
fn the_proofs_beside_the_examples_are_current() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let all: Vec<PathBuf> = fs::read_dir(examples)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "proof"))
        .collect();
    assert!(!all.is_empty());
    for proof in all {
        let model = proof.with_extension("dg");
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .arg("prove")
            .arg(&model)
            .arg("--check")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "run `danger prove {}`\n{}",
            model.display(),
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

/// An acceptance the saved proof rests on keeps its lease in the plain tier: the prove tier still
/// has the claim open (the induction steps wrap unbounded arithmetic), so the proof's `given` is
/// what the acceptance is needed for. Without the saved proof the acceptance is stale again.
#[test]
fn an_acceptance_a_saved_proof_cites_lives_in_the_prove_tier() {
    let source = "shared a: u8 = 0;\nshared b: u8 = 0;\nproc p {\n    let mut r: u8 = 0;\n    loop {\n        if r == 2 { break; }\n        fetch a += 1;\n        fetch b += 1;\n        r += 1;\n    }\n}\ninvariant lag: b <= a;\n";
    let dir = Dir::new("lease", &format!("{source}accept overflow: \"the loops are literal-bounded; the induction's wrap steps cannot happen\";\n"));
    dir.prove(&[], 2);
    let saved = dir.proof().unwrap();
    assert!(saved.contains("given overflow;"), "{saved}");

    // The bounded loop's plain search settles every claim, and the saved proof's `given overflow`
    // keeps the acceptance alive for exactly the prove tier: no stale error here.
    let leased = dir.run("check", &["--json"]);
    assert_ne!(
        leased.0, 4,
        "the saved proof must keep the acceptance: {}",
        leased.1
    );
    assert!(
        leased
            .1
            .contains(r#""accepted":"the loops are literal-bounded"#),
        "{}",
        leased.1
    );

    // Without the proof beside the model the same run calls the acceptance stale.
    fs::remove_file(dir.0.join("m.proof")).unwrap();
    let stale = dir.run("check", &["--json"]);
    assert_eq!(stale.0, 4, "{}", stale.1);
    assert!(
        stale.1.contains(r#""stale_acceptances":["overflow"]"#),
        "{}",
        stale.1
    );
}
