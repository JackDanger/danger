//! `danger prove` and the file of facts it keeps, through the real command and a real Z3.

#[path = "support/start.rs"]
mod start;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
#[cfg(target_os = "linux")]
use std::process::Command;
use std::sync::{Mutex, OnceLock, PoisonError};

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
/// No search finds that bit 1 of `n` stays clear: the counter steps by 4 and sets bit 0, so its gcd is 1.
fn clear_bit() -> String {
    "shared n: i32 = 0;
proc p[i in 0..2] {
    loop {
        fetch n += 4;
    }
}
proc r {
    loop {
        fetch n |= 1;
    }
}
invariant two: n != 15;
expect [] => pass;
"
    .into()
}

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
        start::needs_z3();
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
        let out = start::prover().current_dir(&self.0).args([command, "m.dg"]).args(args).output().unwrap();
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
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_proof_is_saved_rechecked_and_kept_current() {
    let dir = Dir::new("peterson", PETERSON);
    assert!(dir.prove(&["--check"], 2).contains("next: danger prove m.dg"));
    assert_eq!(dir.proof(), None);
    let first = dir.prove(&[], 0);
    assert!(first.contains("wrote m.proof") && first.contains("  + mutual_exclusion: "), "{first}");
    assert!(first.contains("`no_starvation`: proved for runs of every length\n"), "an answer for one size stands for every size: {first}");
    let saved = dir.proof().unwrap();
    assert!(saved.matches("    fact ").count() <= 5 && saved.contains("fact forall a in 0..2 { ") && !saved.contains("worker[0]"), "{saved}");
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

/// A proof that is repeated writes its answer again, so the time of that file says which it was.
#[test]
fn an_answer_is_given_again_only_while_nothing_that_it_rests_on_changed() {
    let dir = Dir::new("settled", TICKET);
    let run = |args: &[&str]| {
        let out = start::prover().env("DANGER_TARGET_DIR", dir.0.join("target")).current_dir(&dir.0).args(["prove", "m.dg"]).args(args).output().unwrap();
        (out.status.code().unwrap(), String::from_utf8(out.stdout).unwrap())
    };
    let kept = |dir: &Dir| -> Vec<(PathBuf, std::time::SystemTime)> {
        let all = fs::read_dir(dir.0.join("target/settled")).into_iter().flatten().flatten();
        let mut all: Vec<_> = all.map(|f| (f.path(), f.metadata().unwrap().modified().unwrap())).collect();
        all.sort();
        all
    };
    let again = |args: &[&str]| {
        let before = (run(args), kept(&dir));
        let after = (run(args), kept(&dir));
        (before.0 == after.0, before.1 == after.1, after.0)
    };
    assert_eq!(run(&[]).0, 0);
    assert!(kept(&dir).is_empty(), "the first answer says that it wrote the file");
    let mut kinds = 0;
    for args in [&[][..], &["--check"], &["--json"]] {
        let (same, given, said) = again(args);
        assert!(same && given && said.0 == 0, "{args:?} {said:?}");
        kinds += 1;
        assert_eq!(kept(&dir).len(), kinds, "{args:?} {said:?}");
    }
    let (same, given, said) = again(&["--fresh"]);
    assert!(same && given && said.0 == 0 && kept(&dir).len() == 3, "--fresh neither keeps an answer nor takes one: {said:?}");

    let (file, time) = kept(&dir).into_iter().find(|(f, _)| fs::read_to_string(f).unwrap().contains("is current")).unwrap();
    let whole = fs::read_to_string(&file).unwrap();
    fs::write(&file, whole.replace("is current", "is perfect")).unwrap();
    let said = run(&["--check"]);
    assert!(said.0 == 0 && said.1.contains("is current") && fs::metadata(&file).unwrap().modified().unwrap() != time, "{said:?}");

    let proof = dir.proof().unwrap();
    let less: String = proof.lines().filter(|l| !l.contains("forall")).map(|l| format!("{l}\n")).collect();
    assert_ne!(proof, less);
    dir.write("m.proof", &less);
    assert_eq!(run(&["--check"]).0, 2, "a fact is missing");
    dir.write("m.proof", &proof);
    assert_eq!(run(&["--check"]).0, 0);

    dir.write("m.dg", &TICKET.replace("until |now| now == mine", "until |now| now <= mine"));
    let broken = run(&["--check"]);
    assert!(broken.0 != 0 && !broken.1.contains("is current"), "{broken:?}");
    assert_ne!(run(&[]).0, 0);
}

#[cfg(unix)]
#[test]
fn a_settled_answer_is_reused_without_external_z3() {
    let dir = Dir::new("again", "shared n: u32 = 0;\nproc p { store n = 1; store n = 2; }\ninvariant two: n <= 2;\naccept break_two: \"only audit reads this\";\n");
    let run = || {
        let out = start::danger().env("PATH", "").env("DANGER_TARGET_DIR", dir.0.join("target")).current_dir(&dir.0).args(["prove", "m.dg"]).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let kept = || fs::read_dir(dir.0.join("target/settled")).into_iter().flatten().count();
    let (first, second) = (run(), run());
    assert!(first == second && first.0 == 0 && kept() == 1 && dir.proof().is_none(), "{first:?} {second:?}");
}

#[test]
fn a_saved_proof_names_the_solver_that_checked_it() {
    let dir = Dir::new("solver", &clear_bit());
    dir.prove(&["--try", "(n & 2) == 0"], 0);
    let saved = dir.proof().unwrap();
    let line = saved.lines().find(|l| l.starts_with("solver \"z3 ")).unwrap_or_else(|| panic!("{saved}")).to_owned();
    assert!(!dir.prove(&["--check"], 0).contains("was checked with"), "{saved}");
    dir.write("m.proof", &saved.replace(&line, "solver \"z3 4.8.0\";"));
    let other = dir.prove(&["--check"], 0);
    assert!(other.contains("m.proof was checked with `z3 4.8.0`, and this run uses z3 "), "{other}");
    assert!(dir.prove(&["--check", "--json"], 0).contains("m.proof was checked with `z3 4.8.0`"));
    dir.prove(&[], 0);
    assert_eq!(dir.proof().unwrap(), saved);
    dir.write("m.proof", &saved.replace(&format!("{line}\n"), ""));
    assert!(!dir.prove(&["--check"], 0).contains("was checked with"), "a file that names no solver is as good as before");
}

/// The prover answers for one `property` of this file, and has no proof of what goes on for ever.
#[test]
fn a_proof_names_the_claims_that_it_never_looked_at() {
    let dir = Dir::new("others", &format!("{PETERSON}\nproperty still: eventually always turn == 0;\n"));
    for text in [dir.prove(&[], 0), dir.prove(&["--check"], 0)] {
        assert!(text.contains("not settled here: `still`") && text.contains("`no_starvation`: proved") && !text.contains("every claim"), "{text}");
    }
    let first = dir.prove(&[], 0);
    assert!(first.contains("every invariant is proved") && first.contains("next: danger check m.dg --prove"), "{first}");
    for form in ["--json", "--brief"] {
        let json = dir.prove(&[form], 0);
        assert!(json.contains("\"not_checked\":[\"still\""), "{json}");
    }
}

/// No claim names the array, which is too long to be taken apart into its elements.
#[test]
fn a_long_array_of_a_process_is_read_off_the_runs() {
    for (ty, value, other) in [("u8", "0", "1"), ("i32", "-3", "3"), ("bool", "true", "false")] {
        let source = |last: &str| format!("shared a: {ty} = {value};\nproc p {{\n    let mut s: [{ty}; 20] = [{value}; 20];\n    store a = s[1];\n    s[7] = {last};\n    store a = s[7];\n}}\ninvariant same: a == {value};\n");
        let dir = Dir::new(&format!("long-{ty}"), &source(value));
        dir.prove(&[], 0);
        dir.prove(&["--check"], 0);
        Dir::new(&format!("long-{ty}-other"), &source(other)).prove(&[], 1);
    }
    let filled = |first: &str| {
        format!(
            "param N: usize = 4;\nmodel {{ constraint N <= 6; }}\nshared a: u32 = 1;\nproc p[w in 0..2] {{\n    let mut s: [u32; N] = [0; N];\n    let mut i: usize = {first};\n    \
             loop {{ if i >= N {{ break; }} s[i] = 1; i += 1; store a = 1; }}\n    let mut k: usize = 0;\n    loop {{ if k == N {{ break; }} store a = s[k]; k += 1; }}\n}}\ninvariant one: a == 1;\n"
        )
    };
    let dir = Dir::new("filled", &filled("0"));
    let text = dir.prove(&[], 0);
    assert!(text.contains(".s[c] == 1"), "{text}");
    dir.prove(&["--check"], 0);
    Dir::new("half-filled", &filled("1")).prove(&[], 1);
}

/// An `unordered` mailbox does not say who sent a message, so a claim cannot ask. A fact can.
#[test]
fn a_fact_says_who_sent_a_message_that_waits() {
    for kind in ["", "(unordered)"] {
        let source = format!(
            "enum M {{ A }}\nshared turn: u64 = 0;\nproc q[w in 0..2] {{\n    send to sink: M::A;\n    store turn = 1;\n}}\n\
             proc sink mailbox<M>{kind} {{\n    loop {{ receive {{ M::A => {{}} }} }}\n}}\ninvariant few: waiting(M::A to sink) <= 2;\n"
        );
        let dir = Dir::new(if kind.is_empty() { "sender" } else { "sender-unordered" }, &source);
        let text = dir.prove(&[], 0);
        let says = |i: &str| text.contains(&format!("waiting(M::A from q[{i}] to sink) == 0"));
        assert!(says("a") || says("b"), "{text}");
        dir.prove(&["--check"], 0);
        let claimed = source.replace("waiting(M::A to sink) <= 2", "forall w in 0..2 { waiting(M::A from q[w] to sink) <= 1 }");
        let (code, text) = Dir::new("sender-claimed", &claimed).run("prove", &[]);
        assert_eq!(code == 0, kind.is_empty(), "{text}");
        assert!(kind.is_empty() || text.contains("cannot ask who sent a message"), "{text}");
    }
}

/// The claim holds even where arithmetic wraps, and the fact only as long as none does.
#[test]
fn a_fact_that_the_proof_leaves_out_says_how_far_it_holds() {
    let source = "shared x: u8 = 0;\nshared y: u8 = 1;\nproc p[i in 0..2] {\n    fetch y -= 1;\n    let mut v: u8 = load x;\n}\ninvariant claim: x <= y;\n";
    let text = Dir::new("reach", source).run("prove", &["--try", "y < 2"]).1;
    let claim = text.lines().find(|l| l.contains("`claim`: proved for runs of every length")).expect(&text);
    assert!(!claim.contains("up to the first"), "{text}");
    assert!(text.contains("it holds in every run, up to the first integer overflow, which it does not rule out at line 4"), "{text}");
}

/// The model only bounds a count that reads shared state, so a run in which it is some number within
/// those bounds is none that the program has.
#[test]
fn a_true_fact_about_a_count_is_never_answered_with_a_made_up_run() {
    let source = "param N: usize = 3;\naux right: [bool; N] = [false; N];\nshared no: usize = 0;\n\
        proc voter[i in 0..N] {\n    fetch no += 1; aux { right[i] = true; }\n    label voted;\n}\ninvariant ok: no * no != 7 || no == 0;\n";
    let dir = Dir::new("made-up", source);
    let args = ["prove", "m.dg", "--try", "no * no == (0..N).filter(|i| right[*i]).count() * no"];
    let out = start::prover().current_dir(&dir.0).env("DANGER_PROVE_WORK", "1000000").args(args).output().unwrap();
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(text.contains("--try '") && !text.contains("refused: "), "{text}");
    assert!(!text.contains("a run that contradicts it") && !text.contains("a run breaks it"), "{text}");
}

/// Both solvers have to say the same of every question. A script stands in for the other one.
#[cfg(unix)]
#[test]
fn a_second_solver_has_to_agree_with_every_step() {
    use std::os::unix::fs::PermissionsExt as _;
    let dir = Dir::new("second", TWICE);
    dir.prove(&[], 0);
    let other = dir.0.join("Cargo.lock");
    let says = |answer: &str| {
        let script = format!("#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'This is cvc5 version 9.9'; exit; fi\ncat > /dev/null\necho {answer}\n");
        fs::write(&other, script).unwrap();
        fs::set_permissions(&other, fs::Permissions::from_mode(0o755)).unwrap();
        dir.run("prove", &["--check", "--solver", other.to_str().unwrap()])
    };
    let (code, text) = says("unsat");
    assert!(code == 0 && text.contains("cvc5 9.9 agrees with z3") && text.contains("m.proof is current"), "{text}");
    let (code, text) = says("sat");
    assert!(code == 2 && text.contains("cvc5 9.9 contradicts z3") && text.contains("does not count"), "{text}");
    let (code, text) = says("unknown");
    assert!(code == 2 && text.contains("does not confirm") && text.contains("it answers unknown"), "{text}");
    fs::remove_file(&other).unwrap();
    let (code, text) = dir.run("prove", &["--check", "--solver", other.to_str().unwrap()]);
    assert!(code == 4 && text.contains(&format!("--solver {}", other.display())), "{text}");
    let (code, text) = dir.run("prove", &["--solver", "cvc5"]);
    assert!(code == 4 && text.contains("goes with --check"), "{text}");
}

/// The search counts processes at more places than the facts it saves name, and those have to do alone.
#[test]
fn a_proof_that_counts_processes_is_current_once_saved() {
    let crowd = "param N: usize = 4;\nmodel { N = 2; }\nshared inside: u64 = 0;\nproc p[i in 0..N] { loop { fetch inside += 1; label cs; fetch inside -= 1; } }\ninvariant few: inside <= N as u64;\n";
    let dir = Dir::new("crowd", crowd);
    assert!(dir.prove(&[], 0).contains("wrote m.proof"));
    assert!(dir.prove(&["--check"], 0).contains("m.proof is current"));
}

/// No search finds `(n & 2) == 0` for this program, so only what the file says can complete the proof.
#[test]
fn a_search_starts_from_the_saved_facts_that_still_hold() {
    let src = clear_bit();
    let dir = Dir::new("seeded", &src);
    dir.prove(&["--fresh"], 2);
    dir.write("m.proof", "proof two { fact n < 4; fact (n & 2) == 0; fact n != 6; fact gone == 1; }");
    let kept = dir.prove(&[], 0);
    assert!(kept.contains("every invariant is proved"), "{kept}");
    let saved = dir.proof().unwrap();
    assert!(saved.contains("fact (n & 2) == 0;") && saved.matches("    fact ").count() == 1, "{saved}");
    dir.write("m.dg", &format!("shared other: u8 = 0;\nproc q {{ store other = 1; }}\n{}", src.replace("expect", "invariant low: other <= 1;\nexpect")));
    assert!(dir.prove(&[], 0).contains("every invariant is proved"));
}

#[test]
fn the_end_of_the_json_names_each_claim_that_is_not_proved() {
    let dir = Dir::new("end", "shared n: i32 = 0;\nshared m: u8 = 0;\nproc p[i in 0..2] { loop { if i == 0 { fetch n += 4; } else { fetch n |= 1; } store m = 1; } }\ninvariant seven: n != 7;\ninvariant eleven: n != 11;\ninvariant fine: m <= 1;\n");
    let json = dir.prove(&["--json"], 2);
    let end = json.lines().next().unwrap().split("\"unproved\":").nth(1).unwrap_or_else(|| panic!("{json}"));
    assert!(end.contains("{\"claim\":\"seven\",\"reason\":\"") && end.contains("{\"claim\":\"eleven\",\"reason\":\"") && !end.contains("\"fine\""), "{end}");
    assert!(end.len() < 1500 && end.ends_with("]}"), "{end}");
}

/// The counters of a ticket lock wrap, and it still excludes for as many processes as they can count.
#[test]
fn a_proof_that_outlives_an_overflow_settles_its_claim() {
    let dir = Dir::new("ticket", TICKET);
    let first = dir.prove(&[], 0);
    assert!(first.contains("wrote m.proof") && first.contains("every invariant is proved") && first.contains("where N <= 4294967296"), "{first}");
    assert!(!dir.proof().unwrap().contains("given "), "{first}");
    let current = dir.prove(&["--check"], 0);
    assert!(current.contains("m.proof is current") && !current.contains("open: "), "{current}");
    assert!(dir.prove(&[], 0).contains("m.proof is unchanged"));
}

/// These counters keep their order only up to the first overflow. That leaves the claim open, and the
/// saved proof can be current all the same.
#[test]
fn a_proof_up_to_an_overflow_is_saved_and_settles_nothing() {
    let dir = Dir::new("lag", LAG);
    let first = dir.prove(&[], 2);
    assert!(first.contains("wrote m.proof") && first.contains("  + lag: given overflow"), "{first}");
    assert!(first.contains("open: `lag` is proved given `overflow`") && first.contains("next: danger check m.dg --prove"), "{first}");
    assert!(!first.contains("every invariant is proved"), "{first}");
    let saved = dir.proof().unwrap();
    assert!(!saved.contains("hold ") && saved.matches("    fact ").count() <= 12, "{saved}");
    assert!(dir.prove(&[], 2).contains("m.proof is unchanged"));
    let current = dir.prove(&["--check"], 0);
    assert!(current.contains("m.proof is current") && current.contains("open: `lag`"), "{current}");
    let json = dir.prove(&["--check", "--json"], 0);
    for part in ["\"status\":\"undecided\"", "\"exit_code\":0", "\"saved\":\"current\"", "\"open\":[{\"claim\":\"lag\",\"given\":[\"overflow\"]"] {
        assert!(json.contains(part), "{part}\n{json}");
    }
    dir.write("m.proof", &saved.replace("    given overflow;\n", ""));
    let silent = dir.prove(&["--check"], 2);
    assert!(silent.contains("rests on nothing, and now it rests on `overflow`"), "{silent}");
    dir.write("m.proof", &saved.replace("given overflow;", "given overflow; given panic;"));
    assert!(dir.prove(&["--check"], 2).contains("rests on `overflow` and `panic`, and now it rests on `overflow`"));
    dir.write("m.proof", &saved);
    dir.write("m.dg", &format!("{LAG}\ninvariant ahead: a >= b || a < b;\n"));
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
fn a_suggested_fact_gets_one_word_for_an_answer() {
    let dir = Dir::new("try", &clear_bit());
    let stuck = dir.prove(&[], 2);
    assert!(stuck.contains("next: no simple fact rules the step out") && stuck.contains("--try 'FACT'"), "{stuck}");
    let escaped = dir.prove(&["--try", "n != 11"], 2);
    assert!(escaped.contains("not_inductive: it may be true") && escaped.contains("stuck at the step of"), "{escaped}");
    assert!(escaped.contains("next: danger prove m.dg --try 'n != 11' --try '"), "{escaped}");
    let wrong = dir.prove(&["--try", "n < 4"], 2);
    assert!(wrong.contains("false: this run contradicts it") && wrong.contains("n == 4"), "{wrong}");
    let placed = dir.prove(&["--try", "!p[1].at(\"fetch n += 4\") || n < 4"], 2);
    assert!(placed.contains("false: this run contradicts it"), "{placed}");
    let idle = dir.prove(&["--try", "n >= 0"], 2);
    assert!(idle.contains("insufficient: ") && idle.contains("next: "), "{idle}");
    assert!(dir.prove(&["--try", "missing == 1"], 2).contains("refused: "));
    assert!(dir.prove(&["--try", "n == "], 4).contains("--try 'n == '"));
    assert_eq!(dir.proof(), None);
    let json = dir.prove(&["--json", "--try", "(n & 2) == 0"], 0);
    assert!(json.contains("\"result\":\"completes\"") && json.contains("\"status\":\"settled\"") && json.contains("\"wrote\":\"m.proof\""), "{json}");
    assert!(dir.proof().unwrap().contains("fact (n & 2) == 0;"));
    let again = dir.prove(&["--try", "n >= 0"], 0);
    assert!(again.contains("does not need it") && again.contains("unchanged"), "{again}");
    dir.write("m.dg", "param N: u64 = 8;\nmodel { N = 2; }\nshared n: u64 = N;\nproc p { store n = 0; }\ninvariant small: n <= N;\n");
    let far = dir.prove(&["--try", "n < 1000"], 0);
    assert!(far.contains("not_confirmed: it may be true") && far.contains("is too large to run"), "{far}");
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
    assert!(saved.contains("forall Msg::Ask {") && saved.contains(" in sent {"), "{saved}");
    assert!(dir.prove(&["--check"], 0).contains("m.proof is current"));
    dir.write("m.proof", &saved.replacen("    fact ", "    fact sent(Msg::Lost from client to server);\n    fact ", 1));
    assert!(dir.prove(&["--check"], 2).contains("`Msg` has no variant `Lost`"));
    dir.write("m.proof", &saved.replace("== 3", "== 4"));
    assert!(!dir.prove(&["--check"], 2).contains("is current"));
}

/// No claim asks what `t` is or what is sent, and a `send` joins the step around it where nobody asks.
const UNASKED: &str = "#[derive(Clone, Copy)]
enum Msg { Ping { n: u64 }, Pong { n: u64 } }
shared x: u64 = 0;
proc a {
    let mut t: u64 = 0;
    t = 3;
    send to b: Msg::Ping { n: 1 };
    t = 0;
    send to b: Msg::Pong { n: 1 };
    store x = 1;
}
proc b mailbox<Msg> { receive { _ => {} } receive { _ => {} } }
invariant small: x <= 1;
";

#[test]
fn a_tried_fact_is_judged_in_the_moments_that_no_claim_asks_about() {
    let dir = Dir::new("tried", UNASKED);
    for fact in ["a.t != 3", "!sent(Msg::Ping { n: 1 } to b) || sent(Msg::Pong { n: 1 } to b)"] {
        let (_, text) = dir.run("prove", &["--try", fact]);
        assert!(["  false:", "  not_inductive:"].iter().any(|r| text.contains(r)) && !text.contains("holds in every run"), "{fact}: {text}");
        dir.write("m.dg", &format!("{UNASKED}invariant never: {fact};\n"));
        let (code, text) = dir.run("check", &[]);
        assert!(code == 1 && text.contains("INVARIANT VIOLATED: `never`"), "{fact}: {text}");
        dir.write("m.dg", UNASKED);
    }
    for fact in ["a.t <= 3", "forall Msg::Ping { n } in sent { n == 1 }"] {
        let text = dir.prove(&["--try", fact], 0);
        assert!(text.contains("  holds: it holds in every run"), "{fact}: {text}");
        dir.prove(&["--check"], 0);
    }
}

#[test]
fn a_cover_is_reached_in_a_moment_that_no_claim_asks_about() {
    let dir = Dir::new("covered", &format!("{UNASKED}cover three: a.t == 3;\ncover never: a.t == 4;\n"));
    let (_, text) = dir.run("check", &[]);
    assert!(text.contains("UNCOVERED: never") && !text.contains("UNCOVERED: three"), "{text}");
}

#[test]
fn the_proofs_beside_the_examples_are_current() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut all: Vec<PathBuf> = fs::read_dir(examples).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "proof")).collect();
    assert!(!all.is_empty());
    // Deterministic largest-first order (model + proof bytes) so slow proofs start immediately and shards stay balanced.
    let weight = |p: &PathBuf| -> u64 {
        let ps = p.metadata().map_or(0, |m| m.len());
        let direct = p.with_extension("dg");
        let dg = if direct.is_file() {
            direct
        } else {
            let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
            let base = stem.split_once('.').map_or(stem, |(b, _)| b);
            p.with_file_name(format!("{base}.dg"))
        };
        ps + dg.metadata().map_or(0, |m| m.len())
    };
    all.sort_by(|a, b| weight(b).cmp(&weight(a)).then_with(|| a.file_name().cmp(&b.file_name())));
    if let Ok(shard) = std::env::var("DANGER_SAVED_EXAMPLES_SHARD") {
        if let Some((idx, total)) = shard.split_once('/').and_then(|(i, t)| Some((i.parse::<usize>().ok()?, t.parse::<usize>().ok()?))) {
            assert!(total > 0 && idx < total, "invalid DANGER_SAVED_EXAMPLES_SHARD={shard}");
            all = all.into_iter().enumerate().filter(|(i, _)| i % total == idx).map(|(_, p)| p).collect();
        }
    }
    if all.is_empty() {
        return;
    }
    let next = AtomicUsize::new(0);
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(4).min(all.len()));
    let failures: Vec<String> = std::thread::scope(|s| {
        let jobs: Vec<_> = (0..workers)
            .map(|_| {
                s.spawn(|| {
                    let mut bad = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= all.len() {
                            return bad;
                        }
                        let mut model = all[i].with_extension("dg");
                        let mut spec = None;
                        if !model.exists() {
                            if let Some((base, spec_name)) = all[i].file_stem().and_then(|s| s.to_str()).and_then(|s| s.rsplit_once('.')) {
                                let candidate = all[i].with_file_name(format!("{base}.dg"));
                                if candidate.exists() {
                                    model = candidate;
                                    spec = Some(spec_name.to_owned());
                                }
                            }
                        }
                        let own;
                        let check = if let Some(ref spec_name) = spec {
                            let out = start::prover().arg("prove").arg(&model).args(["--spec", spec_name, "--check"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
                            own = Check::of(&out);
                            &own
                        } else {
                            check_of(model.file_stem().and_then(|s| s.to_str()).unwrap(), Trail::Kept)
                        };
                        // A file says `open` of an answer that no search finds, so no check looks for it.
                        let searches = check.trace.lines().any(|l| l.contains("attempt at an answer") && l.contains("spent its work limit"));
                        if check.code != Some(0) || searches {
                            let spec_flag = spec.as_deref().map_or(String::new(), |s| format!(" --spec {s}"));
                            bad.push(format!("run `danger prove {}{spec_flag}`\n{}", model.display(), check.said));
                        }
                    }
                })
            })
            .collect();
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect()
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// What is not proved with every size held and up to an overflow is not tried with less.
#[test]
fn a_search_does_not_ask_for_more_where_less_failed() {
    let source = fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/gzippy_ring.dg")).unwrap();
    let broken = source.replace("if idx >= BLOCKS { break; }", "if idx >= BLOCKS - 1 { break; }");
    assert_ne!(broken, source);
    let dir = Dir::new("less-failed", &broken);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_PROVE_WORK", "25000000").env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let tried = |start: &str| -> Vec<String> { trace.lines().filter_map(|l| Some(l.strip_prefix("danger prove: ")?.strip_prefix(start)?.split(": ").next()?.to_owned())).collect() };
    // Two attempts run at once, and the first to end decides whether the same is asked again with other facts.
    let answers = BTreeSet::from([", overflow Excluded", " with BLOCKS and SLOTS and WORKERS held, overflow Excluded"].map(String::from));
    assert_eq!(BTreeSet::from_iter(tried("attempt at an answer")), answers, "{trace}");
    let further = tried("attempt at the built-in claims").into_iter().find(|t| !t.contains("given facts") && t.ends_with("Wraps"));
    assert_eq!(further, None, "{trace}");
}

/// Most questions of a search that divide by a param have a counterexample. The integers took most of its time to find
/// them, in hundreds of questions of up to two million units. A check has nothing but its file to go on, so it still asks so.
#[test]
fn a_search_gives_the_integers_little_time_for_a_division() {
    let source = fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/gzippy_ring.dg")).unwrap();
    let dir = Dir::new("little-time", &source);
    let asked = |how: &str| {
        let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", how]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_TARGET_DIR", dir.0.join("target")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        let trace = String::from_utf8_lossy(&out.stderr).into_owned();
        let with = |most: &str| trace.lines().filter(|l| l.contains(": query ") && l.contains(&format!("(check-sat-using smt).. rlimit {most}:"))).count();
        (out.status.code(), with("10000"), with("2000000"))
    };
    let (_, quick, long) = asked("--fresh");
    assert!(quick > 50 && long < 20, "{quick} quick questions and {long} long ones");
    let (code, quick, _) = asked("--check");
    assert!(code == Some(0) && quick == 0, "{code:?}, {quick} quick questions");
}

/// A file says which measure proves that an answer comes, so a check does not look for one. It is only a hint: once
/// nobody has to let the process go on that brings the answer, the same file proves nothing of the kind.
#[test]
fn a_check_takes_the_measure_from_its_file_and_proves_it_again() {
    let source = "shared asked: u64 = 0;\nshared done: u64 = 0;\nproc asks { store asked = 1; label out; }\n\
        proc serves daemon { loop { load asked until |a| a == 1; store done = 1; } }\n\
        invariant small: done <= 1;\nproperty answered: asked == 1 leads_to done == 1;\n";
    let dir = Dir::new("measure", source);
    let run = |how: &str, place: &str| {
        let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", how]).env("DANGER_SHARED_DIR", dir.0.join(place)).env("DANGER_TARGET_DIR", dir.0.join(format!("{place}-target"))).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        assert_eq!(out.status.code(), Some(0));
        let (said, trace) = (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned());
        (said.contains("`answered`: proved for runs of every length"), trace.contains("of `a line`, as the file says: Unsat"), said)
    };
    let (proved, _, said) = run("--fresh", "first");
    assert!(proved, "{said}");
    let (proved, told, said) = run("--check", "second");
    assert!(proved && told, "{told} {said}");
    dir.write("m.dg", &source.replace("serves daemon", "serves daemon unfair"));
    let (proved, told, said) = run("--check", "third");
    assert!(!proved && !told, "{told} {said}");
}

/// The search for a long run that contradicts a fact took four fifths of the work here, for facts that a later attempt
/// proves.
#[test]
fn a_search_looks_for_no_long_run_against_its_own_facts() {
    let source = "param N: usize = 8;\nmodel { N = 2; }\nshared next: u32 = 0;\nshared serving: u32 = 0;\n\
        proc worker[i in 0..N] { loop { let mine: u32 = fetch next += 1; load serving until |now| now == mine; label critical; fetch serving += 1; } }\n\
        invariant exclusion: forall a in 0..N { forall b in 0..N { a == b || !(worker[a].at(critical) && worker[b].at(critical)) } };\n";
    let dir = Dir::new("no-long-run", source);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{trace}");
    let units = |l: &str| l.split_once(": query ")?.1.split(", ").find_map(|p| p.strip_suffix(" units")?.parse::<u64>().ok());
    let work: u64 = trace.lines().filter_map(units).sum();
    assert!((1..120_000_000).contains(&work), "{work}");
}

/// Once the claims are proved at one size, the attempt at every size ends with the first that needs that size.
#[test]
fn an_attempt_at_every_size_ends_at_the_first_claim_that_needs_one() {
    let candidate = |name: &str| format!("proc {name} mailbox<Rep> {{ let mut votes: usize = 0; while votes <= N / 2 {{ receive {{ Rep::Yes => {{ votes += 1; }} }} }} }}\n");
    let tally = |name: &str| format!("lemma {name}s: {name}.votes == (0..N).filter(|i| received(Rep::Yes from voter[*i] to {name})).count();\n");
    let voter = "proc voter[i in 0..N] { if choose(0..2) == 0 { send to one: Rep::Yes; } else { send to two: Rep::Yes; } }\n";
    let head = "param N: usize = 64;\nmodel { N = 3; }\n#[derive(Clone, Copy)]\nenum Rep { Yes }\n";
    let program = [head, voter, &candidate("one"), &candidate("two"), &tally("one"), &tally("two"), "invariant few: one.votes <= 3;\ninvariant fewer: two.votes <= 4;\n"].concat();
    let dir = Dir::new("every-size", &program);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let open: Vec<&str> = trace.lines().filter_map(|l| l.split_once("attempt with given facts, overflow Excluded: ")?.1.split_once(" claims").map(|(open, _)| open)).collect();
    assert_eq!(open, ["1 of 4"], "{trace}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("invariant `fewer`: proved for runs of every length, only with N = 3"));
}

/// What one `danger prove --check` came to.
struct Check {
    code: Option<i32>,
    said: String,
    trace: String,
}

impl Check {
    fn of(out: &std::process::Output) -> Check {
        Check { code: out.status.code(), said: String::from_utf8_lossy(&out.stdout).into_owned(), trace: String::from_utf8_lossy(&out.stderr).into_owned() }
    }

    fn work(&self) -> u64 {
        self.trace.lines().filter_map(attempted).sum()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Trail {
    Kept,
    /// The file ends where it would say what the questions need.
    Cut,
}

/// A check of an example with the proof beside it, from an empty cache. It runs once for all tests that read it.
fn check_of(model: &str, trail: Trail) -> &'static Check {
    type Once = &'static OnceLock<Check>;
    static ALL: Mutex<BTreeMap<(String, Trail), Once>> = Mutex::new(BTreeMap::new());
    let once: Once = ALL.lock().unwrap_or_else(PoisonError::into_inner).entry((model.to_owned(), trail)).or_insert_with(|| Box::leak(Box::default()));
    once.get_or_init(|| {
        let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let read = |kind: &str| fs::read_to_string(examples.join(format!("{model}.{kind}"))).unwrap();
        let (source, proof) = (read("dg"), read("proof"));
        let dir = Dir::new(&format!("{model}-{trail:?}"), &source);
        dir.write("m.proof", match trail {
            Trail::Kept => &proof,
            Trail::Cut => proof.split_once("// What the questions").unwrap().0,
        });
        Check::of(&start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--check"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_TARGET_DIR", dir.0.join("target")).env("DANGER_PROVE_TRACE", "1").output().unwrap())
    })
}

/// The exit code of a check, what it prints and the work that it takes, which is the same on every machine.
fn checked(name: &str, source: &str, proof: &str) -> (Option<i32>, String, u64) {
    let dir = Dir::new(name, source);
    dir.write("m.proof", proof);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--check"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), trace.lines().filter_map(attempted).sum())
}

/// The work of an attempt that came to its end, if the line of a trace is about one.
fn attempted(line: &str) -> Option<u64> {
    line.split_once(" claims open, ")?.1.split(' ').next()?.parse().ok()
}

/// The trail names what the questions need, so a check need not find it again.
#[test]
fn a_trail_saves_a_check_half_of_its_work() {
    let work = |name: &str| -> (u64, u64) {
        let [with, without] = [Trail::Kept, Trail::Cut].map(|trail| {
            let check = check_of(name, trail);
            assert_eq!(check.code, Some(0), "{}", check.said);
            check.work()
        });
        (with, without)
    };
    let (with, without) = work("paxos");
    assert!(with * 2 < without, "{with} {without}");
    // Few of its questions take much over integers, so there is less for a trail to save.
    let (with, without) = work("two_phase_commit");
    assert!(with < without && without < 60_000_000, "{with} {without}");
}

/// The file names only what the proof of each part rests on. When it named all that the search had gathered,
/// this check took 174 million units of work, and it asked again about lines of `aux` code that the file leaves open.
/// With the counts of every kind of message in each question, and not only of those that it touches, it takes 93.
/// With entries for costly questions only, it takes 39.
#[test]
fn a_check_of_paxos_asks_with_few_hypotheses() {
    let check = check_of("paxos", Trail::Kept);
    assert!(check.code == Some(0) && check.work() < 30_000_000, "{}\n{}", check.work(), check.said);
}

/// All hypotheses of a step are asked about at once, over integers. Where a few were found by trial, over words,
/// the attempts of this search took 1300 million units of work.
#[test]
fn a_search_for_a_proof_of_paxos_asks_over_integers() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let dir = Dir::new("search-paxos", &read("paxos.dg"));
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let work: u64 = trace.lines().filter_map(attempted).sum();
    let facts = |proof: &str| proof.lines().filter(|l| !l.starts_with("//")).collect::<Vec<_>>().join("\n").split("trail {").next().map(str::to_owned);
    assert_eq!(facts(&dir.proof().unwrap()), facts(&read("paxos.proof")));
    assert!(work < 500_000_000, "{work}");
    // One search, one proof from the facts to save, and one of the built-in claims. What a check of the file will ask
    // is known then, and an attempt that spent all of its work is not made again.
    let ended = |how: &str| trace.lines().filter(|l| l.starts_with("danger prove: attempt") && l.contains(how)).count();
    assert_eq!((ended(": 0 of 39 claims open"), ended("spent its work limit")), (3, 2), "{trace}");
}

/// A search beside one with every size held asks first whether a lemma that counts processes fails at every size. An
/// outline at every size, with all claims, would take 100 million units here to find no proof. The attempt with the
/// size held asks for the built-in claims too, and that one is not made again.
#[test]
fn an_outline_at_every_size_waits_for_the_lemma_that_counts() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let dir = Dir::new("search-commit", &read("two_phase_commit.dg"));
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let asked: Vec<&str> = trace.lines().filter_map(|l| l.strip_prefix("danger prove: attempt with an outline")?.split(", overflow").next()).collect();
    assert_eq!(asked, [" at a few claims"], "{trace}");
    // No fact found with the size held says anything new at every size, so the lemma is not asked about again.
    assert!(!trace.contains("attempt at a few claims with facts taken for granted"), "{trace}");
    let whole = trace.lines().filter(|l| l.starts_with("danger prove: attempt at the built-in claims with PARTICIPANTS held,")).count();
    assert_eq!(whole, 1, "{trace}");
    let facts = |proof: &str| proof.lines().filter(|l| !l.starts_with("//")).collect::<Vec<_>>().join("\n").split("trail {").next().map(str::to_owned);
    assert_eq!(facts(&dir.proof().unwrap()), facts(&read("two_phase_commit.proof")));
}

/// A search looks at the built-in claims once beside the declared ones and once for the file, and more often ahead.
/// Whether some loop overflows stays the same.
#[test]
fn a_search_looks_once_for_a_loop_that_overflows() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let dir = Dir::new("loop-once", &fs::read_to_string(examples.join("redo_log.dg")).unwrap());
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    assert_eq!(trace.lines().filter(|l| l.starts_with("danger prove: a loop that overflows")).count(), 1, "{trace}");
}

/// The claims of this program fall into two groups, which are proved apart. What is asked of all claims together is not
/// asked ahead beside each group: nobody could use the answers.
#[test]
fn a_group_of_claims_asks_nothing_that_is_asked_of_all() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let dir = Dir::new("groups", &fs::read_to_string(examples.join("s3_cleanup.dg")).unwrap());
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let asked = trace.lines().filter(|l| l.starts_with("danger prove: attempt at an answer") && !l.ends_with("as before")).count();
    assert!((1..=4).contains(&asked), "{asked}\n{trace}");
}

/// Guesses about messages are asked about over integers first, all at once. With words alone the queries of this search
/// take 342 million units of work, and 504 of them give up. With integers for as long as they take it is 80 million, but
/// that takes the built-in solver longer.
#[test]
fn guesses_about_messages_are_settled_over_integers() {
    let source = r"param N: usize = 3;
#[derive(Clone, Copy)]
enum Msg { Ask { from: usize }, Yes, No }
shared taken: bool = false;
proc server daemon mailbox<Msg> {
    let mut busy: bool = false;
    loop {
        receive {
            Msg::Ask { from } => {
                if busy { send to client[from]: Msg::No; } else { busy = true; send to client[from]: Msg::Yes; }
            }
        }
    }
}
proc client[i in 0..N] mailbox<Msg> {
    let mut won: bool = false;
    send to server: Msg::Ask { from: i };
    receive { Msg::Yes => { won = true; } Msg::No => {} }
    label after;
}
invariant one: forall a in 0..N { forall b in 0..N { a == b || !client[a].won || !client[b].won } };
";
    let dir = Dir::new("guesses", source);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let trace = String::from_utf8_lossy(&out.stderr);
    let spent = |line: &str| line.strip_prefix("danger prove: query [")?.split_once(" units, ")?.0.rsplit(' ').next()?.parse::<u64>().ok();
    let work: u64 = trace.lines().filter_map(spent).sum();
    assert!(work > 1_000_000 && work < 310_000_000, "{work}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("invariant `one` is not proved") || trace.contains("invariant `one` is not proved"), "{trace}");
}

/// The file also says what settled each question, so a check seldom tries what gives up. Without that, 99 such
/// queries of this program give up.
#[test]
fn a_check_seldom_tries_a_costly_way_that_gives_up() {
    let trace = &check_of("termination", Trail::Kept).trace;
    let limit = |line: &str| line.split_once(" rlimit ")?.1.split(':').next()?.parse::<u64>().ok();
    let costly: Vec<&str> = trace.lines().filter(|line| limit(line).is_some_and(|most| most >= 1_000_000)).collect();
    let gave_up = costly.iter().filter(|line| line.contains(": Unknown, ")).count();
    assert!(costly.len() > 50 && gave_up < 5, "{gave_up} of {}", costly.len());
}

/// The file says that line 6 may overflow, which its claim allows for. It is read as before without that.
#[test]
fn a_check_does_not_ask_again_about_a_line_that_the_file_leaves_open() {
    let source = "enum Msg { Add { n: u8 } }\nshared low: u8 = 0;\nshared high: u8 = 1;\n\
                  proc source[i in 0..2] daemon { send to sink: Msg::Add { n: 1 }; label again; send to sink: Msg::Add { n: 1 }; }\n\
                  proc sink daemon mailbox<Msg> {\n    loop { receive { Msg::Add { n } => { fetch high += n; fetch low += n; } } }\n}\n\
                  lemma small: forall Msg::Add { n } in sent { n == 1 };\ninvariant ahead: low < high;\n";
    let dir = Dir::new("open-line", source);
    dir.prove(&["--fresh"], 2);
    let proof = dir.proof().unwrap();
    let check = |name: &str, proof: &str| checked(name, source, proof);
    let (code, said, few) = check("open-line-trail", &proof);
    let (bare, _) = proof.split_once("// What the questions").unwrap();
    let (_, same, more) = check("open-line-bare", bare);
    assert!(code == Some(0) && said == same && said.contains("line 6: `overflow` is not proved"), "{said}\n{same}");
    assert!(few < more, "{few} {more}");
    let (code, said, _) = check("open-line-ungiven", &proof.replace("    given overflow;\n", ""));
    assert!(code == Some(2) && said.contains("now it rests on `overflow`"), "{said}");
}

/// So does `check --prove` of a program with relaxed accesses, which it would read a second time with them in one order.
#[test]
fn a_check_does_not_search_again_for_what_a_file_leaves_open() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |kind: &str| fs::read_to_string(examples.join(format!("gzippy_ring.{kind}"))).unwrap();
    let dir = Dir::new("open-relaxed", &read("dg"));
    dir.write("m.proof", &read("proof"));
    let out = start::prover().current_dir(&dir.0).args(["check", "m.dg", "--prove"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_TARGET_DIR", dir.0.join("target")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let check = Check::of(&out);
    assert!(check.code == Some(0) && check.said.contains("proved, the model's values, given `overflow` and `panic`"), "{}", check.said);
    assert!(check.work() < 40_000_000 && !check.trace.contains("attempt worked back from the claims"), "{}", check.work());
}

/// Only with its accesses in one order does this never fail its assertion, which a check finds out unless the file marks that as open.
#[test]
fn a_check_reads_relaxed_accesses_in_one_order_for_what_no_file_leaves_open() {
    let dir = Dir::new("handed", "param N: usize = 8;\nmodel { N = 2; }\nshared turn: usize = 0;\nshared data: u64 = 0;\n\
        proc p[i in 0..N] { loop {\n    load turn until |t| t == i;\n    let seen = load@relaxed data;\n    assert!(seen <= 1);\n    store@relaxed data = seen ^ 1;\n    store turn = (i + 1) % N;\n} }\n");
    let panic = |proof: &str| {
        dir.write("m.proof", proof);
        let (code, text) = dir.run("check", &["--prove"]);
        assert_eq!(code, 0, "{text}");
        text.lines().find(|l| l.starts_with("  ok        panic ")).unwrap_or_else(|| panic!("{text}")).to_owned()
    };
    for proof in ["", "proof overflow {\n    open;\n}\n"] {
        assert!(panic(proof).contains("proved, every value of the params"), "{proof}");
    }
    assert!(panic("proof panic {\n    open;\n}\n").contains("checked, the model's values"));
}

/// The same of a program without messages, where each line that may overflow was asked about once for every step.
#[test]
fn a_check_of_the_queue_does_not_ask_again_about_open_lines() {
    let [kept, cut] = [Trail::Kept, Trail::Cut].map(|trail| check_of("mpmc_queue", trail));
    let (few, more) = (kept.work(), cut.work());
    assert!(kept.code == Some(0) && kept.said == cut.said, "{}\n{}", kept.said, cut.said);
    assert!(few + 1_500_000 < more, "{few} {more}");
}

/// The file names one place that leaves a line open, and a check asked about each earlier place of the line all the
/// same: 170 questions instead of 148. How many there are is the same each time only on one core.
#[test]
#[cfg(target_os = "linux")]
fn a_check_of_the_queue_asks_nothing_about_lines_that_its_file_calls_open() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let dir = Dir::new("lines-open", &read("mpmc_queue.dg"));
    let proof = read("mpmc_queue.proof");
    let without_liveness = proof.replace("open unless CAP, PER_PRODUCER, PRODUCERS;", "open;");
    assert_ne!(without_liveness, proof);
    dir.write("m.proof", &without_liveness);
    let status = fs::read_to_string("/proc/self/status").unwrap();
    let may = status.lines().find_map(|l| l.strip_prefix("Cpus_allowed_list:")).unwrap().trim();
    let core = may.split([',', '-']).next().unwrap();
    let prover = start::prover();
    let mut one = Command::new("taskset");
    one.args(["-c", core]).arg(prover.get_program()).envs(prover.get_envs().filter_map(|(k, v)| Some((k, v?))));
    let out = one.current_dir(&dir.0).args(["prove", "m.dg", "--check"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_TARGET_DIR", dir.0.join("target")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let asked = String::from_utf8_lossy(&out.stderr).lines().filter(|l| l.contains(": query ") && !l.ends_with(", known")).count();
    assert!((1..200).contains(&asked), "{asked} questions");
}

/// Several solvers show the claims at once, and the check then went through the same questions again, one after the
/// other, only to look up each answer.
#[test]
fn a_check_of_paxos_does_not_look_up_what_it_was_just_told() {
    if std::thread::available_parallelism().map_or(1, usize::from) < 2 {
        return;
    }
    let stderr = &check_of("paxos", Trail::Kept).trace;
    let questions = stderr.lines().filter(|l| l.contains(": query ")).count();
    let known = stderr.lines().filter(|l| l.contains(": query ") && l.ends_with(", known")).count();
    assert!((1..1050).contains(&questions) && known < 50, "{questions} questions ({known} known)");
}

/// The steps of Paxos for any number of acceptors and proposers take fifteen times the terms that they take for the sizes
/// that its proof holds, and a check built them twice only to see that its claims belong together.
#[test]
fn a_check_of_paxos_builds_the_steps_of_the_sizes_that_its_file_holds() {
    let said = &check_of("paxos", Trail::Kept).trace;
    let made: Vec<usize> = said.lines().filter(|l| l.contains("step of ")).filter_map(|l| l.split_once(" new terms")?.0.rsplit(' ').next()?.parse().ok()).collect();
    assert!(!made.is_empty() && made.iter().sum::<usize>() < 20_000, "{made:?}");
}

/// A lemma that needs a later one was first asked about without it at every step, one step after the other. The file
/// says which need all of them, so a check gets no counterexample to a claim that it goes on to prove.
#[test]
fn a_check_of_termination_starts_from_all_lemmas_where_one_needs_them() {
    let refuted = |trail: Trail| {
        let check = check_of("termination", trail);
        assert_eq!(check.code, Some(0));
        check.trace.lines().filter(|l| l.contains("of `token_held`") && l.contains(": Sat, ")).count()
    };
    assert_eq!(refuted(Trail::Kept), 0);
    // Without that, at each step that needs them, however many are asked about at a time.
    assert!(refuted(Trail::Cut) >= 2);
}

/// The prover cannot read what the consumer does to a list, so no search shows that nothing panics. A search and a check
/// tried for 15 seconds and 5, though a run of a few steps gets to that line. A read that may return any value kept them
/// from looking at one. The proof that nobody is stuck still ends at an overflow.
#[test]
fn code_that_the_prover_cannot_read_ends_the_search_also_with_relaxed_reads() {
    let source = |order: &str| format!("shared x: u64 = 0;\nshared y: u64 = 0;\naux seen: Vec<u64> = vec![0; 2];\nproc p {{\n    loop {{\n        store{order} y = 1;\n        store x = 1;\n        aux {{ seen.push(1); let at = seen.iter().position(|&v| v == 1); assert!(at.is_some()); seen.remove(at.unwrap()); }}\n    }}\n}}\ninvariant small: x <= 1;\n");
    for (name, order) in [("unread-strong", ""), ("unread-relaxed", "@relaxed")] {
        let dir = Dir::new(name, &source(order));
        let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--fresh"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        let (said, trace) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(said.contains("`panic` is not proved: the code here may overflow or panic"), "{said}");
        let tried: Vec<&str> = trace.lines().filter(|l| l.contains("attempt at the built-in claims") || l.contains("attempt worked back")).collect();
        assert!(!tried.is_empty() && tried.iter().all(|l| l.contains("with given facts")), "{name}: {tried:#?}");
    }
}

/// Several claims at once are more than z3 takes, which cost it half a second in every check. The file says so, and a
/// check asks about each of them alone. How many questions a check asks depends on the cores, since some are asked ahead. The
/// work of an attempt does not.
#[test]
fn a_check_of_the_queue_does_not_ask_what_z3_gives_up_on() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let (source, proof) = (read("mpmc_queue.dg"), read("mpmc_queue.proof"));
    let measure = |name: &str, proof: &str| {
        let dir = Dir::new(name, &source);
        dir.write("m.proof", proof);
        let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--check"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        assert_eq!(out.status.code(), Some(0));
        let trace = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(!trace.contains("rlimit 3000000: Unknown"), "the integers settle each division before the costly ways");
        let unknowns = trace.lines().filter(|l| l.contains("rlimit 300000: Unknown")).count();
        let attempt = trace.lines().find(|l| l.contains("attempt with given facts, overflow Excluded")).unwrap();
        let work: u64 = attempt.split_once(" claims open, ").unwrap().1.split_once(" of ").unwrap().0.parse().unwrap();
        (unknowns, work)
    };
    let (told_unk, told_work) = measure("queue-told", &proof);
    let (untold_unk, untold_work) = measure("queue-untold", proof.split_once("// What the questions").unwrap().0);
    assert!(told_unk <= untold_unk && told_work * 5 < untold_work * 4, "told=({told_unk}, {told_work}) untold=({untold_unk}, {untold_work})");
}

/// Whether some process can always step rests on all facts at once. The file names the few that show it, and a file that
/// names others for it costs a check work and nothing else.
#[test]
fn a_check_of_two_phase_commit_shows_from_few_facts_that_nobody_is_stuck() {
    let large = |trail: Trail| {
        let check = check_of("two_phase_commit", trail);
        assert_eq!(check.code, Some(0));
        let size = |line: &str| line.split_once("query [query] ")?.1.split_once(" KB")?.0.parse::<u64>().ok();
        (&check.said, check.trace.lines().filter_map(size).filter(|kb| *kb > 500).count())
    };
    let (said, few) = large(Trail::Kept);
    let (same, more) = large(Trail::Cut);
    assert_eq!(said, same);
    assert!(few == 0 && more > 1, "{few} {more}");
}

/// A file says that nothing holds without the constraints, so a check does not try. One that says so of a claim
/// that needs none makes the check say less, and never more.
#[test]
fn a_file_says_that_a_proof_needs_the_constraints() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let (source, proof) = (read("mpmc_queue.dg"), read("mpmc_queue.proof"));
    assert!(proof.contains("given constraint;"), "{proof}");
    let early = |trace: &str| trace.lines().filter(|l| l.contains("attempt") && l.contains("ends early")).count();
    let check = |name: &str, proof: &str| {
        let dir = Dir::new(name, &source);
        dir.write("m.proof", proof);
        // An attempt that ran out of work is not made twice with one cache.
        let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg", "--check"]).env("DANGER_SHARED_DIR", dir.0.join("shared")).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        assert_eq!(out.status.code(), Some(0));
        (String::from_utf8_lossy(&out.stdout).into_owned(), early(&String::from_utf8_lossy(&out.stderr)))
    };
    let kept = check_of("mpmc_queue", Trail::Kept);
    let (said, few) = (&kept.said, early(&kept.trace));
    let (same, more) = check("tried-without", &proof.replace("    given constraint;\n", ""));
    assert!(*said == same && said.contains("where CAP >= 2"), "{said}\n{same}");
    assert!(few == 0 && more > 1, "{few} {more}");

    let free = Dir::new("unconstrained", "param CAP: u32 = 4;\nmodel { constraint CAP >= 2; }\nshared x: u32 = 0;\nproc p { loop { store x = 1; store x = 0; } }\ninvariant low: x < 2;\n");
    free.prove(&["--fresh"], 0);
    let proof = free.proof().unwrap();
    assert!(!proof.contains("constraint"), "{proof}");
    assert!(!free.prove(&["--check"], 0).contains("where CAP"));
    free.write("m.proof", &proof.replace("proof low {\n", "proof low {\n    given constraint;\n"));
    assert!(free.prove(&["--check"], 0).contains("`low`: proved for runs of every length and every CAP where CAP >= 2"));
}

/// `few` holds of wrapping counters too, and `ahead` only until one wraps, so a check tries no more of it.
#[test]
fn a_file_says_which_lemmas_end_at_an_overflow() {
    let source = "shared low: u64 = 0;\nshared high: u64 = 1;\nshared turn: u8 = 0;\n\
                  proc p { loop { fetch high += 1; fetch low += 1; store turn = 1; store turn = 0; } }\n\
                  lemma ahead: low < high;\nlemma few: turn <= 1;\ninvariant apart: low != high || turn > 7;\n";
    let dir = Dir::new("until", source);
    dir.prove(&["--fresh"], 2);
    let proof = dir.proof().unwrap();
    let block = |lemma: &str| proof.split(&format!("proof {lemma} {{")).nth(1).and_then(|rest| rest.split('}').next());
    assert!(block("ahead").is_some_and(|b| b.contains("given overflow;")), "{proof}");
    assert!(block("few").is_none_or(|b| !b.contains("given")), "{proof}");
    dir.prove(&["--check"], 0);
}

/// Induction needs to know what `a` held at each place of `p`, and a search of all states does not.
const TURNS: &str = "param ROUNDS: u32 = 2;
param STEP: u8 = 1;
shared a: [u8; 2] = [0, 0];
proc p[i in 0..2] {
    let mut round: u32 = 0;
    loop {
        round += 1;
        if round > ROUNDS { break; }
        fetch a[i] += STEP;
        label up;
        fetch a[i] -= STEP;
    }
}
invariant low: a[0] <= 1 && a[1] <= 1;
";

#[test]
fn a_search_of_every_state_covers_every_number_of_turns_and_is_saved() {
    let dir = Dir::new("turns", TURNS);
    let (_, text) = dir.run("check", &["--prove"]);
    assert!(text.contains("low") && text.contains("every value of"), "{text}");
    dir.write("m.proof", "solver \"every state\";\nproof low {\n    hold STEP;\n}\n");
    let text = dir.prove(&["--check"], 0);
    assert!(text.contains("states of a copy whose loops may stop at any turn, for every value of ROUNDS") && text.contains("is current"), "{text}");
    for format in ["--json", "--brief"] {
        let report = dir.prove(&["--check", format], 0);
        assert!(report.contains(r#""limits":["#) && report.contains(r#""claim":"low","fixed":{"STEP":"1"}"#), "{report}");
        assert!(!report.contains(r#""ROUNDS":"2""#), "{report}");
    }
    let (_, text) = dir.run("check", &["--prove"]);
    assert!(text.contains("low       checked, every value of ROUNDS"), "{text}");
    dir.write("m.proof", "solver \"every state\";\nproof low {\n}\n");
    let text = dir.prove(&["--check"], 2);
    assert!(text.contains("does not list the claims and params"), "{text}");
    dir.write("m.proof", "solver \"every state\";\nproof low {\n    hold STEP;\n}\n");
    dir.write("m.dg", &TURNS.replace("a[1] <= 1", "a[1] < 1"));
    dir.prove(&["--check"], 2);
}

const BUFFER: &str = "param SIZE: usize = 4;
shared head: Atomic<u64> = 0;
shared tail: Atomic<u64> = 0;
proc producer {
    let mut mine: u64 = 0;
    loop {
        let t = load tail;
        if mine - t < SIZE as u64 { mine += 1; store head = mine; }
        if mine >= 9 { break; }
    }
}
proc consumer {
    let mut mine: u64 = 0;
    loop {
        let h = load head;
        assert!(h - mine <= SIZE as u64);
        if h != mine { mine += 1; store tail = mine; }
        if mine >= 9 { break; }
    }
}
invariant short: head <= 9;
";

/// The assertion holds because the producer is never more than SIZE ahead, which no claim says.
#[test]
fn what_a_built_in_claim_needs_is_found_from_where_it_may_fail_and_saved() {
    let dir = Dir::new("buffer", BUFFER);
    let (_, text) = dir.run("check", &["--prove", "--max-states", "2000"]);
    assert!(text.contains("panic     proved, every value of the params"), "{text}");
    dir.prove(&[], 0);
    let proof = dir.proof().unwrap();
    let panic = proof.split("proof panic {").nth(1).unwrap_or_default();
    assert!(panic.contains("SIZE") && panic.contains("wrapping_sub"), "{proof}");
    assert!(dir.prove(&["--check"], 0).contains("is current"));
    dir.write("m.proof", &format!("{}proof panic {{\n    fact SIZE >= head;\n}}\n", proof.split("proof panic {").next().unwrap()));
    assert!(dir.prove(&["--check"], 2).contains("does not hold what `panic`"));
    dir.write("m.dg", &BUFFER.replace("h - mine <= SIZE", "h - mine < SIZE"));
    let (_, text) = dir.run("prove", &[]);
    assert!(!text.contains("`panic`: proved"), "{text}");
}

const MAILBOX_WINDOW: &str = "param WINDOW: usize = 4;
enum Msg { Item { seq: u64 } }
enum Ack { Done { got: u64 } }
proc sender mailbox<Ack> {
    let mut sent: u64 = 0;
    let mut acked: u64 = 0;
    loop {
        if sent - acked < WINDOW as u64 {
            sent += 1;
            send to receiver: Msg::Item { seq: sent };
        } else {
            receive { Ack::Done { got } => { if got > acked { acked = got; } } }
        }
        if sent >= 9 { break; }
    }
}
proc receiver mailbox<Msg> {
    let mut got: u64 = 0;
    loop {
        receive {
            Msg::Item { seq } => {
                if seq > got {
                    assert!(seq - got <= WINDOW as u64);
                    got = seq;
                    send to sender: Ack::Done { got };
                }
            }
        }
        if got >= 9 { break; }
    }
}
invariant short: sender.sent <= 9;
";

/// The assertion holds because the sender is never more than WINDOW ahead of the receiver, even
/// beside mailboxes and without a hand-written lemma.
#[test]
fn what_a_built_in_claim_needs_beside_mailboxes_is_found_and_saved() {
    let dir = Dir::new("mailbox_window", MAILBOX_WINDOW);
    let (_, text) = dir.run("prove", &[]);
    assert!(text.contains("`panic`: proved"), "{text}");
    let proof = dir.proof().unwrap();
    let panic = proof.split("proof panic {").nth(1).unwrap_or_default();
    assert!(panic.contains("WINDOW") && panic.contains("wrapping_sub"), "{proof}");
    assert!(dir.prove(&["--check"], 0).contains("is current"));
    dir.write("m.proof", &format!("{}proof panic {{\n    fact WINDOW >= 0;\n}}\n", proof.split("proof panic {").next().unwrap()));
    assert!(dir.prove(&["--check"], 2).contains("does not hold what `panic`"));
    let open: String = ["panic", "overflow", "deadlock"].iter().map(|c| format!("proof {c} {{\n    open;\n}}\n")).collect();
    dir.write("m.proof", &format!("{}{open}", proof.split("proof panic {").next().unwrap()));
    let (_, text) = dir.run("prove", &["--check"]);
    assert!(text.contains("`panic` is not proved"), "a check does not look for what the file says is open: {text}");
    dir.write("m.dg", &MAILBOX_WINDOW.replace("seq - got <= WINDOW", "seq - got < WINDOW"));
    let (_, text) = dir.run("prove", &[]);
    assert!(!text.contains("`panic`: proved"), "{text}");
}

/// Every run starts at a value that the prover cannot read, so no helper fact proves the absence of an
/// overflow, and the prover looks for none.
#[test]
fn nothing_is_searched_for_what_the_prover_cannot_read() {
    let source = "param N: usize = 2;\nshared next: u64 = 0;\nshared held: u64 = 0;\naux room: u64 = \"0\".parse().unwrap();\n\
                  proc p[i in 0..N] {\n    let mine: u64 = fetch next += 1;\n    fetch held += mine;\n}\n\
                  lemma taken: next >= 0;\ninvariant ahead: forall a in 0..N { !p[a].done() || p[a].mine < next };\n";
    let dir = Dir::new("unread_start", source);
    let out = start::prover().current_dir(&dir.0).args(["prove", "m.dg"]).env("DANGER_PROVE_TRACE", "1").output().unwrap();
    let (text, trace) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(text.contains("`overflow` is not proved") && trace.contains("attempt at the built-in claims with given facts"), "{text}{trace}");
    assert!(!trace.contains("attempt at the built-in claims, overflow"), "{text}{trace}");
}

/// The program as it stands has no proof of a claim that reads a `relaxed` word, so none is looked for
/// where its words have one order.
#[test]
fn a_claim_that_reads_a_relaxed_word_is_proved_in_one_order_first() {
    let source = "param N: usize = 2;\nshared turn: usize = 0;\nshared data: u64 = 0;\nproc p[i in 0..N] { loop {\n    load turn until |t| t == i;\n    \
                  let seen = load@relaxed data;\n    store@relaxed data = seen ^ 1;\n    store turn = (i + 1) % N;\n} }\ninvariant small: data <= 1;\n";
    let dir = Dir::new("ordered_first", source);
    for command in ["prove", "check"] {
        let args: &[&str] = if command == "check" { &["check", "m.dg", "--prove"] } else { &["prove", "m.dg"] };
        let out = start::prover().current_dir(&dir.0).args(args).env("DANGER_PROVE_TRACE", "1").output().unwrap();
        let (text, trace) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(text.contains("small") && text.contains("proved") && trace.contains("attempt"), "{text}{trace}");
        assert!(!trace.contains("an ordering weaker than seqcst"), "{text}{trace}");
        let _ = fs::remove_file(dir.0.join("m.proof"));
    }
}

const ECHO: &str = "param N: usize = 2;
enum Ask { Double { n: u8 } }
enum Told { Twice { n: u16 } }
proc server[s in 0..1] mailbox<Ask> {
    let mut last: u8 = 0;
    loop {
        receive {
            Ask::Double { n } from client => {
                last = n;
                send to client: Told::Twice { n: n as u16 * 2 };
            }
        }
    }
}
proc client[c in 0..N] mailbox<Told> {
    send to server[0]: Ask::Double { n: c as u8 + 1 };
    receive { Told::Twice { n } => {} }
}
";

/// Only the prover keeps the message that an arm took, so a lemma can name its parts and an invariant
/// cannot.
#[test]
fn a_lemma_names_what_the_arm_of_a_receive_bound() {
    let here = "server[0].at(\"send to client : Told::Twice { n : n as u16 * 2 }\")";
    let with = |claim: &str| format!("{ECHO}{claim}\n");
    let small = "invariant small: forall Told::Twice { n } in sent { n % 2 == 0 };";
    let dir = Dir::new("arm", &with(&format!("lemma kept: !{here} || server[0].n == server[0].last;\n{small}")));
    dir.prove(&["--only", "kept"], 0);
    dir.write("m.dg", &with(&format!("lemma asked: !{here} || server[0].client < 2 && server[0].n as usize == server[0].client + 1;\n{small}")));
    let text = dir.run("prove", &["--only", "asked"]).1;
    assert!(!text.contains("the process local"), "{text}");
    dir.write("m.dg", &with(&format!("lemma wrong: !{here} || server[0].n < 2;\n{small}")));
    assert_ne!(dir.run("prove", &["--only", "wrong"]).0, 0);
    dir.write("m.dg", &with(&format!("invariant arm: !{here} || server[0].n == server[0].last;")));
    let (code, text) = dir.run("check", &[]);
    assert!(code != 0 && text.contains("n"), "{text}");
}

const DEADLOCK: &str = "shared x: Mutex<u8> = 1;
shared y: Mutex<u8> = 1;
proc p { lock a = x { lock b = y { *a = 1; } } }
proc q { lock b = y { lock a = x { *b = 1; } } }
invariant one: *x == 1;
";

#[test]
fn a_run_that_deadlocks_is_the_answer_though_every_claim_has_a_proof() {
    let dir = Dir::new("deadlock", DEADLOCK);
    let text = dir.prove(&[], 1);
    assert!(text.contains("`deadlock` is broken") && text.contains("next: danger check m.dg") && !text.contains("every invariant is proved"), "{text}");
    dir.prove(&["--check"], 0);
    dir.write("m.dg", &format!("{DEADLOCK}accept deadlock: \"the test wants it\";\n"));
    dir.prove(&[], 0);
}

#[test]
fn the_names_that_generated_code_once_used_are_free() {
    let dir = Dir::new("names", "param L: u64 = 1;\nparam DONE: u64 = 2;\nshared n: u64 = 0;\nproc p { store n = L + DONE; }\ninvariant small: n <= 3;\n");
    let (code, text) = dir.run("check", &[]);
    assert_eq!(code, 0, "{text}");
}

/// One command keeps every saved proof of a package current.
#[test]
fn a_folder_proves_each_of_its_models_and_checks_each_saved_proof() {
    let dir = Dir::new("folder", PETERSON);
    let ask = |args: &[&str]| {
        let out = start::prover().current_dir(&dir.0).args(["prove", "."]).args(args).output().unwrap();
        (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let (code, text) = ask(&["--check"]);
    assert!(code == 4 && text.contains("has no saved proof to check"), "{text}");
    dir.write("plain.dg", "pub fn f() {}\n");
    let varied = LAG.replace("invariant", "variant slow;\ninvariant").replace("shared b: u8", "shared b: u16").replace("shared a: u8", "shared a: u16");
    dir.write("lag.dg", &varied);
    dir.write("lag.proof", "proof [slow] lag { fact a == 9; }\n");
    let (code, text) = ask(&[]);
    assert!(code == 2 && text.contains("m.dg: every claim is proved\n") && text.contains("lag.dg: every claim has a proof") && text.contains("lag.dg --variant slow: ") && !text.contains("plain.dg"), "{text}");
    let (code, text) = ask(&["--check"]);
    assert!(code == 0 && text.contains("3 of 3 saved proofs are current"), "{text}");
    dir.write("gone.proof", "proof x { fact 1 == 1; }\n");
    dir.write("m.proof", "proof mutual_exclusion { fact turn == 0; }\n");
    let (code, json) = ask(&["--check", "--json"]);
    assert!(code == 2 && json.contains("\"file\":\"gone.proof\",\"variants\":[],\"spec\":null,\"status\":\"undecided\"") && json.contains("2 of 4 saved proofs are current") && json.contains("next\":\"danger prove m.dg\""), "{json}");
    let (code, text) = ask(&["--try", "turn == 0"]);
    assert!(code == 4 && text.contains("danger prove FOLDER"), "{text}");
    for name in ["plain.dg", "lag.dg", "lag.proof", "gone.proof"] {
        fs::remove_file(dir.0.join(name)).unwrap();
    }
}

#[test]
fn a_file_says_which_params_a_liveness_proof_holds() {
    let examples = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let read = |name: &str| fs::read_to_string(examples.join(name)).unwrap();
    let ring_proof = read("gzippy_ring.proof");
    let queue_proof = read("mpmc_queue.proof");
    assert!(ring_proof.contains("open unless BLOCKS, SLOTS, WORKERS;"), "{ring_proof}");
    assert!(queue_proof.contains("open unless CAP, PER_PRODUCER, PRODUCERS;"), "{queue_proof}");
    let ring = read("gzippy_ring.dg");
    let broken = ring.replace("if idx >= BLOCKS { break; }", "if idx >= BLOCKS - 1 { break; }");
    assert_ne!(broken, ring);
    let dir = Dir::new("liveness-unless", &broken);
    dir.write("m.proof", &ring_proof);
    let (code, text) = dir.run("prove", &["--check"]);
    assert!(code != 0 && !text.contains("`writer_finishes`: proved"), "code={code} text={text}");
    let bogus = ring_proof.replace("open unless BLOCKS, SLOTS, WORKERS;", "open unless BOGUS;");
    let dir_bogus = Dir::new("liveness-unless-bogus", &ring);
    dir_bogus.write("m.proof", &bogus);
    let (code, text) = dir_bogus.run("prove", &["--check"]);
    assert!(code != 0 && text.contains("BOGUS"), "code={code} text={text}");
    let dropped = ring_proof.replace("open unless BLOCKS, SLOTS, WORKERS;", "open unless BLOCKS, SLOTS;");
    let dir_drop = Dir::new("liveness-unless-drop", &ring);
    dir_drop.write("m.proof", &dropped);
    let (code, text) = dir_drop.run("prove", &["--check"]);
    assert!(code != 0, "expected stale when held param is dropped: {text}");
}

#[test]
fn open_unless_checks_cert_params_directly_even_when_held() {
    let model = "\
param P: bool = true;
param Q: u64 = 2;
shared x: bool = false;
shared y: u64 = 1;
proc w {
    if P {
        store x = true;
    }
    let v = load y;
    store y = (v + 1) % Q;
}
invariant q_low: y < 2;
property live: always eventually (x || !P);";
    let dir = Dir::new("unless-held-bypass", model);
    dir.write(
        "m.proof",
        "proof q_low {\n    hold P;\n    hold Q;\n}\nproof live {\n    open unless P, Q;\n}\n",
    );
    let (code, text) = dir.run("prove", &["--check"]);
    assert_eq!(code, 0, "matching held params should pass --check: {text}");
    dir.write(
        "m.proof",
        "proof q_low {\n    hold P;\n    hold Q;\n}\nproof live {\n    open unless Q;\n}\n",
    );
    let (code, text) = dir.run("prove", &["--check"]);
    assert_ne!(code, 0, "dropping held param `P` while `Q` is in seeds.held must be rejected: {text}");
    assert!(text.contains("no longer matches what was proved"), "{text}");
}
