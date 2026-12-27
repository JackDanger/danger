//! Claims that read only params, through the real commands and a real Z3: how long they take, and
//! that a false one never passes.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

const CENSUS: &str = include_str!("fixtures/pure_census.dg");
const OWNERSHIP: &str = include_str!("fixtures/pure_ownership.dg");
const IDLE: &str = "shared tick: u64 = 0;\nproc idle { store tick = 1; }\n";

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str, source: &str) -> Dir {
        assert!(
            Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
            "install z3 and put it on PATH: without it this test checks nothing"
        );
        let dir = std::env::temp_dir().join(format!("danger-pure-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("m.dg"), source).unwrap();
        fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
        Dir(dir)
    }

    /// The exit code, what the command printed, and how long it took.
    fn run(&self, args: &[&str]) -> (i32, String, Duration) {
        let started = Instant::now();
        let out = Command::new(env!("CARGO_BIN_EXE_danger")).current_dir(&self.0).args(args).output().unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.code().unwrap(), text, started.elapsed())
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

fn passes(text: &str) -> usize {
    text.lines().filter(|l| l.starts_with("pass: line") && l.contains("_decides") && l.contains("every A0, A1 (z3)")).count()
}

#[test]
fn a_hundred_claims_about_pure_functions_are_proved_within_a_minute() {
    let dir = Dir::new("ownership", OWNERSHIP);
    let (code, text, took) = dir.run(&["prove", "m.dg"]);
    assert_eq!((code, passes(&text)), (0, 111), "{text}");
    assert!(took < Duration::from_secs(60), "{took:?}");
    let (code, text, _) = dir.run(&["prove", "m.dg", "--check"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_check_settles_pure_claims_for_every_value() {
    let dir = Dir::new("census", CENSUS);
    let (code, text, took) = dir.run(&["check", "m.dg", "--prove"]);
    let settled = text.lines().filter(|l| l.contains("_decides") && l.contains("proved, every value of the params")).count();
    assert_eq!((code, settled), (0, 30), "{text}");
    assert!(took < Duration::from_secs(45), "{took:?}");
}

#[test]
fn a_pure_claim_that_one_value_breaks_is_broken_with_that_value() {
    let wrong = "fn rare(a: u64) -> u64 { if a == 244837814094590 { 1 } else { 0 } }\ninvariant rare_decides: rare(A0) == 0;\n";
    let dir = Dir::new("rare", &format!("{CENSUS}{wrong}"));
    let (code, text, _) = dir.run(&["prove", "m.dg"]);
    assert_eq!((code, passes(&text)), (1, 30), "{text}");
    assert!(text.contains("`rare_decides` is not proved") && text.contains("A0 = 244837814094590"), "{text}");
    let (code, text, _) = dir.run(&["check", "m.dg", "--prove"]);
    assert_ne!(code, 0, "{text}");
    assert!(!text.lines().any(|l| l.contains("rare_decides") && l.contains(" ok ")) && text.contains("A0 = 244837814094590"), "{text}");
}

#[test]
fn a_pure_claim_that_the_models_values_break_is_broken_by_both_commands() {
    let source = format!("param A: u64 = 3;\n{IDLE}fn flip(a: u64) -> u64 {{ a ^ 1 }}\ninvariant same: flip(A) == A;\ninvariant back: flip(flip(A)) == A;\n");
    let dir = Dir::new("model", &source);
    for (args, shows) in [(&["prove", "m.dg"][..], "A = 3"), (&["check", "m.dg", "--prove"], "BROKEN    same")] {
        let (code, text, _) = dir.run(args);
        assert_eq!(code, 1, "{args:?}\n{text}");
        assert!(text.contains(shows), "{args:?}\n{text}");
    }
}

/// `old.level <= level` is about two states, though each side reads the same word.
#[test]
fn a_transition_is_never_taken_for_a_claim_about_one_state() {
    let source = "param A: u64 = 3;\nshared level: u64 = 5;\nproc drain { store level = 1; }\n\
                  invariant pure: (A ^ A) == 0;\ntransition rises: old.level <= level;\n";
    let dir = Dir::new("transition", source);
    for (args, wanted) in [(&["prove", "m.dg"][..], 2), (&["check", "m.dg", "--prove"], 1)] {
        let (code, text, _) = dir.run(args);
        assert_eq!(code, wanted, "{args:?}\n{text}");
        assert!(!text.contains("transition `rises`: proved"), "{args:?}\n{text}");
    }
}

/// The number is prime, so the claim is true, and z3 would have to rule out every pair of factors.
#[test]
fn a_question_too_hard_for_the_solver_ends_soon_and_says_so() {
    let source = format!(
        "param A: u64 = 3;\nparam B: u64 = 5;\n{IDLE}\
         invariant prime: A <= 1 || B <= 1 || A > 4294967295 || B > 4294967295 || A.wrapping_mul(B) != 9223372036854775783;\n\
         invariant easy: (A & B) <= A;\n"
    );
    let dir = Dir::new("hard", &source);
    let (code, text, took) = dir.run(&["prove", "m.dg"]);
    assert_eq!(code, 2, "{text}");
    assert!(took < Duration::from_secs(60), "{took:?}");
    assert!(text.contains("invariant `easy`: proved") && text.contains("no induction or helper fact can help"), "{text}");
    assert!(text.contains("split `prime` into claims"), "{text}");
}

#[test]
fn an_overflow_while_a_pure_claim_is_evaluated_is_not_passed_over() {
    let source = format!("param A: u64 = 3;\nparam B: u64 = 4;\n{IDLE}fn sum(a: u64, b: u64) -> u64 {{ a + b }}\ninvariant grows: sum(A, B) >= A;\n");
    let dir = Dir::new("overflow", &source);
    let (code, text, _) = dir.run(&["prove", "m.dg"]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("`grows` is proved given `overflow`") && text.contains("`overflow` is not proved"), "{text}");
}
