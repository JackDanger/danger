//! The checker agrees with the exhaustive runs that `formal/soundness.rs`
//! holds the proofs against, and never breaks a claim that `--prove` accepts.

#[path = "support/programs.rs"]
mod programs;

use programs::{Outcome, Program, Rng};
use std::process::Command;

fn check(path: &std::path::Path, prove: bool) -> (bool, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_danger"));
    command.arg("check").arg(path);
    if prove {
        command.arg("--prove");
    }
    let out = command.output().unwrap();
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// `DANGER_SOUNDNESS_CHECKS` and `DANGER_SOUNDNESS_SEED` widen the search.
fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |v| v.parse().unwrap())
}

#[test]
fn proofs_hold_in_the_checker() {
    assert!(
        Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
        "install z3 and put it on PATH: without it this test checks nothing"
    );
    let dir = std::env::temp_dir().join(format!("danger_soundness_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut proved, mut broken) = (0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if proved >= wanted && broken >= wanted {
            break;
        }
        let program = Program::random(&mut Rng::new(seed), true);
        let outcome = program.run(false, 5_000);
        if !program.starts_true() || outcome == Outcome::Unfinished {
            continue;
        }
        let source = program.source();
        std::fs::write(&path, &source).unwrap();
        if outcome == Outcome::Broken {
            if broken < wanted {
                broken += 1;
                let (passed, report) = check(&path, false);
                assert!(!passed, "seed {seed}: the checker misses a broken claim\n{report}\n{source}");
            }
        } else if proved < wanted {
            let (accepted, report) = check(&path, true);
            if report.contains("error: --prove") {
                continue;
            }
            proved += 1;
            assert!(!report.contains("invariant `claim` violated"), "seed {seed}\n{report}\n{source}");
            assert_eq!(accepted, outcome == Outcome::Holds { stopped: false }, "seed {seed}\n{report}\n{source}");
        }
    }
    println!("{proved} proofs and {broken} broken claims checked");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}
