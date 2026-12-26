//! The checker agrees with the exhaustive runs that `formal/soundness.rs`
//! holds the proofs against, and never breaks a claim that `--prove` accepts.

#[path = "support/programs.rs"]
mod programs;

#[path = "support/messages.rs"]
mod messages;

#[path = "support/telling.rs"]
mod telling;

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

/// Without this the proofs would be held against the wrong meaning of a network.
#[test]
fn message_runs_agree_with_the_checker() {
    let dir = std::env::temp_dir().join(format!("danger_messages_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut holding, mut broken) = (0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if holding >= wanted && broken >= wanted {
            break;
        }
        let program = messages::Program::random(&mut Rng::new(seed), seed % 2 == 0);
        let outcome = program.run(3_000);
        let kind = match outcome {
            messages::Outcome::Unfinished => continue,
            _ if !program.starts_true() => continue,
            messages::Outcome::Broken => &mut broken,
            messages::Outcome::Holds { .. } => &mut holding,
        };
        if *kind >= wanted {
            continue;
        }
        *kind += 1;
        let source = program.source();
        std::fs::write(&path, &source).unwrap();
        let (passed, report) = check(&path, false);
        assert!(report.contains("RESULT:"), "seed {seed}: the checker did not run\n{report}\n{source}");
        match outcome {
            messages::Outcome::Broken => assert!(!passed, "seed {seed}: the checker misses a broken claim\n{report}\n{source}"),
            messages::Outcome::Holds { stopped } => {
                assert!(!report.contains("`claim` violated"), "seed {seed}: the checker breaks a claim that holds\n{report}\n{source}");
                assert_eq!(passed, !stopped, "seed {seed}\n{report}\n{source}");
            }
            messages::Outcome::Unfinished => {}
        }
    }
    println!("{holding} claims that hold and {broken} broken ones checked");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// Without this the proofs would be held against the wrong meaning of a set or of a claim about
/// messages.
#[test]
fn claims_about_sets_and_messages_agree_with_the_checker() {
    let dir = std::env::temp_dir().join(format!("danger_telling_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut holding, mut broken) = (0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if holding >= wanted && broken >= wanted {
            break;
        }
        let telling = telling::Telling::random(&mut Rng::new(seed));
        let Some(verdicts) = telling.broken(true, 5_000) else { continue };
        let breaks = verdicts.iter().any(|b| b.despite(true));
        let kind = if breaks { &mut broken } else { &mut holding };
        if *kind >= wanted {
            continue;
        }
        *kind += 1;
        let source = telling.source();
        std::fs::write(&path, &source).unwrap();
        let (passed, report) = check(&path, false);
        assert!(report.contains("RESULT:"), "seed {seed}: the checker did not run\n{report}\n{source}");
        assert!(!(breaks && passed), "seed {seed}: the checker misses a broken claim\n{report}\n{source}");
        let late = verdicts.iter().any(|b| b.despite(false));
        assert!(breaks || late || !report.contains("INVARIANT VIOLATED"), "seed {seed}: the checker breaks a claim that holds\n{report}\n{source}");
    }
    println!("{holding} programs whose claims hold and {broken} with a broken one checked");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}
