//! Compares the MIR explorer with an exhaustive run of random programs that has every moment a claim
//! speaks of. It needs a Rattle toolchain, so it runs only when asked:
//! `DANGER_TOOLCHAIN=.. cargo test --release --test mir_agrees -- --ignored`.
#[path = "support/messages.rs"]
#[allow(dead_code)]
mod messages;
#[path = "support/programs.rs"]
#[allow(dead_code)]
mod programs;
#[path = "support/regions.rs"]
#[allow(dead_code)]
mod regions;

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().unwrap())
}

/// The exit code and the output of a check that explores a bounded number of states.
fn checked(file: &Path, target: &Path, mode: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_danger"))
        .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .env("DANGER_TARGET_DIR", target)
        .args(["check", "--explorer", "mir", "--max-states", "60000"])
        .args(mode)
        .arg(file)
        .output()
        .unwrap();
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// A program for this seed, and whether some run of it fails. Nothing where the run is too long, or the claim
/// asks what was sent, received or is waiting, which the MIR explorer refuses.
fn chosen(seed: u64) -> Option<(String, bool)> {
    let mut rng = programs::Rng::new(seed);
    let (source, fails) = if seed.is_multiple_of(2) {
        let program = regions::Program::random(&mut rng);
        let seen = program.run(true, 1_000)?;
        (program.source(), seen.panic || seen.deadlock || seen.broken.contains(&true))
    } else {
        let program = messages::Program::random(&mut rng, seed % 4 == 1);
        let fails = match program.run(1_000) {
            messages::Outcome::Unfinished => return None,
            messages::Outcome::Broken => true,
            messages::Outcome::Holds { stopped } => stopped,
        };
        (program.source(), fails)
    };
    let asks = ["sent", "received", "waiting"].iter().any(|word| source.lines().any(|l| l.starts_with("invariant") && l.contains(word)));
    (!asks).then_some((source, fails))
}

/// The comparisons of one kind of program in one mode, by how they ended.
#[derive(Default, Debug)]
struct Tally {
    found: AtomicU64,
    passed: AtomicU64,
    cut_short: AtomicU64,
    refused: AtomicU64,
    /// Failures in fine steps, which also end between two plain accesses, where no other explorer looks.
    finer: AtomicU64,
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_mir_explorer_sees_every_moment_that_a_claim_speaks_of() {
    let count = setting("DANGER_MIR_PROGRAMS", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 1);
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_agrees");
    std::fs::create_dir_all(&folder).unwrap();
    let next = AtomicU64::new(first);
    let tallies: [[Tally; 2]; 2] = Default::default();
    let (wrong, refusals) = (std::sync::Mutex::new(Vec::new()), std::sync::Mutex::new(std::collections::BTreeMap::new()));
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= first + count {
                    break;
                }
                let Some((source, fails)) = chosen(seed) else { continue };
                let file = folder.join(format!("m{seed}.dg"));
                std::fs::write(&file, &source).unwrap();
                for (mode, tally) in [&[][..], &["--fine"]].iter().zip(&tallies[(seed % 2) as usize]) {
                    let (code, text) = checked(&file, &folder.join("cache"), mode);
                    let ended = if text.contains("RESULT: FAIL") && code != Some(0) {
                        if fails { &tally.found } else { &tally.finer }
                    } else if text.contains("RESULT: PASS") && code == Some(0) {
                        &tally.passed
                    } else if text.contains("RESULT: INCOMPLETE") {
                        &tally.cut_short
                    } else {
                        let why = text.lines().find(|l| l.contains("error:")).unwrap_or(&text).to_owned();
                        *refusals.lock().unwrap().entry(why).or_insert(0) += 1;
                        &tally.refused
                    };
                    ended.fetch_add(1, Ordering::Relaxed);
                    if fails && std::ptr::eq(ended, &tally.passed) || mode.is_empty() && std::ptr::eq(ended, &tally.finer) {
                        wrong.lock().unwrap().push(format!("seed {seed} {mode:?}: a run {} it\n{source}", if fails { "breaks" } else { "never breaks" }));
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    for (kind, [coarse, fine]) in ["regions", "messages"].iter().zip(&tallies) {
        println!("mir, {kind}, coarse: {coarse:?}\nmir, {kind}, fine: {fine:?}");
    }
    println!("refusals: {:#?}", refusals.into_inner().unwrap());
    assert!(wrong.is_empty(), "{} disagree\n{}", wrong.len(), wrong.join("\n"));
    let sum = |of: fn(&Tally) -> &AtomicU64| tallies.iter().flatten().map(|t| of(t).load(Ordering::Relaxed)).sum::<u64>();
    assert!(sum(|t| &t.found) > 0 && sum(|t| &t.passed) > 0, "too few to mean anything");
}
