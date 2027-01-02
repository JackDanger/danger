//! Puts every question that a proof rests on to another solver.
//!
//! A proof is a list of questions that z3 answered `unsat`. A fault in z3 could make one of them wrong.
//! Another solver shares none of its code, so a question that both answer the same way is as good as
//! certain. The questions are asked again as they stand, each to a process of its own, without z3's
//! settings and tactics.

use std::collections::BTreeSet;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::{Duration, Instant};

static ASKED: Mutex<Option<BTreeSet<String>>> = Mutex::new(None);

/// The ways to ask cvc5, each with the seconds it may take. Sums over sets of any size need the words
/// read as integers.
const CVC5: [(&[&str], u64); 3] = [(&["--lang=smt2", "-"], 5), (&["--lang=smt2", "--solve-bv-as-int=sum", "-"], 20), (&["--lang=smt2", "-"], 60)];
const Z3: [(&[&str], u64); 1] = [(&["-in", "-smt2"], 60)];
const WORKERS: usize = 4;

/// Keeps each question that is answered `unsat` from here on.
pub fn record() {
    *ASKED.lock().unwrap() = Some(BTreeSet::new());
}

pub fn is_recording() -> bool {
    ASKED.lock().unwrap().is_some()
}

pub fn note(script: &str) {
    if let Some(all) = ASKED.lock().unwrap().as_mut() {
        all.insert(standing(script));
    }
}

/// What `script` still asserts, in the standard language: no closed scope, and none of z3's settings.
fn standing(script: &str) -> String {
    let mut out = String::new();
    let mut scopes = Vec::new();
    for line in script.lines() {
        match line.trim() {
            "(push)" | "(push 1)" => scopes.push(out.len()),
            "(pop)" | "(pop 1)" => out.truncate(scopes.pop().unwrap_or(0)),
            line if line.starts_with("(set-option ") || line.starts_with("(check-sat") || line.starts_with("(get-") => {}
            _ => {
                out.push_str(line);
                out.push('\n');
            }
        }
    }
    out
}

/// Another solver, and how to have it read a question.
pub struct Second {
    program: PathBuf,
    ways: &'static [(&'static [&'static str], u64)],
    pub name: String,
}

impl Second {
    /// The solver at `path`, or on the search path.
    pub fn find(path: &str) -> Result<Second, String> {
        let out = Command::new(path).arg("--version").stdin(Stdio::null()).output().map_err(|e| format!("--solver {path}: {e}"))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let words: Vec<&str> = text.split_whitespace().collect();
        let version = words.iter().find(|w| w.starts_with(|c: char| c.is_ascii_digit())).ok_or_else(|| format!("--solver {path}: it names no version"))?;
        let (name, ways): (&str, &'static [_]) = match ["cvc5", "Z3"].map(|name| words.contains(&name)) {
            [true, _] => ("cvc5", &CVC5),
            [_, true] => ("z3", &Z3),
            _ => return Err(format!("--solver {path}: this command knows how to ask cvc5 and z3, and it is neither")),
        };
        // The built-in solver answers to z3's name and version. What tells the two apart is its mark.
        if text.contains("(danger-z3-dg)") {
            return Err(format!("--solver {path}: this is the solver built into `danger`, which found the proof"));
        }
        let name = if name == "z3" { format!("external z3 {version}") } else { format!("{name} {version}") };
        Ok(Second { program: Path::new(path).into(), ways, name })
    }

    /// `sat`, `unsat`, or why there is no answer, and whether the linear-integer abstraction
    /// (`whole::read`) was used to settle a symbolic-division query.
    fn answer(&self, question: &str) -> (Result<String, String>, bool) {
        let mut last = Err("it was never asked".to_owned());
        let mut tried_whole = false;
        for (index, (args, seconds)) in self.ways.iter().enumerate() {
            last = self.ask(question, args, Duration::from_secs(*seconds));
            if matches!(last.as_deref(), Ok("sat" | "unsat")) {
                return (last, false);
            }
            // Symbolic 64-bit bitvector division/remainder stalls both bit-blasting and NIA in
            // cvc5. Try the sound QF_ALIA over-approximation from `whole::read` right after the
            // first fast raw-BV attempt: `unsat` on the over-approximation soundly implies `unsat`
            // on the raw query, while `sat` may be spurious and is never treated as a contradiction.
            if index == 0 && !tried_whole && (question.contains("(bvurem ") || question.contains("(bvudiv ")) {
                tried_whole = true;
                if let Some(whole) = super::whole::read(question).filter(|w| w.divides) {
                    if self.ask(&whole.script, args, Duration::from_secs(20)).as_deref() == Ok("unsat") {
                        return (Ok("unsat".to_owned()), true);
                    }
                }
            }
        }
        (last, false)
    }

    fn ask(&self, question: &str, args: &[&str], most: Duration) -> Result<String, String> {
        let mut child = Command::new(&self.program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| e.to_string())?;
        let (mut input, mut output) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
        let text = format!("(set-logic ALL)\n{question}(check-sat)\n(exit)\n");
        let writer = std::thread::spawn(move || input.write_all(text.as_bytes()));
        let reader = std::thread::spawn(move || {
            let mut all = String::new();
            output.read_to_string(&mut all).map(|_| all)
        });
        let end = Instant::now() + most;
        let ended = loop {
            match child.try_wait() {
                Ok(Some(_)) => break true,
                Ok(None) if Instant::now() < end => std::thread::sleep(Duration::from_millis(2)),
                _ => break false,
            }
        };
        if !ended {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = writer.join();
        let said = reader.join().ok().and_then(Result::ok).unwrap_or_default();
        if !ended {
            return Err(format!("no answer in {} s", most.as_secs()));
        }
        Ok(said.lines().next().unwrap_or("nothing").to_owned())
    }

    /// Asks every question that was recorded.
    pub fn replay(&self) -> Replayed {
        let all: Vec<String> = ASKED.lock().unwrap().take().into_iter().flatten().collect();
        let next = AtomicUsize::new(0);
        let found = Mutex::new(Replayed { asked: all.len(), ..Replayed::default() });
        std::thread::scope(|scope| {
            for _ in 0..WORKERS {
                scope.spawn(|| {
                    while let Some(question) = all.get(next.fetch_add(1, Relaxed)) {
                        let (answer, abstracted) = self.answer(question);
                        let mut found = found.lock().unwrap();
                        match answer.as_deref() {
                            Ok("unsat") => {
                                if abstracted {
                                    found.abstracted += 1;
                                }
                            }
                            Ok("sat") => found.against.push(question.clone()),
                            Ok(other) => found.open.push((question.clone(), format!("it answers {other}"))),
                            Err(why) => found.open.push((question.clone(), why.clone())),
                        }
                    }
                });
            }
        });
        found.into_inner().unwrap()
    }
}

#[derive(Default)]
pub struct Replayed {
    pub asked: usize,
    /// Questions confirmed via the sound QF_ALIA linear-integer abstraction (`whole::read`).
    pub abstracted: usize,
    /// The questions that it answers `sat`.
    pub against: Vec<String>,
    /// Those that it does not answer, and why.
    pub open: Vec<(String, String)>,
}

#[cfg(test)]
mod tests {
    use super::standing;

    #[test]
    fn a_question_keeps_only_what_is_still_open() {
        let script = "(set-option :smt.core.minimize true)\n(declare-const a Bool)\n(push)\n(assert a)\n(push)\n(assert (not a))\n(pop)\n(pop)\n(push)\n(assert (or a a))\n";
        assert_eq!(standing(script), "(declare-const a Bool)\n(assert (or a a))\n");
    }

    #[test]
    fn whole_abstraction_is_produced_for_symbolic_64bit_remainder() {
        let script = "(declare-const pos (_ BitVec 64))\n(declare-const cap (_ BitVec 64))\n(assert (bvult (_ bv1 64) cap))\n(assert (bvule cap (bvurem pos cap)))\n";
        let whole = super::super::whole::read(script).expect("symbolic bvurem should lower to QF_ALIA");
        assert!(whole.divides, "64-bit symbolic remainder should mark divides=true");
        assert!(whole.script.contains("(< "), "linear-integer abstraction should bound remainder below divisor");
    }

    #[cfg(unix)]
    #[test]
    fn a_z3_from_outside_is_a_second_opinion_and_the_built_in_one_is_not() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = std::env::temp_dir().join(format!("danger-second-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let find = |name: &str, says: &str| {
            let path = dir.join(name);
            std::fs::write(&path, format!("#!/bin/sh\necho '{says}'\n")).unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
            super::Second::find(path.to_str().unwrap()).map(|s| s.name)
        };
        assert_eq!(find("outside", "Z3 version 5.5.0 - 64 bit").unwrap(), "external z3 5.5.0");
        assert!(find("built-in", "Z3 version 5.5.0 - 64 bit (danger-z3-dg)").unwrap_err().contains("built into"));
    }
}
