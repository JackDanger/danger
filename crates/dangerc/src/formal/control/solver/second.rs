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

pub(super) fn note(script: &str) {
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
        let name = format!("{name} {version}");
        if name == super::super::saved::solver() {
            return Err(format!("--solver {path}: this is {name}, which found the proof"));
        }
        Ok(Second { program: Path::new(path).into(), ways, name })
    }

    /// `sat`, `unsat`, or why there is no answer.
    fn answer(&self, question: &str) -> Result<String, String> {
        let mut last = Err("it was never asked".to_owned());
        for (args, seconds) in self.ways {
            last = self.ask(question, args, Duration::from_secs(*seconds));
            if matches!(last.as_deref(), Ok("sat" | "unsat")) {
                break;
            }
        }
        last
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
                        let answer = self.answer(question);
                        let mut found = found.lock().unwrap();
                        match answer.as_deref() {
                            Ok("unsat") => {}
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
}
