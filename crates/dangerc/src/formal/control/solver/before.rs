//! What a question came to without z3 before, and how much work that took.
//!
//! It is the same every time, so a repeated run need not find out again. The values of a
//! counterexample, and what a question rests on, are kept when they are asked for. As before, nothing
//! that is reported may rest on there being no counterexample.

use super::answers::{self, Use};

/// Shorter questions are answered faster than they are looked up.
const SHORTEST: usize = 1024;

pub struct Before(String);

/// Whether there is a counterexample, or None if that is not known, and the work it took to say so.
pub type Said = (Option<bool>, u64);

impl Before {
    /// Nothing if `script` is not worth it. `most` is the work that it may take.
    pub fn of(script: &str, most: u64) -> Option<Self> {
        if script.len() < SHORTEST || answers::wanted() == Use::Off {
            return None;
        }
        let danger = crate::daemon::current_exe_stamp();
        (danger != "-").then(|| Before(answers::key(&format!("own {danger} {most}"), script)))
    }

    /// The same question, and `what` is asked about the answer.
    pub fn and(&self, what: &str) -> Self {
        Before(answers::key(&self.0, what))
    }

    pub fn known(&self) -> Option<Said> {
        read(&self.lines()?)
    }

    /// What was kept, unless it is only to be compared.
    pub fn lines(&self) -> Option<Vec<String>> {
        if answers::wanted() == Use::On { answers::find(&self.0) } else { None }
    }

    pub fn learn(&self, (said, work): Said) {
        let word = match said {
            Some(true) => "sat",
            Some(false) => "unsat",
            None => "unknown",
        };
        self.keep(&[word.to_owned(), work.to_string()]);
    }

    pub fn keep(&self, lines: &[String]) {
        if answers::wanted() == Use::Verify {
            assert!(answers::find(&self.0).is_none_or(|before| before == lines), "a question without z3 ended in another way before");
        }
        answers::keep(&self.0, lines);
    }
}

fn read(lines: &[String]) -> Option<Said> {
    let [said, work] = lines else { return None };
    let said = match said.as_str() {
        "sat" => Some(true),
        "unsat" => Some(false),
        "unknown" => None,
        _ => return None,
    };
    Some((said, work.parse().ok()?))
}
