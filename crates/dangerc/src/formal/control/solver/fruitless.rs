//! Which questions gave no counterexample without z3 before, and how much work that took.
//!
//! It is the same every time, so a repeated run need not find out again. A counterexample is not
//! kept, since its values are asked for later. As before, nothing that is reported may rest on this.

use super::answers::{self, Use};

/// Shorter questions are answered faster than they are looked up.
const SHORTEST: usize = 16 * 1024;

pub struct Fruitless(String);

/// Whether there is none, or None if that is not known, and the work it took to say so.
pub type Said = (Option<bool>, u64);

impl Fruitless {
    /// Nothing if `script` is not worth it. `most` is the work that it may take.
    pub fn of(script: &str, most: u64) -> Option<Self> {
        if script.len() < SHORTEST || answers::wanted() == Use::Off {
            return None;
        }
        let danger = crate::daemon::current_exe_stamp();
        (danger != "-").then(|| Fruitless(answers::key(&format!("own {danger} {most}"), script)))
    }

    pub fn known(&self) -> Option<Said> {
        if answers::wanted() == Use::On { self.kept() } else { None }
    }

    fn kept(&self) -> Option<Said> {
        let lines = answers::find(&self.0)?;
        let [said, work] = &lines[..] else { return None };
        let said = match said.as_str() {
            "unsat" => Some(false),
            "unknown" => None,
            _ => return None,
        };
        Some((said, work.parse().ok()?))
    }

    pub fn learn(&self, said: Said) {
        if answers::wanted() == Use::Verify {
            assert!(self.kept().is_none_or(|before| before == said), "a question without z3 ended in another way before");
        }
        let word = match said.0 {
            Some(true) => return,
            Some(false) => "unsat",
            None => "unknown",
        };
        answers::keep(&self.0, &[word.to_owned(), said.1.to_string()]);
    }
}
