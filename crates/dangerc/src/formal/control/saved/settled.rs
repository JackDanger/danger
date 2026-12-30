//! What `danger prove` said when it ended well and changed no file.
//!
//! The same program, facts, options, solver and build of Danger would lead to the same words again,
//! so they are printed and the proof is not repeated. One that time or a lost solver cut short is not
//! kept. `--fresh` proves everything again, and so does any `DANGER_PROVE_` setting.

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use super::super::solver::answers;
use crate::ast::Program;

/// Where one command's answer is, and the name of all that it depends on.
pub struct Settled {
    file: PathBuf,
    /// All but the file of facts.
    about: String,
    facts: PathBuf,
    key: String,
    /// What the command said before and its exit code, if it would say so again.
    pub said: Option<(u8, String)>,
    since: Instant,
}

/// What Danger sets for the programs that it starts, anew each time.
const OWN: &str = "DANGER_LIFELINE";
/// The least time after which some engine gives up on a question, whatever work is left.
const SURE: Duration = Duration::from_secs(600);

/// The digits in the name of a file, so that there are never more than 65536. Two commands that
/// share one take turns in it, and each knows its own by the whole key.
const PLACES: usize = 4;

/// Whether more goes into an answer than the program's own text: files that it names.
fn has_more(program: &Program) -> bool {
    !program.bindings.is_empty() || program.rust_items.iter().any(|i| i.module_source.is_some() || i.attrs.iter().any(|t| t.is("path")))
}

/// None if the facts are there and nobody can read them.
fn with_facts(about: &str, facts: &Path) -> Option<String> {
    match std::fs::read(facts) {
        Ok(text) => Some(answers::key(&format!("{about} {}", crate::cli::toolchain::sha256_bytes(&text)), "facts")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && !facts.is_symlink() => Some(answers::key(about, "no facts")),
        Err(_) => None,
    }
}

/// The words and exit code kept under `key`, unless they are damaged.
fn whole(kept: &str, key: &str) -> Option<(u8, String)> {
    let rest = kept.strip_prefix("v2\n")?;
    let (of, rest) = rest.split_once('\n')?;
    let (code_str, rest) = rest.split_once('\n')?;
    let (sum, said) = rest.split_once('\n')?;
    let code: u8 = code_str.parse().ok()?;
    (of == key && sum == answers::key(&format!("{key}\n{code}"), said)).then(|| (code, said.to_owned()))
}

impl Settled {
    /// None if the answer may depend on something that has no name here. `options` are all that the
    /// command was given, and `program` is what is proved.
    pub fn of(source: &crate::Source, options: &str, facts: PathBuf, program: &Program, searched: bool) -> Option<Settled> {
        let mut set: Vec<_> = std::env::vars_os().filter(|(name, _)| name.as_encoded_bytes().starts_with(b"DANGER_") && name != OWN).collect();
        set.sort();
        if set.iter().any(|(name, _)| name.as_encoded_bytes().starts_with(b"DANGER_PROVE_")) || has_more(&source.program) || has_more(program) {
            return None;
        }
        let solver = if searched {
            "search".to_owned()
        } else {
            answers::name(&crate::formal::z3::prepare().ok()?, &["settled".to_owned()])?
        };
        let danger = crate::daemon::current_exe_stamp();
        if danger == "-" {
            return None;
        }
        let here = std::env::current_dir().ok()?;
        let place = answers::key(&format!("{}\n{options}", here.display()), &source.display);
        let about = answers::key(
            &format!("{solver}\n{danger}\n{}\n{set:?}\n{place}", crate::home::RUNTIME_HASH),
            &format!("{}\n{:?}\n{program:?}", source.text, source.program),
        );
        let key = with_facts(&about, &facts)?;
        let file = source.home.work.join("settled").join(&place[..PLACES]);
        let said = std::fs::read_to_string(&file).ok().and_then(|kept| whole(&kept, &key));
        Some(Settled { file, about, facts, key, said, since: Instant::now() })
    }

    /// Keeps what the command said, unless it changed the facts that it began with or was cut short.
    pub fn keep(&self, code: u8, said: &str) {
        if self.since.elapsed() >= SURE || super::super::solver::was_cut() || with_facts(&self.about, &self.facts).as_ref() != Some(&self.key) {
            return;
        }
        if let Some(dir) = self.file.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let sum = answers::key(&format!("{}\n{code}", self.key), said);
        let _ = super::write(&self.file, &format!("v2\n{}\n{code}\n{sum}\n{said}", self.key));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn facts_that_nobody_can_read_are_not_taken_for_none() {
        let dir = std::env::temp_dir().join(format!("danger-settled-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let facts = dir.join("m.proof");
        let none = with_facts("about", &facts);
        std::fs::create_dir(&facts).unwrap();
        let unread = with_facts("about", &facts);
        std::fs::remove_dir(&facts).unwrap();
        std::fs::write(&facts, "").unwrap();
        let empty = with_facts("about", &facts);
        std::fs::remove_file(&facts).unwrap();
        std::fs::remove_dir(&dir).unwrap();
        assert!(none.is_some() && unread.is_none() && empty.is_some() && empty != none);
    }

    #[test]
    fn damaged_words_are_not_given_again() {
        let sum = answers::key("key\n0", "proved\n");
        assert_eq!(whole(&format!("v2\nkey\n0\n{sum}\nproved\n"), "key"), Some((0, "proved\n".into())));
        let sum2 = answers::key("key\n2", "open\n");
        assert_eq!(whole(&format!("v2\nkey\n2\n{sum2}\nopen\n"), "key"), Some((2, "open\n".into())));
        assert_eq!(whole(&format!("v2\nkey\n1\n{sum}\nproved\n"), "key"), None);
        assert_eq!(whole(&format!("v2\nkey\n0\n{sum}\nproved"), "key"), None);
        assert_eq!(whole(&format!("v2\nkey\n0\n{sum}\nproved\n"), "other"), None);
    }
}
