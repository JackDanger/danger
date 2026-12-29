//! The answers that the last proof of one model used, side by side in one file.
//!
//! The shelves of [`super::answers`] hold those of every model, scattered over thousands of files,
//! and a proof opens most of them. The next proof of the same model asks nearly the same again,
//! even after an edit, and so reads one file instead. A question that nothing was kept for is noted
//! too, since looking for it costs as much. What is lost here is still on the shelves.
//!
//! A second copy lies beside the shelves under the model's file name alone, for the first proof in a
//! new checkout or build directory, which would else read thousands of files that no cache holds yet.

use std::collections::HashMap;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock, PoisonError};

use super::answers::{self, Use};
use crate::home::Home;

/// The most bytes that a file holds.
const MOST: usize = 2 * 1024 * 1024;
/// The digits in the name of a file, so that there are never more than 256. Models that share one
/// keep their answers side by side.
const PLACES: usize = 2;
/// Stands for an answer that is on no shelf.
const NONE: &str = "-";

struct Recent {
    file: PathBuf,
    /// Where every checkout of the model finds them.
    shared: Option<PathBuf>,
    /// What the file held, and where in it the answer to each key is.
    before: String,
    places: HashMap<String, Range<usize>>,
    /// The answers used since.
    used: Mutex<HashMap<String, String>>,
}

static RECENT: OnceLock<Recent> = OnceLock::new();

/// Reads what the last proof of `model` used, before this one asks anything.
pub fn begin(work: &Path, model: &Path) {
    if answers::wanted() == Use::On {
        let model = model.canonicalize().unwrap_or_else(|_| model.to_owned());
        let place = |name: String| PathBuf::from("recent").join(&answers::key("recent", &name)[..PLACES]);
        let shared = Home::find().ok().map(|home| home.shared()).filter(|dir| !dir.starts_with(work));
        let shared = shared.zip(model.file_name()).map(|(dir, name)| dir.join(place(name.display().to_string())));
        let _ = RECENT.set(Recent::read(work.join(place(model.display().to_string())), shared));
    }
}

/// Keeps what this proof used for the next one.
pub fn end() {
    if let Some(recent) = RECENT.get() {
        recent.write();
    }
}

/// What is known of `key` without a look at the shelves: its answer, or that it has none.
pub(super) fn find(key: &str) -> Option<Option<Vec<String>>> {
    RECENT.get()?.find(key)
}

pub(super) fn note(key: &str, lines: Option<&[String]>) {
    if let Some(recent) = RECENT.get() {
        recent.note(key, lines);
    }
}

impl Recent {
    fn read(file: PathBuf, shared: Option<PathBuf>) -> Recent {
        let of = |file: &PathBuf| std::fs::read_to_string(file).ok();
        let before = of(&file).or_else(|| of(shared.as_ref()?)).unwrap_or_default();
        let mut places = HashMap::new();
        let mut at = 0;
        for line in before.split_inclusive('\n') {
            if let Some((key, rest)) = line.strip_suffix('\n').and_then(|l| l.split_once(' ')) {
                let from = at + key.len() + 1;
                places.insert(key.to_owned(), from..from + rest.len());
            }
            at += line.len();
        }
        Recent { file, shared, before, places, used: Mutex::default() }
    }

    fn find(&self, key: &str) -> Option<Option<Vec<String>>> {
        let mut used = self.used.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(rest) = used.get(key) {
            return read(key, rest);
        }
        let rest = &self.before[self.places.get(key)?.clone()];
        let known = read(key, rest)?;
        used.insert(key.to_owned(), rest.to_owned());
        Some(known)
    }

    fn note(&self, key: &str, lines: Option<&[String]>) {
        let mut used = self.used.lock().unwrap_or_else(PoisonError::into_inner);
        match lines {
            Some(lines) => {
                if let Some(rest) = answers::written(key, lines) {
                    used.insert(key.to_owned(), rest);
                }
            }
            // Another thread may have kept one since this one looked.
            None => {
                used.entry(key.to_owned()).or_insert_with(|| NONE.to_owned());
            }
        }
    }

    fn write(&self) {
        let used = self.used.lock().unwrap_or_else(PoisonError::into_inner);
        if used.iter().all(|(key, rest)| self.places.get(key).is_some_and(|at| self.before[at.clone()] == *rest)) {
            return;
        }
        let mut text = String::new();
        let others = self.before.lines().filter_map(|l| l.split_once(' ')).filter(|(key, _)| !used.contains_key(*key));
        for (key, rest) in used.iter().map(|(k, r)| (k.as_str(), r.as_str())).chain(others) {
            if text.len() + key.len() + rest.len() + 2 > MOST {
                break;
            }
            text.extend([key, " ", rest, "\n"]);
        }
        for file in std::iter::once(&self.file).chain(&self.shared) {
            answers::replace(file, text.as_bytes());
        }
    }
}

/// None if the entry is damaged.
fn read(key: &str, rest: &str) -> Option<Option<Vec<String>>> {
    if rest == NONE { Some(None) } else { answers::read(key, rest).map(Some) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_next_proof_finds_what_the_last_one_used_and_missed() {
        let dir = std::env::temp_dir().join(format!("danger-recent-{}", std::process::id()));
        let file = dir.join("aa");
        let lines = |word: &str| vec![word.to_owned(), "#x00ff".to_owned()];
        let first = Recent::read(file.clone(), None);
        assert_eq!(first.find("one"), None);
        first.note("one", Some(&lines("sat")));
        first.note("one", None);
        first.note("two", None);
        first.note("three", Some(&lines("unsat")));
        first.write();
        let elsewhere = Recent::read(dir.join("bb"), Some(file.clone()));
        assert_eq!(elsewhere.find("one"), Some(Some(lines("sat"))), "another checkout of the model");
        let second = Recent::read(file.clone(), None);
        assert_eq!(second.find("one"), Some(Some(lines("sat"))));
        assert_eq!(second.find("two"), Some(None));
        second.note("two", Some(&lines("unknown")));
        assert_eq!(second.find("two"), Some(Some(lines("unknown"))));
        second.write();
        let damaged = std::fs::read_to_string(&file).unwrap().replace("unsat", "sat");
        std::fs::write(&file, damaged).unwrap();
        let third = Recent::read(file.clone(), None);
        assert_eq!(third.find("two"), Some(Some(lines("unknown"))));
        assert_eq!(third.find("three"), None);
        std::fs::remove_file(&file).unwrap();
        std::fs::remove_dir(&dir).unwrap();
    }
}
