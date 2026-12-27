//! What z3 answered before, so that the same question is not put to it twice.
//!
//! An answer is kept under everything it depends on: the z3 program, and every byte sent to it since
//! its last reset. Searches are limited in work and not in time, so z3 would say the same again. An
//! answer that time cut short is never kept.
//!
//! `DANGER_PROVE_ANSWERS=off` asks z3 every time. `verify` does too, and fails if it now says
//! something else.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::cli::toolchain::sha256_bytes;

/// The size at which a file forgets the older half of its answers. There are at most 4096 files.
const FULL: u64 = 32 * 1024;
/// An answer longer than this is not kept.
const LONG: usize = 4 * 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Use {
    Off,
    Verify,
    On,
}

pub(super) fn wanted() -> Use {
    static WANTED: OnceLock<Use> = OnceLock::new();
    *WANTED.get_or_init(|| match std::env::var("DANGER_PROVE_ANSWERS").as_deref() {
        Ok("off") => Use::Off,
        Ok("verify") => Use::Verify,
        _ => Use::On,
    })
}

/// Names the z3 program that answers. None if there is none.
pub(super) fn name(z3: &Path, options: &[String]) -> Option<String> {
    let file = z3.canonicalize().ok()?;
    let about = file.metadata().ok()?;
    let age = about.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(sha256_bytes(format!("1\n{}\n{}\n{}\n{options:?}", file.display(), about.len(), age.as_nanos()).as_bytes()))
}

/// The key of a question that follows those of `before`.
pub(super) fn key(before: &str, text: &str) -> String {
    sha256_bytes(format!("{before}\n{text}").as_bytes())
}

fn dir() -> Option<&'static Path> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| Some(crate::home::Home::find().ok()?.shared().join("answers"))).as_deref()
}

fn sum(key: &str, lines: &str) -> String {
    sha256_bytes(format!("{key} {lines}").as_bytes())[..16].to_owned()
}

/// The lines of one answer, if it was kept and is whole.
pub(super) fn find(key: &str) -> Option<Vec<String>> {
    find_in(dir()?, key)
}

fn find_in(dir: &Path, key: &str) -> Option<Vec<String>> {
    let all = std::fs::read(dir.join(&key[..3])).ok()?;
    let all = String::from_utf8_lossy(&all);
    let kept = all.lines().rev().filter_map(|l| l.strip_prefix(key)?.strip_prefix(' ')?.split_once(' '));
    let mut whole = kept.filter(|(check, lines)| *check == sum(key, lines));
    whole.next().map(|(_, lines)| lines.split('\t').map(str::to_owned).collect())
}

/// Losing an answer costs time and nothing else, so nothing here is an error.
pub(super) fn keep(key: &str, lines: &[String]) {
    if let Some(dir) = dir() {
        keep_in(dir, key, lines);
    }
}

fn keep_in(dir: &Path, key: &str, lines: &[String]) {
    let text = lines.join("\t");
    if lines.is_empty() || text.len() > LONG || text.contains('\n') || text.matches('\t').count() + 1 != lines.len() {
        return;
    }
    let file = dir.join(&key[..3]);
    let _ = std::fs::create_dir_all(dir);
    if file.metadata().is_ok_and(|m| m.len() > FULL) {
        forget_older(dir, &file);
    }
    // One write, so that what two commands add at once stays apart.
    if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(file) {
        let _ = file.write_all(format!("{key} {} {text}\n", sum(key, &text)).as_bytes());
    }
}

fn forget_older(dir: &Path, file: &Path) {
    let Ok(all) = std::fs::read(file) else { return };
    let newer = &all[all.len() / 2..];
    let from = newer.iter().position(|&b| b == b'\n').map_or(newer.len(), |n| n + 1);
    let own = dir.join(format!("own-{}-{:?}", std::process::id(), std::thread::current().id()));
    if std::fs::write(&own, &newer[from..]).is_ok() {
        let _ = std::fs::rename(&own, file);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_whole_answer_to_the_same_question_is_found() {
        let dir = std::env::temp_dir().join(format!("danger-answers-{}", std::process::id()));
        let (one, two) = (key("", "one"), key("", "two"));
        let lines = ["unsat".to_owned(), "(:rlimit 7)".to_owned()];
        keep_in(&dir, &one, &lines);
        assert_eq!(find_in(&dir, &one).as_deref(), Some(&lines[..]));
        assert_eq!(find_in(&dir, &two), None);
        let file = dir.join(&one[..3]);
        let damaged = std::fs::read_to_string(&file).unwrap().replace("unsat", "sat");
        std::fs::write(&file, damaged).unwrap();
        assert_eq!(find_in(&dir, &one), None);
        keep_in(&dir, &one, &lines);
        assert_eq!(find_in(&dir, &one).as_deref(), Some(&lines[..]));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_full_file_keeps_its_newer_answers() {
        let dir = std::env::temp_dir().join(format!("danger-answers-full-{}", std::process::id()));
        let keys: Vec<String> = (0..600).map(|n| format!("abc{}", &key("", &n.to_string())[3..])).collect();
        keys.iter().for_each(|k| keep_in(&dir, k, &["sat".to_owned()]));
        assert!(dir.join("abc").metadata().unwrap().len() < 2 * FULL);
        assert!(find_in(&dir, &keys[0]).is_none() && find_in(&dir, &keys[599]).is_some());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
