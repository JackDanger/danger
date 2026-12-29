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

use super::recent;
use crate::cli::toolchain::sha256_bytes;

/// The size at which a file forgets the older half of its answers. There are at most 4096 files on
/// each [`Shelf`].
const FULL: u64 = 64 * 1024;
/// An answer longer than this is not kept.
const LONG: usize = 32 * 1024;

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
pub(in super::super) fn name(z3: &Path, options: &[String]) -> Option<String> {
    let file = z3.canonicalize().ok()?;
    let about = file.metadata().ok()?;
    let age = about.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
    Some(sha256_bytes(format!("1\n{}\n{}\n{}\n{options:?}", file.display(), about.len(), age.as_nanos()).as_bytes()))
}

/// The key of a question that follows those of `before`.
pub(in super::super) fn key(before: &str, text: &str) -> String {
    sha256_bytes(format!("{before}\n{text}").as_bytes())
}

/// Where answers are kept. A full shelf forgets its oldest, so what took long stands apart from the
/// many that did not.
#[derive(Clone, Copy)]
pub(super) enum Shelf {
    /// What Danger found without z3.
    Quick,
    Usual,
    /// What took at least [`SLOW`].
    Slow,
}

pub(super) const SLOW: std::time::Duration = std::time::Duration::from_millis(300);

impl Shelf {
    fn dir(self) -> Option<PathBuf> {
        static SHARED: OnceLock<Option<PathBuf>> = OnceLock::new();
        let shared = SHARED.get_or_init(|| Some(crate::home::Home::find().ok()?.shared())).as_deref()?;
        Some(shared.join(match self {
            Shelf::Quick => "answers-quick",
            Shelf::Usual => "answers",
            Shelf::Slow => "answers-slow",
        }))
    }
}

/// Writes each word without its leading zeros, since most words of a model are small: `#x00ff` is
/// `#4xff`, which Z3 never writes.
fn short(text: &str) -> String {
    let mut out = String::new();
    let mut parts = text.split("#x");
    out.push_str(parts.next().unwrap_or_default());
    for part in parts {
        let digits = part.bytes().take_while(u8::is_ascii_hexdigit).count();
        let (word, rest) = part.split_at(digits);
        out.push_str(&format!("#{digits}x{}{rest}", word.trim_start_matches('0')));
    }
    out
}

/// What [`short`] was given. None if it cannot have written this.
fn long(text: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('#') {
        out.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        let count = rest.bytes().take_while(u8::is_ascii_digit).count();
        if count == 0 {
            continue;
        }
        let digits: usize = rest[..count].parse().ok().filter(|n| *n <= 64)?;
        rest = rest[count..].strip_prefix('x')?;
        let kept = rest.bytes().take_while(u8::is_ascii_hexdigit).count();
        out.push('x');
        (kept..digits).for_each(|_| out.push('0'));
        out.push_str(&rest[..kept]);
        rest = &rest[kept..];
    }
    out.push_str(rest);
    Some(out)
}

fn sum(key: &str, lines: &str) -> String {
    sha256_bytes(format!("{key} {lines}").as_bytes())[..16].to_owned()
}

/// The lines of one answer, if it was kept on one of these and is whole.
pub(super) fn find(key: &str, shelves: &[Shelf]) -> Option<Vec<String>> {
    if let Some(known) = recent::find(key) {
        return known;
    }
    let found = shelves.iter().find_map(|s| find_in(&s.dir()?, key));
    recent::note(key, found.as_deref());
    found
}

/// Where an answer of z3 may be.
pub(super) const OF_Z3: [Shelf; 2] = [Shelf::Usual, Shelf::Slow];

fn find_in(dir: &Path, key: &str) -> Option<Vec<String>> {
    let all = std::fs::read(dir.join(&key[..3])).ok()?;
    let all = String::from_utf8_lossy(&all);
    all.lines().rev().filter_map(|l| l.strip_prefix(key)?.strip_prefix(' ')).find_map(|rest| read(key, rest))
}

/// The lines of an answer from what [`written`] made of them. None if it is damaged.
pub(super) fn read(key: &str, rest: &str) -> Option<Vec<String>> {
    let (check, lines) = rest.split_once(' ')?;
    if check != sum(key, lines) {
        return None;
    }
    Some(long(lines)?.split('\t').map(str::to_owned).collect())
}

/// What stands after the key of an answer. None if it cannot be kept.
pub(super) fn written(key: &str, lines: &[String]) -> Option<String> {
    let given = lines.join("\t");
    let text = short(&given);
    let whole = !lines.is_empty() && text.len() <= LONG && !text.contains('\n') && text.matches('\t').count() + 1 == lines.len();
    (whole && long(&text).as_ref() == Some(&given)).then(|| format!("{} {text}", sum(key, &text)))
}

/// Losing an answer costs time and nothing else, so nothing here is an error.
pub(super) fn keep(key: &str, shelf: Shelf, lines: &[String]) {
    recent::note(key, Some(lines));
    if let Some(dir) = shelf.dir() {
        keep_in(&dir, key, lines);
    }
}

fn keep_in(dir: &Path, key: &str, lines: &[String]) {
    let Some(rest) = written(key, lines) else { return };
    let file = dir.join(&key[..3]);
    let _ = std::fs::create_dir_all(dir);
    if file.metadata().is_ok_and(|m| m.len() > FULL) {
        forget_older(&file);
    }
    // One write, so that what two commands add at once stays apart.
    if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(file) {
        let _ = file.write_all(format!("{key} {rest}\n").as_bytes());
    }
}

fn forget_older(file: &Path) {
    let Ok(all) = std::fs::read(file) else { return };
    let newer = &all[all.len() / 2..];
    let from = newer.iter().position(|&b| b == b'\n').map_or(newer.len(), |n| n + 1);
    replace(file, &newer[from..]);
}

/// Puts a file in place at once, so that no command reads half of it.
pub(super) fn replace(file: &Path, all: &[u8]) {
    let Some(dir) = file.parent() else { return };
    let _ = std::fs::create_dir_all(dir);
    let own = dir.join(format!("own-{}-{:?}", std::process::id(), std::thread::current().id()));
    if std::fs::write(&own, all).is_err() || std::fs::rename(&own, file).is_err() {
        let _ = std::fs::remove_file(&own);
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
    fn words_are_written_short_and_read_back() {
        for text in ["#x00000000000000ff", "#x0000 #b0101 ((as const (Array A B)) #x0a)", "sat", "(store #xffff #x00a #x0)", "#", "a #3 b"] {
            assert!(long(&short(text)).is_none_or(|t| t == text), "{text}");
        }
        assert_eq!(short("#x00000000000000ff #x00"), "#16xff #2x");
        assert_eq!(long("#16xff #2x").as_deref(), Some("#x00000000000000ff #x00"));
    }

    #[test]
    fn a_full_file_keeps_its_newer_answers() {
        let dir = std::env::temp_dir().join(format!("danger-answers-full-{}", std::process::id()));
        let keys: Vec<String> = (0..1500).map(|n| format!("abc{}", &key("", &n.to_string())[3..])).collect();
        keys.iter().for_each(|k| keep_in(&dir, k, &["sat".to_owned()]));
        assert!(dir.join("abc").metadata().unwrap().len() < 2 * FULL);
        assert!(find_in(&dir, &keys[0]).is_none() && find_in(&dir, &keys[1499]).is_some());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
