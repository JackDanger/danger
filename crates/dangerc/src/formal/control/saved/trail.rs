//! What the questions of a proof needed, but for the smallest, kept in its file: which hypotheses, and which way of asking.
//!
//! Most of the work of a question goes to finding them. A check starts from what the file names
//! and asks the solver all the same, so a wrong trail costs time and never proves a claim. Only a line that may
//! overflow or panic is not asked about again, where every claim of the file allows for that ([`grant`]), and several claims
//! that the solver gave up on together are asked about one by one. An entry is found by the
//! terms of its question ([`super::super::term::prints`]), so after an edit those of other questions still serve.

use std::collections::BTreeMap;
use std::sync::Mutex;

use super::super::eval::Kind;

/// The work of a question that is worth an entry. What a question needs is found by one counterexample after
/// another, each of which is asked for again by every check that has no entry. Less than this makes files longer
/// and checks no faster.
pub const COSTLY: u64 = 3_000;
/// The only way of a question that nothing settled.
const OPEN: u32 = 64;
/// The most entries of a file.
const MOST: usize = 1000;
const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
/// How many letters go on a line, a multiple of four.
const WIDTH: usize = 96;

/// What one question needed.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Needed {
    /// For each part of its claim.
    pub parts: Vec<Part>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Part {
    /// What settled it, or zero.
    pub way: u32,
    /// The places of its hypotheses among those that the question may use.
    pub places: Vec<u32>,
}

impl Needed {
    fn size(&self) -> usize {
        self.parts.iter().map(|part| part.places.len()).sum()
    }
}

/// A question, what it needed and its work.
pub type Note = (Name, Needed, u64);

pub type Trail = BTreeMap<u32, Needed>;

/// What became of the questions that rest on all facts at once and are worth an entry. What a search says of one is of
/// no use to a check, which knows only the facts of the file, so they are noted once those are chosen.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Whole {
    #[default]
    Unasked,
    Asked,
    /// The facts are chosen.
    Noted,
}

#[derive(Default)]
struct Walked {
    known: Trail,
    /// Those of `known` that a question asked for.
    used: Trail,
    new: Trail,
    /// What the file says may happen in every claim that it proves.
    given: Vec<Kind>,
    whole: Whole,
}

static WALKED: Mutex<Walked> = Mutex::new(Walked { known: Trail::new(), used: Trail::new(), new: Trail::new(), given: Vec::new(), whole: Whole::Unasked });

/// Names a question by what its terms say. It is the same in every build and on every machine.
#[derive(Clone, Copy, Debug)]
pub struct Name(u64);

impl Name {
    pub fn of(places: usize) -> Name {
        Name(0xcbf2_9ce4_8422_2325).and(places as u64)
    }

    pub fn and(self, print: u64) -> Name {
        Name(print.to_le_bytes().into_iter().fold(self.0, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)))
    }

    pub fn short(self) -> u32 {
        (self.0 ^ (self.0 >> 32)) as u32
    }
}

/// Starts questions from what `trail` says.
pub fn follow(trail: &Trail) {
    if !trail.is_empty() {
        WALKED.lock().unwrap().known.extend(trail.clone());
    }
}

/// Takes the file's word for the lines that it says may do one of `given`, which no claim of it rules out.
/// So a wrong entry leaves such a line open and takes nothing from any claim.
pub fn grant(given: Vec<Kind>) {
    WALKED.lock().unwrap().given = given;
}

/// Whether to note now what a question needs that rests on all facts at once.
pub fn notes_whole() -> bool {
    let mut walked = WALKED.lock().unwrap();
    if walked.whole == Whole::Unasked {
        walked.whole = Whole::Asked;
    }
    walked.whole == Whole::Noted
}

/// Whether there was such a question. From now on they are noted.
pub fn note_whole() -> bool {
    std::mem::replace(&mut WALKED.lock().unwrap().whole, Whole::Noted) == Whole::Asked
}

/// Whether [`is_open`] may be so of any question.
pub fn grants() -> bool {
    !WALKED.lock().unwrap().given.is_empty()
}

/// Whether the file says that nothing rules out `kind` in the question `name`.
pub fn is_open(name: Name, kind: Kind) -> bool {
    let walked = WALKED.lock().unwrap();
    walked.given.contains(&kind) && walked.known.get(&name.short()).is_some_and(|needed| matches!(&needed.parts[..], [part] if part.way == OPEN))
}

/// Whether the file says that it is of no use to ask the question `name`, since the solver gives up on it.
pub fn is_vain(name: Name) -> bool {
    ask(name).is_some_and(|needed| matches!(&needed.parts[..], [part] if part.way == OPEN))
}

/// What to note of a question that nothing settled.
pub fn open(name: Name) -> Note {
    (name, Needed { parts: vec![Part { way: OPEN, places: Vec::new() }] }, COSTLY)
}

/// Starts every question from nothing again.
pub fn forget() {
    *WALKED.lock().unwrap() = Walked::default();
}

/// How many entries are known, on which the work of an attempt depends.
pub fn known() -> usize {
    WALKED.lock().unwrap().known.len()
}

pub fn ask(name: Name) -> Option<Needed> {
    WALKED.lock().unwrap().known.get(&name.short()).cloned()
}

/// Whether a question that took `work` is worth an entry.
pub fn is_costly(work: u64) -> bool {
    work >= COSTLY
}

/// Notes what a question with a proof needed, after `work`.
pub fn note((name, needed, work): Note) {
    let mut walked = WALKED.lock().unwrap();
    let name = name.short();
    let to = if walked.known.contains_key(&name) {
        &mut walked.used
    } else if is_costly(work) {
        &mut walked.new
    } else {
        return;
    };
    // Several attempts may ask the same, in any order.
    let kept = to.entry(name).or_insert_with(|| needed.clone());
    if (needed.size(), &needed) < (kept.size(), kept) {
        *kept = needed;
    }
}

/// What a file that said `old` is to say now. It stays as it is unless a costly question had no entry. `alone`
/// says that the file is about nothing but what this run asked.
pub fn walked(old: &Trail, alone: bool) -> Trail {
    let walked = WALKED.lock().unwrap();
    if walked.new.is_empty() && !old.is_empty() {
        return old.clone();
    }
    let kept = if alone { &walked.used } else { old };
    walked.new.iter().chain(kept).take(MOST).map(|(name, needed)| (*name, needed.clone())).collect()
}

/// The lines of a file that say `trail`.
pub fn written(trail: &Trail) -> Vec<String> {
    let mut bytes = Vec::new();
    for (name, needed) in trail {
        bytes.extend(name.to_le_bytes());
        number(&mut bytes, needed.parts.len() as u32);
        for Part { way, places } in &needed.parts {
            number(&mut bytes, *way);
            number(&mut bytes, places.len() as u32);
            let mut next = 0;
            for place in places {
                number(&mut bytes, place - next);
                next = place + 1;
            }
        }
    }
    let letters: Vec<u8> = bytes
        .chunks(3)
        .flat_map(|c| {
            let word = c.iter().fold(0, |w, b| (w << 8) | u32::from(*b)) << (8 * (3 - c.len()));
            (0..=c.len()).map(move |k| ALPHABET[(word >> (18 - 6 * k)) as usize & 63])
        })
        .collect();
    letters.chunks(WIDTH).map(|line| String::from_utf8_lossy(line).into_owned()).collect()
}

/// Nothing if `text` is not what [`written`] gives.
pub fn read(text: &str) -> Option<Trail> {
    let mut bytes = Vec::new();
    for c in text.as_bytes().chunks(4) {
        let word = c.iter().try_fold(0u32, |w, l| Some((w << 6) | ALPHABET.iter().position(|a| a == l)? as u32))? << (6 * (4 - c.len()));
        bytes.extend(word.to_be_bytes()[1..].iter().take(c.len() - 1));
    }
    let mut trail = Trail::new();
    let mut left = bytes.as_slice();
    while !left.is_empty() {
        let (name, rest) = left.split_first_chunk::<4>()?;
        left = rest;
        let mut parts = Vec::new();
        for _ in 0..taken(&mut left)? {
            let (way, count) = (taken(&mut left)?, taken(&mut left)?);
            let mut next = 0u32;
            let mut places = Vec::new();
            for _ in 0..count {
                let place = next.checked_add(taken(&mut left)?)?;
                places.push(place);
                next = place.checked_add(1)?;
            }
            parts.push(Part { way, places });
        }
        trail.insert(u32::from_le_bytes(*name), Needed { parts });
    }
    Some(trail)
}

/// Seven bits a byte, the lowest first.
fn number(out: &mut Vec<u8>, mut n: u32) {
    while n > 127 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn taken(left: &mut &[u8]) -> Option<u32> {
    let mut out = 0;
    for shift in (0..32).step_by(7) {
        let (byte, rest) = left.split_first()?;
        *left = rest;
        out |= u32::from(byte & 127) << shift;
        if byte & 128 == 0 {
            return Some(out);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_is_taken_as_open_only_where_every_claim_allows_it() {
        let name = Name::of(7_100_001);
        let (_, needed, _) = open(name);
        follow(&Trail::from([(name.short(), needed), (Name::of(7_100_002).short(), Needed::default())]));
        assert!(!is_open(name, Kind::Overflow));
        grant(vec![Kind::Overflow]);
        assert!(is_open(name, Kind::Overflow) && !is_open(name, Kind::Panic) && !is_open(Name::of(7_100_002), Kind::Overflow));
        grant(Vec::new());
        assert!(!is_open(name, Kind::Overflow));
    }

    #[test]
    fn a_trail_reads_back_as_it_was_written() {
        for entries in 0..9u32 {
            let part = |k: u32, w: u32| Part { way: w * 45, places: (w..k * 40).filter(|p| p % (k + 1) != 0).map(|p| p * p * 97).collect() };
            let needed = |k: u32| Needed { parts: (0..k % 4).map(|w| part(k, w)).collect() };
            let trail: Trail = (0..entries).map(|k| (k.wrapping_mul(0x9e37_79b9), needed(k))).collect();
            let lines = written(&trail);
            assert!(lines.iter().all(|l| l.len() <= WIDTH), "{lines:?}");
            assert_eq!(read(&lines.concat()), Some(trail));
        }
        assert_eq!(read("no trail!"), None);
        assert_eq!(read("AAAA"), None);
    }
}
