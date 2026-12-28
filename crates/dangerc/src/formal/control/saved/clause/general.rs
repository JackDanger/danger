//! Facts about each process of a set of known size, written as one about them all.
//!
//! The engine finds `!w[0].at(x) || flag[0]` and `!w[1].at(x) || flag[1]` apart. A reader wants
//! `forall a in 0..2 { !w[a].at(x) || flag[a] }`, which also outlives a change of the set's size.

use std::collections::{BTreeMap, BTreeSet};

use super::{cut, merged, parts, Clause};

/// The most processes that one fact names.
const MOST_ROLES: usize = 2;
/// The most other numbers in a fact that may each stand for a process.
const MOST_FREE: usize = 4;

/// A set of processes `name[i in 0..end]`.
pub struct Set {
    pub name: String,
    pub end: String,
}

/// How the two ways to write a fact in general differ.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reach {
    /// It may say more than the facts that it replaces, about processes that they leave out.
    Further,
    /// It says exactly what they say.
    Same,
}

/// A piece of a fact's text.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Piece {
    Text(String),
    Number(u64),
}

/// `text` cut at each decimal number that stands for itself, outside of quotes.
fn pieces(text: &str) -> Vec<Piece> {
    let mut out = vec![Piece::Text(String::new())];
    let mut rest = text.char_indices().peekable();
    let (mut quoted, mut before) = (false, ' ');
    while let Some((at, c)) = rest.next() {
        let starts = !quoted && c.is_ascii_digit() && !(before.is_alphanumeric() || matches!(before, '_' | '.'));
        if starts {
            let mut end = at + 1;
            while rest.next_if(|(_, d)| d.is_alphanumeric() || matches!(d, '_' | '.')).is_some_and(|(k, d)| {
                end = k + d.len_utf8();
                true
            }) {}
            before = '0';
            match text[at..end].parse() {
                Ok(n) => out.extend([Piece::Number(n), Piece::Text(String::new())]),
                Err(_) => push(&mut out, &text[at..end]),
            }
            continue;
        }
        if c == '"' && before != '\\' {
            quoted = !quoted;
        }
        before = if before == '\\' && c == '\\' { ' ' } else { c };
        push(&mut out, c.encode_utf8(&mut [0; 4]));
    }
    out
}

fn push(out: &mut Vec<Piece>, text: &str) {
    match out.last_mut() {
        Some(Piece::Text(last)) => last.push_str(text),
        _ => out.push(Piece::Text(text.to_owned())),
    }
}

/// The set that the number after `text` picks a process of.
fn picked<'s>(text: &str, sets: &'s [Set]) -> Option<&'s Set> {
    let text = text.strip_suffix('[')?;
    sets.iter().find(|s| {
        text.strip_suffix(s.name.as_str()).is_some_and(|before| !before.ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '.')))
    })
}

/// What one number of a general fact stands for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Same(u64),
    Role(usize),
    /// The other one of two processes.
    Other(usize),
}

struct Pattern<'s> {
    pieces: Vec<Piece>,
    /// One for each number.
    parts: Vec<Part>,
    roles: Vec<&'s Set>,
}

impl Pattern<'_> {
    fn written(&self, number: impl Fn(Part, &str) -> String) -> String {
        let mut parts = self.parts.iter();
        let mut out = String::new();
        for piece in &self.pieces {
            match piece {
                Piece::Text(text) => out.push_str(text),
                Piece::Number(_) => {
                    let written = parts.next().map_or_else(String::new, |p| number(*p, &out));
                    out.push_str(&written);
                }
            }
        }
        out
    }

    /// The fact about the processes `at`.
    fn about(&self, at: &[u64]) -> String {
        self.written(|part, _| {
            match part {
                Part::Same(n) => n,
                Part::Role(r) => at[r],
                Part::Other(r) => 1 - at[r],
            }
            .to_string()
        })
    }

    /// The fact about every process, with a name for each role.
    fn text(&self, names: &[String], types: &BTreeMap<String, String>) -> String {
        let body = self.written(|part, before| {
            let text = match part {
                Part::Same(n) => return n.to_string(),
                Part::Role(r) => names[r].clone(),
                Part::Other(r) => format!("1 - {}", names[r]),
            };
            match typed(before, types) {
                Some(ty) if part.is_plain() => format!("{text} as {ty}"),
                Some(ty) => format!("({text}) as {ty}"),
                None => text,
            }
        });
        let twins = self.roles.len() == 2 && self.roles[0].name == self.roles[1].name;
        let body = if twins { format!("{} == {} || {body}", names[0], names[1]) } else { body };
        self.roles.iter().zip(names).rev().fold(body, |body, (set, name)| format!("forall {name} in 0..{} {{ {body} }}", set.end))
    }
}

impl Part {
    fn is_plain(self) -> bool {
        !matches!(self, Part::Other(_))
    }
}

/// The type to write an index as after `before`, if that compares it with a word of another type.
fn typed<'t>(before: &str, types: &'t BTreeMap<String, String>) -> Option<&'t str> {
    let left = [" == ", " != ", " < ", " <= ", " > ", " >= "].iter().find_map(|by| before.strip_suffix(by))?;
    let left = if let Some(array) = left.strip_suffix(']') { array.rsplit_once('[')?.0 } else { left };
    let start = left.rfind(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.'))).map_or(0, |at| at + 1);
    types.get(&left[start..]).map(String::as_str).filter(|ty| *ty != "usize")
}

/// The same fact however its conditions are ordered.
fn plain(text: &str) -> String {
    let Some(mut clause) = Clause::read(text) else { return text.to_owned() };
    clause.when.sort();
    if let Some(body) = &mut clause.body {
        let mut all = cut(body, " || ");
        all.sort_unstable();
        *body = all.join(" || ");
    }
    clause.text()
}

/// Each choice of `count` different processes, given how many each role has.
fn choices(roles: &[&Set], size: &BTreeMap<&str, u64>) -> Vec<Vec<u64>> {
    let mut all = vec![Vec::new()];
    for (r, set) in roles.iter().enumerate() {
        let of = |done: &Vec<u64>| -> Vec<Vec<u64>> {
            let free = |n: &u64| !(0..r).any(|k| roles[k].name == set.name && done[k] == *n);
            (0..size[set.name.as_str()]).filter(free).map(|n| [done.as_slice(), &[n]].concat()).collect()
        };
        all = all.iter().flat_map(of).collect();
    }
    all
}

/// Every way to read `text` as a fact about the processes that it names, with who they are.
fn patterns<'s>(text: &str, sets: &'s [Set], size: &BTreeMap<&str, u64>) -> Vec<Pattern<'s>> {
    let pieces = pieces(text);
    let mut roles: Vec<(&Set, u64)> = Vec::new();
    let mut fixed: Vec<Option<Part>> = Vec::new();
    let mut numbers = Vec::new();
    for (k, piece) in pieces.iter().enumerate() {
        let Piece::Number(n) = piece else { continue };
        numbers.push(*n);
        let Some(Piece::Text(before)) = pieces.get(k.wrapping_sub(1)) else { return Vec::new() };
        fixed.push(picked(before, sets).map(|set| {
            let role = roles.iter().position(|(s, m)| s.name == set.name && m == n).unwrap_or_else(|| {
                roles.push((set, *n));
                roles.len() - 1
            });
            Part::Role(role)
        }));
    }
    if roles.is_empty() || roles.len() > MOST_ROLES || fixed.iter().filter(|f| f.is_none()).count() > MOST_FREE {
        return Vec::new();
    }
    let mut all: Vec<Vec<Part>> = vec![Vec::new()];
    for (n, fixed) in numbers.iter().zip(fixed) {
        let mut may = vec![fixed.unwrap_or(Part::Same(*n))];
        if fixed.is_none() {
            may.extend((0..roles.len()).filter(|r| roles[*r].1 == *n).map(Part::Role));
            let pair = |r: &usize| size[roles[*r].0.name.as_str()] == 2 && roles[*r].1 + n == 1;
            may.extend((0..roles.len()).filter(pair).filter(|_| roles.len() == 1).map(Part::Other));
        }
        all = all.iter().flat_map(|done| may.iter().map(|one| [done.as_slice(), &[*one]].concat())).collect();
    }
    let roles: Vec<&Set> = roles.into_iter().map(|r| r.0).collect();
    all.into_iter().map(|parts| Pattern { pieces: pieces.clone(), parts, roles: roles.clone() }).collect()
}

/// Names that no fact uses.
fn unused(facts: &[String]) -> Vec<String> {
    let used: BTreeSet<&str> = facts.iter().flat_map(|f| f.split(|c: char| !(c.is_alphanumeric() || c == '_'))).collect();
    (b'a'..=b'z').map(|c| char::from(c).to_string()).filter(|c| !used.contains(c.as_str())).take(MOST_ROLES).collect()
}

/// The same facts with those about each process of a set written once, or nothing if there are none.
/// `types` gives the type of each shared word.
pub fn general(facts: &[String], sets: &[Set], types: &BTreeMap<String, String>, reach: Reach) -> Option<Vec<String>> {
    let names = unused(facts);
    if names.len() < MOST_ROLES {
        return None;
    }
    let mut left: Vec<String> = Vec::new();
    for fact in facts {
        let split = parts(fact);
        left.extend(if split.is_empty() { vec![fact.clone()] } else { split });
    }
    let mut size: BTreeMap<&str, u64> = BTreeMap::new();
    for set in sets {
        let named = left.iter().flat_map(|f| {
            let all = pieces(f);
            let of = all.windows(2).filter_map(|w| match w {
                [Piece::Text(before), Piece::Number(n)] if picked(before, sets).is_some_and(|s| s.name == set.name) => Some(n + 1),
                _ => None,
            });
            of.collect::<Vec<_>>()
        });
        let most = set.end.parse().unwrap_or_else(|_| named.max().unwrap_or(0));
        size.insert(&set.name, most.min(16));
    }
    let mut out = Vec::new();
    let mut changed = false;
    while !left.is_empty() {
        let fact = left.remove(0);
        let mut best: Option<(Vec<String>, String)> = None;
        for pattern in patterns(&fact, sets, &size) {
            let all: BTreeSet<String> = choices(&pattern.roles, &size).iter().map(|at| plain(&pattern.about(at))).collect();
            let found: Vec<String> = left.iter().filter(|f| all.contains(&plain(f))).cloned().collect();
            let known: BTreeSet<String> = found.iter().chain([&fact]).map(|f| plain(f)).collect();
            let enough = if reach == Reach::Same { known.len() == all.len() } else { known.len() > 1 };
            if enough && all.len() > 1 && best.as_ref().is_none_or(|(b, _)| found.len() > b.len()) {
                best = Some((found, pattern.text(&names, types)));
            }
        }
        match best {
            Some((found, text)) => {
                left.retain(|f| !found.contains(f));
                out.push(text);
                changed = true;
            }
            None => out.push(fact),
        }
    }
    changed.then(|| merged(out))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(facts: &[&str], end: &str, reach: Reach) -> Vec<String> {
        let facts: Vec<String> = facts.iter().map(|f| (*f).to_owned()).collect();
        let sets = [Set { name: "w".into(), end: end.into() }];
        let types = BTreeMap::from([("turn".to_owned(), "u8".to_owned()), ("who".to_owned(), "usize".to_owned())]);
        general(&facts, &sets, &types, reach).unwrap_or(facts)
    }

    #[test]
    fn a_fact_about_each_process_is_written_once() {
        assert_eq!(of(&["!w[0].at(x) || flag[0]", "!w[1].at(x) || flag[1]"], "2", Reach::Same), ["forall a in 0..2 { !w[a].at(x) || flag[a] }"]);
        assert_eq!(of(&["!w[0].at(x) || flag[1]", "!w[1].at(x) || flag[0]"], "2", Reach::Same), ["forall a in 0..2 { !w[a].at(x) || flag[1 - a] }"]);
        assert_eq!(of(&["!w[0].at(x) || n == 0", "!w[1].at(x) || n == 0"], "2", Reach::Same), ["forall a in 0..2 { !w[a].at(x) || n == 0 }"]);
        assert_eq!(of(&["!w[0].at(x) || turn == 0", "!w[1].at(x) || turn == 1"], "2", Reach::Same), ["forall a in 0..2 { !w[a].at(x) || turn == a as u8 }"]);
        let merged = ["!(w[0].at(x) || w[0].at(\"load flag[1]\")) || y", "!(w[1].at(\"load flag[1]\") || w[1].at(x)) || y"];
        assert_eq!(of(&merged, "2", Reach::Same), ["forall a in 0..2 { !(w[a].at(x) || w[a].at(\"load flag[1]\")) || y }"]);
    }

    #[test]
    fn a_fact_about_two_processes_is_written_once_whatever_the_order_of_its_conditions() {
        let two = ["!(w[0].at(x) && w[1].at(y)) || who == 0", "!(w[0].at(y) && w[1].at(x)) || who == 1"];
        assert_eq!(of(&two, "2", Reach::Same), ["forall a in 0..2 { forall b in 0..2 { a == b || !(w[a].at(x) && w[b].at(y)) || who == a } }"]);
    }

    #[test]
    fn a_fact_that_leaves_a_process_out_is_only_general_if_it_may_say_more() {
        let some = ["!w[0].at(x) || flag[0]", "!w[1].at(x) || flag[1]"];
        assert_eq!(of(&some, "3", Reach::Same), some);
        assert_eq!(of(&some, "3", Reach::Further), ["forall a in 0..3 { !w[a].at(x) || flag[a] }"]);
        assert_eq!(of(&some, "N", Reach::Same), ["forall a in 0..N { !w[a].at(x) || flag[a] }"]);
        for apart in [&["!w[0].at(x)", "!w[1].at(y)"][..], &["n == 0", "n != 1"], &["!aw[0].at(x)", "!aw[1].at(x)"], &["!w[0].at(x) || n == 3", "!w[1].at(x) || n == 4"]] {
            assert_eq!(of(apart, "2", Reach::Further), apart);
        }
    }
}
