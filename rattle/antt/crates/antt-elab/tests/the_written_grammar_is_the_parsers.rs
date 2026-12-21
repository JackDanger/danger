// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Appendix A of the elaborator's specification (docs/elaborator/appendix-grammar-and-names.md) is the grammar that `parse.rs` reads. This program reads
//! the appendix, turns it into plain rules, and holds an Earley recognizer over those rules to the parser: what the parser reads the grammar derives, and
//! what the grammar derives the parser reads, except for the conditions that the appendix lists above the grammar.

#[allow(dead_code)] // (this program uses a part of the generator)
mod common;

use antt_elab::token::TokKind::{self, *};
use antt_elab::token::{Token, lex};
use antt_text::hashed::Set;
use common::Rng;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const MEND: &str =
    "if the parser is right, mend Appendix A in docs/elaborator/appendix-grammar-and-names.md";

/// Names that are words only where the grammar quotes them.
const WORDS_BY_POSITION: [&str; 9] = [
    "pattern",
    "instance",
    "instances",
    "syntax",
    "←",
    "*",
    "+",
    "⊔",
    "≥",
];

/// Whether a token of this kind and this text is a certain terminal.
type Is = dyn Fn(TokKind, &str) -> bool;

/// The terminals that are not quoted, as the appendix's legend names them, each with the text that `spell` writes for it (none for what layout or the lexer writes).
const CLASSES: [(&str, &str, &Is); 15] = [
    ("Name", "x", &|k, _| k == Name),
    ("QName", "a.b", &|k, _| k == QName),
    ("Numeral", "0x7", &|k, _| matches!(k, Numeral(_))),
    ("BigNumeral", "9999999999", &|k, _| k == BigNumeral),
    (
        "Digits",
        "7",
        &|k, text| matches!(k, Numeral(n) if text == n.to_string()),
    ),
    ("Text", "\"t\"", &|k, _| k == Text),
    ("Proj", ".f", &|k, _| matches!(k, ProjName | ProjNum(_))),
    ("Hole", "?", &|k, _| matches!(k, Hole | NamedHole)),
    ("LevelBlank", "?ℓ1", &|_, text| {
        (text.strip_prefix("?ℓ"))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    }),
    ("SyntaxOpen", "⟦", &|k, _| k == SyntaxOpen),
    ("SyntaxBody", "", &|k, _| k == SyntaxBody),
    ("SyntaxClose", "⟧", &|k, _| k == SyntaxClose),
    ("⟨", "", &|k, _| k == VOpen),
    (";;", "", &|k, _| k == VSep),
    ("⟩", "", &|k, _| k == VClose),
];

/// The refusals that the appendix lists as what its rules cannot say, each with a text that the grammar derives and the parser refuses under that code.
const CONDITIONS: [(&str, &str); 12] = [
    ("space-round-the-dot-of-a-group", "use a .{b}"),
    ("second-module-line", "module {a}\nmodule {b}"),
    ("hole-given-to-a-module", "use (a ?)"),
    ("two-dots-beside-more", "module {a}\nuse (a ..)"),
    (
        "no-line-for-a-named-block",
        "mod a where\n  use P.{syntax ⟦◌⟧}",
    ),
    ("header-line-below-a-declaration", "f = x\nuse a"),
    ("use-above-its-block", "f = x\nuse a\nmod a where\n  f = x"),
    ("group-outside-the-header", "f = λ x.{a = b}"),
    ("package-elsewhere-in-a-header", "use a.{package.b}"),
    ("hole-in-the-value-of-an-open", "open ? use {a}"),
    ("comma-after-a-cofibration", "f : [ a, ] → b"),
    (
        "open-not-under-its-field",
        "record R : T where open f use *",
    ),
];

/// The class of the texts that the parser refuses and the grammar derives only by reading a bare `←` as a `Name`.
const ARROW: &str = "← as a name";

/// The same for a `∀` before a name, in a cofibration.
const FOR_ALL: &str = "∀ as a name";

/// Forms that no other text of [`texts`] holds.
const CORNERS: &str = "use P.{syntax ⟦◌⟧, syntax ⟪◌⟫ as ⦅◌⦆}
pattern unfoldable abbrev mutual
  g : T
module _ where
mod _ where
record O : T where
  a : T
  open a use {b}
x = unfold a b in λ (a b c : T). coe r s (i. A) coe r s (i. A) λ y. ⟦ a ⟧ ⦅ b ⦆.f.0
unfolding k = (a, b.c,)
pub instances s = (a, b)
pub y = record ? { } record _ { } hcom r s [ φ ] [ ]
pub z a b = record c { a.b = c; d = e; }
w = f a coe r s (i. A) λ y. y
v = f do a
    b → g do a
    b c do a
    b c d λ y. y
u = f do a
    b coe r s (i. A) λ y. y
t = f do a
    b
record { a = c } = b
use (p a)
unfoldable pub use (p a) as q
use p a
use p a as q
from p a use
from p a use x, y as z, syntax s, syntax s as t,
open p use x
open p use x, y, z,
record R : T where
  f : T
  open f use x
";

/// Headers, one text each, since a text has one `module` line.
const HEADERS: [&str; 9] = [
    "mod a where",
    "mod b {a} (x : T) (y : T) where\nf = x",
    "mod a (x : T) where\nuse p",
    "module {a}\nuse (p {a})\nuse (p.q {a, 0}) as r\nuse (p {a, a, a,}).{}\nuse (p {a}).{x}\nuse (p {a}).{x, y, z,}",
    "module {a} (x : T) {y : T}",
    "module (x : T)",
    "module (x : T) {y : T}",
    "use (p ..).{x}\nfrom p use *\nfrom p use * as x\nfrom p use x",
    "pub mod b where\n  use p\nmod c where\n  use p\n  use q\n  use r\npub mod d {u} (x : T) (y : T) where\n  f = x\n  use t\n  g = x\nmod d {u} x {y} ⦃z⦄ where\n  f = x\nmod e where\n  f = x\nuse e",
];

#[derive(Clone, Copy, PartialEq)]
enum Sym {
    Non(usize),
    Tok(usize),
    /// the next token is not this terminal
    Not(usize),
}

struct Rule {
    of: usize,
    rhs: Vec<Sym>,
    /// the alternative as the appendix writes it
    says: String,
    /// a bit for each terminal that can begin what it derives, and [`EMPTY`] if that can be empty
    begins: u128,
    /// the depth of its least deep derivation
    depth: usize,
}

const EMPTY: u128 = 1 << 127;

/// A rule, how much of it is read, and where it began.
type Item = (usize, usize, usize);

/// A rule, and a place in it.
type Step = (usize, usize);

/// Plain rules. Nonterminal 0 is `file`. A group, and a `?`, `*` or `+` with what it repeats, is a nonterminal with no name.
#[derive(Default)]
struct Grammar {
    terminals: Vec<(String, Box<Is>)>,
    names: Vec<String>,
    rules: Vec<Rule>,
    /// the rules of each nonterminal
    of: Vec<Vec<usize>>,
    /// where each nonterminal stands
    within: Vec<Vec<Step>>,
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The text above the grammar, and the grammar.
fn appendix() -> (String, Grammar) {
    let page = root().join("docs/elaborator/appendix-grammar-and-names.md");
    let page = std::fs::read_to_string(page).expect("the appendix is readable");
    let parts: Vec<&str> = page.split("```").collect();
    let mut words: Vec<&str> = Vec::new();
    for line in parts[1].lines() {
        let mut rest = line.split("--").next().unwrap_or_default().trim();
        while let Some(c) = rest.chars().next() {
            let len = match c {
                '\'' => 2 + rest[1..].find('\'').expect("a closing quote"),
                '(' | ')' | '|' | '?' | '*' | '+' | '!' => 1,
                _ => (rest.find(|c| " ()|?*+".contains(c))).unwrap_or(rest.len()),
            };
            words.push(&rest[..len]);
            rest = rest[len..].trim_start();
        }
    }
    let mut g = Grammar::default();
    let heads: Vec<usize> = (1..words.len()).filter(|&i| words[i] == "::=").collect();
    for name in heads.iter().map(|at| words[at - 1].to_string()) {
        assert!(!g.names.contains(&name), "`{name}` stands twice: {MEND}");
        g.nonterminal(name);
    }
    assert_eq!(g.names[0], "file", "the first rule must be `file`: {MEND}");
    for (n, &at) in heads.iter().enumerate() {
        let end = heads.get(n + 1).map_or(words.len(), |next| next - 1);
        let rest = g.alternatives(n, words[at - 1], &words[at + 1..end]);
        assert!(rest.is_empty(), "a stray `)` in `{}`: {MEND}", g.names[n]);
    }
    while g.measure() {}
    (parts[0].to_string(), g)
}

impl Grammar {
    fn terminal(&mut self, written: &str) -> usize {
        if let Some(known) = self.terminals.iter().position(|t| t.0 == written) {
            return known;
        }
        let word = written.trim_matches('\'').to_string();
        let quoted = word != written;
        // (behind `{!`, since `!}` is a token only there)
        let toks = lex(&format!("{{! {word}")).map_or(Vec::new(), |lexed| lexed.toks);
        let kind = toks.get(1).filter(|_| toks.len() == 3).map(|t| t.kind);
        let is: Box<Is> = match (CLASSES.iter().find(|c| c.0 == written), kind) {
            (Some(class), _) => Box::new(class.2),
            // (the lexer tells where it is a word)
            _ if word == "from" => Box::new(|k, _| k == Rw(antt_elab::token::Rw::From)),
            (_, Some(Name)) if quoted && WORDS_BY_POSITION.contains(&&*word) => {
                Box::new(move |k, text| k == Name && text == word)
            }
            (_, Some(kind)) if quoted && kind != Name => Box::new(move |k, _| k == kind),
            _ => panic!(
                "`{written}` is no token, no class and no word by position: {MEND}, or add it to CLASSES or WORDS_BY_POSITION in this file"
            ),
        };
        self.terminals.push((written.to_string(), is));
        self.terminals.len() - 1
    }

    fn nonterminal(&mut self, name: String) -> usize {
        self.names.push(name);
        self.of.push(Vec::new());
        self.within.push(Vec::new());
        self.names.len() - 1
    }

    fn rule(&mut self, of: usize, rhs: Vec<Sym>, says: String) {
        self.of[of].push(self.rules.len());
        for (k, sym) in rhs.iter().enumerate() {
            if let Sym::Non(n) = *sym {
                self.within[n].push((self.rules.len(), k));
            }
        }
        let (begins, depth) = (0, 99);
        self.rules.push(Rule {
            of,
            rhs,
            says,
            begins,
            depth,
        });
    }

    /// Reads the alternatives of `of`, which stands in the production `name`, up to a `)` that closes nothing. Gives the words from there on.
    fn alternatives<'w>(&mut self, of: usize, name: &str, all: &'w [&'w str]) -> &'w [&'w str] {
        let said = |from: &[&str], to: &[&str]| from[..from.len() - to.len()].join(" ");
        let (mut rhs, mut began, mut words) = (Vec::new(), all, all);
        loop {
            let here = words;
            let mut sym = match *words {
                [] | ["|" | ")", ..] => {
                    let says = format!("`{}` in `{name}`", said(began, words));
                    self.rule(of, std::mem::take(&mut rhs), says);
                    let ["|", rest @ ..] = words else {
                        return words;
                    };
                    (words, began) = (rest, rest);
                    continue;
                }
                ["(", ..] => {
                    let group = self.nonterminal(String::new());
                    words = self.alternatives(group, name, &words[1..]);
                    assert!(!words.is_empty(), "an open `(` in `{name}`: {MEND}");
                    Sym::Non(group)
                }
                ["!", word, ..] => {
                    words = &words[1..];
                    Sym::Not(self.terminal(word))
                }
                [word, ..] if word.starts_with(|c: char| c.is_ascii_lowercase()) => {
                    let known = self.names.iter().position(|n| n == word);
                    Sym::Non(known.unwrap_or_else(|| panic!("`{word}` is not defined: {MEND}")))
                }
                [word, ..] => Sym::Tok(self.terminal(word)),
            };
            words = &words[1..];
            if let [times @ ("?" | "*" | "+"), rest @ ..] = words {
                words = rest;
                let (new, it) = (self.nonterminal(String::new()), said(here, words));
                let (fewest, more) = match *times {
                    "?" => (vec![], vec![sym]),
                    "*" => (vec![], vec![Sym::Non(new), sym]),
                    _ => (vec![sym], vec![Sym::Non(new), sym]),
                };
                self.rule(new, fewest, format!("`{it}` in `{name}`, at its fewest"));
                self.rule(new, more, format!("`{it}` in `{name}`, once more"));
                sym = Sym::Non(new);
            }
            rhs.push(sym);
        }
    }

    /// One round of working out [`Rule::begins`] and [`Rule::depth`]. Whether it changed anything.
    fn measure(&mut self) -> bool {
        let mut changed = false;
        for k in 0..self.rules.len() {
            let (mut begins, mut depth) = (EMPTY, 0);
            for sym in &self.rules[k].rhs {
                let bits = match *sym {
                    Sym::Tok(t) => 1 << t,
                    Sym::Not(_) => EMPTY,
                    Sym::Non(n) => {
                        let rules = || self.of[n].iter().map(|&r| &self.rules[r]);
                        depth = depth.max(rules().fold(99, |d, r| d.min(r.depth + 1)));
                        rules().fold(0, |bits, r| bits | r.begins)
                    }
                };
                if begins & EMPTY != 0 {
                    begins = begins & !EMPTY | bits;
                }
            }
            let rule = &mut self.rules[k];
            changed |= (begins, depth) != (rule.begins, rule.depth);
            (rule.begins, rule.depth) = (begins, depth);
        }
        changed
    }

    /// The terminals that each token is, a bit each. A projection that does not touch the token before it is none. `arrow`: a bare `←` is no `Name`.
    fn bits(&self, src: &str, toks: &[Token], arrow: bool) -> Vec<u128> {
        let of = |(at, tok): (usize, &Token)| {
            let text = tok.span.text(src);
            let apart = at == 0 || toks[at - 1].span.end != tok.span.start;
            let barred = |t: &str| (t == "Proj" && apart) || (t == "Name" && arrow && text == "←");
            (self.terminals.iter().enumerate())
                .filter(|(_, t)| t.1(tok.kind, text) && !barred(&t.0))
                .fold(0, |bits, (k, _)| bits | 1 << k)
        };
        toks.iter().enumerate().map(of).collect()
    }

    /// Earley's recognizer over `toks`, of which the last is the end of the file. `Err`: the token at which no derivation goes on. Marks as `used` the rules that some derivation of the whole uses.
    fn derives(&self, toks: &[u128], used: &mut [bool]) -> Result<(), usize> {
        let next = |(rule, dot, _): Item| self.rules[rule].rhs.get(dot).copied();
        let mut sets: Vec<Vec<Item>> = vec![self.of[0].iter().map(|&r| (r, 0, 0)).collect()];
        let mut unused = false;
        for (at, &tok) in toks.iter().enumerate() {
            let (mut set, mut shifted) = (std::mem::take(&mut sets[at]), Vec::new());
            // (the nonterminals that were predicted here, and those that were completed empty here)
            let (mut predicted, mut empty) = (vec![false; self.of.len()], Vec::new());
            let (mut seen, mut k) = (Set::new(), 0);
            while let Some(&item @ (rule, dot, from)) = set.get(k) {
                let mut new = Vec::new();
                match next(item) {
                    Some(Sym::Tok(t)) if tok & 1 << t != 0 => shifted.push((rule, dot + 1, from)),
                    Some(Sym::Not(t)) if tok & 1 << t == 0 => new.push((rule, dot + 1, from)),
                    Some(Sym::Non(n)) => {
                        if !std::mem::replace(&mut predicted[n], true) {
                            let fits = |r: &&usize| self.rules[**r].begins & (tok | EMPTY) != 0;
                            set.extend(self.of[n].iter().filter(fits).map(|&r| (r, 0, at)));
                        }
                        new.extend(empty.contains(&n).then_some((rule, dot + 1, from)));
                    }
                    Some(_) => {}
                    None => {
                        let of = self.rules[rule].of;
                        unused |= !used[rule];
                        empty.extend((from == at).then_some(of));
                        let waiting = if from == at { &set } else { &sets[from] };
                        let waits = |i: &&Item| next(**i) == Some(Sym::Non(of));
                        new.extend(waiting.iter().filter(waits).map(|i| (i.0, i.1 + 1, i.2)));
                    }
                }
                set.extend(new.into_iter().filter(|i| seen.insert(*i)));
                k += 1;
            }
            // (too many readings to follow in time: the rules are very ambiguous, or the text nests some thousand deep)
            if set.len() >= 3_000 {
                return Err(at);
            }
            sets[at] = set;
            if shifted.is_empty() && at + 1 < toks.len() {
                return Err(at);
            }
            sets.push(shifted);
        }
        // back from the end, through the items that a derivation of the whole goes through
        let last = toks.len() - 1;
        let done = |of: usize, at: usize| {
            let ends = move |i: &&Item| self.rules[i.0].of == of && next(**i).is_none();
            sets[at].iter().filter(ends).copied()
        };
        let mut todo: Vec<(Item, usize)> = done(0, last).map(|i| (i, last)).collect();
        if todo.is_empty() {
            return Err(last);
        }
        let mut seen = Set::new();
        while let Some(((rule, dot, from), at)) = todo.pop().filter(|_| unused) {
            used[rule] = true;
            let Some(dot) = dot.checked_sub(1) else {
                continue;
            };
            let (before, mut more) = ((rule, dot, from), Vec::new());
            match self.rules[rule].rhs[dot] {
                Sym::Tok(_) => more.push((before, at - 1)),
                Sym::Not(_) => more.push((before, at)),
                Sym::Non(n) => (done(n, at).filter(|i| sets[i.2].contains(&before)))
                    .for_each(|i| more.extend([(i, at), (before, i.2)])),
            }
            todo.extend(more.into_iter().filter(|m| seen.insert(*m)));
        }
        Ok(())
    }

    /// A short random way up from `rule` to `file`: each step is where the nonterminal of the step before stands.
    fn road(&self, rng: &mut Rng, rule: usize) -> Vec<Step> {
        for _ in 0..10_000 {
            let mut road = vec![(rule, usize::MAX)];
            while let (Some(&(last, _)), ..20) = (road.last(), road.len()) {
                match (self.rules[last].of, &*self.within[self.rules[last].of]) {
                    (0, _) => return road,
                    (_, []) => break,
                    (_, up) => road.push(up[rng.below(up.len())]),
                }
            }
        }
        panic!("`file` does not reach {}: {MEND}", self.rules[rule].says)
    }

    /// Writes out a random derivation that goes down `road`, in a block whose items stand at column `col`. With no `room` left, each rule is less deep than the one above it.
    fn spell(&self, rng: &mut Rng, road: &[Step], room: usize, col: &mut usize, out: &mut String) {
        let (&(rule, down), below) = road.split_last().expect("a rule");
        let rhs = &self.rules[rule].rhs;
        let shares = rhs.iter().filter(|s| matches!(s, Sym::Non(_))).count();
        for (k, sym) in rhs.iter().enumerate() {
            let word = match *sym {
                Sym::Not(_) => continue,
                Sym::Tok(t) => &*self.terminals[t].0,
                Sym::Non(_) if k == down => {
                    self.spell(rng, below, room, col, out);
                    continue;
                }
                Sym::Non(n) => {
                    let fits =
                        |r: &usize| room > 0 || self.rules[*r].depth < self.rules[rule].depth;
                    let fit: Vec<usize> = self.of[n].iter().copied().filter(fits).collect();
                    let pick = [(fit[rng.below(fit.len())], usize::MAX)];
                    self.spell(rng, &pick, room.saturating_sub(1) / shares, col, out);
                    continue;
                }
            };
            match word {
                "⟨" => *col += 4,
                "⟩" => *col -= 4,
                "Proj" | "'.'" => out.truncate(out.trim_end_matches(' ').len()),
                _ => {}
            }
            // (a binder's dot has a space behind it, and no other dot has)
            let term = |n: usize| ["expr", "cof"].contains(&&*self.names[n]);
            let binds = matches!(rhs.get(k + 1), Some(&Sym::Non(n)) if term(n));
            *out += &match (word, CLASSES.iter().find(|c| c.0 == word)) {
                ("⟨" | ";;", _) => format!("\n{}", " ".repeat(*col)),
                ("⟩", _) => format!("\n{}", " ".repeat(*col + 2)),
                ("'.'", _) if !binds => ".".to_string(),
                ("QName", _) if rng.chance(10) => "package.a ".to_string(),
                ("Name", _) if out.ends_with("syntax ") => "⟪◌⟫ ".to_string(),
                ("Name", _) if out.ends_with("⟫ as ") => "⦅◌⦆ ".to_string(),
                ("Name", _) if rng.chance(5) => format!("{} ", rng.pick(&WORDS_BY_POSITION)),
                (_, class) => format!("{} ", class.map_or(word.trim_matches('\''), |c| c.1)),
            };
        }
    }

    /// What the parser and the grammar make of `src`: the class that it falls in, or how they disagree.
    fn judge(&self, src: &str, used: &mut [bool]) -> Result<&'static str, String> {
        let Ok(toks) = lex(src).and_then(|raw| antt_elab::layout::layout(src, raw)) else {
            return Ok("not lexed or laid out");
        };
        let parsed = antt_elab::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED);
        let mut derives = |arrow| self.derives(&self.bits(src, &toks.toks, arrow), used);
        let no_dot = |three: &[antt_elab::token::Token]| {
            three[0].span.text(src) == "∀" && three[2].span.text(src) != "."
        };
        match (parsed, derives(false)) {
            (Ok(_), Ok(())) => Ok("read by both"),
            (Err(_), Err(_)) => Ok("refused by both"),
            (Ok(_), Err(at)) => Err(format!(
                "the parser reads this text, and the grammar stops on line {} at `{}` ({:?}): {MEND}. (It also stops where a text nests some thousand deep: keep such a text out of the folders that this test reads.)",
                toks.toks[at].line + 1,
                toks.toks[at].span.text(src),
                toks.toks[at].kind,
            )),
            (Err(e), Ok(())) => match e.message.matter().map_or("", |m| m.code()) {
                code if CONDITIONS.iter().any(|c| c.0 == code) => Ok(code),
                _ if derives(true).is_err() => Ok(ARROW),
                _ if toks.toks.windows(3).any(no_dot) => Ok(FOR_ALL),
                code => Err(format!(
                    "the grammar derives this text, and the parser refuses it (`{code}`; {}): {MEND}; if no rule can say it, list the code above the grammar and in CONDITIONS",
                    e.render(src)
                )),
            },
        }
    }
}

/// The surface files under `dir`, in sorted order.
fn files(dir: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("an entry").path()).collect();
    paths.sort();
    let ends = |path: &Path, end: &str| path.to_string_lossy().ends_with(end);
    let under = |path: PathBuf| match path.is_dir() {
        true => files(&path),
        false if ends(&path, ".antt") && !ends(&path, ".core.antt") => vec![path],
        false => Vec::new(),
    };
    paths.into_iter().flat_map(under).collect()
}

/// Texts that the parser reads, each with a name.
fn texts() -> Vec<(String, String)> {
    let whole = [
        "crates/antt-elab/tests/fmt",
        "fixtures/surface",
        "docs/primer",
        "lib",
    ];
    // (a tenth of port/, for time)
    let paths = (whole.iter().flat_map(|dir| files(&root().join(dir))))
        .chain(files(&root().join("port")).into_iter().step_by(10));
    let read = |path: &Path| {
        std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    (paths.map(|path| (path.display().to_string(), read(&path))))
        .chain((0..100).map(|seed| (format!("program {seed}"), common::program(seed))))
        .chain(["", CORNERS].map(|text| ("CORNERS".to_string(), text.to_string())))
        .chain(HEADERS.map(|text| ("HEADERS".to_string(), text.to_string())))
        .collect()
}

/// `src` with a token dropped, doubled, swapped with the next, or replaced or joined by `piece`.
fn damaged(rng: &mut Rng, src: &str, piece: &str) -> Option<String> {
    let toks = lex(src).ok()?.toks;
    let nth = rng.below(toks.len());
    let (it, next) = (toks[nth].span, toks.get(nth + 1)?.span);
    let (before, after) = (&src[..it.start as usize], &src[it.end as usize..]);
    let between = src.get(it.end as usize..next.start as usize)?;
    let (rest, it, next) = (&src[next.end as usize..], it.text(src), next.text(src));
    Some(match rng.below(6) {
        0 => format!("{before}{after}"),
        1 => format!("{before}{it} {it}{after}"),
        2 => format!("{before}{next}{between}{it}{rest}"),
        3 => format!("{before}{piece}{after}"),
        4 => format!("{before}{it}{piece}{after}"),
        _ => format!("{before}{piece} {it}{after}"),
    })
}

#[test]
fn the_legend_and_the_list_above_the_grammar_are_this_programs() {
    let (prose, g) = appendix();
    for word in (CLASSES.iter().map(|c| c.0)).chain(WORDS_BY_POSITION) {
        let named = prose.contains(&format!("`{word}`"));
        assert!(named, "the legend lacks `{word}`: {MEND}");
    }
    let code = |line: &str| Some(line.strip_prefix("- `")?.split_once("`:")?.0.to_string());
    let listed: Vec<String> = prose.lines().filter_map(code).collect();
    assert_eq!(
        listed,
        CONDITIONS.map(|c| c.0),
        "the list above the grammar and CONDITIONS differ: {MEND}, or CONDITIONS in this file"
    );
    let as_names = [
        (ARROW, "x = (← → a)"),
        (FOR_ALL, "f : (j : T) [ ∀ i (i = 0) ] → A"),
    ];
    for (code, text) in CONDITIONS.into_iter().chain(as_names) {
        let class = g.judge(text, &mut vec![true; g.rules.len()]);
        assert_eq!(
            class,
            Ok(code),
            "`{text}` no longer meets `{code}`: give a new text in this file, or take the code off the list"
        );
    }
}

#[test]
fn what_the_parser_reads_is_derived_and_every_alternative_is_used() {
    antt_terms::with_large_stack(|_| {
        let g = appendix().1;
        let (mut used, mut wrong) = (vec![false; g.rules.len()], Vec::new());
        for (name, src) in texts() {
            match g.judge(&src, &mut used) {
                Ok("read by both") => {}
                Ok(class) => wrong.push(format!("{name}: {class}; a file in these folders must parse: mend it, or keep it out of them")),
                Err(why) => wrong.push(format!("{name}: {why}")),
            }
        }
        for (Rule { says, .. }, _) in g.rules.iter().zip(used).filter(|(_, used)| !used) {
            wrong.push(format!(
                "no text uses {says}: {MEND}, or add a text to CORNERS"
            ));
        }
        let (all, first) = (wrong.len(), wrong[..wrong.len().min(20)].join("\n"));
        assert!(all == 0, "{all} faults; the first:\n{first}");
    });
}

#[test]
fn on_doubtful_texts_the_parser_and_the_grammar_agree() {
    let n = std::env::var("ANTT_GRAMMAR_CASES").map_or(12_000, |n| n.parse().expect("a number"));
    antt_terms::with_large_stack(move |_| {
        let (g, texts) = (appendix().1, texts());
        let quoted = g.terminals.iter().filter(|t| t.0.starts_with('\''));
        let mut pieces: Vec<&str> = quoted.map(|t| t.0.trim_matches('\'')).collect();
        pieces.extend(CLASSES.map(|c| c.1));
        pieces.extend(["\n", "\n  ", "\n      ", " ", "[]"]);
        let (mut classes, mut wrong) = (BTreeMap::new(), Vec::new());
        for seed in 0..n {
            let mut rng = Rng::new(seed as u64);
            let kind = ["damaged", "derived", "derived and damaged"][seed % 3];
            let mut src = "    use P.{syntax ⟦◌⟧}".to_string();
            if kind == "damaged" {
                let parts: Vec<&str> = texts[rng.below(texts.len())].1.split("\n\n").collect();
                let at = rng.below(parts.len());
                src = parts[at..parts.len().min(at + 2)].join("\n");
            } else {
                let (road, room) = (g.road(&mut rng, seed / 3 % g.rules.len()), rng.below(16));
                g.spell(&mut rng, &road, room, &mut 0, &mut src);
            }
            if kind != "derived" {
                let piece = rng.pick(&pieces);
                src = damaged(&mut rng, &src, piece).unwrap_or(src);
            }
            match g.judge(&src, &mut vec![true; g.rules.len()]) {
                Ok(class) => *classes.entry((kind, class)).or_insert(0) += 1,
                Err(why) => wrong.push(format!("{why}\n{src}\n")),
            }
        }
        (classes.iter())
            .for_each(|class| eprintln!("{}: {}: {} texts", class.0.0, class.0.1, class.1));
        wrong.sort_by_key(String::len);
        let (all, shortest) = (wrong.len(), wrong[..wrong.len().min(5)].join("\n"));
        assert!(
            all == 0,
            "the parser and the grammar disagree on {all} of {n} texts; the shortest:\n{shortest}"
        );
        let read = classes.get(&("derived", "read by both")).unwrap_or(&0);
        assert!(
            read * 6 >= n,
            "most derivations are written out wrongly: mend `spell`"
        );
    });
}
