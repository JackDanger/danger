// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From Agda qualified names to antt modules and identifiers.
//!
//! An entry's module is the longest dotted prefix of its qualified name that is a source file
//! under one of the roots (the libraries' include directories, Agda's primitive library); all
//! names with one module hash share it. The local name is the rest with anonymous-module
//! segments ('_') and empty segments (Agda prints a pattern lambda as 'M..extendedlambda0')
//! dropped and the remaining segments joined by '-' (antt names cannot contain '.'), and then
//! spelled as the port's table says ([`Spellings`]); collisions within a module — distinct internal names that print alike — get subscript
//! suffixes in dump order. A named module that is called like its file is the file: its segment is dropped too.
//! Then [`Names::place`] moves the names of the named modules that become antt modules (emit/modules.rs).

use crate::antt_library::Import;
use crate::syntax::{Defn, Entry, QName};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// antt's reserved words (a test compares them with tools/words/words.json), and `V`, its four kin and the signs of cofibrations, which are names of `Prim`: never emitted as identifiers.
pub const RESERVED: &[&str] = &[
    "..",
    "data",
    "record",
    "where",
    "deriving",
    "module",
    "mutual",
    "use",
    "mod",
    "pub",
    "package",
    "open",
    "unfolding",
    "unfoldable",
    "abbrev",
    "axiom",
    "unfold",
    "ruleset",
    "let",
    "in",
    "do",
    "elim",
    "as",
    "infix",
    "infixl",
    "infixr",
    "Type",
    "𝕀",
    "𝔽",
    "coe",
    "fcoe",
    "tcoe",
    "hcom",
    "com",
    "V",
    "vin",
    "vproj",
    "in_s",
    "out_s",
    "λ",
    "→",
    "×",
    ":",
    "=",
    "↦",
    "∀",
    "∧",
    "∨",
    "|",
    "[",
    "]",
    "_",
];

/// The characters that end an antt name, besides white space. The same test checks them.
pub const DELIMITERS: &str = "(){}⦃⦄.;,@\"«»";

/// What marks an argument's place in an antt name, where Agda has '_' (antt_text::atoms::HOLE).
pub const HOLE: char = '◌';

/// Make an Agda-side string into a legal antt identifier: [`HOLE`] for each '_', apostrophes for primes, none of [`DELIMITERS`],
/// no whitespace, and no part between the places reserved, a numeral, or starting with '?' or "--".
pub fn sanitize(raw: &str) -> String {
    let mut s: String = (raw.replace('′', "'").replace('″', "''").replace('‴', "'''"))
        .chars()
        .map(|c| match c {
            c if DELIMITERS.contains(c) || c.is_whitespace() || c.is_control() => '-',
            c => c,
        })
        .collect();
    if s.is_empty() || s == "_" {
        s = "x".into();
    }
    // antt wants every part of a name between its places to be a name by itself
    // (a whole name is its own one part): Agda's '_×_' and '_≃[_]_' are renamed part by part
    let parts = |s: &str| {
        let parts: Vec<_> = s.split(['_', HOLE]).map(name_part).collect();
        parts.join(&HOLE.to_string())
    };
    s = parts(&s);
    // a run starting with '[' must end with ']' (and conversely) or antt reads a tight bracket;
    // the dashes that replace the brackets can begin a part with "--", so the parts are redone
    if s.starts_with('[') != s.ends_with(']') {
        s = parts(&s.replace(['[', ']'], "-"));
    }
    s
}

/// Rewrites one part of a name so that antt lexes it as a name on its own.
fn name_part(part: &str) -> String {
    let mut p = part.to_string();
    // "--" opens a comment at the start of a run; Agda's absurd binder "()" would become it
    if p.starts_with("--") {
        p = format!("x{}", p.trim_start_matches('-'));
    }
    if p.starts_with('?') {
        p.insert(0, 'q');
    }
    // antt also takes for a numeral what begins "0x", "0o" or "0b" (or "0X", "0O", "0B") and goes on in ASCII letters and digits
    let prefixed = matches!(p.as_bytes(), [b'0', b'x' | b'X' | b'o' | b'O' | b'b' | b'B', rest @ ..]
        if rest.iter().all(u8::is_ascii_alphanumeric));
    let a_byte = matches!(p.as_bytes(), [b'b', b'\'', c, b'\''] if *c != b'\'');
    if !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()) || prefixed || a_byte {
        p.insert(0, 'n');
    }
    if RESERVED.contains(&p.as_str()) {
        p.push('\'');
    }
    p
}

/// A binder's spelling: [`sanitize`] of the name with each place written '-', since a place
/// would make the binder an operator with name parts, and then each hyphen inside it written
/// '_'. A binder made from an operator that begins with an underscore begins with '-'. After
/// '{' antt would read that as the start of a block comment, so the printers put a space there
/// (antt.rs 'braced'). A front of two hyphens would be a line comment; 'sanitize' writes 'x'
/// there instead ('_-_' is 'x', '_-ᴺ_' is 'xᴺ-'). The names that the emitter invents for its
/// helper definitions have a hyphen inside ('f-split', 'f-λ₀', 'f-pointwise', 'self-f'), so no
/// term or dimension binder made from an Agda variable's name can be spelled like one. (A level
/// variable keeps its hyphens: antt has levels in a namespace of their own.)
pub fn sanitize_binder(raw: &str) -> String {
    if raw.chars().all(|c| c == '_') {
        return "x".into();
    }
    let dashed = sanitize(&raw.replace(['_', HOLE], "-"));
    let last = dashed.chars().count() - 1;
    let inside = |(k, c): (usize, char)| match c {
        '-' if 0 < k && k < last => '_',
        c => c,
    };
    name_part(&dashed.chars().enumerate().map(inside).collect::<String>())
}

/// How a port spells names and parts of modules' names that it does not spell as the converter would (the port's SPELLINGS.tsv).
#[derive(Clone, Default)]
pub struct Spellings(HashMap<String, String>);

impl Spellings {
    /// One row a line: the converter's spelling, a tab, the port's. A line that begins with '# ' is a comment.
    pub fn read(table: &str) -> Result<Spellings, String> {
        let rows = table
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with("# "));
        rows.map(|row| match row.split_once('\t') {
            Some((ours, theirs)) => Ok((ours.to_string(), theirs.to_string())),
            None => Err(format!("a row of the spellings has no tab: {row}")),
        })
        .collect::<Result<_, _>>()
        .map(Spellings)
    }

    pub fn name(&self, ours: String) -> String {
        self.0.get(&ours).cloned().unwrap_or(ours)
    }

    /// A row may hold for one module alone, 'M.N.x'.
    pub fn name_in(&self, module: &str, ours: String) -> String {
        let its_own = self.0.get(&format!("{module}.{ours}"));
        its_own.cloned().unwrap_or_else(|| self.name(ours))
    }

    /// The name under which a module is brought in ([`crate::emit::alias_of`]).
    pub fn alias(&self, module: &str) -> String {
        self.name(crate::emit::alias_of(module))
    }

    pub fn module(&self, dotted: &str) -> String {
        let parts: Vec<_> = dotted.split('.').map(|p| self.name(p.into())).collect();
        parts.join(".")
    }
}

pub fn subscript(n: usize) -> String {
    const DIGITS: [char; 10] = ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'];
    n.to_string()
        .chars()
        .map(|d| DIGITS[d.to_digit(10).unwrap() as usize])
        .collect()
}

#[derive(Clone, Debug)]
pub struct Named {
    /// the antt module that declares it, dotted
    pub module: String,
    /// identifier within the module
    pub local: String,
    /// the module of its Agda file (the Agda module's name, as the port spells it)
    pub file: String,
    /// the module in which other files find it
    pub found_in: String,
    /// the named module of the file that holds it, if that can be an antt module, and its name there; a record at the
    /// top of the file lies in its own module; None for a constructor and a field
    pub inner: Option<(String, String)>,
}

/// A module below a file's own that holds some of the file's declarations.
struct Part {
    file: String,
    /// where other files find what it declares: 'F.S' for the named module 'S' of the file 'F', 'F' for the file's private module
    found_in: String,
}

/// Where the names of one file go (emit/modules.rs).
pub struct Layout {
    pub file: String,
    /// the private module below the file that holds what the file both passes on and uses
    pub private: Option<String>,
    /// each named module that becomes an antt module, with the module that declares its names
    pub modules: BTreeMap<String, String>,
    /// each name that moves, with the named module that it goes to (None: the private module)
    pub moved: Vec<(QName, Option<String>)>,
}

pub struct Names {
    roots: Vec<PathBuf>,
    module_of_hash: HashMap<u64, String>,
    named: HashMap<QName, Named>,
    /// for each module that had to be guessed, one name that showed it: no dotted prefix of
    /// the name is a source file under the roots
    guessed: Vec<String>,
    pub spellings: Spellings,
    /// the antt library's name, with which 'use' lines and whole paths begin
    pub library: String,
    parts: BTreeMap<String, Part>,
    /// by file, its private module
    private: HashMap<String, String>,
}

/// The last name of a path.
pub fn last(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

impl Names {
    /// 'roots': directories under which 'A/B/C.agda' (or .lagda*) means module A.B.C exists.
    pub fn new(roots: Vec<PathBuf>) -> Names {
        Names {
            roots,
            module_of_hash: HashMap::new(),
            named: HashMap::new(),
            guessed: Vec::new(),
            spellings: Spellings::default(),
            library: String::new(),
            parts: BTreeMap::new(),
            private: HashMap::new(),
        }
    }

    /// One name for each module that 'assign' had to guess (see 'module_for').
    pub fn guessed(&self) -> &[String] {
        &self.guessed
    }

    /// The source file of a module under the roots, if there is one.
    pub fn source_file(&self, dotted: &str) -> Option<PathBuf> {
        if dotted.split('.').any(str::is_empty) {
            return None;
        }
        let rel: PathBuf = dotted.split('.').collect();
        self.roots.iter().find_map(|r| {
            [
                "agda",
                "lagda",
                "lagda.md",
                "lagda.tex",
                "lagda.rst",
                "lagda.org",
            ]
            .iter()
            .map(|ext| r.join(&rel).with_extension(ext))
            .find(|p| p.is_file())
        })
    }

    fn is_module(&self, dotted: &str) -> bool {
        // A name with an empty part is never a module name: 'A.B.' would otherwise find A/B.agda,
        // the empty last component being dropped from the path. Agda's own names have such
        // parts: 'A.B..generalizedField-x', 'A.B._..extendedlambda0'.
        if dotted.split('.').any(str::is_empty) {
            return false;
        }
        let rel: PathBuf = dotted.split('.').collect();
        self.roots.iter().any(|r| {
            [
                "agda",
                "lagda",
                "lagda.md",
                "lagda.tex",
                "lagda.rst",
                "lagda.org",
            ]
            .iter()
            .any(|ext| r.join(&rel).with_extension(ext).is_file())
        })
    }

    /// The module (file) that declares q: what 'dump --own --closure' asks for each name that a
    /// file's own definitions mention, to know which files are still to dump.
    pub fn module_of(&mut self, q: &QName) -> String {
        self.module_for(q)
    }

    fn module_for(&mut self, q: &QName) -> String {
        if let Some(m) = self.module_of_hash.get(&q.module_hash) {
            return m.clone();
        }
        let segs: Vec<&str> = q.text.split('.').collect();
        let mut best = None;
        for k in (1..segs.len()).rev() {
            let cand = segs[..k].join(".");
            if self.is_module(&cand) {
                best = Some(cand);
                break;
            }
        }
        // Not on disk (should not happen with correct roots): the module is guessed from the
        // name, so the run degrades visibly rather than aborting.
        let m = best.unwrap_or_else(|| {
            eprintln!(
                "agda2antt: no source file found for any prefix of {}; guessing its module",
                q.text
            );
            self.guessed.push(q.text.to_string());
            // The guess: the name without its last part, and without the run of empty and
            // anonymous ('_') parts that stands directly before it, which cannot be file names
            // ('A.B._..extendedlambda0' is guessed into 'A.B'); 'Unknown' where nothing is left.
            let mut parts = &segs[..segs.len().saturating_sub(1)];
            while let Some((last, rest)) = parts.split_last()
                && (last.is_empty() || *last == "_")
            {
                parts = rest;
            }
            if parts.is_empty() {
                "Unknown".to_string()
            } else {
                parts.join(".")
            }
        });
        self.module_of_hash.insert(q.module_hash, m.clone());
        m
    }

    /// Assign antt names to every entry. Collision suffixes go by the names' internal identity
    /// (module hash, index — Agda's source order within a file), not by the order the walk met
    /// them, so adding or reordering roots cannot move a suffix from one definition to another.
    pub fn assign(&mut self, entries: &[Entry]) {
        let mut entries: Vec<&Entry> = entries.iter().collect();
        entries.sort_by_key(|e| (e.name.module_hash, e.name.idx));
        let mut taken: HashMap<String, [HashSet<String>; 2]> = HashMap::new();
        let mut counters: BTreeMap<(String, String), usize> = BTreeMap::new();
        // constructors are D-qualified and fields R-qualified in Agda's names (Nat.suc,
        // Σ.fst); antt resolves constructors by type and fields by projection, so they keep
        // just their own segment
        let mut short: HashSet<QName> = HashSet::new();
        for e in &entries {
            match &e.defn {
                Defn::DataCons { .. } => {
                    short.insert(e.name.clone());
                }
                Defn::Record { con, fields } => {
                    short.insert(con.clone());
                    for f in fields {
                        short.insert(f.value.clone());
                    }
                }
                Defn::Data { cons, .. } => {
                    for c in cons {
                        short.insert(c.clone());
                    }
                }
                _ => {}
            }
        }
        // by file and named module, the names that keep their spelling there
        let mut kept: HashSet<(String, String, String)> = HashSet::new();
        for e in &entries {
            if self.named.contains_key(&e.name) {
                continue;
            }
            let module = self.module_for(&e.name);
            let rest = e
                .name
                .text
                .strip_prefix(&format!("{module}."))
                .unwrap_or(&e.name.text);
            let mut segs: Vec<&str> = rest
                .split('.')
                .filter(|s| !s.is_empty() && *s != "_")
                .collect();
            let mut inner = segs.len() > 1 && !short.contains(&e.name);
            if inner && segs[0] == last(&module) {
                segs.remove(0);
                inner = false;
            }
            let base = if segs.is_empty() {
                "anonymous".to_string()
            } else if short.contains(&e.name) {
                segs.last().unwrap().to_string()
            } else {
                segs.join("-")
            };
            let module = self.spellings.module(&module);
            // (the table is asked for the name with its suffix, and what it gives may be taken too)
            let [ours, theirs] = taken.entry(module.clone()).or_default();
            let mut free = |base: String, set: &mut HashSet<String>| {
                let mut local = base.clone();
                while !set.insert(local.clone()) {
                    let c = counters.entry((module.clone(), base.clone())).or_insert(0);
                    *c += 1;
                    local = format!("{base}{}", subscript(*c));
                }
                local
            };
            let base = sanitize(&base);
            let local = free(base.clone(), ours);
            let first = segs.first().copied().unwrap_or_default();
            let holder = self.spellings.name_in(&module, sanitize(first));
            let mut inner = (inner && !RESERVED.contains(&first))
                .then(|| holder.clone())
                .filter(|named| !named.contains([HOLE, '/', '\\', '*', '?', '<', '>', '|', ':']))
                .map(|named| {
                    let there = sanitize(&segs[1..].join("-")) + &local[base.len()..];
                    let there = self.spellings.name_in(&format!("{module}.{named}"), there);
                    (named, there)
                });
            let local = free(self.spellings.name_in(&module, local), theirs);
            let in_its_own = matches!(e.defn, Defn::Record { .. }) && local == holder;
            if in_its_own {
                inner = Some((local.clone(), local.clone()));
            }
            if in_its_own || short.contains(&e.name) {
                // (a field's label has no suffix, whatever its name has here)
                for name in [local.clone(), self.spellings.name(base)] {
                    kept.insert((module.clone(), holder.clone(), name));
                }
            }
            let named = Named {
                file: module.clone(),
                found_in: module.clone(),
                module,
                local,
                inner,
            };
            self.named.insert(e.name.clone(), named);
        }
        for e in &entries {
            let n = self.named.get_mut(&e.name).expect("assigned above");
            if let Some((named, there)) = &mut n.inner
                && n.local != *named
            {
                // (antt refuses a declaration that is spelled like the first name of a 'use' line)
                let suffixed = (1..).map(|k| format!("{there}{}", subscript(k)));
                *there = (std::iter::once(there.clone()).chain(suffixed))
                    .filter(|name| *name != self.library)
                    .find(|name| kept.insert((n.file.clone(), named.clone(), name.clone())))
                    .expect("the candidates do not run out");
            }
        }
    }

    /// Moves the names of a file as 'layout' says. A name of a named module takes the name that it has there.
    pub fn place(&mut self, layout: Layout) {
        let file = &layout.file;
        let part = |found_in: String| Part {
            file: file.clone(),
            found_in,
        };
        for (named, module) in &layout.modules {
            (self.parts).insert(module.clone(), part(format!("{file}.{named}")));
        }
        if let Some(private) = &layout.private {
            self.parts.insert(private.clone(), part(file.clone()));
            self.private.insert(file.clone(), private.clone());
        }
        for (q, to) in &layout.moved {
            let n = self.named.get_mut(q).expect("a name that was assigned");
            let Some(to) = to else {
                n.module = layout.private.clone().expect("a private module");
                continue;
            };
            n.module = layout.modules[to].clone();
            // (the file passes on the record that lies in its own module)
            if n.inner.is_none() || n.local != *to {
                n.found_in = format!("{file}.{to}");
            }
            if let Some((_, there)) = &n.inner {
                n.local = there.clone();
            }
        }
    }

    /// Whether 'n' is a name of the module 'from': declared there, or passed on by it.
    pub fn stands_in(&self, n: &Named, from: &str) -> bool {
        n.module == from || n.found_in == from
    }

    /// Whether 'n' is written behind the name of its module wherever it does not stand, 'S.x'.
    pub fn behind_its_module(&self, n: &Named) -> bool {
        n.inner.is_some() && n.found_in != n.file
    }

    /// Whether the module 'from' is 'file', or stands at or below the file's private module. These cannot go
    /// through 'file' for what it passes on, since it is checked after them.
    fn inside(&self, from: &str, file: &str) -> bool {
        let below = |private: &String| from.strip_prefix(private.as_str());
        let below = self.private.get(file).and_then(below);
        from == file || below.is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }

    /// The module through which 'from' names 'n'.
    pub fn path_from<'n>(&self, n: &'n Named, from: &str) -> &'n str {
        match self.inside(from, &n.file) {
            true => &n.module,
            false => &n.found_in,
        }
    }

    /// The module that 'from' has to write for the module 'path', which is written as other files write it.
    pub fn path_to<'n>(&'n self, path: &'n str, from: &str) -> &'n str {
        (self.parts.iter())
            .find(|(_, part)| part.found_in == path && self.inside(from, &part.file))
            .map_or(path, |(module, _)| module)
    }

    /// The module that declares the names of the named module at 'path', which is that module or where other files find it.
    pub fn named_module(&self, path: &str) -> Option<&str> {
        (self.parts.iter())
            .find(|(module, p)| p.found_in != p.file && (*module == path || p.found_in == path))
            .map(|(module, _)| module.as_str())
    }

    /// Where other files find what 'module' declares: the folder of its overrides has that name.
    pub fn found_in<'n>(&'n self, module: &'n str) -> &'n str {
        self.parts.get(module).map_or(module, |p| &p.found_in)
    }

    /// The modules made for a file's declarations that 'module' knows by their last names: its children, and those that it passes on.
    pub fn parts_seen_in<'n>(&'n self, module: &'n str) -> impl Iterator<Item = &'n str> {
        let child = move |part: &str| part.rsplit_once('.').is_some_and(|(m, _)| m == module);
        (self.parts.iter())
            .filter(move |(part, p)| p.file == module || child(part))
            .map(|(part, _)| part.as_str())
    }

    /// What 'file' passes on from below, each path without the library's name.
    pub fn passed_on(&self, file: &str) -> Vec<Import<'_>> {
        let mut out = Vec::new();
        for (part, p) in self.parts.iter().filter(|(_, p)| p.file == file) {
            let lent = |n: &Named| n.module == *part && n.found_in == file;
            let lends = self.named.values().any(lent);
            if p.found_in == file {
                out.extend(lends.then_some(Import::All(part)));
            } else if p.found_in != *part {
                out.push(Import::Module(part, None));
                out.extend(lends.then(|| Import::Names(part, vec![last(part)])));
            }
        }
        out
    }

    /// Whether any definition in the dumps given to this run (the closure of the roots: all
    /// that a module of the run can import), in whatever module, is spelled 'local'. The names
    /// the emitter invents for helper definitions avoid these: an import of that spelling
    /// would be written unqualified and read as the helper.
    pub fn any_spelled(&self, local: &str) -> bool {
        self.named.values().any(|n| n.local == local)
    }

    /// Every name that has a module and a spelling, in no particular order.
    pub fn all(&self) -> impl Iterator<Item = (&QName, &Named)> {
        self.named.iter()
    }

    pub fn get(&self, q: &QName) -> Option<&Named> {
        self.named.get(q)
    }

    pub fn module_path(src: &Path, module: &str) -> PathBuf {
        let mut p = src.to_path_buf();
        for seg in module.split('.') {
            // a segment is one path component under src/, never a path of its own
            assert!(
                !seg.is_empty() && seg != ".." && !seg.contains(['/', '\\']),
                "module segment {seg:?} of {module} is not a file name"
            );
            p.push(seg);
        }
        p.set_extension("antt");
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_words_and_delimiters_are_antts() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../words/words.json");
        let text = std::fs::read_to_string(path).unwrap();
        let table: serde_json::Value = serde_json::from_str(&text).unwrap();
        let mut words = vec!["V", "vin", "vproj", "in_s", "out_s", "∀", "∧", "∨"];
        for kind in ["keywords", "sorts", "signs"] {
            let of_the_kind = table[kind].as_array().unwrap();
            words.extend(of_the_kind.iter().map(|word| word.as_str().unwrap()));
        }
        let mut here = RESERVED.to_vec();
        words.sort_unstable();
        here.sort_unstable();
        assert_eq!(here, words, "RESERVED differs from tools/words/words.json");
        let delimiters = table["delimiters"].as_str().unwrap();
        let (mut here, mut there): (Vec<_>, Vec<_>) =
            (DELIMITERS.chars().collect(), delimiters.chars().collect());
        here.sort_unstable();
        there.sort_unstable();
        assert_eq!(
            here, there,
            "DELIMITERS differs from tools/words/words.json"
        );
    }

    #[test]
    fn a_port_spells_names_and_modules_by_its_table() {
        let table =
            Spellings::read("# a comment\nHITs\tHits\nHopf-uaLem\tHopf-ua_lem\nA.B.join\tJoin\n")
                .unwrap();
        assert_eq!(table.module("Cubical.HITs.S1"), "Cubical.Hits.S1");
        assert_eq!(table.name("Hopf-uaLem".into()), "Hopf-ua_lem");
        assert_eq!(table.name("uaLem".into()), "uaLem");
        assert_eq!(table.name_in("A.B", "join".into()), "Join");
        assert_eq!(table.name_in("A.C", "join".into()), "join");
        assert!(Spellings::read("no tab\n").is_err());
    }

    #[test]
    fn a_name_with_an_empty_part_belongs_to_the_module_before_it() {
        // Some of Agda's own names have an empty part ('A.B..generalizedField-x' for a generalized
        // variable's field, 'A.B._..extendedlambda0' for a pattern-matching λ): the module is
        // A.B, whose file is on disk, never 'A.B.' or 'A.B._.'
        let root = std::env::temp_dir().join(format!("agda2antt-names-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("A")).unwrap();
        std::fs::write(root.join("A").join("B.agda"), "module A.B where\n").unwrap();
        let mut names = Names::new(vec![root.clone()]);
        assert!(names.is_module("A.B"));
        assert!(!names.is_module("A.B."));
        assert!(!names.is_module("A..B"));
        let q = QName {
            text: "A.B..generalizedField-x".into(),
            idx: 1,
            module_hash: 7,
        };
        assert_eq!(names.module_for(&q), "A.B");
        // (another file's hash, so that the answer is not the one remembered for the first)
        std::fs::write(root.join("A").join("C.agda"), "module A.C where\n").unwrap();
        let lambda = QName {
            text: "A.C._..extendedlambda0".into(),
            idx: 1,
            module_hash: 8,
        };
        assert_eq!(names.module_for(&lambda), "A.C");
        assert!(names.guessed().is_empty());
        // a name of no file under the roots is guessed into its module without the empty and
        // anonymous parts, and the run says that it guessed
        let lost = QName {
            text: "X.Y._..extendedlambda0".into(),
            idx: 1,
            module_hash: 9,
        };
        assert_eq!(names.module_for(&lost), "X.Y");
        assert_eq!(names.guessed(), ["X.Y._..extendedlambda0".to_string()]);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_binder_from_an_operator_never_begins_a_comment() {
        assert_eq!(sanitize_binder("_≟ᴺ_"), "-≟ᴺ-");
        assert_eq!(sanitize_binder("x_y"), "x_y");
        // '--' begins a line comment wherever a name may stand
        for raw in ["_-_", "_--_", "_-ᴺ_", "_-ᴺ-_", "__x_", "-_", "_-"] {
            let spelled = sanitize_binder(raw);
            assert!(!spelled.starts_with("--"), "{raw} is spelled {spelled}");
            assert!(!spelled.is_empty());
        }
        assert_eq!(sanitize_binder("_-_"), "x");
        assert_eq!(sanitize_binder("_-ᴺ_"), "xᴺ-");
        // (a run of hyphens inside a name is one name to antt's lexers and to its splitter of a
        // file into declarations: nothing is done to it)
        assert_eq!(sanitize_binder("a_-_b"), "a___b");
        // a level list goes through the same function: a level variable may begin with a hyphen
        assert_eq!(crate::antt::braced("-ℓ ℓ'"), "{ -ℓ ℓ'}");
        // '{-' begins a block comment: the printers put a space after the brace
        assert_eq!(crate::antt::braced("-≟ᴺ- : T"), "{ -≟ᴺ- : T}");
        assert_eq!(crate::antt::braced("-≟ᴺ- = -≟ᴺ-"), "{ -≟ᴺ- = -≟ᴺ-}");
        assert_eq!(crate::antt::braced("A : T"), "{A : T}");
    }

    #[test]
    fn sanitizes_generated_names() {
        assert_eq!(sanitize("y.A"), "y-A");
        assert_eq!(sanitize("_"), "x");
        assert_eq!(sanitize("1"), "n1");
        assert_eq!(sanitize("0b"), "n0b");
        assert_eq!(sanitize("_0x1F_"), "◌n0x1F◌");
        assert_eq!(sanitize("0≤n"), "0≤n");
        assert_eq!(sanitize("0A"), "0A");
        assert_eq!(sanitize("where"), "where'");
        assert_eq!(sanitize("[a"), "-a");
        assert_eq!(sanitize("[[_]]"), "[[◌]]");
        assert_eq!(sanitize("_×_"), "◌×'◌");
        assert_eq!(sanitize("_≃[_]_"), "◌≃[◌]'◌");
        assert_eq!(sanitize("x_1"), "x◌n1");
        assert_eq!(sanitize("_?_"), "◌q?◌");
        assert_eq!(sanitize("[_]"), "-'◌-'");
        assert_eq!(sanitize("[[_]"), "x◌-'");
        assert_eq!(sanitize("[-x"), "xx");
        assert_eq!(sanitize("if_then_else_"), "if◌then◌else◌");
        assert_eq!(sanitize_binder("x_V"), "x_V");
        assert_eq!(sanitize_binder("in-s"), "in_s'");
        assert_eq!(sanitize_binder("_×_"), "-×-");
        assert_eq!(sanitize_binder("__"), "x");
        assert_eq!(sanitize_binder("where"), "where'");
        assert_eq!(sanitize_binder("f-λ₀"), "f_λ₀");
        assert_eq!(sanitize_binder("_·_"), "-·-");
    }
}
