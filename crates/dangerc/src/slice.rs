//! The slice of a program that one claim's verdict depends on, and its digest.
//!
//! `danger digest FILE.dg --claim NAME` hashes only what a check (or, with `--prove`, a proof) of
//! the claim can read: the claim itself; the state, the init and every action of the spec (or every
//! process of the program), whatever the claim names; the selected `model` block's constraints and
//! the values it gives the params; the variants, as on or off; and every item that these name,
//! transitively. A gate keys each result by it, and carries a result whose digest did not move.
//!
//! The slice is taken from the tokens, after `use`, `codes`, `names` and `record` have become plain
//! items, so a comment or a line break changes nothing. It errs on the side of too much:
//!
//! - an item is reached when any identifier in what is reached spells its name: a local that
//!   shadows a function reaches the function, and a method name reaches every `impl` and `trait`
//!   that defines one of that name;
//! - an `impl` is reached by any name in its header, so reaching a type reaches all its impls;
//! - a top-level piece that is not a known definition, claim or `model` (a process, `fair`,
//!   `refines`, `monitor`, `use`, `mod`, `#![..]`, anything this module does not know) is in every
//!   slice, and so are the files that a `#[path]` module reads;
//! - order is kept: moving an item moves the digest.
//!
//! What is left out: other claims, other specs, other `model` blocks, `expect` lines, the `accept`
//! lines of other claims, and every definition that nothing reached names. A check that judges
//! several claims stops sooner once one breaks, so the digest of a claim keys what is true of that
//! claim (and exactly the run of `danger check --only NAME`), not the reason another claim gave. The
//! pseudo-claim `@run` keys a whole run: every claim of the spec (or program) is in its slice.

//!
//! # Slices by what a search called
//!
//! `danger check --explorer local --record-calls SIDECAR` builds a checker whose every top-level
//! function notes, the first time the search calls it, its name ([`recorder`]); the set is E. The
//! slice of a claim with E (see [`Selection::called`]) leaves out each function outside E that only
//! other functions name. `danger digest --carry SIDECAR FILE.dg` carries the answer when that slice
//! of FILE has the digest it had. Why that is sound, for a spec without processes:
//!
//! - Let S be the states whose successors, claims and constraints the old search worked out. The
//!   slice holds the init, every action, the claim, the constraints, the bound params and variants,
//!   every function in E, every non-function item any of them names (consts, types, impls, macros),
//!   and every function a non-function item names. All of it is unchanged.
//! - Work on a state s of S calls, in the old program, only functions of E. By induction on the
//!   calls: the code that runs first (an action, a claim) is unchanged, and so is each function it
//!   calls, being in E, with the same arguments; so each call it makes is the same call, to a function
//!   of E. A function outside E is never called on S in the new program either, so a change to one
//!   changes nothing there. A change that makes new code run must change code that runs: a function
//!   of E, or what one names, which is in the slice. A `const fn` or `async fn`, and a function the
//!   front end inlines, may run where nothing records it, so it is never left out.
//! - So on S the new program steps and judges as the old did, and from the same init. A search that
//!   finished saw every reachable state: the new program reaches the same states, by the same steps,
//!   with the same claims, so its verdict is the same, whatever order a search takes. A broken claim's
//!   trace runs through S and is still a run. A search that did not finish is undecided, which a
//!   carry may keep.
//! - The run's options, the binary and the files of `#[path]` modules are in every slice. For
//!   programs with processes, uncalled pure helpers are cut while op-bearing inlined functions
//!   (and contracted functions under `--prove`) and functions directly named by process/machine
//!   roots remain pinned.
//!
//! What this leaves open: nondeterminism that the inputs do not fix (a `HashMap`'s random order in
//! the model's own code), and code that does not compile but never runs.

use std::collections::{BTreeSet, HashMap};

use crate::lexer::{Kind, Token};

/// The file a checker built for `danger check --record-calls` appends the name of each function to,
/// the first time the search calls it, after a line `@ran` when it starts.
pub const CALLS_ENV: &str = "DANGER_RECORD_CALLS";

/// Whether the checker being written records its calls.
pub fn recording() -> bool {
    std::env::var_os(CALLS_ENV).is_some_and(|v| !v.is_empty())
}

fn record_line(line: &str) {
    use std::io::Write;
    static RECORDED: std::sync::Mutex<Option<(std::ffi::OsString, BTreeSet<String>)>> = std::sync::Mutex::new(None);
    let Some(path) = std::env::var_os(CALLS_ENV).filter(|v| !v.is_empty()) else { return };
    let mut guard = RECORDED.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let state = match guard.as_mut() {
        Some((p, set)) if *p == path => set,
        _ => {
            *guard = Some((path.clone(), BTreeSet::new()));
            &mut guard.as_mut().unwrap().1
        }
    };
    if !state.insert(line.to_owned()) {
        return;
    }
    let _ = std::fs::OpenOptions::new().create(true).append(true).open(&path).and_then(|mut f| writeln!(f, "{line}"));
}

pub fn record_ran() {
    record_line("@ran");
}

pub fn record_call(name: &str) {
    record_line(name);
    if let Some((_, tail)) = name.rsplit_once("::") {
        if !tail.is_empty() {
            record_line(tail);
        }
    }
}

/// The code that records calls, for a checker of `count` functions.
pub fn recorder(count: usize) -> String {
    format!(
        "static __DG_CALLED: [::std::sync::atomic::AtomicBool; {n}] = {{ const F: ::std::sync::atomic::AtomicBool = ::std::sync::atomic::AtomicBool::new(false); [F; {n}] }};\n\
         #[cold]\n#[inline(never)]\nfn __dg_record(line: &str) {{\n    use ::std::io::Write;\n    let Some(path) = ::std::env::var_os(\"{CALLS_ENV}\") else {{ return }};\n    \
         let wrote = ::std::fs::OpenOptions::new().create(true).append(true).open(path).and_then(|mut f| f.write_all(format!(\"{{line}}\\n\").as_bytes()));\n    \
         if wrote.is_err() {{ ::std::eprintln!(\"danger: cannot record the calls of this search in ${CALLS_ENV}\"); ::std::process::exit(4); }}\n}}\n\
         #[inline(always)]\nfn __dg_called(k: usize, name: &str) {{\n    if !__DG_CALLED[k].load(::std::sync::atomic::Ordering::Relaxed) && !__DG_CALLED[k].swap(true, ::std::sync::atomic::Ordering::Relaxed) {{ __dg_record(name); }}\n}}\n",
        n = count.max(1)
    )
}

/// The name of the pseudo-claim whose slice has every claim in it.
pub const RUN: &str = "@run";

/// Keywords of definitions that a slice reaches only by name.
const DEFINITIONS: &[&str] = &["fn", "const", "type", "struct", "enum", "union", "trait", "impl", "macro_rules", "param", "variant", "predicate"];
/// Definitions that are state of the process model: in every slice of a process claim.
const STATE: &[&str] = &["static", "shared", "aux"];
/// Claims, at the top level or in a spec.
const CLAIMS: &[&str] = &["invariant", "transition", "lemma", "property", "cover", "local", "assumed"];
/// Pieces that end at the first `;` outside brackets, braces or not.
const ENDS_AT_SEMICOLON: &[&str] = &[
    "use", "const", "static", "type", "param", "variant", "shared", "aux", "invariant", "transition", "lemma", "property", "cover", "accept",
    "expect", "fair", "requires", "guarantees", "binds", "local", "assumed", "ghost",
];
/// Members of a spec that end at the first `;`. An action ends at its body's `}`.
const SPEC_ENDS_AT_SEMICOLON: &[&str] = &["var", "durable", "volatile", "crash", "fsync", "invariant", "lemma", "property", "cover", "constraint", "canonicalize", "normal"];

/// A top-level item, or a member of a spec: its tokens, attributes included.
#[derive(Debug, Clone)]
pub struct Piece {
    pub kind: String,
    pub name: Option<String>,
    pub tokens: Vec<Token>,
    /// A spec's members.
    pub members: Vec<Piece>,
}

impl Piece {
    fn label(&self) -> String {
        match &self.name {
            Some(name) => format!("{} {name}", self.kind),
            None => self.kind.clone(),
        }
    }
}

fn is_open(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), "(" | "[" | "{")
}

fn is_close(t: &Token) -> bool {
    t.kind == Kind::Punct && matches!(t.text.as_str(), ")" | "]" | "}")
}

/// The index past the group that opens at `at`.
fn past_group(tokens: &[Token], at: usize) -> usize {
    let mut depth = 0i32;
    let mut i = at;
    while i < tokens.len() {
        if is_open(&tokens[i]) {
            depth += 1;
        } else if is_close(&tokens[i]) {
            depth -= 1;
            if depth <= 0 {
                return i + 1;
            }
        }
        i += 1;
    }
    tokens.len()
}

/// Splits `tokens` into pieces. `in_spec`: they are the members of a spec.
pub fn split(tokens: &[Token], in_spec: bool) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let start = i;
        // `#![..]`: a piece of its own.
        if tokens[i].is("#") && tokens.get(i + 1).is_some_and(|t| t.is("!")) && tokens.get(i + 2).is_some_and(|t| t.is("[")) {
            let end = past_group(tokens, i + 2);
            out.push(Piece { kind: "#!".into(), name: None, tokens: tokens[start..end].to_vec(), members: Vec::new() });
            i = end;
            continue;
        }
        let mut k = i;
        while tokens.get(k).is_some_and(|t| t.is("#")) && tokens.get(k + 1).is_some_and(|t| t.is("[")) {
            k = past_group(tokens, k + 1);
        }
        if tokens.get(k).is_some_and(|t| t.is("pub")) {
            k += 1;
            if tokens.get(k).is_some_and(|t| t.is("(")) {
                k = past_group(tokens, k);
            }
        }
        while let Some(t) = tokens.get(k) {
            let next_fn = tokens.get(k + 1).is_some_and(|n| n.is("fn") || n.is("unsafe") || n.is("async") || n.is("extern"));
            if t.is("unsafe") || t.is("async") || t.is("default") || (t.is("const") && next_fn) {
                k += 1;
            } else if t.is("extern") && tokens.get(k + 1).is_some_and(|n| n.kind == Kind::Literal || n.is("fn")) {
                k += if tokens[k + 1].kind == Kind::Literal { 2 } else { 1 };
            } else {
                break;
            }
        }
        let Some(head) = tokens.get(k) else {
            out.push(Piece { kind: "?".into(), name: None, tokens: tokens[start..].to_vec(), members: Vec::new() });
            break;
        };
        let mut kind = if head.kind == Kind::Ident { head.text.clone() } else { "?".to_string() };
        // The name: the identifier after the keyword (and after `!`, `mut`, `[..]` or `action`).
        let mut n = k + 1;
        if in_spec && kind == "fair" {
            while tokens.get(n).is_some_and(|t| t.is("weak") || t.is("strong")) {
                n += 1;
            }
            if tokens.get(n).is_some_and(|t| t.is("action")) {
                kind = "action".into();
                n += 1;
            }
        }
        if matches!(kind.as_str(), "local" | "assumed") && tokens.get(n).is_some_and(|t| t.is("invariant")) {
            n += 1;
        }
        if tokens.get(n).is_some_and(|t| t.is("!") || t.is("mut")) {
            n += 1;
        }
        if CLAIMS.contains(&kind.as_str()) && tokens.get(n).is_some_and(|t| t.is("[")) {
            n = past_group(tokens, n);
        }
        let name = tokens.get(n).filter(|t| t.is_ident() && !matches!(kind.as_str(), "impl" | "?")).map(|t| t.text.clone());
        let semicolon_only = if in_spec { SPEC_ENDS_AT_SEMICOLON.contains(&kind.as_str()) } else { ENDS_AT_SEMICOLON.contains(&kind.as_str()) };
        let mut depth = 0i32;
        let mut end = tokens.len();
        let mut j = k;
        while j < tokens.len() {
            let t = &tokens[j];
            if is_open(t) {
                depth += 1;
            } else if is_close(t) {
                depth -= 1;
                if depth == 0 && t.is("}") && !semicolon_only {
                    end = j + 1;
                    // `macro_rules! m ( .. );` and `struct S { .. };` may close with a `;` too.
                    if tokens.get(end).is_some_and(|t| t.is(";")) && kind == "macro_rules" {
                        end += 1;
                    }
                    break;
                }
                if depth < 0 {
                    // A stray closer: end the piece before it, and let it be a piece of its own.
                    end = if j == start { j + 1 } else { j };
                    break;
                }
            } else if depth == 0 && t.is(";") {
                end = j + 1;
                break;
            }
            j += 1;
        }
        let piece_tokens = tokens[start..end].to_vec();
        let members = if !in_spec && kind == "spec" {
            match piece_tokens.iter().position(|t| t.is("{")) {
                Some(open) if piece_tokens.last().is_some_and(|t| t.is("}")) => split(&piece_tokens[open + 1..piece_tokens.len() - 1], true),
                _ => Vec::new(),
            }
        } else {
            Vec::new()
        };
        out.push(Piece { kind, name, tokens: piece_tokens, members });
        i = end;
    }
    out
}

/// The names that a definition defines: its own, the variants of an enum, every name in an
/// `impl`'s header, and the functions, constants and types inside an `impl` or a `trait`.
fn defines(piece: &Piece) -> Vec<String> {
    let mut names: Vec<String> = piece.name.iter().cloned().collect();
    let tokens = &piece.tokens;
    let Some(open) = tokens.iter().position(|t| t.is("{")) else { return names };
    match piece.kind.as_str() {
        "impl" => {
            const WORDS: &[&str] = &["impl", "for", "where", "dyn", "const", "mut", "unsafe", "pub", "crate", "Self", "self", "super"];
            names.extend(tokens[..open].iter().filter(|t| t.is_ident() && !WORDS.contains(&t.text.as_str())).map(|t| t.text.clone()));
        }
        "enum" => {
            let mut depth = 0;
            for (i, t) in tokens.iter().enumerate().skip(open) {
                if is_open(t) {
                    depth += 1;
                } else if is_close(t) {
                    depth -= 1;
                } else if depth == 1 && t.is_ident() && tokens.get(i.wrapping_sub(1)).is_some_and(|p| p.is("{") || p.is(",") || p.is("]")) {
                    names.push(t.text.clone());
                }
            }
        }
        _ => {}
    }
    if matches!(piece.kind.as_str(), "impl" | "trait") {
        for w in tokens[open..].windows(2) {
            if (w[0].is("fn") || w[0].is("const") || w[0].is("type")) && w[1].is_ident() {
                names.push(w[1].text.clone());
            }
        }
    }
    names
}

/// The names that tokens may refer to: each identifier, and each `{name` in a string, which a
/// `format!` reads as the variable or constant `name`.
fn referenced(tokens: &[Token]) -> Vec<String> {
    let mut out = Vec::new();
    for t in tokens {
        if t.is_ident() {
            out.push(t.text.clone());
        } else if t.kind == Kind::Literal && t.text.contains('"') {
            let mut rest = t.text.as_str();
            while let Some(at) = rest.find('{') {
                rest = &rest[at + 1..];
                let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                if name.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') {
                    out.push(name);
                }
            }
        }
    }
    out
}

/// The canonical text of tokens: one per line, with its kind, as the semantic digest has it.
fn canonical(tokens: &[Token], out: &mut String) {
    for t in tokens {
        out.push(match t.kind {
            Kind::Ident => 'i',
            Kind::Literal => 'l',
            Kind::Lifetime => 't',
            Kind::Punct => 'p',
        });
        out.push_str(&t.text);
        out.push('\n');
    }
}

/// What a slice is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Check,
    Prove,
}

/// What, besides the file, a slice depends on.
pub struct Selection<'a> {
    pub spec: Option<&'a str>,
    pub mode: Mode,
    /// The variants that are on.
    pub variants: &'a [String],
    /// Each param's value once the selected `model` block is applied, as tokens.
    pub params: HashMap<String, (Vec<Token>, Vec<Token>)>,
    /// The selected `model` block's constraints.
    pub constraints: Vec<Vec<Token>>,
    /// Text that every slice has: the binary, the options of the run, the `#[path]` modules.
    pub fixed: String,
    /// The functions that a search of the spec called (`danger check --record-calls`), with the names
    /// of functions that run without a call the search sees (`const fn`, `async fn`, inlined ones).
    pub called: Option<BTreeSet<String>>,
    pub pinned: BTreeSet<String>,
    /// Fold what the model fixes before slicing (see [`fold_tokens`]): a check of a spec without
    /// processes only. A slice that folds has a digest of its own version.
    pub fold: bool,
}

/// One claim's slice: the labels of what is in it, in order, with each one's text.
pub struct Slice {
    pub claim: String,
    pub kind: String,
    pub units: Vec<(String, String)>,
    /// Whether what the model fixes was folded first.
    pub folded: bool,
}

impl Slice {
    pub fn digest(&self, fixed: &str) -> String {
        let version = if self.folded { "v2" } else { "v1" };
        let mut text = format!("danger claim slice {version}\n{fixed}\nclaim {} {}\n", self.kind, self.claim);
        for (label, body) in &self.units {
            text.push_str("== ");
            text.push_str(label);
            text.push('\n');
            text.push_str(body);
        }
        crate::cli::toolchain::sha256_bytes(text.as_bytes())
    }
}

/// The claims of the spec (or of the program, without one), by name, with their kind.
pub fn claims(pieces: &[Piece], spec: Option<&str>) -> Vec<(String, String)> {
    let from: Vec<&Piece> = match spec.and_then(|s| pieces.iter().find(|p| p.kind == "spec" && p.name.as_deref() == Some(s))) {
        Some(spec) => spec.members.iter().collect(),
        None => pieces.iter().collect(),
    };
    from.iter().filter(|p| CLAIMS.contains(&p.kind.as_str())).filter_map(|p| Some((p.name.clone()?, p.kind.clone()))).collect()
}

/// The slice of `claim` (or [`RUN`]) in `pieces`. `Err` when no claim has that name.
pub fn slice(pieces: &[Piece], claim: &str, sel: &Selection) -> Result<Slice, String> {
    let folds = sel.fold && sel.mode == Mode::Check && sel.spec.is_some() && !pieces.iter().any(|p| matches!(p.kind.as_str(), "proc" | "machine"));
    let folded_pieces;
    let pieces = if folds {
        folded_pieces = fold_spec_pieces(pieces, sel);
        &folded_pieces[..]
    } else {
        pieces
    };
    let spec = sel.spec.and_then(|s| pieces.iter().find(|p| p.kind == "spec" && p.name.as_deref() == Some(s)));
    let run = claim == RUN;
    let is_claim = |p: &Piece| CLAIMS.contains(&p.kind.as_str());
    let in_spec = spec.is_some_and(|s| s.members.iter().any(|m| is_claim(m) && m.name.as_deref() == Some(claim)));
    let top_claim = pieces.iter().any(|p| is_claim(p) && p.name.as_deref() == Some(claim));
    if !run && !in_spec && !top_claim {
        let known: Vec<String> = claims(pieces, sel.spec).into_iter().map(|(n, _)| format!("`{n}`")).collect();
        return Err(format!("no claim `{claim}`{}; the claims are {}, and `{RUN}` for the whole run", sel.spec.map(|s| format!(" in spec `{s}`")).unwrap_or_default(), known.join(", ")));
    }
    // A claim of the spec is judged on the spec's states; any other on the program's processes.
    let spec_claims = spec.is_some() && (in_spec || (run && !pieces.iter().any(|p| matches!(p.kind.as_str(), "proc" | "machine"))));
    let kind = if run {
        "run".to_string()
    } else if in_spec {
        spec.unwrap().members.iter().find(|m| is_claim(m) && m.name.as_deref() == Some(claim)).unwrap().kind.clone()
    } else {
        pieces.iter().find(|p| is_claim(p) && p.name.as_deref() == Some(claim)).unwrap().kind.clone()
    };
    // Whether a claim piece is in the slice: this claim, every claim of a run, and every claim the
    // prover proves together with it (the invariants and lemmas), or an assumed one.
    let wanted = |p: &Piece| -> bool {
        run || p.name.as_deref() == Some(claim)
            || (sel.mode == Mode::Prove && matches!(p.kind.as_str(), "invariant" | "lemma" | "transition" | "local" | "assumed"))
            || p.kind == "assumed"
    };

    let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
    let definition = |p: &Piece| DEFINITIONS.contains(&p.kind.as_str()) || (spec_claims && STATE.contains(&p.kind.as_str()));
    for (k, p) in pieces.iter().enumerate() {
        if definition(p) {
            for name in defines(p) {
                by_name.entry(name).or_default().push(k);
            }
        }
    }

    // The roots: (where in the file, label, tokens).
    let mut roots: Vec<(usize, usize, String, Vec<Token>)> = Vec::new();
    for (k, p) in pieces.iter().enumerate() {
        let root = match p.kind.as_str() {
            _ if definition(p) => false,
            "model" | "expect" => false,
            "accept" => run || p.tokens.get(1).is_some_and(|t| t.is(claim)),
            "spec" => {
                if spec.is_some_and(|s| std::ptr::eq(s, p)) {
                    for (m, member) in p.members.iter().enumerate() {
                        let take = if is_claim(member) { spec_claims && wanted(member) } else { true };
                        if take {
                            roots.push((k, m, format!("spec {} / {}", p.name.as_deref().unwrap_or("?"), member.label()), member.tokens.clone()));
                        }
                    }
                }
                false
            }
            _ if is_claim(p) => !spec_claims && wanted(p),
            _ => true,
        };
        if root {
            roots.push((k, 0, p.label(), p.tokens.clone()));
        }
    }
    for (c, constraint) in sel.constraints.iter().enumerate() {
        roots.push((usize::MAX, c, "model constraint".into(), constraint.clone()));
    }

    // The closure, by name. With the calls of a search (see [`Selection::called`]), a function that
    // the search never called is left out when only other functions name it.
    let cuts = sel.called.as_ref();
    let excludable = |p: &Piece| {
        let head = p.tokens.iter().position(|t| t.is("fn")).map_or(&p.tokens[..], |at| &p.tokens[..at]);
        p.kind == "fn" && !head.iter().any(|t| t.is("const") || t.is("async")) && p.name.as_ref().is_some_and(|n| !sel.pinned.contains(n))
    };
    let cut = |p: &Piece| cuts.is_some_and(|called| excludable(p) && !called.contains(p.name.as_deref().unwrap_or("")));
    let mut reached: BTreeSet<usize> = BTreeSet::new();
    // Each name once as named by a function, and once as named by anything else.
    let (mut seen, mut seen_by_fn) = (BTreeSet::<String>::new(), BTreeSet::<String>::new());
    let mut queue: Vec<(String, bool)> = Vec::new();
    let mut names_in = |tokens: &[Token], by_fn: bool, queue: &mut Vec<(String, bool)>| {
        for name in referenced(tokens) {
            if seen.contains(&name) || (by_fn && !seen_by_fn.insert(name.clone())) {
                continue;
            }
            if !by_fn {
                seen.insert(name.clone());
            }
            queue.push((name, by_fn));
        }
    };
    for (_, _, _, tokens) in &roots {
        names_in(tokens, false, &mut queue);
    }
    // Every function the search called is in, whoever names it.
    if let Some(called) = cuts {
        for (k, p) in pieces.iter().enumerate() {
            if p.kind == "fn" && p.name.as_ref().is_some_and(|n| called.contains(n)) && reached.insert(k) {
                names_in(&p.tokens, true, &mut queue);
            }
        }
    }
    while let Some((name, by_fn)) = queue.pop() {
        for &k in by_name.get(&name).map(Vec::as_slice).unwrap_or(&[]) {
            let p = &pieces[k];
            if (by_fn && cut(p)) || !reached.insert(k) {
                continue;
            }
            let from_fn = p.kind == "fn";
            match p.kind.as_str() {
                "param" => {
                    if let Some((ty, value)) = sel.params.get(p.name.as_deref().unwrap_or("")) {
                        names_in(ty, false, &mut queue);
                        names_in(value, false, &mut queue);
                    } else {
                        names_in(&p.tokens, false, &mut queue);
                    }
                }
                _ => names_in(&p.tokens, from_fn, &mut queue),
            }
        }
    }

    let mut units: Vec<(usize, usize, String, String)> = Vec::new();
    for (k, m, label, tokens) in roots {
        let mut text = String::new();
        canonical(&tokens, &mut text);
        units.push((k, m, label, text));
    }
    for k in reached {
        let p = &pieces[k];
        let mut text = String::new();
        match p.kind.as_str() {
            "variant" => {
                let name = p.name.as_deref().unwrap_or("");
                text = format!("variant {name} = {}\n", sel.variants.iter().any(|v| v == name));
            }
            "param" => match sel.params.get(p.name.as_deref().unwrap_or("")) {
                Some((ty, value)) => {
                    text.push_str("param ");
                    text.push_str(p.name.as_deref().unwrap_or(""));
                    text.push_str("\n: \n");
                    canonical(ty, &mut text);
                    text.push_str("= \n");
                    canonical(value, &mut text);
                }
                None => canonical(&p.tokens, &mut text),
            },
            _ => canonical(&p.tokens, &mut text),
        }
        units.push((k, 0, p.label(), text));
    }
    units.sort_by_key(|u| (u.0, u.1));
    Ok(Slice { claim: claim.to_string(), kind, units: units.into_iter().map(|(_, _, label, text)| (label, text)).collect(), folded: folds })
}

// ---------------------------------------------------------------------------------------------
// Folding what a model fixes.
//
// A `param` is a Rust `const` in the checker, and so is a `variant` (true when it is on). With the
// model's values bound, an `if` whose condition reads only those constants, literals, `!`, `==`,
// `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||` and brackets always takes the same branch. Before a check's
// slice is taken (and hashed), each such `if` becomes the block it takes (an `if` with no `else`
// whose condition is false becomes `{}`, or nothing where it is a statement: after `;`, `{` or
// `}`), and inside a condition that does not fold a conjunct that
// is true is dropped (`A && true` is `A`), and so is a disjunct that is false; what follows a false
// conjunct or a true disjunct that comes first goes. So a scenario's edit to the branch of a
// dispatcher that another model never takes moves no digest of that model, and the param and the
// variants that the branch read are reached only if something else still names them.
//
// Each step keeps the meaning of the program under the model's values: the branch that is replaced
// is never taken, a block runs as the `if` that took it did (both are expressions with a block in
// Rust's grammar), and an `&&` or `||` with a constant operand is its other operand or a constant,
// with no operand left out that would have been evaluated. So two programs whose folded slices are
// the same behave the same on the model. A name is not folded in a piece where it may mean anything
// else: after `.`, `::`, `let`, `mut`, `ref`, `const`, `static`, `fn`, `for`, `|` or a keyword that
// defines, before `:`, `@`, `in`, `|`, `(` or `!`; nor where a spec `var` has the name, nor where
// two definitions do. A param whose value is not a single literal is not folded, nothing in a
// macro's arguments is, and nothing is when the run's options name features.
// ---------------------------------------------------------------------------------------------

/// A value the fold knows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Val {
    Int(u128),
    Bool(bool),
}

const MAX_DOM: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Dom {
    Empty,
    Finite(BTreeSet<Val>),
    Top,
}

impl Dom {
    fn join(&mut self, other: &Self) {
        match (&mut *self, other) {
            (_, Self::Empty) | (Self::Top, _) => {}
            (_, Self::Top) => *self = Self::Top,
            (Self::Empty, Self::Finite(s)) => *self = Self::Finite(s.clone()),
            (Self::Finite(a), Self::Finite(b)) => {
                a.extend(b.iter().copied());
                if a.len() > MAX_DOM {
                    *self = Self::Top;
                }
            }
        }
    }

    fn as_finite(&self) -> Option<&BTreeSet<Val>> {
        match self {
            Self::Finite(s) if !s.is_empty() => Some(s),
            _ => None,
        }
    }
}

/// The names a fold may replace by their value.
type Consts = HashMap<String, Val>;
type Doms = HashMap<String, BTreeSet<Val>>;
type ArrayDoms = HashMap<String, Vec<Dom>>;

const MAX_ARRAY_SLOTS: usize = 64;
const ARRAY_MUT_METHODS: &[&str] = &[
    "swap", "fill", "fill_with", "sort", "sort_unstable", "sort_by", "sort_by_key",
    "reverse", "rotate_left", "rotate_right", "copy_from_slice", "clone_from_slice",
    "swap_with_slice", "copy_within",
];

fn int_literal(text: &str) -> Option<u128> {
    let t: String = text.chars().filter(|c| *c != '_').collect();
    let (radix, digits) = if let Some(r) = t.strip_prefix("0x") {
        (16, r)
    } else if let Some(r) = t.strip_prefix("0o") {
        (8, r)
    } else if let Some(r) = t.strip_prefix("0b") {
        (2, r)
    } else {
        (10, t.as_str())
    };
    const SUFFIXES: &[&str] = &["u128", "usize", "u64", "u32", "u16", "u8", "i128", "isize", "i64", "i32", "i16", "i8"];
    let digits = SUFFIXES.iter().find_map(|s| digits.strip_suffix(s)).unwrap_or(digits);
    if digits.is_empty() || (radix == 10 && !digits.chars().all(|c| c.is_ascii_digit())) {
        return None;
    }
    u128::from_str_radix(digits, radix).ok()
}

/// The value of one token of a model's value, when it is a plain literal.
fn literal_value(tokens: &[Token]) -> Option<Val> {
    let [t] = tokens else { return None };
    match t.kind {
        Kind::Ident if t.text == "true" => Some(Val::Bool(true)),
        Kind::Ident if t.text == "false" => Some(Val::Bool(false)),
        Kind::Literal => int_literal(&t.text).map(Val::Int),
        _ => None,
    }
}

/// The constants that fold in a check of `pieces` with `sel`'s params and variants.
fn consts_of(pieces: &[Piece], sel: &Selection) -> Consts {
    let mut defined: HashMap<String, usize> = HashMap::new();
    for p in pieces {
        for name in defines(p) {
            *defined.entry(name).or_default() += 1;
        }
        // Spec state and other members that define a name.
        for m in &p.members {
            // Storage lowering introduces these variables after slicing the source.
            // They shadow equally named params and variants just like an explicit var.
            if m.kind == "crash" {
                defined.insert("epoch".into(), 2);
                defined.insert("recovering".into(), 2);
            }
            if m.kind == "fsync" {
                defined.insert("fsync_failures".into(), 2);
            }
            if m.kind == "recovery" {
                defined.insert("recovery_step".into(), 2);
            }
            if m.kind == "durable" {
                if let Some(name) = &m.name {
                    defined.insert(format!("disk_{name}"), 2);
                }
            }
            if let Some(n) = &m.name {
                *defined.entry(n.clone()).or_default() += 2;
            }
        }
    }
    let mut out = Consts::new();
    for p in pieces {
        let Some(name) = p.name.as_deref() else { continue };
        if defined.get(name) != Some(&1) {
            continue;
        }
        let value = match p.kind.as_str() {
            "variant" => Some(Val::Bool(sel.variants.iter().any(|v| v == name))),
            "param" => sel.params.get(name).and_then(|(_, value)| literal_value(value)),
            _ => None,
        };
        if let Some(v) = value {
            out.insert(name.to_string(), v);
        }
    }
    out
}

/// The constants of `consts` that every occurrence in `tokens` names as the constant.
fn consts_in(tokens: &[Token], consts: &Consts) -> Consts {
    const BEFORE: &[&str] = &[".", "::", "let", "mut", "ref", "const", "static", "fn", "for", "|", "var", "struct", "enum", "union", "type", "trait", "mod", "macro_rules", "action", "@", "$"];
    const AFTER: &[&str] = &[":", "@", "in", "|", "(", "!", "::"];
    let mut out = Consts::new();
    let mut blocked = BTreeSet::new();
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() || !consts.contains_key(&t.text) {
            continue;
        }
        let before = i.checked_sub(1).map(|j| &tokens[j]);
        let after = tokens.get(i + 1);
        if before.is_some_and(|b| b.kind != Kind::Literal && BEFORE.contains(&b.text.as_str())) || after.is_some_and(|a| a.kind != Kind::Literal && AFTER.contains(&a.text.as_str())) {
            blocked.insert(t.text.clone());
        } else {
            out.insert(t.text.clone(), consts[&t.text]);
        }
    }
    out.retain(|k, _| !blocked.contains(k));
    out
}

/// A condition, folded.
enum Folded {
    Const(bool),
    Expr(Vec<Token>),
}

fn punct(text: &str) -> Token {
    Token { kind: Kind::Punct, text: text.into(), line: 0 }
}

fn ident(text: &str) -> Token {
    Token { kind: Kind::Ident, text: text.into(), line: 0 }
}

/// `tokens` cut at each `op` outside brackets. `None` when a part is empty.
fn split_top<'t>(tokens: &'t [Token], op: &str) -> Option<Vec<&'t [Token]>> {
    let (mut parts, mut depth, mut from) = (Vec::new(), 0i32, 0);
    for (i, t) in tokens.iter().enumerate() {
        if is_open(t) {
            depth += 1;
        } else if is_close(t) {
            depth -= 1;
        } else if depth == 0 && t.kind == Kind::Punct && t.text == op {
            parts.push(&tokens[from..i]);
            from = i + 1;
        }
    }
    parts.push(&tokens[from..]);
    parts.iter().all(|p| !p.is_empty()).then_some(parts)
}

/// The value of `tokens`, when only constants, literals and the operators above are in it.
fn evaluate(tokens: &[Token], consts: &Consts) -> Option<Val> {
    struct P<'a> {
        t: &'a [Token],
        at: usize,
        consts: &'a Consts,
    }
    impl P<'_> {
        fn peek(&self, s: &str) -> bool {
            self.t.get(self.at).is_some_and(|t| t.kind == Kind::Punct && t.text == s)
        }
        fn or(&mut self) -> Option<Val> {
            let mut v = self.and()?;
            while self.peek("||") {
                self.at += 1;
                let r = self.and()?;
                let (Val::Bool(a), Val::Bool(b)) = (v, r) else { return None };
                v = Val::Bool(a || b);
            }
            Some(v)
        }
        fn and(&mut self) -> Option<Val> {
            let mut v = self.cmp()?;
            while self.peek("&&") {
                self.at += 1;
                let r = self.cmp()?;
                let (Val::Bool(a), Val::Bool(b)) = (v, r) else { return None };
                v = Val::Bool(a && b);
            }
            Some(v)
        }
        fn cmp(&mut self) -> Option<Val> {
            let l = self.unary()?;
            let Some(op) = ["==", "!=", "<=", ">=", "<", ">"].into_iter().find(|o| self.peek(o)) else { return Some(l) };
            self.at += 1;
            let r = self.unary()?;
            Some(Val::Bool(match (l, r, op) {
                (a, b, "==") if std::mem::discriminant(&a) == std::mem::discriminant(&b) => a == b,
                (a, b, "!=") if std::mem::discriminant(&a) == std::mem::discriminant(&b) => a != b,
                (Val::Int(a), Val::Int(b), "<") => a < b,
                (Val::Int(a), Val::Int(b), "<=") => a <= b,
                (Val::Int(a), Val::Int(b), ">") => a > b,
                (Val::Int(a), Val::Int(b), ">=") => a >= b,
                _ => return None,
            }))
        }
        fn unary(&mut self) -> Option<Val> {
            if self.peek("!") {
                self.at += 1;
                let Val::Bool(b) = self.unary()? else { return None };
                return Some(Val::Bool(!b));
            }
            if self.peek("(") {
                self.at += 1;
                let v = self.or()?;
                if !self.peek(")") {
                    return None;
                }
                self.at += 1;
                return Some(v);
            }
            let t = self.t.get(self.at)?;
            self.at += 1;
            match t.kind {
                Kind::Ident if t.text == "true" => Some(Val::Bool(true)),
                Kind::Ident if t.text == "false" => Some(Val::Bool(false)),
                Kind::Ident => self.consts.get(&t.text).copied(),
                Kind::Literal => int_literal(&t.text).map(Val::Int),
                _ => None,
            }
        }
    }
    let mut p = P { t: tokens, at: 0, consts };
    let v = p.or()?;
    (p.at == tokens.len()).then_some(v)
}

fn strip_parens(mut tokens: &[Token]) -> &[Token] {
    while tokens.len() >= 2 && tokens[0].is("(") && past_group(tokens, 0) == tokens.len() {
        tokens = &tokens[1..tokens.len() - 1];
    }
    tokens
}

fn strip_as_usize(tokens: &[Token]) -> &[Token] {
    if tokens.len() >= 3 && tokens[tokens.len() - 2].is("as") && tokens[tokens.len() - 1].is("usize") {
        strip_parens(&tokens[..tokens.len() - 2])
    } else {
        tokens
    }
}

fn is_pure_index_expr(tokens: &[Token]) -> bool {
    if tokens.is_empty() {
        return false;
    }
    for (i, t) in tokens.iter().enumerate() {
        if t.kind == Kind::Punct && matches!(t.text.as_str(), ";" | "{" | "}" | "=" | "!" | "&" | "|" | "->" | "=>") {
            return false;
        }
        if t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is("(") || n.is("!")) {
            return false;
        }
    }
    true
}

fn is_pure_array_read(tokens: &[Token], arrays: &ArrayDoms) -> bool {
    let s = strip_parens(tokens);
    s.len() >= 4
        && s[0].is_ident()
        && arrays.contains_key(&s[0].text)
        && s[1].is("[")
        && past_group(s, 1) == s.len()
        && is_pure_index_expr(&s[2..s.len() - 1])
}

fn array_slot_dom(slots: &[Dom], idx_tokens: &[Token], consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Dom {
    let idx_dom = eval_dom(strip_as_usize(idx_tokens), consts, doms, arrays);
    let mut out = Dom::Empty;
    if let Some(indices) = idx_dom.as_finite() {
        if indices.iter().all(|v| matches!(v, Val::Int(k) if (*k as usize) < slots.len())) {
            for v in indices {
                if let Val::Int(k) = v {
                    out.join(&slots[*k as usize]);
                }
            }
            return out;
        }
    }
    for slot in slots {
        out.join(slot);
    }
    out
}

fn parse_array_len(ty: &[Token], consts: &Consts) -> Option<usize> {
    if ty.len() < 4 || !ty[0].is("[") || !ty[ty.len() - 1].is("]") || past_group(ty, 0) != ty.len() {
        return None;
    }
    let parts = split_top(&ty[1..ty.len() - 1], ";")?;
    let [elem, len_toks] = parts.as_slice() else { return None };
    if !matches!(elem, [t] if t.is_ident() && PRIMITIVES.contains(&t.text.as_str())) {
        return None;
    }
    match evaluate(len_toks, consts)? {
        Val::Int(n) if n >= 1 && n as usize <= MAX_ARRAY_SLOTS => Some(n as usize),
        _ => None,
    }
}

fn parse_array_rhs(rhs: &[Token], len: usize, consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Option<Vec<Dom>> {
    let s = strip_parens(rhs);
    if s.len() < 2 || !s[0].is("[") || !s[s.len() - 1].is("]") || past_group(s, 0) != s.len() {
        return None;
    }
    let inner = &s[1..s.len() - 1];
    if let Some(parts) = split_top(inner, ";") {
        if let [elem, count] = parts.as_slice() {
            if evaluate(count, consts) == Some(Val::Int(len as u128)) {
                let d = eval_dom(elem, consts, doms, arrays);
                return Some(vec![d; len]);
            }
            return None;
        }
    }
    let mut parts = split_top(inner, ",")?;
    if parts.last().is_some_and(|p| p.is_empty()) {
        parts.pop();
    }
    if parts.len() != len {
        return None;
    }
    Some(parts.into_iter().map(|p| eval_dom(p, consts, doms, arrays)).collect())
}

fn parse_array_spec_var_init(ty: &[Token], init: &[Token], consts: &Consts, empty_doms: &Doms) -> Option<Vec<Dom>> {
    let len = parse_array_len(ty, consts)?;
    let empty_arrays = HashMap::new();
    Some(parse_array_rhs(init, len, consts, empty_doms, &empty_arrays).unwrap_or_else(|| vec![Dom::Top; len]))
}

fn array_doms_in(tokens: &[Token], arrays: &ArrayDoms) -> ArrayDoms {
    if arrays.is_empty() {
        return HashMap::new();
    }
    const BEFORE: &[&str] = &[".", "::", "let", "mut", "ref", "const", "static", "fn", "for", "|", "var", "struct", "enum", "union", "type", "trait", "mod", "macro_rules", "action", "@", "$"];
    const AFTER: &[&str] = &[":", "@", "in", "|", "(", "!", "::"];
    let mut out = HashMap::new();
    let mut blocked = BTreeSet::new();
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() || !arrays.contains_key(&t.text) {
            continue;
        }
        let before = i.checked_sub(1).map(|j| &tokens[j]);
        let after = tokens.get(i + 1);
        if before.is_some_and(|b| b.kind != Kind::Literal && BEFORE.contains(&b.text.as_str())) || after.is_some_and(|a| a.kind != Kind::Literal && AFTER.contains(&a.text.as_str())) {
            blocked.insert(t.text.clone());
        } else {
            out.insert(t.text.clone(), arrays[&t.text].clone());
        }
    }
    out.retain(|k, _| !blocked.contains(k));
    out
}

fn eval_over_doms(tokens: &[Token], consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Option<BTreeSet<Val>> {
    if let Some(v) = evaluate(tokens, consts) {
        return Some(BTreeSet::from([v]));
    }
    if doms.is_empty() && arrays.is_empty() {
        return None;
    }
    let stripped = strip_parens(tokens);
    if let [t] = stripped {
        if t.is_ident() {
            return doms.get(&t.text).filter(|s| !s.is_empty()).cloned();
        }
    }
    let mut rewritten: Vec<Token> = Vec::new();
    let mut local_doms: Doms = doms.clone();
    let mut vars: Vec<String> = Vec::new();
    let mut arr_keys: Vec<(Vec<Token>, String)> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let before = i.checked_sub(1).map(|j| &tokens[j]);
        if !arrays.is_empty()
            && t.is_ident()
            && arrays.contains_key(&t.text)
            && !before.is_some_and(|b| b.is(".") || b.is("::"))
            && tokens.get(i + 1).is_some_and(|n| n.is("["))
        {
            let close = past_group(tokens, i + 1);
            let idx_tokens = &tokens[i + 2..close - 1];
            if !is_pure_index_expr(idx_tokens) {
                return None;
            }
            let slice = &tokens[i..close];
            let placeholder = if let Some((_, name)) = arr_keys.iter().find(|(prev, _)| prev.len() == slice.len() && prev.iter().zip(slice).all(|(a, b)| a.text == b.text && a.kind == b.kind)) {
                name.clone()
            } else {
                let d = array_slot_dom(&arrays[&t.text], idx_tokens, consts, doms, arrays);
                let vals = d.as_finite()?.clone();
                let name = format!("__arr_{}", arr_keys.len());
                local_doms.insert(name.clone(), vals);
                arr_keys.push((slice.to_vec(), name.clone()));
                vars.push(name.clone());
                name
            };
            rewritten.push(ident(&placeholder));
            i = close;
            continue;
        }
        rewritten.push(t.clone());
        i += 1;
    }
    let eval_slice = if arr_keys.is_empty() { tokens } else { &rewritten };
    if arr_keys.len() == 1 && strip_parens(eval_slice).len() == 1 {
        return local_doms.get(&arr_keys[0].1).cloned();
    }
    for (i, t) in eval_slice.iter().enumerate() {
        if t.is_ident()
            && !matches!(t.text.as_str(), "true" | "false")
            && local_doms.contains_key(&t.text)
            && !consts.contains_key(&t.text)
        {
            let before = i.checked_sub(1).map(|j| &eval_slice[j]);
            if before.is_some_and(|b| b.is(".") || b.is("::")) {
                return None;
            }
            if !vars.contains(&t.text) {
                vars.push(t.text.clone());
            }
        }
    }
    if vars.is_empty() || vars.len() > 2 {
        return None;
    }
    let product: usize = vars.iter().try_fold(1usize, |acc, v| acc.checked_mul(local_doms[v].len()))?;
    if product == 0 || product > MAX_DOM {
        return None;
    }
    let mut out = BTreeSet::new();
    let mut env = consts.clone();
    match vars.as_slice() {
        [v0] => {
            for &val0 in &local_doms[v0] {
                env.insert(v0.clone(), val0);
                out.insert(evaluate(eval_slice, &env)?);
            }
        }
        [v0, v1] => {
            for &val0 in &local_doms[v0] {
                env.insert(v0.clone(), val0);
                for &val1 in &local_doms[v1] {
                    env.insert(v1.clone(), val1);
                    out.insert(evaluate(eval_slice, &env)?);
                }
            }
        }
        _ => return None,
    }
    (out.len() <= MAX_DOM).then_some(out)
}

fn eval_dom(tokens: &[Token], consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Dom {
    match eval_over_doms(tokens, consts, doms, arrays) {
        Some(s) if !s.is_empty() && s.len() <= MAX_DOM => Dom::Finite(s),
        _ => Dom::Top,
    }
}

fn doms_in(tokens: &[Token], doms: &Doms) -> Doms {
    const BEFORE: &[&str] = &[".", "::", "let", "mut", "ref", "const", "static", "fn", "for", "|", "var", "struct", "enum", "union", "type", "trait", "mod", "macro_rules", "action", "@", "$"];
    const AFTER: &[&str] = &[":", "@", "in", "|", "(", "!", "::"];
    let mut out = Doms::new();
    let mut blocked = BTreeSet::new();
    for (i, t) in tokens.iter().enumerate() {
        if !t.is_ident() || !doms.contains_key(&t.text) {
            continue;
        }
        let before = i.checked_sub(1).map(|j| &tokens[j]);
        let after = tokens.get(i + 1);
        if before.is_some_and(|b| b.kind != Kind::Literal && BEFORE.contains(&b.text.as_str())) || after.is_some_and(|a| a.kind != Kind::Literal && AFTER.contains(&a.text.as_str())) {
            blocked.insert(t.text.clone());
        } else {
            out.insert(t.text.clone(), doms[&t.text].clone());
        }
    }
    out.retain(|k, _| !blocked.contains(k));
    out
}

/// A condition (or a bracketed part of one) folded: see above.
fn fold_condition(tokens: &[Token], consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Folded {
    let untouched = || Folded::Expr(tokens.to_vec());
    let Some(disjuncts) = split_top(tokens, "||") else { return untouched() };
    let mut kept: Vec<Vec<Token>> = Vec::new();
    for d in disjuncts {
        let Some(conjuncts) = split_top(d, "&&") else { return untouched() };
        let mut all: Vec<Vec<Token>> = Vec::new();
        let mut value = None;
        for c in conjuncts {
            let folded = match eval_over_doms(c, consts, doms, arrays) {
                Some(vals) if vals.iter().all(|v| matches!(v, Val::Bool(true))) => Folded::Const(true),
                Some(vals) if vals.iter().all(|v| matches!(v, Val::Bool(false))) => Folded::Const(false),
                Some(vals) if vals.iter().all(|v| matches!(v, Val::Int(_))) => return untouched(),
                _ if c.len() >= 2 && c[0].is("(") && past_group(c, 0) == c.len() => match fold_condition(&c[1..c.len() - 1], consts, doms, arrays) {
                    Folded::Const(b) => Folded::Const(b),
                    Folded::Expr(inner) => Folded::Expr([vec![punct("(")], inner, vec![punct(")")]].concat()),
                },
                _ => Folded::Expr(c.to_vec()),
            };
            match folded {
                Folded::Const(true) => {}
                Folded::Const(false) if all.is_empty() => {
                    value = Some(false);
                    break;
                }
                Folded::Const(false) => {
                    all.push(vec![ident("false")]);
                    break;
                }
                Folded::Expr(e) => all.push(e),
            }
        }
        match value {
            Some(false) => continue,
            _ if all.is_empty() && kept.is_empty() => return Folded::Const(true),
            _ if all.is_empty() => {
                kept.push(vec![ident("true")]);
                break;
            }
            _ => kept.push(all.join(&punct("&&"))),
        }
    }
    if kept.is_empty() {
        Folded::Const(false)
    } else {
        Folded::Expr(kept.join(&punct("||")))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatMatch {
    Always,
    Matches,
    NoMatch,
    Unknown,
}

fn pat_single(pat: &[Token], v: Val) -> PatMatch {
    let pat = strip_parens(pat);
    match pat {
        [t] if t.is("_") => PatMatch::Always,
        [t] if t.is("true") => if v == Val::Bool(true) { PatMatch::Matches } else { PatMatch::NoMatch },
        [t] if t.is("false") => if v == Val::Bool(false) { PatMatch::Matches } else { PatMatch::NoMatch },
        [t] if t.kind == Kind::Literal => match (int_literal(&t.text), v) {
            (Some(n), Val::Int(m)) if n == m => PatMatch::Matches,
            (Some(_), Val::Int(_)) => PatMatch::NoMatch,
            _ => PatMatch::Unknown,
        },
        [lo, op, hi] if op.is("..=") || op.is("..") => match (int_literal(&lo.text), int_literal(&hi.text), v) {
            (Some(a), Some(b), Val::Int(m)) => {
                let hit = if op.is("..=") { m >= a && m <= b } else { m >= a && m < b };
                if hit { PatMatch::Matches } else { PatMatch::NoMatch }
            }
            _ => PatMatch::Unknown,
        },
        [lo, op] if op.is("..") => match (int_literal(&lo.text), v) {
            (Some(a), Val::Int(m)) if m >= a => PatMatch::Matches,
            (Some(_), Val::Int(_)) => PatMatch::NoMatch,
            _ => PatMatch::Unknown,
        },
        [op, hi] if op.is("..=") || op.is("..") => match (int_literal(&hi.text), v) {
            (Some(b), Val::Int(m)) => {
                let hit = if op.is("..=") { m <= b } else { m < b };
                if hit { PatMatch::Matches } else { PatMatch::NoMatch }
            }
            _ => PatMatch::Unknown,
        },
        _ => PatMatch::Unknown,
    }
}

fn pat_match(pat: &[Token], v: Val) -> PatMatch {
    let pat = strip_parens(pat);
    let pat = if pat.first().is_some_and(|t| t.is("|")) { &pat[1..] } else { pat };
    let Some(alts) = split_top(pat, "|") else { return PatMatch::Unknown };
    let mut best = PatMatch::NoMatch;
    for alt in alts {
        match pat_single(alt, v) {
            PatMatch::Always => return PatMatch::Always,
            PatMatch::Matches => best = PatMatch::Matches,
            PatMatch::Unknown if best == PatMatch::NoMatch => best = PatMatch::Unknown,
            PatMatch::NoMatch | PatMatch::Unknown => {}
        }
    }
    best
}

struct MatchArm<'a> {
    pat: &'a [Token],
    guard: Option<&'a [Token]>,
    body: &'a [Token],
}

fn is_expr_continuation(t: &Token) -> bool {
    t.kind != Kind::Literal
        && matches!(
            t.text.as_str(),
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "." | "?" | "as" | "else" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "=" | "(" | "["
        )
}

fn has_top_arrow_before_sep(tokens: &[Token]) -> bool {
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if is_open(t) {
            i = past_group(tokens, i);
            continue;
        }
        if t.is("=>") {
            return true;
        }
        if t.is(";") || t.is(",") {
            return false;
        }
        i += 1;
    }
    false
}

fn parse_match_arms(body: &[Token]) -> Option<Vec<MatchArm<'_>>> {
    let mut arms = Vec::new();
    let mut i = 0;
    while i < body.len() {
        if body[i].is("#") {
            return None;
        }
        let mut arrow = None;
        let mut j = i;
        while j < body.len() {
            if is_open(&body[j]) {
                j = past_group(body, j);
                continue;
            }
            if is_close(&body[j]) {
                return None;
            }
            if body[j].is("=>") {
                arrow = Some(j);
                break;
            }
            j += 1;
        }
        let arrow = arrow?;
        let pat_and_guard = &body[i..arrow];
        if pat_and_guard.is_empty() {
            return None;
        }
        let mut if_at = None;
        let mut k = 0;
        while k < pat_and_guard.len() {
            if is_open(&pat_and_guard[k]) {
                k = past_group(pat_and_guard, k);
                continue;
            }
            if pat_and_guard[k].is("if") {
                if_at = Some(k);
                break;
            }
            k += 1;
        }
        let (pat, guard) = match if_at {
            Some(at) => (&pat_and_guard[..at], Some(&pat_and_guard[at + 1..])),
            None => (pat_and_guard, None),
        };
        if pat.is_empty() || guard.is_some_and(<[Token]>::is_empty) {
            return None;
        }
        let start = arrow + 1;
        let end;
        let next;
        let mut m = start;
        loop {
            if m >= body.len() {
                end = body.len();
                next = body.len();
                break;
            }
            if body[m].is("(") || body[m].is("[") {
                m = past_group(body, m);
                continue;
            }
            if body[m].is("{") {
                m = past_group(body, m);
                if m == body.len() {
                    end = m;
                    next = m;
                    break;
                }
                if body[m].is(",") {
                    end = m;
                    next = m + 1;
                    break;
                }
                if !is_expr_continuation(&body[m]) && has_top_arrow_before_sep(&body[m..]) {
                    end = m;
                    next = m;
                    break;
                }
                continue;
            }
            if is_close(&body[m]) {
                return None;
            }
            if body[m].is(",") {
                end = m;
                next = m + 1;
                break;
            }
            m += 1;
        }
        if end == start {
            return None;
        }
        arms.push(MatchArm { pat, guard, body: &body[start..end] });
        i = next;
    }
    (!arms.is_empty()).then_some(arms)
}

fn fold_match(tokens: &[Token], at: usize, consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Option<(Vec<Token>, usize)> {
    if at > 0 && (tokens[at - 1].is(".") || tokens[at - 1].is("::")) {
        return None;
    }
    let mut b = at + 1;
    loop {
        let t = tokens.get(b)?;
        if t.is(";") {
            return None;
        }
        if t.is("{") {
            break;
        }
        if t.is("(") || t.is("[") {
            b = past_group(tokens, b);
        } else if is_close(t) {
            return None;
        } else {
            b += 1;
        }
    }
    let scrutinee = &tokens[at + 1..b];
    if scrutinee.is_empty() {
        return None;
    }
    let body_end = past_group(tokens, b);
    if !tokens.get(body_end - 1).is_some_and(|t| t.is("}")) {
        return None;
    }
    let pure_ident = matches!(strip_parens(scrutinee), [t] if t.is_ident() && doms.contains_key(&t.text));
    if evaluate(scrutinee, consts).is_none() && !pure_ident && !is_pure_array_read(scrutinee, arrays) {
        return None;
    }
    let scrut_dom = eval_dom(scrutinee, consts, doms, arrays).as_finite()?.clone();
    let arms = parse_match_arms(&tokens[b + 1..body_end - 1])?;
    let mut remaining = scrut_dom;
    let mut kept: Vec<(MatchArm<'_>, Vec<Token>)> = Vec::new();
    for arm in arms {
        if remaining.is_empty() {
            continue;
        }
        if !remaining.iter().any(|&v| pat_match(arm.pat, v) != PatMatch::NoMatch) {
            continue;
        }
        if arm.guard.is_none() {
            remaining.retain(|&v| matches!(pat_match(arm.pat, v), PatMatch::NoMatch | PatMatch::Unknown));
        }
        let folded_body = fold_tokens(arm.body, consts, doms, arrays);
        kept.push((arm, folded_body));
    }
    if kept.is_empty() {
        return None;
    }
    if kept.len() == 1 && remaining.is_empty() && kept[0].0.guard.is_none() {
        let body = kept.pop().unwrap().1;
        let out = if body.first().is_some_and(|t| t.is("{")) && past_group(&body, 0) == body.len() {
            body
        } else {
            [vec![punct("{")], body, vec![punct("}")]].concat()
        };
        return Some((out, body_end));
    }
    let mut out = vec![ident("match")];
    out.extend_from_slice(scrutinee);
    out.push(punct("{"));
    for (arm, folded_body) in kept {
        out.extend_from_slice(arm.pat);
        if let Some(guard) = arm.guard {
            out.push(ident("if"));
            out.extend_from_slice(guard);
        }
        out.push(punct("=>"));
        out.extend(folded_body);
        out.push(punct(","));
    }
    out.push(punct("}"));
    Some((out, body_end))
}

/// `tokens` with each `if` and `match` that `consts`, `doms` and `arrays` decide folded: see above.
fn fold_tokens(tokens: &[Token], consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Vec<Token> {
    if consts.is_empty() && doms.is_empty() && arrays.is_empty() {
        return tokens.to_vec();
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        // A macro's arguments are its own to read: as written.
        if tokens[i].is_ident() && tokens.get(i + 1).is_some_and(|t| t.is("!")) && tokens.get(i + 2).is_some_and(is_open) {
            let end = past_group(tokens, i + 2);
            out.extend_from_slice(&tokens[i..end]);
            i = end;
            continue;
        }
        if tokens[i].is("if") {
            if let Some((folded, end)) = fold_if(tokens, i, consts, doms, arrays) {
                out.extend(folded);
                i = end;
                continue;
            }
        }
        if tokens[i].is("match") {
            if let Some((folded, end)) = fold_match(tokens, i, consts, doms, arrays) {
                out.extend(folded);
                i = end;
                continue;
            }
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out
}

/// The `if` (and its `else` chain) at `at`, folded, and the index past it; `None` to leave it.
fn fold_if(tokens: &[Token], at: usize, consts: &Consts, doms: &Doms, arrays: &ArrayDoms) -> Option<(Vec<Token>, usize)> {
    const NOT_IN_CONDITION: &[&str] = &["let", "if", "match", "loop", "while", "for", "move", "return", "break", "continue", "async", "unsafe", "|", "=", "=>", "..", "..=", "...", ";"];
    let mut b = at + 1;
    loop {
        let t = tokens.get(b)?;
        if t.kind != Kind::Literal && NOT_IN_CONDITION.contains(&t.text.as_str()) {
            return None;
        }
        if t.is("{") {
            break;
        }
        if t.is("(") || t.is("[") {
            b = past_group(tokens, b);
        } else if is_close(t) {
            return None;
        } else {
            b += 1;
        }
    }
    if b == at + 1 {
        return None;
    }
    let block_end = past_group(tokens, b);
    if !tokens.get(block_end - 1).is_some_and(|t| t.is("}")) {
        return None;
    }
    let then = [vec![punct("{")], fold_tokens(&tokens[b + 1..block_end - 1], consts, doms, arrays), vec![punct("}")]].concat();
    let (otherwise, end) = if tokens.get(block_end).is_some_and(|t| t.is("else")) {
        let e = block_end + 1;
        if tokens.get(e).is_some_and(|t| t.is("if")) {
            fold_if(tokens, e, consts, doms, arrays)?
        } else if tokens.get(e).is_some_and(|t| t.is("{")) {
            let g = past_group(tokens, e);
            if !tokens.get(g - 1).is_some_and(|t| t.is("}")) {
                return None;
            }
            ([vec![punct("{")], fold_tokens(&tokens[e + 1..g - 1], consts, doms, arrays), vec![punct("}")]].concat(), g)
        } else {
            return None;
        }
    } else {
        (Vec::new(), block_end)
    };
    let folded = match fold_condition(&tokens[at + 1..b], consts, doms, arrays) {
        Folded::Const(true) => then,
        // A statement that does nothing: gone, as if it had never been written.
        Folded::Const(false) if otherwise.is_empty() && (at == 0 || [";", "{", "}"].iter().any(|t| tokens[at - 1].is(t))) => Vec::new(),
        Folded::Const(false) if otherwise.is_empty() => vec![punct("{"), punct("}")],
        Folded::Const(false) => otherwise,
        Folded::Expr(cond) => {
            let mut v = vec![ident("if")];
            v.extend(cond);
            v.extend(then);
            // `else {}` is no `else`: both are of type `()`.
            let empty = otherwise.len() == 2 && otherwise[0].is("{") && otherwise[1].is("}");
            if !otherwise.is_empty() && !empty {
                v.push(ident("else"));
                v.extend(otherwise);
            }
            v
        }
    };
    Some((folded, end))
}

const PRIMITIVES: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool"];
const COMPOUND_ASSIGN: &[&str] = &["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="];
const NOT_VAR_BEFORE: &[&str] = &[".", "::", "let", "mut", "ref", "const", "static", "var", "fn", "for", "action"];

struct FnSig {
    idx: usize,
    params: Vec<Option<String>>,
    pinned_top: Vec<bool>,
    body_start: usize,
}

fn parse_fn_sig(idx: usize, piece: &Piece) -> Option<FnSig> {
    if piece.kind != "fn" {
        return None;
    }
    let tokens = &piece.tokens;
    let fn_kw = tokens.iter().position(|t| t.is("fn"))?;
    let head = &tokens[..fn_kw];
    if head.iter().any(|t| t.is("async") || t.is("unsafe") || t.is("extern")) {
        return None;
    }
    let name_at = fn_kw + 1;
    if !tokens.get(name_at).is_some_and(Token::is_ident) {
        return None;
    }
    let open = name_at + 1;
    if !tokens.get(open).is_some_and(|t| t.is("(")) {
        return None;
    }
    let close = past_group(tokens, open);
    let body_start = tokens[close..].iter().position(|t| t.is("{")).map(|p| close + p)?;
    let inner = &tokens[open + 1..close - 1];
    let mut params = Vec::new();
    let mut pinned_top = Vec::new();
    if !inner.is_empty() {
        let parts = split_top(inner, ",")?;
        for part in parts {
            if part.is_empty() {
                continue;
            }
            if let [name, colon, ty] = part {
                if name.is_ident() && colon.is(":") && ty.is_ident() && PRIMITIVES.contains(&ty.text.as_str()) {
                    params.push(Some(name.text.clone()));
                    pinned_top.push(false);
                    continue;
                }
            }
            params.push(None);
            pinned_top.push(true);
        }
    }
    let body = &tokens[body_start..];
    for (j, pname) in params.iter().enumerate() {
        let Some(pname) = pname else { continue };
        let allowed = doms_in(body, &Doms::from([(pname.clone(), BTreeSet::new())]));
        if !allowed.contains_key(pname) {
            pinned_top[j] = true;
            continue;
        }
        for (k, t) in body.iter().enumerate() {
            if t.is_ident() && t.text == *pname {
                let next = body.get(k + 1);
                let prev = k.checked_sub(1).map(|p| &body[p]);
                if next.is_some_and(|n| n.is("=") || COMPOUND_ASSIGN.contains(&n.text.as_str()))
                    || prev.is_some_and(|p| p.is("&") || p.is("mut"))
                {
                    pinned_top[j] = true;
                    break;
                }
            }
        }
    }
    Some(FnSig { idx, params, pinned_top, body_start })
}

fn parse_action_param_doms(tokens: &[Token], consts: &Consts) -> (Doms, usize) {
    let mut out = Doms::new();
    let Some(open) = tokens.iter().position(|t| t.is("(")) else { return (out, 0) };
    let close = past_group(tokens, open);
    let inner = &tokens[open + 1..close - 1];
    if let Some(parts) = split_top(inner, ",") {
        for part in parts {
            let Some(in_pos) = part.iter().position(|t| t.is("in")) else { continue };
            let name = match part[..in_pos].first() {
                Some(t) if t.is_ident() => t.text.clone(),
                _ => continue,
            };
            let range = &part[in_pos + 1..];
            let vals = match range {
                [lo, op, hi] if op.is("..") || op.is("..=") => {
                    let (Some(Val::Int(a)), Some(Val::Int(b))) = (evaluate(std::slice::from_ref(lo), consts), evaluate(std::slice::from_ref(hi), consts)) else {
                        continue;
                    };
                    let end = if op.is("..=") { b.checked_add(1) } else { Some(b) };
                    match end.and_then(|e| e.checked_sub(a)) {
                        Some(len) if len > 0 && len as usize <= MAX_DOM => (a..a + len).map(Val::Int).collect::<BTreeSet<_>>(),
                        _ => continue,
                    }
                }
                _ => continue,
            };
            out.insert(name, vals);
        }
    }
    let start = tokens[close..].iter().position(|t| t.is("when") || t.is("{")).map_or(close, |p| close + p);
    (out, start)
}

fn scan_rhs_end(tokens: &[Token], from: usize) -> usize {
    let mut j = from;
    while j < tokens.len() {
        let t = &tokens[j];
        if is_open(t) {
            j = past_group(tokens, j);
            continue;
        }
        if is_close(t) || t.is(";") || t.is(",") {
            break;
        }
        j += 1;
    }
    j
}

fn widen_all_in_tokens(
    tokens: &[Token],
    spec_vars: &mut HashMap<String, Dom>,
    spec_arrays: &mut ArrayDoms,
    fn_sigs: &HashMap<String, FnSig>,
    fn_params: &mut HashMap<String, Vec<Dom>>,
    reachable_fns: &mut BTreeSet<String>,
) {
    for t in tokens {
        if !t.is_ident() {
            continue;
        }
        if let Some(d) = spec_vars.get_mut(&t.text) {
            *d = Dom::Top;
        }
        if let Some(slots) = spec_arrays.get_mut(&t.text) {
            slots.fill(Dom::Top);
        }
        if fn_sigs.contains_key(&t.text) {
            reachable_fns.insert(t.text.clone());
            if let Some(params) = fn_params.get_mut(&t.text) {
                params.fill(Dom::Top);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_code_effects(
    tokens: &[Token],
    consts: &Consts,
    env: &Doms,
    array_env: &ArrayDoms,
    scan_writes: bool,
    spec_vars: &mut HashMap<String, Dom>,
    spec_arrays: &mut ArrayDoms,
    fn_sigs: &HashMap<String, FnSig>,
    fn_params: &mut HashMap<String, Vec<Dom>>,
    reachable_fns: &mut BTreeSet<String>,
) {
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is("!")) && tokens.get(i + 2).is_some_and(is_open) {
            let end = past_group(tokens, i + 2);
            widen_all_in_tokens(&tokens[i + 2..end], spec_vars, spec_arrays, fn_sigs, fn_params, reachable_fns);
            i = end;
            continue;
        }
        if !t.is_ident() {
            i += 1;
            continue;
        }
        let prev = i.checked_sub(1).map(|j| &tokens[j]);
        if scan_writes && spec_vars.contains_key(&t.text) {
            let blocked_prev = prev.is_some_and(|p| p.kind != Kind::Literal && NOT_VAR_BEFORE.contains(&p.text.as_str()));
            if !blocked_prev {
                let ref_taken = prev.is_some_and(|p| p.is("&")) || (i >= 2 && tokens[i - 2].is("&") && tokens[i - 1].is("mut"));
                if ref_taken || tokens.get(i + 1).is_some_and(|n| n.kind != Kind::Literal && COMPOUND_ASSIGN.contains(&n.text.as_str())) {
                    spec_vars.insert(t.text.clone(), Dom::Top);
                } else if tokens.get(i + 1).is_some_and(|n| n.is("=")) {
                    let rhs_end = scan_rhs_end(tokens, i + 2);
                    let d = eval_dom(&tokens[i + 2..rhs_end], consts, env, array_env);
                    spec_vars.get_mut(&t.text).unwrap().join(&d);
                }
            }
        }
        if scan_writes && spec_arrays.contains_key(&t.text) {
            let blocked_prev = prev.is_some_and(|p| p.kind != Kind::Literal && NOT_VAR_BEFORE.contains(&p.text.as_str()));
            if !blocked_prev {
                let ref_taken = prev.is_some_and(|p| p.is("&")) || (i >= 2 && tokens[i - 2].is("&") && tokens[i - 1].is("mut"));
                if tokens.get(i + 1).is_some_and(|n| n.is("[")) {
                    let close = past_group(tokens, i + 1);
                    let idx_tokens = &tokens[i + 2..close - 1];
                    let op = tokens.get(close);
                    let is_compound = op.is_some_and(|n| n.kind != Kind::Literal && COMPOUND_ASSIGN.contains(&n.text.as_str()));
                    let is_assign = op.is_some_and(|n| n.is("="));
                    if ref_taken || is_compound || is_assign {
                        let rhs_dom = if is_assign {
                            let rhs_end = scan_rhs_end(tokens, close + 1);
                            eval_dom(&tokens[close + 1..rhs_end], consts, env, array_env)
                        } else {
                            Dom::Top
                        };
                        let idx_dom = if is_pure_index_expr(idx_tokens) {
                            eval_dom(strip_as_usize(idx_tokens), consts, env, array_env)
                        } else {
                            Dom::Top
                        };
                        let slots = spec_arrays.get_mut(&t.text).unwrap();
                        if let Some(indices) = idx_dom.as_finite() {
                            if indices.iter().all(|v| matches!(v, Val::Int(k) if (*k as usize) < slots.len())) {
                                for v in indices {
                                    if let Val::Int(k) = v {
                                        slots[*k as usize].join(&rhs_dom);
                                    }
                                }
                            } else {
                                for s in slots.iter_mut() {
                                    s.join(&rhs_dom);
                                }
                            }
                        } else {
                            for s in slots.iter_mut() {
                                s.join(&rhs_dom);
                            }
                        }
                    }
                } else if ref_taken {
                    spec_arrays.get_mut(&t.text).unwrap().fill(Dom::Top);
                } else if tokens.get(i + 1).is_some_and(|n| n.is("=")) {
                    let rhs_end = scan_rhs_end(tokens, i + 2);
                    let len = spec_arrays[&t.text].len();
                    let parsed = parse_array_rhs(&tokens[i + 2..rhs_end], len, consts, env, array_env);
                    let slots = spec_arrays.get_mut(&t.text).unwrap();
                    match parsed {
                        Some(new_slots) => {
                            for (dst, src) in slots.iter_mut().zip(&new_slots) {
                                dst.join(src);
                            }
                        }
                        None => slots.fill(Dom::Top),
                    }
                } else if tokens.get(i + 1).is_some_and(|n| n.is(".")) {
                    if let Some(m) = tokens.get(i + 2).filter(|m| m.is_ident()) {
                        if ARRAY_MUT_METHODS.contains(&m.text.as_str()) || m.text.contains("mut") {
                            spec_arrays.get_mut(&t.text).unwrap().fill(Dom::Top);
                        }
                    }
                }
            }
        }
        if let Some(sig) = fn_sigs.get(&t.text) {
            let not_direct_prev = prev.is_some_and(|p| p.is(".") || p.is("::"));
            let direct_call = !not_direct_prev && tokens.get(i + 1).is_some_and(|n| n.is("("));
            reachable_fns.insert(t.text.clone());
            let mut handled = false;
            if direct_call {
                let close = past_group(tokens, i + 1);
                let inner = &tokens[i + 2..close - 1];
                let args: Option<Vec<&[Token]>> = if inner.is_empty() {
                    Some(Vec::new())
                } else {
                    split_top(inner, ",").map(|mut parts| {
                        if parts.last().is_some_and(|p| p.is_empty()) {
                            parts.pop();
                        }
                        parts
                    })
                };
                if let Some(args) = args {
                    if args.len() == sig.params.len() {
                        handled = true;
                        let target = fn_params.get_mut(&t.text).unwrap();
                        for (j, arg) in args.iter().enumerate() {
                            if !sig.pinned_top[j] {
                                let d = eval_dom(arg, consts, env, array_env);
                                target[j].join(&d);
                            }
                        }
                    }
                }
            }
            if !handled {
                if let Some(params) = fn_params.get_mut(&t.text) {
                    params.fill(Dom::Top);
                }
            }
        }
        i += 1;
    }
}

fn fold_spec_pieces(pieces: &[Piece], sel: &Selection) -> Vec<Piece> {
    let consts = consts_of(pieces, sel);
    let base = fold_pieces(pieces, &consts, &HashMap::new(), &HashMap::new(), &HashMap::new());
    let Some(spec_name) = sel.spec else { return base };
    let Some(spec_piece) = base.iter().find(|p| p.kind == "spec" && p.name.as_deref() == Some(spec_name)) else {
        return base;
    };
    let mut top_counts: HashMap<String, usize> = HashMap::new();
    for p in &base {
        for name in defines(p) {
            *top_counts.entry(name).or_default() += 1;
        }
    }
    let mut member_counts: HashMap<String, usize> = HashMap::new();
    let mut shadowed_storage: BTreeSet<String> = BTreeSet::new();
    for m in &spec_piece.members {
        if m.kind == "crash" {
            shadowed_storage.insert("epoch".into());
            shadowed_storage.insert("recovering".into());
        }
        if m.kind == "fsync" {
            shadowed_storage.insert("fsync_failures".into());
        }
        if m.kind == "recovery" {
            shadowed_storage.insert("recovery_step".into());
        }
        if m.kind == "durable" {
            if let Some(n) = &m.name {
                shadowed_storage.insert(format!("disk_{n}"));
            }
        }
        if let Some(n) = &m.name {
            *member_counts.entry(n.clone()).or_default() += 1;
        }
    }
    let empty_doms = Doms::new();
    let empty_arrays = HashMap::new();
    let mut spec_vars: HashMap<String, Dom> = HashMap::new();
    let mut spec_arrays: ArrayDoms = HashMap::new();
    for m in &spec_piece.members {
        if m.kind != "var" {
            continue;
        }
        let Some(name) = m.name.as_deref() else { continue };
        if top_counts.get(name).copied().unwrap_or(0) != 0 || member_counts.get(name).copied().unwrap_or(0) != 1 || shadowed_storage.contains(name) {
            continue;
        }
        let Some(eq) = m.tokens.iter().position(|t| t.is("=")) else { continue };
        let Some(colon) = m.tokens[..eq].iter().position(|t| t.is(":")) else { continue };
        let ty = &m.tokens[colon + 1..eq];
        let end = m.tokens[eq + 1..].iter().position(|t| t.is(";")).map_or(m.tokens.len(), |p| eq + 1 + p);
        if matches!(ty, [t] if t.is_ident() && PRIMITIVES.contains(&t.text.as_str())) {
            spec_vars.insert(name.to_owned(), eval_dom(&m.tokens[eq + 1..end], &consts, &empty_doms, &empty_arrays));
        } else if let Some(slots) = parse_array_spec_var_init(ty, &m.tokens[eq + 1..end], &consts, &empty_doms) {
            spec_arrays.insert(name.to_owned(), slots);
        }
    }
    let mut fn_counts: HashMap<String, usize> = HashMap::new();
    for p in &base {
        if p.kind == "fn" {
            if let Some(name) = &p.name {
                *fn_counts.entry(name.clone()).or_default() += 1;
            }
        }
    }
    let mut fn_sigs: HashMap<String, FnSig> = HashMap::new();
    let mut fn_params: HashMap<String, Vec<Dom>> = HashMap::new();
    for (idx, p) in base.iter().enumerate() {
        if let Some(name) = p.name.as_deref() {
            if fn_counts.get(name).copied().unwrap_or(0) != 1 || top_counts.get(name).copied().unwrap_or(0) != 1 {
                continue;
            }
            if let Some(sig) = parse_fn_sig(idx, p) {
                let init = sig.pinned_top.iter().map(|&top| if top { Dom::Top } else { Dom::Empty }).collect();
                fn_params.insert(name.to_owned(), init);
                fn_sigs.insert(name.to_owned(), sig);
            }
        }
    }
    let mut non_fn_by_name: HashMap<String, Vec<usize>> = HashMap::new();
    for (idx, p) in base.iter().enumerate() {
        if DEFINITIONS.contains(&p.kind.as_str()) && p.kind != "fn" {
            for name in defines(p) {
                non_fn_by_name.entry(name).or_default().push(idx);
            }
        }
    }
    let mut reachable_fns: BTreeSet<String> = BTreeSet::new();
    let mut converged = false;
    for _ in 0..64 {
        let cur_spec_doms: Doms = spec_vars.iter().filter_map(|(k, d)| d.as_finite().map(|s| (k.clone(), s.clone()))).collect();
        let mut cur_fn_doms: HashMap<String, Doms> = HashMap::new();
        for fname in &reachable_fns {
            let sig = &fn_sigs[fname];
            let params = &fn_params[fname];
            let mut env = Doms::new();
            for (j, pname) in sig.params.iter().enumerate() {
                if let (Some(pname), Some(set)) = (pname, params[j].as_finite()) {
                    env.insert(pname.clone(), set.clone());
                }
            }
            if !env.is_empty() {
                cur_fn_doms.insert(fname.clone(), env);
            }
        }
        let mut next_spec = spec_vars.clone();
        let mut next_arrays = spec_arrays.clone();
        let mut next_fn = fn_params.clone();
        let mut next_reach = reachable_fns.clone();
        let mut seen_non_fn: BTreeSet<usize> = BTreeSet::new();
        let mut non_fn_queue: Vec<String> = Vec::new();
        for constraint in &sel.constraints {
            scan_code_effects(constraint, &consts, &empty_doms, &empty_arrays, false, &mut next_spec, &mut next_arrays, &fn_sigs, &mut next_fn, &mut next_reach);
            non_fn_queue.extend(referenced(constraint));
        }
        for m in &spec_piece.members {
            if m.kind == "var" {
                continue;
            }
            let c_in = consts_in(&m.tokens, &consts);
            let mut d_in = doms_in(&m.tokens, &cur_spec_doms);
            let a_in = array_doms_in(&m.tokens, &spec_arrays);
            let body_tokens;
            let scan_slice = if m.kind == "action" {
                let (p_doms, start) = parse_action_param_doms(&m.tokens, &consts);
                for (pk, pv) in p_doms {
                    d_in.insert(pk, pv);
                }
                body_tokens = fold_tokens(&m.tokens[start..], &c_in, &d_in, &a_in);
                &body_tokens[..]
            } else {
                body_tokens = fold_tokens(&m.tokens, &c_in, &d_in, &a_in);
                &body_tokens[..]
            };
            scan_code_effects(scan_slice, &consts, &d_in, &a_in, m.kind == "action", &mut next_spec, &mut next_arrays, &fn_sigs, &mut next_fn, &mut next_reach);
            non_fn_queue.extend(referenced(scan_slice));
        }
        for fname in &reachable_fns {
            let sig = &fn_sigs[fname];
            let p = &base[sig.idx];
            let c_in = consts_in(&p.tokens[sig.body_start..], &consts);
            let d_in = cur_fn_doms.get(fname).map(|env| doms_in(&p.tokens[sig.body_start..], env)).unwrap_or_default();
            let folded_body = fold_tokens(&p.tokens[sig.body_start..], &c_in, &d_in, &empty_arrays);
            scan_code_effects(&folded_body, &consts, &d_in, &empty_arrays, false, &mut next_spec, &mut next_arrays, &fn_sigs, &mut next_fn, &mut next_reach);
            non_fn_queue.extend(referenced(&folded_body));
        }
        while let Some(name) = non_fn_queue.pop() {
            for &idx in non_fn_by_name.get(&name).map(Vec::as_slice).unwrap_or(&[]) {
                if !seen_non_fn.insert(idx) {
                    continue;
                }
                let p = &base[idx];
                for t in &p.tokens {
                    if t.is_ident() && fn_sigs.contains_key(&t.text) {
                        next_reach.insert(t.text.clone());
                        if let Some(params) = next_fn.get_mut(&t.text) {
                            params.fill(Dom::Top);
                        }
                    }
                }
                non_fn_queue.extend(referenced(&p.tokens));
            }
        }
        if next_spec == spec_vars && next_arrays == spec_arrays && next_fn == fn_params && next_reach == reachable_fns {
            converged = true;
            break;
        }
        spec_vars = next_spec;
        spec_arrays = next_arrays;
        fn_params = next_fn;
        reachable_fns = next_reach;
    }
    if !converged {
        return base;
    }
    let final_spec_doms: Doms = spec_vars.iter().filter_map(|(k, d)| d.as_finite().map(|s| (k.clone(), s.clone()))).collect();
    let mut final_fn_doms: HashMap<String, Doms> = HashMap::new();
    for fname in &reachable_fns {
        let sig = &fn_sigs[fname];
        let params = &fn_params[fname];
        let mut env = Doms::new();
        for (j, pname) in sig.params.iter().enumerate() {
            if let (Some(pname), Some(set)) = (pname, params[j].as_finite()) {
                env.insert(pname.clone(), set.clone());
            }
        }
        if !env.is_empty() {
            final_fn_doms.insert(fname.clone(), env);
        }
    }
    fold_pieces(&base, &consts, &final_spec_doms, &spec_arrays, &final_fn_doms)
}

/// `pieces` with what `consts`, `doms` and `arrays` decide folded in each that runs as code.
fn fold_pieces(pieces: &[Piece], consts: &Consts, spec_doms: &Doms, spec_arrays: &ArrayDoms, fn_doms: &HashMap<String, Doms>) -> Vec<Piece> {
    let empty_arrays = HashMap::new();
    pieces
        .iter()
        .map(|p| {
            if matches!(p.kind.as_str(), "macro_rules" | "param" | "variant" | "model" | "use" | "#!" | "?" | "mod") {
                return p.clone();
            }
            let members = fold_pieces(&p.members, consts, spec_doms, spec_arrays, fn_doms);
            let tokens = if p.kind == "spec" {
                p.tokens.clone()
            } else if p.kind == "fn" {
                if let Some(d_src) = p.name.as_deref().and_then(|n| fn_doms.get(n)) {
                    if let Some(sig) = parse_fn_sig(0, p) {
                        let c_in = consts_in(&p.tokens[sig.body_start..], consts);
                        let d_in = doms_in(&p.tokens[sig.body_start..], d_src);
                        let mut out = p.tokens[..sig.body_start].to_vec();
                        out.extend(fold_tokens(&p.tokens[sig.body_start..], &c_in, &d_in, &empty_arrays));
                        out
                    } else {
                        let c_in = consts_in(&p.tokens, consts);
                        fold_tokens(&p.tokens, &c_in, &HashMap::new(), &empty_arrays)
                    }
                } else {
                    let c_in = consts_in(&p.tokens, consts);
                    fold_tokens(&p.tokens, &c_in, &HashMap::new(), &empty_arrays)
                }
            } else {
                let c_in = consts_in(&p.tokens, consts);
                let d_in = doms_in(&p.tokens, spec_doms);
                let a_in = array_doms_in(&p.tokens, spec_arrays);
                fold_tokens(&p.tokens, &c_in, &d_in, &a_in)
            };
            Piece { kind: p.kind.clone(), name: p.name.clone(), tokens, members }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pieces(text: &str) -> Vec<Piece> {
        split(&crate::lexer::lex(text).unwrap(), false)
    }

    #[test]
    fn splits_items_and_spec_members() {
        let p = pieces(
            "#![panic(unwind)]\n#[inline] pub const fn f(x: u64) -> u64 { x }\nconst A: [u64; 2] = [0; 2];\nimpl<T> Foo for Bar<T> { fn go(&self) {} }\n\
             invariant [v, !w] safe: { 1 } == 1;\nspec S { var x: u64 = 0; fair strong action a(k in 0..2) when x < 2 { x = x + 1; } invariant i: x < 3; }\nmodel { N = 1; }",
        );
        let labels: Vec<String> = p.iter().map(Piece::label).collect();
        assert_eq!(labels, ["#!", "fn f", "const A", "impl", "invariant safe", "spec S", "model"]);
        let members: Vec<String> = p[5].members.iter().map(Piece::label).collect();
        assert_eq!(members, ["var x", "action a", "invariant i"]);
        let imp = defines(&p[3]);
        assert!(imp.contains(&"Bar".to_string()) && imp.contains(&"go".to_string()) && imp.contains(&"Foo".to_string()));
        assert!(!imp.contains(&"for".to_string()));
        let names = referenced(&crate::lexer::lex("f(\"{LIMIT} and {{x}} {0}\")").unwrap());
        assert_eq!(names, ["f", "LIMIT", "x"]);
    }

    #[test]
    fn array_slot_dispatch_folds_and_widens_soundly() {
        let src = r#"
            fn f0() -> u64 { 0 }
            fn f1() -> u64 { 1 }
            fn dead() -> u64 { 9 }
            fn dispatch(m: u64) -> u64 {
                match m {
                    0 => f0(),
                    1 => f1(),
                    2 => dead(),
                    _ => 0,
                }
            }
            spec S {
                var mode: [u64; 2] = [0, 0];
                var out: u64 = 0;
                action set(slot: usize in 0..2) {
                    mode[slot] = 1;
                    out = dispatch(mode[slot]);
                }
                action run(slot: usize in 0..2) {
                    match mode[slot] {
                        0 => { out = f0(); }
                        1 => { out = f1(); }
                        2 => { out = dead(); }
                        _ => {}
                    }
                }
                invariant ok: out < 5;
            }
        "#;
        let sel = Selection {
            spec: Some("S"),
            mode: Mode::Check,
            variants: &[],
            params: HashMap::new(),
            constraints: Vec::new(),
            fixed: String::new(),
            called: None,
            pinned: BTreeSet::new(),
            fold: true,
        };
        let has_unit = |s: &Slice, name: &str| s.units.iter().any(|(l, _)| l == name);
        let s = slice(&pieces(src), "ok", &sel).unwrap();
        assert!(!has_unit(&s, "fn dead"), "expected dead() to be pruned: {:?}", s.units.iter().map(|(l, _)| l).collect::<Vec<_>>());
        assert!(has_unit(&s, "fn f0") && has_unit(&s, "fn f1"));

        let slot_src = r#"
            fn dead() -> u64 { 9 }
            fn live() -> u64 { 2 }
            spec S {
                var mode: [u64; 2] = [0, 2];
                var out: u64 = 0;
                action run() {
                    if mode[0] == 2 { out = dead(); }
                    if mode[1] == 2 { out = live(); }
                }
                invariant ok: out < 10;
            }
        "#;
        let s2 = slice(&pieces(slot_src), "ok", &sel).unwrap();
        assert!(!has_unit(&s2, "fn dead"), "slot 0 cannot be 2: {:?}", s2.units.iter().map(|(l, _)| l).collect::<Vec<_>>());
        assert!(has_unit(&s2, "fn live"), "slot 1 can be 2: {:?}", s2.units.iter().map(|(l, _)| l).collect::<Vec<_>>());

        for widen in [
            "let _ = &mut mode;",
            "mode[0] += 1;",
            "mode.swap(0, 1);",
            "let mode = [2u64, 2]; if mode[0] == 2 { out = live(); }",
        ] {
            let widened = format!(
                "fn live() -> u64 {{ 2 }} spec S {{ var mode: [u64; 2] = [0, 2]; var out: u64 = 0; action run() {{ {widen} if mode[0] == 2 {{ out = live(); }} }} invariant ok: out < 10; }}"
            );
            let sw = slice(&pieces(&widened), "ok", &sel).unwrap();
            assert!(has_unit(&sw, "fn live"), "must widen soundly for `{widen}`");
        }
    }
}
