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
//! - The run's options, the binary and the files of `#[path]` modules are in every slice. A program
//!   with processes is not cut: its front end reads functions to lay out the steps.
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
const DEFINITIONS: &[&str] = &["fn", "const", "type", "struct", "enum", "union", "trait", "impl", "macro_rules", "param", "variant"];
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
const SPEC_ENDS_AT_SEMICOLON: &[&str] = &["var", "invariant", "lemma", "property", "cover", "constraint"];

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
}

/// One claim's slice: the labels of what is in it, in order, with each one's text.
pub struct Slice {
    pub claim: String,
    pub kind: String,
    pub units: Vec<(String, String)>,
}

impl Slice {
    pub fn digest(&self, fixed: &str) -> String {
        let mut text = format!("danger claim slice v1\n{fixed}\nclaim {} {}\n", self.kind, self.claim);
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
    let cuts = sel.called.as_ref().filter(|_| spec_claims && !pieces.iter().any(|p| matches!(p.kind.as_str(), "proc" | "machine")));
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
    Ok(Slice { claim: claim.to_string(), kind, units: units.into_iter().map(|(_, _, label, text)| (label, text)).collect() })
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
}
