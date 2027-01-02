//! Helper facts that outlive a run: the file beside the program that holds them, and the facts an
//! agent suggests.
//!
//! The file is untrusted. A fact from it enters the engine only as one more goal, so it is proved
//! from the program like a claim or dropped. No verdict is read from the file.

mod clause;
pub use self::clause::merged;
pub mod command;
mod package;
pub mod reduce;
pub mod run;
mod settled;
pub mod stuck;
pub mod trail;
pub mod written;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::syntax::{expression, refuse, Expr, ExprKind, Result as Parsed};
use crate::ast::Tokens;
use crate::lexer::{lex, Kind, Token};
use crate::messages::{Asked, How, MACRO};

/// Far more than a reader could follow, and few enough to recheck in one pass.
pub const MOST_FACTS: usize = 400;
const MOST_TOKENS: usize = 600;
const MOST_NESTED: usize = 40;
const MOST_QUANTIFIERS: usize = 3;
const MOST_BYTES: u64 = 1_000_000;

#[derive(Clone, Debug)]
pub struct Fact {
    /// As the file writes it, which differs from the tokens that the engine reads.
    pub text: String,
    pub expr: Tokens,
    pub line: u32,
    /// An agent suggested it, so its result is reported as a whole.
    pub tried: bool,
}

impl Fact {
    pub fn parse(text: &str) -> Result<Fact, String> {
        let tokens = lex(text).map_err(|e| e.message)?;
        Fact::read(&tokens, 1)
    }

    fn read(tokens: &[Token], line: u32) -> Result<Fact, String> {
        if tokens.len() > MOST_TOKENS || nesting(tokens) > MOST_NESTED {
            return Err("the fact is too large".into());
        }
        if tokens.iter().filter(|t| ["forall", "exists", "all", "any"].iter().any(|q| t.is(q))).count() > MOST_QUANTIFIERS {
            return Err(format!("the fact has more than {MOST_QUANTIFIERS} quantifiers"));
        }
        let expr = crate::sugar::quantify(tokens).map_err(|e| e.message)?;
        let parsed = expression(&expr, line).and_then(|e| plain(&e));
        parsed.map_err(|r| r.what)?;
        Ok(Fact { text: tidy(tokens), expr, line, tried: false })
    }
}

/// The one way that a fact is written, so that equal facts have equal text.
fn tidy(tokens: &[Token]) -> String {
    let mut out = String::new();
    let mut tight = true;
    for (k, t) in tokens.iter().enumerate() {
        let before = k.checked_sub(1).map(|k| &tokens[k]);
        let any = |all: &[&str]| all.iter().any(|s| t.is(s));
        let after_value = before.is_some_and(|b| b.is_ident() || b.kind == Kind::Literal || b.is(")") || b.is("]"));
        let rest = t.is("..") && tokens.get(k + 1).is_some_and(|n| n.is("}"));
        let joins = !rest && any(&[",", ";", ":", ".", ")", "]", "..", "..=", "::"]) || (any(&["(", "["]) && after_value && !before.is_some_and(|b| b.is("in")));
        if !tight && !joins {
            out.push(' ');
        }
        out.push_str(&t.text);
        let prefix = any(&["!"]) || (any(&["-", "*", "&"]) && !after_value);
        tight = !rest && (prefix || any(&["(", "[", ".", "..", "..=", "::"]));
    }
    out
}

fn nesting(tokens: &[Token]) -> usize {
    let (mut depth, mut most, mut unary) = (0usize, 0, 0usize);
    for t in tokens {
        let any = |all: &[&str]| all.iter().any(|s| t.is(s));
        if any(&["(", "[", "{"]) {
            depth += 1;
        } else if any(&[")", "]", "}"]) {
            depth = depth.saturating_sub(1);
        }
        unary = if any(&["!", "-", "*", "&", "|"]) { unary + 1 } else { 0 };
        most = most.max(depth + unary);
    }
    most
}

/// A fact is one predicate: it declares, assigns, returns and asserts nothing.
fn plain(e: &Expr) -> Parsed<()> {
    match &*e.kind {
        ExprKind::Int(..) | ExprKind::Bool(_) | ExprKind::Text(_) | ExprKind::Name(_) => Ok(()),
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) | ExprKind::Field(a, _) | ExprKind::Closure(_, a) => plain(a),
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) | ExprKind::Range(a, b, _) => plain(a).and_then(|()| plain(b)),
        ExprKind::Method(a, _, args) => plain(a).and_then(|()| args.iter().try_for_each(plain)),
        ExprKind::Call(name, _) if name == "__dg_choose" => refuse(e.line, "`choose` in a fact"),
        ExprKind::Call(_, args) => args.iter().try_for_each(plain),
        ExprKind::Block(b) if b.stmts.is_empty() => b.value.as_ref().map_or_else(|| refuse(e.line, "an empty block in a fact"), plain),
        ExprKind::Macro(name, body) if name == MACRO => match Asked::read(body, e.line) {
            Some(asked) => about_messages(&asked),
            None => refuse(e.line, "a claim about messages that cannot be read"),
        },
        _ => refuse(e.line, "a fact is a single predicate, built from comparisons, `!`, `&&`, `||`, `forall` and `exists`"),
    }
}

/// What a predicate about messages compares or asks of them must be plain too.
fn about_messages(asked: &Asked) -> Parsed<()> {
    let ends = [&asked.from, &asked.to].into_iter().flatten().filter_map(|end| end.index.clone());
    let values = asked.fields().0.into_iter().map(|(_, value)| value);
    let body = [asked.body.clone()].into_iter();
    let parts: Vec<Tokens> = if matches!(asked.how, How::Is | How::Behind) { ends.chain(values.filter(|v| !matches!(v.as_slice(), [one] if one.is("_")))).collect() } else { body.collect() };
    parts.iter().try_for_each(|part| expression(part, asked.line).and_then(|e| plain(&e)))
}

/// The facts for one claim under one selection of variants.
#[derive(Clone, Debug)]
pub struct Block {
    pub variants: Vec<String>,
    pub claim: String,
    /// Params that the proof holds at the model's value.
    pub held: Vec<String>,
    /// The claims without which the proof says nothing. It is only compared with what a proof rests on.
    pub given: Vec<String>,
    /// Nothing that the search proved holds without the constraints on the params, so a check tries none without them.
    pub bounded: bool,
    pub facts: Vec<Fact>,
    /// The prover found no proof of this built-in claim or property, so a check looks for none.
    pub open: Option<Vec<String>>,
    /// The solver that checked it, if the file says so.
    pub solver: Option<String>,
}

/// The solver that this run checks proofs with, as a file names it.
pub fn solver() -> String {
    format!("z3 {}", crate::formal::z3::Z3_REQUIRED_VERSION)
}

/// What a file names in place of a solver when a search of every state settled the claims.
pub const SEARCH: &str = "every state";

/// Whether the saved proof of the program at `path` is a search of every state.
pub fn searched(path: &Path, variants: &[String]) -> bool {
    Book::load(path).and_then(|book| book.select(variants)).is_some_and(|seeds| seeds.by_search())
}

#[derive(Clone, Debug, Default)]
pub struct Book {
    pub blocks: Vec<Block>,
    /// The parts of the file that were skipped, by line.
    pub problems: Vec<(u32, String)>,
    pub trail: trail::Trail,
}

/// The spec that this `danger prove` proves, set once by `--spec` (or by a file of one spec), for
/// the name of its proof file and the commands it suggests.
pub static SPEC: std::sync::OnceLock<String> = std::sync::OnceLock::new();

/// The lemmas that `--assume` names and an earlier run of the same file proved.
pub static ASSUMED: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// The declared claims that `--only` leaves out of the proof. F6.10: `--only` limits what is
/// reported, not what is assumed — these stay hypotheses at both endpoints of every consecution
/// this run asks, and this run does not prove them again.
pub static ONLY_GIVEN: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// Where the facts for `source` are kept: `FILE.proof`, or `FILE.SPEC.proof` for a spec.
pub fn beside(source: &Path) -> PathBuf {
    match SPEC.get() {
        Some(spec) => source.with_extension(format!("{spec}.proof")),
        None => source.with_extension("proof"),
    }
}

impl Book {
    /// What every proof of the file says may happen.
    pub fn granted(&self, variants: &[String]) -> Vec<super::eval::Kind> {
        use super::eval::Kind::{Ghost, Overflow, Panic, Unread};
        let wanted = sorted(variants);
        let closed: Vec<&Block> = self.blocks.iter().filter(|b| b.variants == wanted && b.open.is_none()).collect();
        if closed.is_empty() {
            return Vec::new();
        }
        let all = |claim: &str| closed.iter().all(|b| b.given.iter().any(|g| g == claim));
        let both: &[&str] = &["overflow", "panic"];
        let kinds: [(&[&str], _); 4] = [(&["overflow"], Overflow), (&["panic"], Panic), (both, Unread), (both, Ghost)];
        kinds.into_iter().filter(|(claims, _)| claims.iter().all(|c| all(c))).map(|(_, kind)| kind).collect()
    }

    /// The book beside `source`, or nothing if there is none.
    pub fn load(source: &Path) -> Option<Book> {
        let path = beside(source);
        path.exists().then(|| Book::read(&path))
    }

    /// The book at `path`. One that cannot be read holds nothing but the reason.
    fn read(path: &Path) -> Book {
        let unreadable = |why: String| Book { problems: vec![(1, why)], ..Book::default() };
        match std::fs::metadata(path) {
            Ok(m) if m.is_file() && m.len() <= MOST_BYTES => {}
            Ok(_) => return unreadable("it is not a file of at most a megabyte".into()),
            Err(e) => return unreadable(e.to_string()),
        }
        match std::fs::read_to_string(path) {
            Ok(text) => Book::parse(&text),
            Err(e) => unreadable(e.to_string()),
        }
    }

    /// Reads what it can: a block that does not parse is skipped, and so is a fact.
    pub fn parse(text: &str) -> Book {
        let mut book = Book::default();
        let tokens = match lex(text) {
            Ok(tokens) => tokens,
            Err(e) => {
                book.problems.push((e.line, e.message));
                return book;
            }
        };
        let mut at = 0;
        let mut count = 0;
        let mut solver = None;
        while at < tokens.len() {
            let line = tokens[at].line;
            if let [word, name, end, ..] = &tokens[at..] {
                if let (true, true, Some(name)) = (word.is("solver"), end.is(";"), super::syntax::quoted(&name.text)) {
                    solver = Some(name);
                    at += 3;
                    continue;
                }
            }
            if let [word, open, rest @ ..] = &tokens[at..] {
                if word.is("trail") && open.is("{") {
                    let len = rest.iter().take_while(|t| !t.is("}")).count();
                    let text: Option<String> = rest[..len].iter().filter(|t| !t.is(";")).map(|t| super::syntax::quoted(&t.text)).collect();
                    match text.and_then(|text| trail::read(&text)) {
                        Some(trail) => book.trail = trail,
                        None => book.problems.push((line, "a trail that cannot be read".into())),
                    }
                    at += len + 3;
                    continue;
                }
            }
            let Some((mut block, open)) = header(&tokens, at) else {
                book.problems.push((line, format!("expected `proof CLAIM {{ .. }}`, found `{}`", tokens[at].text)));
                at += 1;
                while at < tokens.len() && header(&tokens, at).is_none() {
                    at += 1;
                }
                continue;
            };
            at = open + 1;
            block.solver.clone_from(&solver);
            loop {
                let Some(first) = tokens.get(at) else {
                    book.problems.push((line, format!("the block of `{}` is not closed", block.claim)));
                    break;
                };
                if first.is("}") {
                    at += 1;
                    break;
                }
                let end = statement(&tokens, at);
                match &tokens[at..end] {
                    [word, name] if word.is("hold") && name.is_ident() => block.held.push(name.text.clone()),
                    [word, name] if word.is("given") && name.is(CONSTRAINT) => block.bounded = true,
                    [word, name] if word.is("given") && name.is_ident() => block.given.push(name.text.clone()),
                    [word] if word.is("open") => block.open = Some(Vec::new()),
                    [word, unless, held @ ..] if word.is("open") && unless.is("unless") && !held.is_empty() && held.len() % 2 == 1 && held.iter().step_by(2).all(Token::is_ident) && held.iter().skip(1).step_by(2).all(|t| t.is(",")) => {
                        block.open = Some(held.iter().step_by(2).map(|t| t.text.clone()).collect());
                    }
                    [word, ..] if word.is("fact") && count == MOST_FACTS => {
                        book.problems.push((first.line, format!("only the first {MOST_FACTS} facts are read")));
                    }
                    [word, fact @ ..] if word.is("fact") => match Fact::read(fact, first.line) {
                        Ok(fact) => {
                            count += 1;
                            block.facts.push(fact);
                        }
                        Err(why) => book.problems.push((first.line, why)),
                    },
                    _ => book.problems.push((first.line, format!("expected `fact EXPR;`, `hold PARAM;`, `given CLAIM;`, `open;` or `open unless PARAM;`, found `{}`", first.text))),
                }
                at = if tokens.get(end).is_some_and(|t| t.is(";")) { end + 1 } else { end };
            }
            book.blocks.push(block);
        }
        book
    }

    pub fn text(&self, source: &Path) -> String {
        let name = source.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let mut out = format!(
            "// Helper facts for {name}, written by `danger prove {name}`. Every check proves them again\n\
             // from the program, so a wrong fact can fail or cost time but never prove a false claim.\n"
        );
        let mut solver = &None;
        for block in &self.blocks {
            if let Some(name) = block.solver.as_ref().filter(|_| block.solver != *solver) {
                out.push_str(&format!("\nsolver \"{name}\";\n"));
            }
            solver = &block.solver;
            let variants = if block.variants.is_empty() { String::new() } else { format!("[{}] ", block.variants.join(", ")) };
            out.push_str(&format!("\nproof {variants}{} {{\n", block.claim));
            for param in &block.held {
                out.push_str(&format!("    hold {param};\n"));
            }
            for claim in &block.given {
                out.push_str(&format!("    given {claim};\n"));
            }
            if block.bounded {
                out.push_str(&format!("    given {CONSTRAINT};\n"));
            }
            if let Some(held) = &block.open {
                out.push_str(&if held.is_empty() { "    open;\n".to_owned() } else { format!("    open unless {};\n", held.join(", ")) });
            }
            for fact in &block.facts {
                out.push_str(&format!("    fact {};\n", fact.text));
            }
            out.push_str("}\n");
        }
        if !self.trail.is_empty() {
            out.push_str("\n// What the questions needed. A check starts from it, and the solver decides all the same.\ntrail {\n");
            for line in trail::written(&self.trail) {
                out.push_str(&format!("    \"{line}\";\n"));
            }
            out.push_str("}\n");
        }
        out
    }

    /// The facts and held params for a selection of variants, or nothing if the book has no proof for it.
    pub fn select(&self, variants: &[String]) -> Option<Seeds> {
        let wanted = sorted(variants);
        let mut seeds: Option<Seeds> = None;
        for block in self.blocks.iter().filter(|b| b.variants == wanted) {
            let all = seeds.get_or_insert_with(Seeds::default);
            all.held.extend(block.held.iter().cloned());
            all.apart.entry(block.claim.clone()).or_default().extend(block.held.iter().cloned());
            all.solvers.extend(block.solver.iter().cloned());
            all.open.extend(block.open.iter().map(|held| (block.claim.clone(), held.clone())));
            all.claims.entry(block.claim.clone()).or_default().extend(block.given.iter().cloned());
            if block.open.is_none() {
                all.bounded = Some(block.bounded && all.bounded != Some(false));
            }
            if BUILT_IN.contains(&block.claim.as_str()) {
                all.beside.entry(block.claim.clone()).or_default().extend(block.facts.iter().cloned());
            } else {
                all.add(&block.facts);
            }
        }
        seeds
    }

    /// Replaces the proofs for a selection of variants and leaves the others.
    pub fn replace(&mut self, variants: &[String], blocks: Vec<Block>) {
        let wanted = sorted(variants);
        self.blocks.retain(|b| b.variants != wanted);
        self.blocks.extend(blocks);
        self.blocks.sort_by(|a, b| (a.variants.len(), &a.variants).cmp(&(b.variants.len(), &b.variants)));
        self.problems.clear();
    }
}

pub fn sorted(variants: &[String]) -> Vec<String> {
    variants.iter().cloned().collect::<BTreeSet<_>>().into_iter().collect()
}

/// What a file says that a proof is given where it needs the constraints on the params. No claim has this name.
pub const CONSTRAINT: &str = "constraint";

/// The claims that every program makes, by the names that a file gives them.
pub const BUILT_IN: [&str; 4] = ["panic", "overflow", "deadlock", "leak"];

/// The claims that a long search did not prove for every value of the params, each with those that a
/// proof of it holds at the model's value, or none if there is no proof.
pub type Open = BTreeMap<String, Vec<String>>;

/// What a proof starts from.
#[derive(Clone, Debug, Default)]
pub struct Seeds {
    pub facts: Vec<Fact>,
    /// What the claims that every program makes need beyond the plain guesses, which prove these facts
    /// together with them.
    pub beside: ByClaim,
    /// Those of them, and the properties, that the last search left open.
    pub open: Open,
    pub held: BTreeSet<String>,
    /// What each claim holds of these.
    pub apart: BTreeMap<String, BTreeSet<String>>,
    /// Each claim that the file has a proof of, and what it says the proof rests on.
    pub claims: BTreeMap<String, BTreeSet<String>>,
    /// Whether each of them needs the constraints on the params, if there is one.
    pub bounded: Option<bool>,
    /// The solvers that the file says checked them.
    pub solvers: BTreeSet<String>,
}

impl Seeds {
    /// These with the facts of `more`.
    pub fn with(&self, more: &ByClaim) -> Seeds {
        let mut out = self.clone();
        more.values().for_each(|facts| out.add(facts));
        out
    }

    /// Whether the file says that its proof of `claim` ends at the first overflow.
    pub fn until(&self, claim: &str) -> bool {
        self.claims.get(claim).is_some_and(|given| given.contains("overflow"))
    }

    pub fn by_search(&self) -> bool {
        self.solvers.iter().eq([SEARCH])
    }

    /// The same facts with each merged one split, or nothing if none is merged.
    pub fn split(&self) -> Option<Seeds> {
        let mut out = Seeds { facts: Vec::new(), ..self.clone() };
        for fact in &self.facts {
            let parts = if fact.tried { Vec::new() } else { clause::parts(&fact.text) };
            let parts: Vec<Fact> = parts.iter().filter_map(|p| Fact::parse(p).ok()).map(|p| Fact { line: fact.line, ..p }).collect();
            out.add(if parts.is_empty() { std::slice::from_ref(fact) } else { &parts });
        }
        (out.facts.len() > self.facts.len()).then_some(out)
    }

    /// The same facts with each unknown statement replaced by the one that an edit most likely
    /// made of it, or nothing if every statement is known. `places` lists the statements of each
    /// process. A wrong match is a wrong fact, so it costs time and proves nothing.
    pub fn follow(&self, places: &BTreeMap<String, Vec<String>>) -> Option<Seeds> {
        let mut out = self.clone();
        let mut named: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (_, name, said) in self.facts.iter().flat_map(|f| positions(&f.expr)) {
            named.entry(name).or_default().insert(said);
        }
        let mut now: BTreeMap<(String, String), String> = BTreeMap::new();
        for (name, said) in named {
            let Some(places) = places.get(&name) else { continue };
            let mut free: Vec<&String> = places.iter().filter(|p| !said.contains(*p)).collect();
            for gone in said.iter().filter(|s| !places.contains(s)) {
                let best = free.iter().enumerate().map(|(k, p)| (alike(gone, p), k)).max_by_key(|(same, k)| (*same, std::cmp::Reverse(*k)));
                if let Some((_, k)) = best.filter(|(same, _)| *same >= 50) {
                    now.insert((name.clone(), gone.clone()), free.remove(k).clone());
                }
            }
        }
        for fact in out.facts.iter_mut().filter(|f| !f.tried) {
            let changed: Vec<(usize, String)> = positions(&fact.expr).filter_map(|(k, name, said)| Some((k, now.get(&(name, said))?.clone()))).collect();
            for (k, said) in &changed {
                fact.expr[*k].text = written::text_of(said);
            }
            if !changed.is_empty() {
                fact.text = tidy(&fact.expr);
            }
        }
        (!now.is_empty()).then_some(out)
    }

    pub fn add(&mut self, facts: &[Fact]) {
        for fact in facts {
            match self.facts.iter_mut().find(|f| f.text == fact.text) {
                Some(same) => same.tried |= fact.tried,
                None => self.facts.push(fact.clone()),
            }
        }
    }
}

/// Each position that `tokens` names by its statement: the place of the text, the process and the
/// statement.
fn positions(tokens: &[Token]) -> impl Iterator<Item = (usize, String, String)> + '_ {
    (3..tokens.len()).filter_map(|k| {
        if !tokens[k].text.starts_with('"') || !tokens[k - 1].is("(") || !tokens[k - 2].is("at") || !tokens[k - 3].is(".") {
            return None;
        }
        let mut of = k.checked_sub(4)?;
        if tokens[of].is("]") {
            of = tokens[..of].iter().rposition(|t| t.is("["))?.checked_sub(1)?;
        }
        Some((k, tokens[of].text.clone(), super::syntax::quoted(&tokens[k].text)?))
    })
}

/// How much two statements have in common, in percent of their words.
fn alike(a: &str, b: &str) -> usize {
    let (a, mut b): (Vec<&str>, Vec<&str>) = (a.split_whitespace().collect(), b.split_whitespace().collect());
    let most = a.len().max(b.len()).max(1);
    let same = a.iter().filter(|w| b.iter().position(|x| x == *w).map(|k| b.remove(k)).is_some()).count();
    same * 100 / most
}

fn header(tokens: &[Token], at: usize) -> Option<(Block, usize)> {
    if !tokens[at].is("proof") {
        return None;
    }
    let mut at = at + 1;
    let mut variants = Vec::new();
    if tokens.get(at)?.is("[") {
        at += 1;
        while !tokens.get(at)?.is("]") {
            if tokens[at].is_ident() {
                variants.push(tokens[at].text.clone());
            } else if !tokens[at].is(",") {
                return None;
            }
            at += 1;
        }
        at += 1;
    }
    let claim = tokens.get(at).filter(|t| t.is_ident())?.text.clone();
    tokens.get(at + 1)?.is("{").then(|| (Block { variants: sorted(&variants), claim, held: Vec::new(), given: Vec::new(), bounded: false, facts: Vec::new(), open: None, solver: None }, at + 1))
}

/// The end of the statement at `at`: its `;`, or the bracket that closes the block around it.
fn statement(tokens: &[Token], at: usize) -> usize {
    let mut depth = 0usize;
    for (k, t) in tokens.iter().enumerate().skip(at) {
        if ["(", "[", "{"].iter().any(|b| t.is(b)) {
            depth += 1;
        } else if [")", "]", "}"].iter().any(|b| t.is(b)) {
            if depth == 0 {
                return k.max(at + 1);
            }
            depth -= 1;
        } else if depth == 0 && t.is(";") {
            return k.max(at + 1);
        }
    }
    tokens.len()
}

/// Puts `text` in place of the file at once, so a reader never sees half of it.
pub fn write(path: &Path, text: &str) -> Result<(), String> {
    let part = path.with_extension(format!("proof.{}", std::process::id()));
    let done = std::fs::write(&part, text).and_then(|()| std::fs::rename(&part, path));
    done.map_err(|e| {
        let _ = std::fs::remove_file(&part);
        format!("cannot write {}: {e}", path.display())
    })
}

#[cfg(test)]
mod tests;

/// The facts of each claim, by its name.
pub type ByClaim = BTreeMap<String, Vec<Fact>>;
