//! Deliberate breaks of a program, each one a bug that real concurrent code has had. Every break
//! of a file is compiled into one checker, which turns on one at a time.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::*;
use crate::lexer::{render, Token};
use crate::sema::{free_identifiers, Hoisted, ProcInfo, Symbols};
use crate::sugar::toks;

/// The function a broken program asks whether a break is on. Its number is the argument.
pub const ASK: &str = "__danger_broken";
/// Written in a lock's `until`: the region runs without the lock.
pub const UNLOCKED: &str = "__danger_unlocked";
/// Written in a lock's `until`: the region works on a copy it read earlier.
pub const TORN: &str = "__danger_torn";
/// Written in a lock's `until`: the lock is never released.
pub const HELD: &str = "__danger_held";

#[derive(Debug, Clone)]
pub struct Break {
    /// `break_PROC_KIND_PLACE`, which stays the same when lines move.
    pub id: String,
    pub line: u32,
    pub what: String,
}

pub struct Broken {
    pub program: Program,
    pub breaks: Vec<Break>,
    /// Operations written with an ordering that could be weakened.
    pub orderings: usize,
}

/// A break of the statements `first..=last` of one block.
struct Cut {
    first: usize,
    last: usize,
    number: usize,
    instead: Vec<Stmt>,
}

struct Cutter<'a> {
    symbols: &'a Symbols,
    on: &'a [String],
    variants: BTreeSet<&'a str>,
    proc: String,
    locals: BTreeSet<String>,
    /// Each local that an operation sets, with the operation as the source writes it.
    set_by: BTreeMap<String, String>,
    breaks: Vec<Break>,
    ids: BTreeMap<String, usize>,
    extra: Vec<Hoisted>,
    orderings: usize,
}

/// The program with every break in it, all off. `infos` gains the locals the breaks need.
pub fn all(program: &Program, symbols: &Symbols, infos: &mut [ProcInfo], on: &[String]) -> Broken {
    let mut broken = program.clone();
    let mut cutter = Cutter {
        symbols,
        on,
        variants: program.variants.iter().map(|v| v.name.as_str()).collect(),
        proc: String::new(),
        locals: BTreeSet::new(),
        set_by: BTreeMap::new(),
        breaks: Vec::new(),
        ids: BTreeMap::new(),
        extra: Vec::new(),
        orderings: 0,
    };
    for (proc, info) in broken.procs.iter_mut().zip(infos) {
        cutter.proc.clone_from(&proc.name);
        cutter.locals = info.hoisted.iter().map(|h| h.name.clone()).collect();
        cutter.set_by.clear();
        walk(&proc.body, &mut |s| {
            if let (Some(name), Some(op)) = (bound(s), s.op()) {
                if op.is_interleaving_point() {
                    cutter.set_by.insert(name.to_string(), source_of(s));
                }
            }
        });
        proc.body = cutter.block(&proc.body);
        info.hoisted.append(&mut cutter.extra);
    }
    Broken {
        program: broken,
        breaks: cutter.breaks,
        orderings: cutter.orderings,
    }
}

pub fn asks(cond: &[Token]) -> bool {
    cond.first().is_some_and(|t| t.is(ASK))
}

fn at_index(place: &Place) -> String {
    place
        .index
        .as_ref()
        .map_or(String::new(), |i| format!("[{}]", render(i).trim()))
}

fn shown(place: &Place) -> String {
    format!("{}{}", place.name, at_index(place)).replace(" ", "")
}

fn source_of(s: &Stmt) -> String {
    let text = s
        .source
        .trim()
        .trim_end_matches(';')
        .trim_end()
        .replace(" : ", ": ")
        .replace(" @ ", "@");
    match text.split_once("until | ") {
        Some((op, until)) => format!("{op}until |{}", until.replacen(" | ", "| ", 1)),
        None => text,
    }
}

/// The local a statement's operation is stored in.
fn bound(s: &Stmt) -> Option<&str> {
    match &s.kind {
        StmtKind::Let {
            name,
            rhs: Rhs::Op(_),
            ..
        }
        | StmtKind::Assign { name, .. } => Some(name),
        _ => None,
    }
}

fn mentions(s: &Stmt, name: &str) -> bool {
    s.tokens().into_iter().flatten().any(|t| t.is(name))
}

fn independent(a: &Stmt, b: &Stmt) -> bool {
    let free = |a: &Stmt, b: &Stmt| bound(a).is_none_or(|n| !mentions(b, n) && bound(b) != Some(n));
    free(a, b) && free(b, a)
}

fn statement(line: u32, source: &str, kind: StmtKind) -> Stmt {
    Stmt {
        line,
        source: source.to_string(),
        kind,
    }
}

fn rust(line: u32, text: &str) -> Stmt {
    statement(line, "", StmtKind::Rust(toks(text, line)))
}

/// `s` with its operation replaced, keeping where the result goes.
fn with_op(s: &Stmt, source: &str, op: Op) -> Stmt {
    let mut next = s.clone();
    next.source = source.to_string();
    if let Some(old) = next.op_mut() {
        *old = op;
    }
    next
}

/// A loop that only reads shared state until something it reads lets it out.
fn waits(s: &Stmt) -> Option<&Vec<Stmt>> {
    let (StmtKind::Loop { body } | StmtKind::While { body, .. }) = &s.kind else {
        return None;
    };
    let (mut loads, mut acts) = (false, false);
    walk(
        std::slice::from_ref(&statement(s.line, "", StmtKind::Block(body.clone()))),
        &mut |inner| match &inner.kind {
            StmtKind::Block(_) | StmtKind::If { .. } | StmtKind::Break | StmtKind::Continue => {}
            StmtKind::Let {
                rhs: Rhs::Expr(_), ..
            } => {}
            _ => match inner.op() {
                Some(Op::Load { .. }) => loads = true,
                _ => acts = true,
            },
        },
    );
    (loads && !acts).then_some(body)
}

/// The locals set by a loop that only looks, or tries a compare-and-swap, until one works. What a
/// failed round reads is thrown away.
pub fn retries(s: &Stmt) -> Option<BTreeSet<String>> {
    let (StmtKind::Loop { body } | StmtKind::While { body, .. }) = &s.kind else {
        return None;
    };
    let (mut tries, mut acts, mut leaves) =
        (false, false, matches!(s.kind, StmtKind::While { .. }));
    let mut sets = BTreeSet::new();
    walk(body, &mut |inner| {
        match &inner.kind {
            StmtKind::Break | StmtKind::Return => leaves = true,
            StmtKind::Block(_)
            | StmtKind::If { .. }
            | StmtKind::Match { .. }
            | StmtKind::While { .. }
            | StmtKind::Loop { .. }
            | StmtKind::Continue => {}
            StmtKind::Let {
                rhs: Rhs::Expr(_),
                aux: false,
                ..
            } => {}
            StmtKind::Rust(tokens) => sets.extend(
                tokens
                    .first()
                    .filter(|t| t.is_ident())
                    .map(|t| t.text.clone()),
            ),
            _ => match inner.op() {
                Some(Op::Load { .. } | Op::Cas { .. }) => tries = true,
                _ => acts = true,
            },
        }
        if let StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } = &inner.kind {
            sets.insert(name.clone());
        }
    });
    (tries && leaves && !acts).then_some(sets)
}

/// The fields of a lock's value that a region reads, or one empty name for the whole value. What
/// it only writes is left out.
pub fn looked_at(guard: &str, body: &[Stmt]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    walk(body, &mut |s| {
        for tokens in s
            .tokens()
            .into_iter()
            .filter(|_| !matches!(s.kind, StmtKind::Aux(_)))
        {
            for (i, _) in tokens.iter().enumerate().filter(|(_, t)| t.is(guard)) {
                let next = |k: usize| tokens.get(i + k);
                let field = next(1).is_some_and(|t| t.is("."))
                    && next(2).is_some_and(Token::is_ident)
                    && next(3).is_none_or(|t| !t.is("("));
                let after = if field { 3 } else { 1 };
                let starts = i == 0 || i == 1 && tokens[0].is("*");
                let set =
                    |t: &Token| matches!(t.text.as_str(), "=" | "+=" | "-=" | "|=" | "&=" | "^=");
                let end = if next(after).is_some_and(|t| t.is("[")) {
                    crate::rename::group_end(tokens, i + after)
                } else {
                    i + after
                };
                if !(starts && tokens.get(end).is_some_and(set)) {
                    found.insert(if field {
                        tokens[i + 2].text.clone()
                    } else {
                        String::new()
                    });
                }
            }
        }
    });
    if found.contains("") {
        BTreeSet::from([String::new()])
    } else {
        found
    }
}

/// The tokens with one comparison moved by one, for each comparison there is.
fn off_by_one(tokens: &[Token]) -> Vec<(Tokens, String)> {
    let mut all = Vec::new();
    if tokens
        .iter()
        .any(|t| t.is("let") || t.is("=>") || t.is("|") || t.is("||") && tokens[0].is("||"))
    {
        return all;
    }
    for (i, t) in tokens.iter().enumerate() {
        let Some(before) = i.checked_sub(1).map(|j| &tokens[j]) else {
            continue;
        };
        let generic = before.is("::")
            || before.text.starts_with(|c: char| c.is_ascii_uppercase())
                && before.text.contains(|c: char| c.is_ascii_lowercase());
        let to = match t.text.as_str() {
            "<" if generic => return Vec::new(),
            "<" => "<=",
            ">" => ">=",
            "<=" => "<",
            ">=" => ">",
            _ => continue,
        };
        let mut moved = tokens.to_vec();
        moved[i].text = to.to_string();
        all.push((moved, format!("`{}` becomes `{to}`", t.text)));
    }
    all
}

impl Cutter<'_> {
    fn new_break(&mut self, kind: &str, place: &str, line: u32, what: String) -> usize {
        let place: String = place
            .split('[')
            .next()
            .unwrap_or_default()
            .chars()
            .filter(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        let mut id = format!("break_{}_{kind}", self.proc);
        if !place.is_empty() {
            id = format!("{id}_{place}");
        }
        let seen = self.ids.entry(id.clone()).or_default();
        *seen += 1;
        if *seen > 1 {
            id = format!("{id}_{seen}");
        }
        self.breaks.push(Break { id, line, what });
        self.breaks.len()
    }

    fn local(&mut self, ty: String, line: u32) -> String {
        let name = format!("__danger_local_{}", self.breaks.len());
        self.extra.push(Hoisted {
            name: name.clone(),
            ty,
            aux: false,
            line,
        });
        name
    }

    fn ask(number: usize, line: u32) -> Tokens {
        toks(&format!("{ASK}({number})"), line)
    }

    /// The value of a condition that names one of the file's variants, whose value this build fixes.
    fn fixed(&self, cond: &[Token]) -> Option<bool> {
        let on = |t: &Token| {
            self.variants
                .contains(t.text.as_str())
                .then(|| self.on.contains(&t.text))
        };
        match cond {
            [v] => on(v),
            [not, v] if not.is("!") => on(v).map(|b| !b),
            [v, and, ..] if and.is("&&") => on(v).filter(|b| !b),
            [v, or, ..] if or.is("||") => on(v).filter(|b| *b),
            [not, v, and, ..] if not.is("!") && and.is("&&") => on(v).map(|b| !b).filter(|b| !b),
            [not, v, or, ..] if not.is("!") && or.is("||") => on(v).map(|b| !b).filter(|b| *b),
            _ => None,
        }
    }

    fn block(&mut self, stmts: &[Stmt]) -> Vec<Stmt> {
        let mut cuts: Vec<Cut> = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            for (number, instead) in self.single(s) {
                cuts.push(Cut {
                    first: i,
                    last: i,
                    number,
                    instead,
                });
            }
            self.moves(stmts, i, &mut cuts);
        }
        let mut out = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            let mut kept = self.inside(s);
            for cut in cuts
                .iter()
                .rev()
                .filter(|c| (c.first..=c.last).contains(&i))
            {
                let then = if cut.first == i {
                    cut.instead.clone()
                } else {
                    Vec::new()
                };
                kept = statement(
                    s.line,
                    &s.source,
                    StmtKind::If {
                        cond: Self::ask(cut.number, s.line),
                        then,
                        otherwise: Some(vec![kept]),
                    },
                );
            }
            out.push(kept);
        }
        out
    }

    /// Two neighboring operations in the other order, and a store moved ahead of all the stores
    /// before it.
    fn moves(&mut self, stmts: &[Stmt], i: usize, cuts: &mut Vec<Cut>) {
        let place = |s: &Stmt| s.op().and_then(Op::place).cloned();
        let s = &stmts[i];
        let Some(here) = place(s) else { return };
        if let Some((next, there)) = stmts.get(i + 1).and_then(|n| Some((n, place(n)?))) {
            if here.name != there.name && independent(s, next) {
                let what = format!("`{}` and `{}` change places", source_of(s), source_of(next));
                let number = self.new_break(
                    "reorder",
                    &format!("{}_{}", here.name, there.name),
                    s.line,
                    what,
                );
                cuts.push(Cut {
                    first: i,
                    last: i + 1,
                    number,
                    instead: vec![next.clone(), s.clone()],
                });
            }
        }
        if !matches!(s.op(), Some(Op::Store { .. })) {
            return;
        }
        let earlier = |j: &usize| {
            matches!(stmts[*j].op(), Some(Op::Store { .. }))
                && place(&stmts[*j]).is_some_and(|p| p.name != here.name)
        };
        let run = (0..i).rev().take_while(earlier).count();
        if run >= 2 {
            let what = format!(
                "`{}` moves ahead of the {run} stores before it",
                source_of(s)
            );
            let number = self.new_break("early", &here.name, s.line, what);
            let instead = std::iter::once(s)
                .chain(&stmts[i - run..i])
                .cloned()
                .collect();
            cuts.push(Cut {
                first: i - run,
                last: i,
                number,
                instead,
            });
        }
    }

    /// The breaks of one statement: each one's number and what runs instead.
    fn single(&mut self, s: &Stmt) -> Vec<(usize, Vec<Stmt>)> {
        let mut cuts = Vec::new();
        let source = source_of(s);
        if let Some(op) = s.op() {
            self.orderings += op
                .orderings()
                .iter()
                .filter(|o| **o != Ordering::Relaxed)
                .count()
                .min(1);
            let Some(place) = op.place().cloned() else {
                return cuts;
            };
            let (line, name) = (s.line, shown(&place));
            let prim = self
                .symbols
                .atomics
                .get(&place.name)
                .map(|(p, _)| p.clone())
                .unwrap_or_default();
            let load = |order: Ordering| Op::Load {
                place: place.clone(),
                order,
                until: None,
            };
            let halves = |cutter: &mut Self,
                          result: Option<&str>,
                          order: Ordering,
                          value: &dyn Fn(&str) -> Tokens| {
                let (held, own) = match result {
                    Some(n) => (n.to_string(), false),
                    None => (cutter.local(prim.clone(), line), true),
                };
                let mut both = vec![
                    statement(
                        line,
                        &format!("load {name} (first half of `{source}`)"),
                        StmtKind::Assign {
                            name: held.clone(),
                            op: load(order),
                        },
                    ),
                    statement(
                        line,
                        &format!("store {name} (second half of `{source}`)"),
                        StmtKind::OpStmt(Op::Store {
                            place: place.clone(),
                            order,
                            value: value(&held),
                        }),
                    ),
                ];
                if own {
                    both.push(rust(line, &format!("{held} = Default::default();")));
                }
                both
            };
            match op {
                Op::Fetch {
                    order, kind, value, ..
                } => {
                    let sign = match kind {
                        FetchOp::Add => "+",
                        FetchOp::Sub => "-",
                        FetchOp::And => "&",
                        FetchOp::Or => "|",
                        FetchOp::Xor => "^",
                    };
                    let number = self.new_break(
                        "split",
                        &place.name,
                        line,
                        format!("`{source}` becomes a load and a separate store"),
                    );
                    let text = render(value);
                    cuts.push((
                        number,
                        halves(self, bound(s), *order, &|held| {
                            toks(&format!("{held} {sign} ({text})"), line)
                        }),
                    ));
                    let number = self.new_break(
                        "drop",
                        &place.name,
                        line,
                        format!("`{source}` no longer writes"),
                    );
                    cuts.push((
                        number,
                        if bound(s).is_some() {
                            vec![with_op(s, &format!("load {name}"), load(*order))]
                        } else {
                            Vec::new()
                        },
                    ));
                }
                Op::Swap { order, value, .. } => {
                    let number = self.new_break(
                        "split",
                        &place.name,
                        line,
                        format!("`{source}` becomes a load and a separate store"),
                    );
                    cuts.push((number, halves(self, bound(s), *order, &|_| value.clone())));
                    let number = self.new_break(
                        "drop",
                        &place.name,
                        line,
                        format!("`{source}` no longer writes"),
                    );
                    cuts.push((
                        number,
                        if bound(s).is_some() {
                            vec![with_op(s, &format!("load {name}"), load(*order))]
                        } else {
                            Vec::new()
                        },
                    ));
                }
                Op::Store { .. } => {
                    let number =
                        self.new_break("drop", &place.name, line, format!("`{source}` is missing"));
                    cuts.push((number, Vec::new()));
                }
                Op::Load {
                    order,
                    until: Some(_),
                    ..
                } => {
                    let number = self.new_break(
                        "nowait",
                        &place.name,
                        line,
                        format!("`{source}` no longer waits"),
                    );
                    cuts.push((
                        number,
                        vec![with_op(s, &format!("load {name}"), load(*order))],
                    ));
                }
                Op::Cas {
                    success,
                    failure,
                    old,
                    new,
                    ..
                } => {
                    let (old, new) = (render(old), new.clone());
                    let answer = |text: String| {
                        bound(s)
                            .map(|r| rust(line, &format!("{r} = {text};")))
                            .into_iter()
                    };
                    let number = self.new_break(
                        "split",
                        &place.name,
                        line,
                        format!("`{source}` checks and writes in two steps"),
                    );
                    let held = self.local(prim.clone(), line);
                    let store = statement(
                        line,
                        &format!("store {name} (second half of `{source}`)"),
                        StmtKind::OpStmt(Op::Store {
                            place: place.clone(),
                            order: *success,
                            value: new.clone(),
                        }),
                    );
                    let first = statement(
                        line,
                        &format!("load {name} (first half of `{source}`)"),
                        StmtKind::Assign {
                            name: held.clone(),
                            op: load(*failure),
                        },
                    );
                    let then = std::iter::once(store)
                        .chain(answer(format!("Ok({old})")))
                        .collect();
                    let otherwise = Some(answer(format!("Err({held})")).collect());
                    let decide = statement(
                        line,
                        "",
                        StmtKind::If {
                            cond: toks(&format!("{held} == ({old})"), line),
                            then,
                            otherwise,
                        },
                    );
                    cuts.push((
                        number,
                        vec![
                            first,
                            decide,
                            rust(line, &format!("{held} = Default::default();")),
                        ],
                    ));

                    let number = self.new_break(
                        "unchecked",
                        &place.name,
                        line,
                        format!("`{source}` writes without comparing"),
                    );
                    let write = StmtKind::OpStmt(Op::Store {
                        place: place.clone(),
                        order: *success,
                        value: new,
                    });
                    let write =
                        statement(line, &format!("store {name} (without comparing)"), write);
                    cuts.push((
                        number,
                        std::iter::once(write)
                            .chain(answer(format!("Ok({old})")))
                            .collect(),
                    ));
                }
                Op::Load { .. } | Op::Fence | Op::Choose(_) => {}
            }
            return cuts;
        }
        match &s.kind {
            StmtKind::Lock {
                guard,
                lock,
                index,
                until,
                body,
            } => {
                let again = |mark: &str, number: usize| {
                    let mut marked = toks(&format!("{mark} {number}"), s.line);
                    marked.extend(until.iter().flatten().cloned());
                    let kind = StmtKind::Lock {
                        guard: guard.clone(),
                        lock: lock.clone(),
                        index: index.clone(),
                        until: Some(marked),
                        body: body.clone(),
                    };
                    vec![statement(
                        s.line,
                        &format!("{source} (without the lock)"),
                        kind,
                    )]
                };
                let inside = body.iter().any(Stmt::contains_interleaving_point);
                let number = self.new_break(
                    "unlocked",
                    lock,
                    s.line,
                    format!("the region of `{source}` runs without the lock"),
                );
                if !inside {
                    let ty = self.symbols.mutexes[lock].0.clone();
                    for part in ["copy", "before"] {
                        self.extra.push(Hoisted {
                            name: format!("__danger_{part}_{number}"),
                            ty: ty.clone(),
                            aux: false,
                            line: s.line,
                        });
                    }
                }
                cuts.push((number, again(if inside { UNLOCKED } else { TORN }, number)));
                let number =
                    self.new_break("held", lock, s.line, format!("`{source}` never unlocks"));
                cuts.push((number, again(HELD, number)));
                if until.is_some() {
                    let number = self.new_break(
                        "nowait",
                        lock,
                        s.line,
                        format!("`{source}` no longer waits for its condition"),
                    );
                    let kind = StmtKind::Lock {
                        guard: guard.clone(),
                        lock: lock.clone(),
                        index: index.clone(),
                        until: None,
                        body: body.clone(),
                    };
                    cuts.push((number, vec![statement(s.line, &source, kind)]));
                }
            }
            StmtKind::Send { target, .. } => {
                let to = target.first().map(|t| t.text.clone()).unwrap_or_default();
                let number =
                    self.new_break("unsent", &to, s.line, format!("`{source}` is missing"));
                cuts.push((number, Vec::new()));
            }
            StmtKind::Start { proc, .. } => {
                let number =
                    self.new_break("unstarted", proc, s.line, format!("`{source}` is missing"));
                cuts.push((number, Vec::new()));
            }
            _ => {
                if let Some(body) = waits(s) {
                    let place = std::cell::RefCell::new(String::new());
                    walk(body, &mut |inner| {
                        if let Some(p) = inner.op().and_then(Op::place) {
                            place.borrow_mut().clone_from(&p.name);
                        }
                    });
                    let number = self.new_break(
                        "nowait",
                        &place.into_inner(),
                        s.line,
                        "the loop looks once and goes on".to_string(),
                    );
                    let mut once = s.clone();
                    if let StmtKind::Loop { body } | StmtKind::While { body, .. } = &mut once.kind {
                        body.push(statement(s.line, "", StmtKind::Break));
                    }
                    cuts.push((number, vec![once]));
                }
            }
        }
        cuts
    }

    /// The statement itself, with the breaks of its conditions and of the blocks in it.
    fn inside(&mut self, s: &Stmt) -> Stmt {
        let mut next = s.clone();
        let line = s.line;
        match &mut next.kind {
            StmtKind::If {
                cond,
                then,
                otherwise,
            } => {
                let fixed = self.fixed(cond);
                if fixed != Some(false) {
                    *then = self.block(then);
                }
                if let (Some(otherwise), true) = (otherwise, fixed != Some(true)) {
                    *otherwise = self.block(otherwise);
                }
                if fixed.is_none() {
                    let checks = free_identifiers(cond)
                        .iter()
                        .any(|t| self.set_by.contains_key(&t.text));
                    let leaves =
                        matches!(&then[..], [only] if matches!(only.kind, StmtKind::Break));
                    let shown = self.shown(cond);
                    let place = self.place_of(cond);
                    self.bounds(cond, line);
                    if checks && !leaves && !cond.iter().any(|t| t.is("let")) {
                        let number = self.new_break(
                            "unguarded",
                            &place,
                            line,
                            format!("`if {shown}` no longer checks"),
                        );
                        *cond = toks(&format!("({ASK}({number}) || {})", render(cond)), line);
                    }
                }
            }
            StmtKind::While { cond, body } => {
                *body = self.block(body);
                self.bounds(cond, line);
            }
            StmtKind::For { iter, body, .. } => {
                *body = self.block(body);
                let ends = crate::sugar::split_top(iter, "..");
                if let [low, high] = &ends[..] {
                    if !low.is_empty() && !high.is_empty() {
                        let (low, high) = (render(low), render(high));
                        let number = self.new_break(
                            "short",
                            "loop",
                            line,
                            format!("the loop over `{}` ends one early", self.shown(iter)),
                        );
                        *iter = toks(&format!("{low} .. (if {ASK}({number}) && ({high}) > ({low}) {{ ({high}) - 1 }} else {{ {high} }})"), line);
                    }
                }
            }
            StmtKind::Let {
                rhs: Rhs::Expr(e),
                aux: false,
                ..
            } => self.bounds(e, line),
            _ => {
                for child in next.children_mut() {
                    *child = self.block(child);
                }
            }
        }
        next
    }

    /// An expression as the source writes it, with each operation in it back in its place.
    fn shown(&self, tokens: &[Token]) -> String {
        let text: Vec<&str> = tokens
            .iter()
            .map(|t| {
                self.set_by
                    .get(&t.text)
                    .filter(|_| t.text.starts_with("__"))
                    .map_or(t.text.as_str(), String::as_str)
            })
            .collect();
        let mut text = text.join(" ");
        for (loose, tight) in [
            (" . ", "."),
            (" ( ", "("),
            (" )", ")"),
            ("! ", "!"),
            (" [ ", "["),
            (" ]", "]"),
            (" :: ", "::"),
        ] {
            text = text.replace(loose, tight);
        }
        text
    }

    /// The first local or shared name an expression reads.
    fn place_of(&self, tokens: &[Token]) -> String {
        let name = free_identifiers(tokens)
            .into_iter()
            .map(|t| t.text.clone())
            .find(|n| self.locals.contains(n))
            .unwrap_or_default();
        match self.set_by.get(&name) {
            Some(op) if name.starts_with("__") => {
                op.split_whitespace().nth(1).unwrap_or_default().to_string()
            }
            _ if name.starts_with("__") => String::new(),
            _ => name,
        }
    }

    fn bounds(&mut self, tokens: &mut Tokens, line: u32) {
        if !free_identifiers(tokens)
            .iter()
            .any(|t| self.locals.contains(&t.text))
        {
            return;
        }
        let original = render(tokens);
        let (shown, place) = (self.shown(tokens), self.place_of(tokens));
        let mut text = original.clone();
        for (moved, how) in off_by_one(tokens) {
            let number = self.new_break("bound", &place, line, format!("{how} in `{shown}`"));
            text = format!(
                "if {ASK}({number}) {{ {} }} else {{ {text} }}",
                render(&moved)
            );
        }
        if text != original {
            *tokens = toks(&format!("({text})"), line);
        }
    }
}
