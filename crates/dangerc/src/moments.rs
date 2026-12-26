//! Which `send` and `start` statements begin a step, and which releases of a lock end one.
//!
//! One joins the step before it where nobody can tell: a message that arrives early only adds to
//! what others can do, because a receive may take any sender's message or time out, so the moment
//! before a `send` matters only to a claim about messages, and the moment after it only if the code
//! up to the sender's next step changes or reads something that is not its own.
//!
//! A release ends its step, since another process may take the lock at once. What the region did stays
//! with the release, because nobody could look at the data before, and the code behind it stays too
//! where nobody can tell: it cannot stop, and touches only locals that nobody else reads. Two releases
//! in a row are one, since a lock that is free early only lets others do more.
//!
//! `place` decides this once, on the program that the explorer, the audit, a replayed trace and the prover all run.
use std::cell::RefCell;
use std::collections::BTreeSet;

use crate::ast::{Program, Rhs, Stmt, StmtKind, Temporal};
use crate::lexer::{Kind, Token};

/// Functions that code after a `send` may call without any risk of a panic.
const TOTAL: &[&str] = &["Some", "Ok", "Err", "is_some", "is_none", "is_empty", "contains", "len"];

/// What code may do before the next step.
#[derive(Clone, Copy, Default)]
struct Doing {
    /// It can stop the process.
    stops: bool,
    /// It changes what a claim, `aux` code or another process can read, or reads what others change.
    shows: bool,
}

impl Doing {
    fn or(self, other: Doing) -> Doing {
        Doing { stops: self.stops || other.stops, shows: self.shows || other.shows }
    }
}

/// What follows a block or a statement.
#[derive(Clone, Copy, Default)]
struct Rest {
    does: Doing,
    /// The same for what follows a `break` here, and a `continue`.
    out: (Doing, Doing),
    /// It starts with code that cannot stop, which stays in the step of a `send` before it.
    joins: bool,
    /// What comes after that code can stop the process.
    later: bool,
    /// A `break` or `continue` here releases a lock.
    held: bool,
}

struct Placer {
    /// Whether a claim tells what was sent, received or waits.
    messages: bool,
    /// Whether a claim or `aux` code asks what has started.
    started: bool,
    /// What a process has beyond its own: the locals that claims, `aux` code and functions read as a
    /// field of a process, guards, and all that is declared outside of processes.
    names: BTreeSet<String>,
    /// The first release that shows others what comes behind it.
    shown: RefCell<Option<String>>,
}

/// Makes a step of each `send` and `start` that must be one.
pub fn place(program: &mut Program) {
    drop(placer(program));
}

/// The first release of a lock behind which a process does what others can see before its next step.
pub fn shown_after_a_release(program: &Program) -> Option<String> {
    let mut program = program.for_model();
    let holds = |body: &[Token]| body.iter().enumerate().any(|(k, t)| t.is("lock") && !(k > 0 && body[k - 1].is(".")));
    let apart = program.rust_items.iter().filter(|i| i.keyword == "fn" && !i.inlined && holds(&i.body)).find_map(|i| i.name.clone());
    let shown = placer(&mut program).shown.into_inner();
    shown.or_else(|| apart.filter(|_| !program.auxes.is_empty()).map(|name| format!("a release of a lock in `fn {name}`")))
}

/// A process and a local of it that a claim reads.
pub fn local_in_a_claim(program: &Program) -> Option<(String, String)> {
    let program = program.for_model();
    let maps = program.refinements.iter().flat_map(|r| r.fields.iter().map(|(_, e)| e));
    let steps = program.transitions.iter().map(|t| &t.expr);
    let read: BTreeSet<&str> = crate::messages::claims(&program).into_iter().chain(maps).chain(steps).flat_map(|t| fields(&program, t)).collect();
    program.procs.iter().find_map(|p| {
        let mut found = None;
        crate::ast::walk(&p.body, &mut |s| {
            if let StmtKind::Let { name, .. } | StmtKind::For { var: name, .. } = &s.kind {
                if found.is_none() && read.contains(name.as_str()) {
                    found = Some((p.name.clone(), name.clone()));
                }
            }
        });
        found
    })
}

/// The names that `tokens` reads as a field of something other than `aux` or `shared` state.
fn fields<'t>(program: &Program, tokens: &'t [Token]) -> Vec<&'t str> {
    let state = |name: &str| program.auxes.iter().any(|a| a.name == name) || program.shared.iter().any(|s| s.name == name);
    let field = |k: usize| tokens[k].is(".") && tokens.get(k + 1).is_some_and(Token::is_ident) && !tokens.get(k + 2).is_some_and(|t| t.is("("));
    let own = |k: usize| !owner(tokens, k).is_some_and(|o| state(&tokens[o].text));
    (0..tokens.len()).filter(|k| field(*k) && own(*k)).map(|k| tokens[k + 1].text.as_str()).collect()
}

/// Where the name stands that the path before the `.` at `dot` starts with.
fn owner(tokens: &[Token], dot: usize) -> Option<usize> {
    let mut k = dot.checked_sub(1)?;
    while tokens[k].is("]") {
        let mut depth = 0;
        loop {
            depth += i32::from(tokens[k].is("]")) - i32::from(tokens[k].is("["));
            k = k.checked_sub(1)?;
            if depth == 0 {
                break;
            }
        }
    }
    match k.checked_sub(1) {
        Some(before) if tokens[before].is(".") => owner(tokens, before),
        _ => Some(k),
    }
}

fn placer(program: &mut Program) -> Placer {
    program.placed = true;
    let mut names = BTreeSet::new();
    let mut read = |tokens: &[Token]| names.extend(tokens.windows(2).filter(|w| w[0].is(".")).map(|w| w[1].text.clone()));
    let claims = program.invariants.iter().chain(&program.transitions).chain(&program.lemmas);
    claims.for_each(|c| read(&c.expr));
    program.models.iter().flat_map(|m| &m.constraints).for_each(|c| read(c));
    program.refinements.iter().flat_map(|r| &r.fields).for_each(|(_, e)| read(e));
    program.rust_items.iter().filter(|i| i.keyword == "fn").for_each(|i| read(&i.body));
    for p in &program.properties {
        match &p.formula {
            Temporal::LeadsTo { p, q } => [p, q].into_iter().for_each(|t| read(t)),
            Temporal::AlwaysEventually { p } | Temporal::Eventually { p } | Temporal::EventuallyAlways { p } => read(p),
        }
    }
    for p in &program.procs {
        crate::ast::walk(&p.body, &mut |s| {
            if let StmtKind::Aux(tokens) | StmtKind::Let { aux: true, rhs: Rhs::Expr(tokens), .. } = &s.kind {
                read(tokens);
            }
        });
    }
    names.extend(program.auxes.iter().map(|a| a.name.clone()));
    names.extend(program.shared.iter().map(|s| s.name.clone()));
    names.extend(program.monitors.iter().map(|m| m.name.clone()));
    names.insert("announce".to_owned());
    for p in &program.procs {
        names.insert(p.name.clone());
        crate::ast::walk(&p.body, &mut |s| {
            if let StmtKind::Lock { guard, .. } = &s.kind {
                names.insert(guard.clone());
            }
        });
    }
    let messages = crate::messages::claims(program).into_iter().any(|c| !crate::messages::asked(c).is_empty());
    let placer = Placer { messages, started: names.contains("started"), names, shown: RefCell::new(None) };
    for p in &mut program.procs {
        placer.block(&mut p.body, Rest::default());
        if matches!(p.body.first(), Some(Stmt { kind: StmtKind::Pause, .. })) {
            p.body.remove(0);
        }
    }
    placer
}

/// Whether `place` made some step.
pub fn placed(program: &Program) -> bool {
    let mut found = false;
    program.procs.iter().for_each(|p| crate::ast::walk(&p.body, &mut |s| found |= matches!(s.kind, StmtKind::Pause)));
    found
}

impl Placer {
    /// Places the steps in a block. Returns what the code between the start of the block and the next
    /// step does, and the pause that belongs behind the code that follows the block.
    fn block(&self, body: &mut Vec<Stmt>, rest: Rest) -> (Doing, Option<Stmt>) {
        let (mut does, mut owed) = (rest.does, None);
        let mut placed: Vec<Stmt> = Vec::with_capacity(body.len());
        let mut from: Vec<Doing> = Vec::with_capacity(body.len());
        let mut left = std::mem::take(body).into_iter().rev().peekable();
        while let Some(mut s) = left.next() {
            let joined = placed.iter().rev().take_while(|s| self.joins_a_send(s)).count();
            let (joins, later) = match (placed.len() - joined).checked_sub(1) {
                Some(next) => (joined > 0, from[next].stops),
                None => (joined > 0 || rest.joins, if rest.joins { rest.later } else { rest.does.stops }),
            };
            let releases = match s.kind {
                StmtKind::Lock { .. } => Some(does),
                StmtKind::Break if rest.held => Some(rest.out.0),
                StmtKind::Continue if rest.held => Some(rest.out.1),
                _ => None,
            };
            if releases.is_some_and(|next| next.shows || next.stops) {
                let source = s.source.split(" {").next().unwrap_or_default().trim().trim_end_matches(';');
                if releases.is_some_and(|next| next.shows) {
                    self.shown.borrow_mut().get_or_insert_with(|| format!("the release of `{source}` at line {}", s.line));
                }
                placed.push(Stmt { line: s.line, source: format!("after `{source}`"), kind: StmtKind::Pause });
                from.push(Doing::default());
                does = Doing::default();
                self.statement(&mut s, Rest { does, joins: false, later: false, ..rest });
                placed.push(s);
                from.push(does);
                continue;
            }
            let every = match s.kind {
                StmtKind::Send { .. } => Some(self.messages),
                StmtKind::Start { .. } => Some(self.started),
                _ => None,
            };
            let begins = every.is_some_and(|every| every || does.shows);
            let (before, mut late) = self.statement(&mut s, Rest { does, joins, later, ..rest });
            if begins && later && every == Some(true) {
                let source = format!("after `{}`", s.source.trim().trim_end_matches(';').trim_end());
                late = Some(Stmt { line: s.line, source, kind: StmtKind::Pause });
            }
            if let Some(pause) = late {
                if joined == placed.len() && rest.joins {
                    owed = Some(pause);
                } else {
                    placed.insert(placed.len() - joined, pause);
                    from.insert(from.len() - joined, Doing::default());
                }
            }
            does = before;
            if begins {
                let pause = Stmt { line: s.line, source: s.source.clone(), kind: StmtKind::Pause };
                if let StmtKind::Send { apart, .. } = &mut s.kind {
                    *apart = true;
                }
                placed.push(s);
                from.push(Doing::default());
                while let Some(part) = left.next_if(is_part_of_a_send) {
                    placed.push(part);
                    from.push(Doing::default());
                }
                placed.push(pause);
                from.push(Doing::default());
                does = Doing::default();
            } else {
                let sending = matches!(&placed[..], [.., before, Stmt { kind: StmtKind::Pause, .. }] if !before.is_interleaving_point());
                if sending && matches!(s.kind, StmtKind::Label(_)) {
                    placed.pop();
                    from.pop();
                }
                placed.push(s);
                from.push(before);
            }
        }
        placed.reverse();
        *body = placed;
        (does, owed)
    }

    /// Places the steps inside one statement, and returns what `block` does.
    fn statement(&self, s: &mut Stmt, rest: Rest) -> (Doing, Option<Stmt>) {
        let own = self.own(s);
        let inner = Rest { joins: false, later: rest.does.stops, held: true, ..rest };
        match &mut s.kind {
            StmtKind::While { body, .. } | StmtKind::Loop { body } | StmtKind::For { body, .. } => {
                let past = own.or(rest.does);
                let once = Rest { does: past, out: (rest.does, past), joins: false, later: past.stops, held: false };
                let again = past.or(self.block(&mut body.clone(), once).0);
                self.block(body, Rest { does: again, out: (rest.does, again), joins: false, later: again.stops, held: false });
                (again, None)
            }
            StmtKind::Break => (rest.out.0, None),
            StmtKind::Continue => (rest.out.1, None),
            StmtKind::Return => (Doing::default(), None),
            StmtKind::Lock { body, .. } => {
                self.block(body, inner);
                (Doing::default(), None)
            }
            StmtKind::If { then, otherwise, .. } => {
                let (then, owed) = self.block(then, rest);
                let (otherwise, more) = otherwise.as_mut().map_or((rest.does, None), |o| self.block(o, rest));
                (own.or(then).or(otherwise), owed.or(more))
            }
            _ => {
                let boundary = s.is_interleaving_point();
                let inside: Vec<_> = s.children_mut().into_iter().map(|b| self.block(b, rest)).collect();
                let next = if inside.is_empty() { rest.does } else { inside.iter().fold(Doing::default(), |all, (does, _)| all.or(*does)) };
                let does = if boundary { Doing::default() } else { own.or(next) };
                (does, inside.into_iter().find_map(|(_, owed)| owed))
            }
        }
    }

    /// What the statement does itself, without the blocks in it.
    fn own(&self, s: &Stmt) -> Doing {
        let read = |t: &Token| self.names.contains(&t.text);
        match &s.kind {
            StmtKind::Aux(tokens) => Doing { stops: true, shows: tokens.iter().any(read) },
            StmtKind::Let { aux: true, name, .. } => Doing { stops: true, shows: self.names.contains(name) || s.tokens().into_iter().flatten().any(read) },
            StmtKind::Goto(_) | StmtKind::Start { .. } => Doing { stops: true, shows: true },
            StmtKind::Rust(tokens) if is_log(tokens) => Doing::default(),
            StmtKind::Rust(tokens) => Doing { stops: !self.is_calm(tokens), shows: !tokens.first().is_some_and(Token::is_ident) || tokens.iter().any(read) },
            kind => {
                let shows = matches!(kind, StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } | StmtKind::For { var: name, .. } if self.names.contains(name));
                Doing { stops: !s.tokens().into_iter().all(|t| self.is_calm(t)), shows }
            }
        }
    }

    /// Whether `s` stays in the step of a `send` before it: `aux` code does, and code that cannot stop.
    fn joins_a_send(&self, s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Aux(_) | StmtKind::Let { aux: true, .. } => true,
            StmtKind::Rust(tokens) if is_log(tokens) => true,
            StmtKind::Let { .. } | StmtKind::Rust(_) | StmtKind::Assign { .. } | StmtKind::If { .. } | StmtKind::Block(_) => {
                !s.is_interleaving_point() && s.tokens().into_iter().all(|t| self.is_calm(t)) && s.children().into_iter().flatten().all(|s| self.joins_a_send(s))
            }
            _ => false,
        }
    }

    /// Whether this can neither panic nor, where that counts, overflow, as far as its words show.
    ///
    /// Without a claim about messages a sum does not count: a release build wraps it and goes on, and
    /// where it overflows it breaks `overflow`, on which every other verdict then rests.
    fn is_calm(&self, tokens: &[Token]) -> bool {
        const PLAIN: &[&str] = &["=", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "!", ".", "..", "::", ",", "(", ")", "{", "}", ":", ";"];
        const SUMS: &[&str] = &["+", "-", "*", "+=", "-=", "*="];
        tokens.iter().enumerate().all(|(k, t)| {
            let next = tokens.get(k + 1);
            match t.kind {
                Kind::Punct if t.is("%") || t.is("/") => next.is_some_and(|n| n.text.parse::<u64>().is_ok_and(|n| n > 0)),
                Kind::Punct => PLAIN.iter().any(|p| t.is(p)) || !self.messages && SUMS.iter().any(|p| t.is(p)),
                _ => !next.is_some_and(|n| n.is("!") || (n.is("(") && !TOTAL.iter().any(|f| t.is(f)))),
            }
        })
    }
}

/// Whether the parser made `s` to compute the target or the message of the `send` after it.
fn is_part_of_a_send(s: &Stmt) -> bool {
    matches!(&s.kind, StmtKind::Let { name, .. } if name.starts_with("__dg_op_")) && !s.is_interleaving_point()
}

/// The model erases `log!`.
fn is_log(tokens: &[Token]) -> bool {
    matches!(tokens, [name, bang, ..] if name.is("log") && bang.is("!"))
}
