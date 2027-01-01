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
//! `place` decides this on the program that the explorer, the audit, a replayed trace and the prover all run.
//! A lemma about messages makes steps that only the prover needs, since a search judges no lemma. A search
//! goes without them, so its states are some of those the prover speaks of, and what is proved holds in
//! them. That is so of a refinement as well: what joins a step changes nothing that it reads, so it sees one
//! change in it at most, and it allows a step that changes nothing. But each step changes where a process
//! is, so if it reads a process, both take the same steps. So they do with a `transition`, which a step that
//! changes nothing may break.
use std::collections::BTreeSet;

use crate::ast::{Program, Rhs, Sending, Stmt, StmtKind};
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
    /// The loops of the process that run at least once.
    once: crate::once::Loops,
}

/// Whether the steps show what the lemmas ask about.
#[derive(Clone, Copy, PartialEq)]
pub enum Lemmas {
    Seen,
    Unread,
}

/// Makes a step of each `send` and `start` that must be one.
pub fn place(program: &mut Program, lemmas: Lemmas) {
    program.placed = true;
    let unread = lemmas == Lemmas::Unread && program.transitions.is_empty() && !refinement_reads_a_process(program);
    let aside = if unread { std::mem::take(&mut program.lemmas) } else { Vec::new() };
    let mut names = BTreeSet::new();
    let mut read = |tokens: &[Token]| names.extend(tokens.windows(2).filter(|w| w[0].is(".")).map(|w| w[1].text.clone()));
    let claims = program.invariants.iter().chain(&program.transitions).chain(&program.lemmas);
    claims.chain(&program.covers).for_each(|c| read(&c.expr));
    program.told.iter().for_each(|t| read(t));
    program.models.iter().flat_map(|m| &m.constraints).for_each(|c| read(c));
    program.refinements.iter().flat_map(|r| &r.fields).for_each(|(_, e)| read(e));
    program.rust_items.iter().filter(|i| i.keyword == "fn").for_each(|i| read(&i.body));
    for p in &program.properties {
        p.exprs().into_iter().for_each(|t| read(t));
    }
    for o in &program.overtakes {
        o.parts().into_iter().for_each(|t| read(t));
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
    let said = crate::messages::claims(program).into_iter().chain(program.covers.iter().map(|c| &c.expr)).chain(&program.told);
    let messages = said.into_iter().any(|c| !crate::messages::asked(c).is_empty());
    let mut placer = Placer { messages, started: names.contains("started"), names, once: Default::default() };
    let once: Vec<_> = program.procs.iter().map(|p| crate::once::loops(program, p)).collect();
    for (p, once) in program.procs.iter_mut().zip(once) {
        placer.once = once;
        placer.block(&mut p.body, Rest::default());
        if matches!(p.body.first(), Some(Stmt { kind: StmtKind::Pause, .. })) {
            p.body.remove(0);
        }
    }
    program.lemmas.extend(aside);
}

/// Whether a refinement names a process, and so may tell where it is.
fn refinement_reads_a_process(program: &Program) -> bool {
    let mut read = program.refinements.iter().flat_map(|r| &r.fields).flat_map(|(_, e)| e);
    read.any(|t| program.procs.iter().any(|p| t.is(&p.name)))
}

/// Makes the steps those of `--fine` for the prover: what joined a step happens when the step is over.
pub fn defer(program: &mut Program) {
    program.fine = true;
    for proc in &mut program.procs {
        let marked = crate::ast::walk_mut(&mut proc.body, &mut |s| {
            if let StmtKind::Send { when: when @ Sending::Joined, .. } = &mut s.kind {
                *when = Sending::Deferred;
            }
            Ok(())
        });
        marked.expect("marking cannot fail");
    }
}

/// Makes the steps those that the explorer judges a promise by. Were a lock taken and released in one
/// step, nobody would see it held, so a process that takes it for ever would starve another in runs that look
/// unfair to that one (`proofs/src/Lassos.antt`, `weak_fairness_does_not_carry_over`). So that release
/// happens when the step is over, and so does all that an `unfair` process may stop before.
pub fn part(program: &mut Program) {
    let mut found = false;
    for proc in &mut program.procs {
        let unfair = proc.unfair;
        let marked = crate::ast::walk_mut(&mut proc.body, &mut |s| {
            match &mut s.kind {
                StmtKind::Lock { .. } => found = true,
                StmtKind::Send { when: when @ Sending::Joined, .. } if unfair => {
                    found = true;
                    *when = Sending::Deferred;
                }
                _ => {}
            }
            Ok(())
        });
        marked.expect("marking cannot fail");
    }
    program.fair = found;
}

/// Whether `place` made the same steps of both, which differ in what is told of them.
pub fn alike(a: &Program, b: &Program) -> bool {
    let steps = |program: &Program| {
        let mut all = Vec::new();
        program.procs.iter().for_each(|p| {
            crate::ast::walk(&p.body, &mut |s| match &s.kind {
                StmtKind::Pause => all.push((s.line, s.source.clone(), None)),
                StmtKind::Send { when, .. } => all.push((s.line, s.source.clone(), Some(*when))),
                _ => {}
            })
        });
        all
    };
    steps(a) == steps(b)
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
                if let StmtKind::Send { when, .. } = &mut s.kind {
                    *when = Sending::Apart;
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
        let runs = matches!(s.kind, StmtKind::While { .. }) && self.once.contains(&(s.line, s.source.clone()));
        let inner = Rest { joins: false, later: rest.does.stops, held: true, ..rest };
        match &mut s.kind {
            StmtKind::While { body, .. } | StmtKind::Loop { body } | StmtKind::For { body, .. } => {
                let past = own.or(rest.does);
                let once = Rest { does: past, out: (rest.does, past), joins: false, later: past.stops, held: false };
                let again = past.or(self.block(&mut body.clone(), once).0);
                let start = self.block(body, Rest { does: again, out: (rest.does, again), joins: false, later: again.stops, held: false }).0;
                (if runs { own.or(start) } else { again }, None)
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
