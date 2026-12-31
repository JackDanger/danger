//! Lowering `.dg` programs into control-flow-oblivious word update summaries.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{FetchOp, InvariantScope, Op, Ordering, Place, Program, Rhs, SharedKind, Stmt, StmtKind, Tokens};
use crate::lexer::{Kind, Token};

use super::smt::{fits, pure_tokens, Resolve};
use super::{Joint, Lowered, Lowering, PureFns, PureTerm, Update, Word, Words};

/// A local's value as a function of one value that one read of one word returned.
#[derive(Clone, Debug)]
pub(super) struct Snapshot {
    /// The word and which read of it, or `None` for a constant.
    pub(super) read: Option<(String, usize)>,
    pub(super) term: PureTerm,
}

/// What each local of a process holds. A name with no snapshot is known to
/// hold something else, so it never falls back to the word of that name.
pub(super) type Locals = BTreeMap<String, Option<Snapshot>>;

#[cfg(test)]
pub(in crate::formal) fn lower_program(program: &Program) -> Lowered<'_> {
    lower_program_with_variants(program, &[])
}

/// Lowers the program for induction under a `--variant` selection: a
/// branch whose condition names a declared variant (or its negation) only
/// contributes the side the selection takes, so the folded transition
/// relation covers the selected run — the base selection (`[]`) keeps
/// every variant-false arm, and a broken variant's amputation stays out
/// of the base program's proof.
pub(in crate::formal) fn lower_program_with_variants<'a>(program: &'a Program, selected: &[String]) -> Lowered<'a> {
    let active: BTreeSet<String> = selected.iter().cloned().collect();
    let declared: BTreeSet<String> = program.variants.iter().map(|v| v.name.clone()).collect();
    let (_, infos) = crate::sema::analyze(program).map_err(|e| e.to_string())?;
    // Translation validation removes only the guarantees it has already proved.
    // A remaining contract can neither supply an assumption nor inherit a pass.
    if let Some(contract) = program.contracts.first() {
        return Err(format!("unproved or unsupported contract `{}`", contract.name));
    }
    // A `use` item only names a type the element code needs (the lock's
    // std::sync::Mutex is the one that appears); it cannot touch the
    // proof state, so it does not gate the lowering. A pure-scalar `fn`
    // wraps one parameter's `- + * / %` arithmetic over numerals — a
    // derived view whose call sites (stores, invariant atoms) the
    // induction renders into SMT. Its body shape is validated in the
    // collection below, and every shape-invalid `fn` (ops over state
    // words, `aux` blocks, statements) stays OUT of the map, gating the
    // model: the accepted fragment fails closed.
    let pure_fns = collect_pure_fns(&program.rust_items);
    // A model with `spec`/`refines` machines still lowers: the induction
    // covers the MODEL's own invariants (the spec's obligations ride the
    // pair machinery separately), so a refinement and an inductive proof
    // coexist — each engine owns its own verdict, and --prove's pass
    // count reads the model's invariant list.
    if !program.params.is_empty() {
        return Err(format!(
            "the model's param `{}` bounds the exploration but has no solver scalar: the induction covers bounds-less models",
            program.params[0].name
        ));
    }
    if !program.rust_items.iter().all(|item| {
        item.keyword == "use" || item.name.as_deref().is_some_and(|name| pure_fns.contains_key(name))
    })
        || !program.transitions.is_empty()
        || !program.monitors.is_empty()
        || !program.bindings.is_empty()
        || program.models.iter().any(|m| !m.values.is_empty() || !m.constraints.is_empty())
        || program.invariant_scopes.iter().any(|(_, scope)| *scope == InvariantScope::Assumed)
    {
        return Err("only unconditional state invariants in a scalar atomic model are supported".into());
    }
    let mut names = BTreeSet::new();
    for inv in &program.invariants {
        if !names.insert(&inv.name) {
            return Err(format!("duplicate invariant `{}`", inv.name));
        }
    }

    let mut words = Words::new();
    for shared in &program.shared {
        let prim = match &shared.kind {
            SharedKind::Atomic { prim } if !shared.havoc && !shared.durable => prim.as_str(),
            // The region lock is bookkeeping: no invariant reads it, and
            // the statements below just descend the region's body.
            SharedKind::Mutex { .. } => continue,
            SharedKind::AtomicArray { .. } => {
                return Err(format!(
                    "the model's shared array `{}` has no solver scalar form: the induction covers scalar words (the explorer and the refines engine check the array model)",
                    shared.name
                ));
            }
            _ => return Err(format!("unsupported shared state `{}`", shared.name)),
        };
        let bits = match prim {
            "i8" | "u8" | "bool" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return Err(format!("unsupported atomic type `{prim}`")),
        };
        let mut word = Word { prim, bits, init: 0, writes: Vec::new() };
        word.init = word.literal(&shared.init)?;
        words.insert(&shared.name, word);
    }
    for aux in &program.auxes {
        // A ghost word shares the shared words' fixed widths and literal
        // rules. Nothing else about it changes: its updates join the same
        // transition relation below, and an invariant over it proves like
        // one over a shared word.
        if aux.init.first().is_some_and(|t| t.is("|")) {
            return Err(format!("unsupported ghost initializer for `{}`", aux.name));
        }
        let prim = match aux.ty.as_slice() {
            [t] => t.text.as_str(),
            _ => return Err(format!("unsupported ghost state `{}`", aux.name)),
        };
        let bits = match prim {
            "i8" | "u8" | "bool" => 8,
            "i16" | "u16" => 16,
            "i32" | "u32" => 32,
            "i64" | "u64" => 64,
            _ => return Err(format!("unsupported atomic type `{prim}`")),
        };
        let mut word = Word { prim, bits, init: 0, writes: Vec::new() };
        word.init = word.literal(&aux.init)?;
        words.insert(&aux.name, word);
    }
    let ghosts: BTreeSet<String> = program.auxes.iter().map(|a| a.name.clone()).collect();
    let mut guards = BTreeMap::new();
    for proc in &program.procs {
        guarded(&proc.body, &mut Vec::new(), &mut guards);
    }
    let mut joints = Vec::new();
    for (proc, info) in program.procs.iter().zip(infos) {
        if let Some((name, lo, hi)) = &proc.index {
            let bound =
                |tokens: &[Token]| matches!(tokens, [t] if t.kind == Kind::Literal && t.text.parse::<usize>().is_ok());
            if words.contains_key(name.as_str()) || !bound(lo) || !bound(hi) {
                return Err(format!("unsupported index for proc `{}`", proc.name));
            }
        }
        if proc.mailbox.is_some() {
            return Err("mailboxes are unsupported".into());
        }
        let mut lowerer = Lowerer {
            words: &mut words,
            joints: &mut joints,
            assignable: &info.real_locals,
            ghosts: &ghosts,
            declared: &declared,
            active: &active,
            pure_fns: &pure_fns,
            guards: &guards,
            locals: Locals::new(),
            current: BTreeSet::new(),
            held: Vec::new(),
            reads: 0,
        };
        if let Some((index, _, _)) = &proc.index {
            lowerer.locals.insert(index.clone(), None);
        }
        lowerer.statements(&proc.body)?;
    }
    Ok(Lowering { words, joints, pure_fns })
}

/// Collects the model's pure-scalar `fn` views. The accepted shape:
/// `fn NAME(w: PRIM) -> PRIM2 { <expr> }` whose body is one parameter's
/// arithmetic over numerals and `- + * / %`, optionally parenthesized and
/// closed by one `as`-cast (the `usize` reads). Anything else about the
/// item leaves it out, and the rust-items gate refuses the model.
fn collect_pure_fns(items: &[crate::ast::RustItem]) -> PureFns {
    let mut pure_fns = PureFns::new();
    for item in items {
        if item.keyword != "fn" {
            continue;
        }
        let Some(name) = item.name.as_deref() else { continue };
        let Some(open) = item.body.iter().position(|t| t.is("{")) else { continue };
        let Some(close) = item.body.iter().rposition(|t| t.is("}")) else { continue };
        if close <= open + 1 {
            continue;
        }
        let inner = &item.body[open + 1..close];
        // The one parameter is a plain unsigned word: a reference could change
        // the caller's local.
        let unsigned = |t: &Token| match t.text.as_str() {
            "u8" => Some(8),
            "u16" => Some(16),
            "u32" => Some(32),
            "u64" | "usize" => Some(64),
            _ => None,
        };
        let Some(paren) = item.body.iter().position(|t| t.is("(")) else { continue };
        let [param_tok, colon, ty, end, ..] = &item.body[paren + 1..] else { continue };
        let Some(width) = unsigned(ty) else { continue };
        if !param_tok.is_ident() || !colon.is(":") || !end.is(")") {
            continue;
        }
        // A trailing cast (`(w % 5) as usize`) belongs to the view's own
        // return type: the call site renders over the written word's
        // declared width instead, so the cast must keep every value.
        let mut toks = inner;
        if toks.len() >= 2 && toks[toks.len() - 2].is("as") {
            if unsigned(&toks[toks.len() - 1]).is_none_or(|to| to < width) {
                continue;
            }
            toks = &toks[..toks.len() - 2];
        }
        let param = param_tok.text.clone();
        let ok = toks.iter().all(|t| {
            t.kind == crate::lexer::Kind::Literal || t.kind == crate::lexer::Kind::Punct || t.text == param
        });
        if !ok || toks.is_empty() {
            continue;
        }
        pure_fns.insert(name.to_owned(), (param, toks.to_owned()));
    }
    pure_fns
}

/// The locks held at every write of a word, over the whole program.
fn guarded(stmts: &[Stmt], held: &mut Vec<String>, guards: &mut BTreeMap<String, BTreeSet<String>>) {
    for stmt in stmts {
        if let Some(op) = stmt.op().filter(|op| !matches!(op, Op::Load { .. })) {
            if let Some(place) = op.place() {
                let here: BTreeSet<String> = held.iter().cloned().collect();
                guards.entry(place.name.clone()).and_modify(|all| all.retain(|l| here.contains(l))).or_insert(here);
            }
        }
        let lock = match &stmt.kind {
            StmtKind::Lock { lock, index: None, .. } => Some(lock.clone()),
            _ => None,
        };
        held.extend(lock.clone());
        for child in stmt.children() {
            guarded(child, held, guards);
        }
        if lock.is_some() {
            held.pop();
        }
    }
}

/// The names an expression may change: all it mentions, once it holds
/// anything that could write a local.
fn disturbed(tokens: &[Token]) -> Vec<String> {
    let writes = |t: &Token| {
        t.kind == Kind::Punct
            && (matches!(t.text.as_str(), "{" | "." | "|" | "||")
                || (t.text.ends_with('=') && !matches!(t.text.as_str(), "==" | "!=" | "<=" | ">=")))
    };
    if tokens.iter().any(|t| writes(t) || t.is("mut") || t.is("let")) {
        tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect()
    } else {
        Vec::new()
    }
}

struct Lowerer<'l, 'a> {
    words: &'l mut Words<'a>,
    joints: &'l mut Vec<Joint<'a>>,
    assignable: &'l BTreeSet<String>,
    ghosts: &'l BTreeSet<String>,
    declared: &'l BTreeSet<String>,
    active: &'l BTreeSet<String>,
    pure_fns: &'l PureFns,
    guards: &'l BTreeMap<String, BTreeSet<String>>,
    locals: Locals,
    /// The reads whose word cannot have changed since: under a lock held at
    /// every write of it, with no write by this process after the read.
    current: BTreeSet<(String, usize)>,
    /// The locks around the statement. Holders of different elements of a
    /// lock array exclude nobody, so an indexed one has no name here.
    held: Vec<String>,
    reads: usize,
}

impl Lowerer<'_, '_> {
    fn forget(&mut self, names: impl IntoIterator<Item = String>) {
        for name in names {
            self.locals.insert(name, None);
        }
    }

    /// Every name and word that some statement of `body` writes or binds.
    fn forget_writes(&mut self, body: &[Stmt]) {
        let (mut names, mut words) = (Vec::new(), BTreeSet::new());
        crate::ast::walk(body, &mut |s| {
            names.extend(binds(s));
            if let Some(place) = s.op().filter(|op| !matches!(op, Op::Load { .. })).and_then(Op::place) {
                words.insert(place.name.clone());
            }
        });
        self.forget(names);
        self.current.retain(|(word, _)| !words.contains(word));
    }

    /// A body that may run or not, or whose bindings end with it: afterwards
    /// a local is known only if the body left it alone.
    fn nested(&mut self, body: &[Stmt]) -> Result<(), String> {
        let (locals, current) = (self.locals.clone(), self.current.clone());
        self.statements(body)?;
        self.locals = locals;
        self.current = current;
        self.forget_writes(body);
        Ok(())
    }

    fn statements(&mut self, stmts: &[Stmt]) -> Result<(), String> {
        for stmt in stmts {
            let unsupported = || format!("unsupported statement at line {}", stmt.line);
            match &stmt.kind {
                StmtKind::Let { name, aux: false, rhs: Rhs::Expr(tokens), .. } => {
                    self.forget(disturbed(tokens));
                    let value = self.render(tokens, None, u64::BITS).ok();
                    self.locals.insert(name.clone(), value);
                }
                StmtKind::Let { name, aux: false, rhs: Rhs::Op(op), .. } => self.bind(stmt.line, name, op)?,
                StmtKind::Assign { name, op } if self.assignable.contains(name) => self.bind(stmt.line, name, op)?,
                StmtKind::OpStmt(op) => self.leaf_op(stmt.line, op)?,
                // Control flow is forgotten: every branch's updates join the
                // transition relation, so a pass covers the model and every
                // variant it can gate. Statements that only observe (an `aux`
                // assertion) and labels contribute nothing.
                StmtKind::Loop { body } | StmtKind::While { body, .. } | StmtKind::For { body, .. } => {
                    self.forget(binds(stmt));
                    self.forget_writes(body);
                    self.nested(body)?;
                }
                StmtKind::Block(body) => self.nested(body)?,
                StmtKind::If { cond, then, otherwise } => {
                    // A branch whose condition names a declared variant (or
                    // its negation) contributes only the side the selection
                    // takes: the folded relation then covers exactly the
                    // selected run. Every other condition folds both sides as
                    // before.
                    self.forget(binds(stmt));
                    let side = variant_side(cond, self.declared, self.active);
                    let (before, current) = (self.locals.clone(), self.current.clone());
                    if side != Some(false) {
                        self.nested(then)?;
                    }
                    let after = std::mem::replace(&mut self.locals, before);
                    let still = std::mem::replace(&mut self.current, current);
                    if let (Some(otherwise), true) = (otherwise, side != Some(true)) {
                        self.nested(otherwise)?;
                    }
                    self.forget(after.into_iter().filter(|(_, v)| v.is_none()).map(|(name, _)| name));
                    self.current.retain(|read| still.contains(read));
                }
                StmtKind::Match { arms, .. } => {
                    self.forget(binds(stmt));
                    for (_, body) in arms {
                        self.forget_writes(body);
                    }
                    for (_, body) in arms {
                        self.nested(body)?;
                    }
                }
                StmtKind::Lock { guard, lock, index, until, body, .. } => {
                    // The region's ops join the same transition relation; the
                    // relation's forgetting admits extra interleavings inside
                    // the region, never fewer than the explorer's steps.
                    self.forget(until.iter().flat_map(|u| disturbed(u)).chain([guard.clone()]));
                    self.held.push(if index.is_none() { lock.clone() } else { String::new() });
                    self.nested(body)?;
                    self.held.pop();
                    let (guards, held) = (self.guards, &self.held);
                    self.current.retain(|(word, _)| guards.get(word).is_none_or(|g| g.iter().any(|l| held.contains(l))));
                }
                StmtKind::Aux(tokens) => self.aux_block(tokens).map_err(|e| format!("line {}: {e}", stmt.line))?,
                StmtKind::Label(_) | StmtKind::Pause | StmtKind::Break | StmtKind::Continue | StmtKind::Return => {}
                _ => return Err(unsupported()),
            }
        }
        Ok(())
    }

    /// `name` takes the value `op` returns: for a load, a swap or a fetch,
    /// what the word held then.
    fn bind(&mut self, line: u32, name: &str, op: &Op) -> Result<(), String> {
        self.leaf_op(line, op)?;
        let place = op.place().ok_or_else(|| format!("unsupported statement at line {line}"))?;
        let value = matches!(op, Op::Load { .. } | Op::Swap { .. } | Op::Fetch { .. }).then(|| {
            self.reads += 1;
            let read = (place.name.clone(), self.reads);
            let steady = self.guards.get(&place.name).is_none_or(|g| g.iter().any(|l| self.held.contains(l)));
            if steady && matches!(op, Op::Load { .. }) {
                self.current.insert(read.clone());
            }
            Snapshot { read: Some(read), term: PureTerm::Self_ }
        });
        self.locals.insert(name.to_owned(), value);
        Ok(())
    }

    fn render(&self, tokens: &[Token], own: Option<&str>, bits: u32) -> Result<Snapshot, String> {
        let read = std::cell::RefCell::new(None);
        let resolve = Resolve { own, bits, locals: &self.locals, pure_fns: self.pure_fns, read: &read };
        let term = pure_tokens(tokens, &resolve, 0)?;
        Ok(Snapshot { read: read.into_inner(), term })
    }

    /// One leaf statement's write: the scalar-place resolution, the word's
    /// record (its own pure-view fallback on a non-literal store), and the
    /// statement's own one-write joint push. One leaf statement is one joint
    /// write: every op in the model is its own atomic step here, and the
    /// relational transition adds each recorded joint as a unit.
    fn leaf_op(&mut self, line: u32, op: &Op) -> Result<(), String> {
        if matches!(op, Op::Fence { .. }) {
            return Ok(());
        }
        let place = op
            .place()
            .filter(|p| p.index.is_none())
            .ok_or_else(|| format!("expected a scalar atomic operation at line {line}"))?;
        if let Some((name, update)) = self.record(op, place, false).map_err(|e| format!("line {line}: {e}"))? {
            self.joints.push([(name, update)].into_iter().collect());
        }
        Ok(())
    }
}

impl<'a> Lowerer<'_, 'a> {
    fn record(&mut self, op: &Op, place: &Place, ghost: bool) -> Result<Option<(&'a str, Update)>, String> {
        let unknown = || format!("unknown word `{}`", place.name);
        let (name, bits) = self.words.get_key_value(place.name.as_str()).map(|(k, w)| (*k, w.bits)).ok_or_else(unknown)?;
        let mut word = self.words.remove(name).ok_or_else(unknown)?;
        let update = word.record(op, |value| {
            let Snapshot { read, term } = self.render(value, ghost.then_some(name), bits)?;
            if !fits(&term, bits) {
                return Err("numeral out of the written word's range".into());
            }
            let current = match &read {
                None => true,
                // Outside a region the model gains nothing from a snapshot
                // that another process may already have replaced.
                Some((from, _)) if from != name || (self.held.is_empty() && !ghost) => {
                    return Err("a stale or foreign read".into());
                }
                Some(read) => read.1 == 0 || self.current.contains(read),
            };
            Ok(Update::Expr { term, current })
        });
        self.words.insert(name, word);
        let update = update?;
        if update.is_some() {
            self.current.retain(|(from, _)| from != name);
        }
        Ok(update.map(|u| (name, u)))
    }

    /// The only `aux { .. }` content induction accepts: whole statements of the
    /// form `ghost += lit;`, `ghost -= lit;` or `ghost = lit;`, where the place
    /// is a declared scalar ghost word and the literal is in range for its type.
    /// Anything else in an aux block — loads, calls, conditionals, arrays,
    /// shared words — keeps the model outside the prover's fragment, exactly
    /// like other unsupported syntax. The statements are checked with the same
    /// literal and update rules as the shared words, so only validated numbers
    /// reach the solver.
    fn aux_block(&mut self, tokens: &Tokens) -> Result<(), String> {
        let unsupported = "unsupported update in an aux block (a scalar ghost with an in-range literal is the accepted fragment)";
        // The whole block is one statement, so all its ghost writes are one
        // joint: the paired counters move together in the relational
        // transition, never split.
        let mut group: Joint<'a> = Joint::new();
        for segment in tokens.split(|t| t.is(";")) {
            if segment.is_empty() {
                continue;
            }
            let line = segment.first().map(|t| t.line).unwrap_or(0);
            let refused = || format!("line {line}: {unsupported}");
            let [name, assign, value @ ..] = segment else { return Err(refused()) };
            match value {
                [_] => {}
                [minus, _] if minus.is("-") => {}
                _ => return Err(refused()),
            }
            let place = Place { name: name.text.clone(), index: None };
            let fetch = |kind| Op::Fetch { place: place.clone(), order: Ordering::SeqCst, scope: None, kind, value: value.to_owned() };
            let op = match assign.text.as_str() {
                "+=" => fetch(FetchOp::Add),
                "-=" => fetch(FetchOp::Sub),
                "|=" => fetch(FetchOp::Or),
                "&=" => fetch(FetchOp::And),
                "^=" => fetch(FetchOp::Xor),
                "=" => Op::Store { place: place.clone(), order: Ordering::SeqCst, scope: None, value: value.to_owned() },
                _ => return Err(refused()),
            };
            // The place must name a declared scalar ghost: aux code mutates
            // model-only state. A shared, unknown, or non-ghost name cannot lower.
            if !self.ghosts.contains(name.text.as_str()) {
                return Err(format!("line {line}: `{}` is not a declared ghost word", name.text));
            }
            if let Some((word, update)) = self.record(&op, &place, true).map_err(|e| format!("line {line}: {e}"))? {
                // A joint holds one update of each word, so a second would
                // hide the first.
                if group.insert(word, update).is_some() {
                    return Err(format!("line {line}: a second update of `{word}` in one aux block"));
                }
            }
        }
        if !group.is_empty() {
            self.joints.push(group);
        }
        Ok(())
    }
}

/// The names a statement writes or binds itself, apart from its nested bodies'.
fn binds(stmt: &Stmt) -> Vec<String> {
    let mentioned = |tokens: &[Token]| tokens.iter().filter(|t| t.is_ident()).map(|t| t.text.clone()).collect::<Vec<_>>();
    match &stmt.kind {
        StmtKind::Let { name, rhs, .. } => {
            let mut names = vec![name.clone()];
            if let Rhs::Expr(tokens) = rhs {
                names.extend(disturbed(tokens));
            }
            names
        }
        StmtKind::Assign { name, .. } => vec![name.clone()],
        StmtKind::If { cond, .. } | StmtKind::While { cond, .. } => disturbed(cond),
        StmtKind::For { var, iter, .. } => disturbed(iter).into_iter().chain([var.clone()]).collect(),
        StmtKind::Match { scrutinee, arms, .. } => {
            disturbed(scrutinee).into_iter().chain(arms.iter().flat_map(|(pattern, _)| mentioned(pattern))).collect()
        }
        StmtKind::Lock { guard, until, .. } => {
            until.iter().flat_map(|u| disturbed(u)).chain([guard.clone()]).collect()
        }
        StmtKind::Rust(tokens) => mentioned(tokens),
        _ => Vec::new(),
    }
}

/// Whether an `if` condition is a plain variant gate (the identifier of a
/// declared variant, or its negation, optionally parenthesized): `Some`
/// carries whether the selected run takes the `then` branch. Only a
/// declared variant gates — any other identifier folds both sides, exactly
/// as before.
fn variant_side(cond: &[Token], declared: &BTreeSet<String>, active: &BTreeSet<String>) -> Option<bool> {
    let cond = unparen(cond);
    let (negative, ident) = match cond {
        [t] if t.is_ident() => (false, t.text.clone()),
        [bang, t] if bang.is("!") && t.is_ident() => (true, t.text.clone()),
        _ => return None,
    };
    if !declared.contains(&ident) {
        return None;
    }
    let taken = active.contains(&ident);
    Some(if negative { !taken } else { taken })
}

pub(super) fn unparen(tokens: &[Token]) -> &[Token] {
    // Only remove parentheses around the entire expression. In (x) == (0)
    // the first closing parenthesis belongs to the left operand.
    if let [open, body @ .., close] = tokens {
        if open.is("(") && close.is(")") {
            let mut depth = 0;
            for token in body {
                if token.is("(") {
                    depth += 1;
                } else if token.is(")") {
                    if depth == 0 {
                        return tokens;
                    }
                    depth -= 1;
                }
            }
            if depth == 0 {
                return body;
            }
        }
    }
    tokens
}

// Use a single SMT definition for both occurrences of the predicate, so
// renaming a variable cannot accidentally change any other term. The
// definition is kept beside the state declarations: the batched session
// declares every obligation's definition once and asserts each one under its
// own `push`/`pop`.
