//! `BTreeSet`s that `aux` code keeps, iterator chains over them, and quorums.
//!
//! A set is a map from its elements to whether they are in it. A quantifier over a set of unknown
//! size speaks of one arbitrary element where it must be proved, and of the elements that the step
//! names where it may be used. A count needs finitely many candidates: every part of an element is
//! either fixed by an equation in the filter or bounded by the inserts that the program makes.

use crate::formal::control::vals::Vals;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::eval::{names, Reach, parse_ty, span, unwritten, visit, Eval, Kind, Reached, Reading, Site, State, Ty, Val, World};
use super::mail::scalars;
use super::syntax::{refuse, Expr, ExprKind, Pattern, Result};
use super::term::{Scalar, Sort, Terms, T};
use crate::ast::{Program, StmtKind, Tokens};
use crate::lexer::{render, Token};
use crate::sugar::split_top;

#[derive(Debug)]
pub enum Seq {
    Filter(Val, Pattern, Expr, Captured),
    Map(Val, Pattern, Expr, Captured),
    MapBy(Val, String),
    /// A set of what the chain yields.
    Collected(Val),
    /// A sequence with one additional element inserted.
    Insert(Val, Val),
    /// A conditional merge of two sequences.
    Choice(T, Val, Val),
    /// How many elements there are.
    Count(Val),
}

/// Two that were built apart count as different.
impl PartialEq for Seq {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

/// The names that a closure sees.
#[derive(Clone, Debug)]
pub struct Captured {
    scopes: Vec<Vals>,
    in_function: usize,
}

#[derive(Debug, Default)]
pub struct Sets {
    /// The `aux` sets that every block which changes what they read recomputes the same way, with
    /// that expression: they are read as it, so no fact has to tie the two together.
    pub derived: BTreeMap<String, Tokens>,
    /// For each part of a set's elements, the range from which every insert takes it.
    pub domains: BTreeMap<String, Vec<Option<(u64, u64)>>>,
}

const READS: [&str; 6] = ["contains", "len", "iter", "is_empty", "into_iter", "clone"];

fn aux_blocks(program: &Program) -> Vec<(Option<usize>, Tokens)> {
    let mut out = Vec::new();
    for (k, proc) in program.procs.iter().enumerate() {
        crate::ast::walk(&proc.body, &mut |s| match &s.kind {
            StmtKind::Aux(tokens) => out.push((Some(k), tokens.clone())),
            StmtKind::Let { aux: true, rhs: crate::ast::Rhs::Expr(tokens), .. } => out.push((None, tokens.clone())),
            _ => {}
        });
    }
    out
}

/// Whether the name at `at` is only read there.
fn only_read(tokens: &[Token], at: usize) -> bool {
    let next = |k: usize| tokens.get(at + k).map_or("", |t| t.text.as_str());
    match next(1) {
        "." => READS.contains(&next(2)),
        "," | ")" => at > 0 && tokens[at - 1].is("&"),
        _ => false,
    }
}

fn mentions(tokens: &[Token], name: &str) -> Vec<usize> {
    let free = |i: usize| i == 0 || !tokens[i - 1].is(".");
    (0..tokens.len()).filter(|&i| tokens[i].is_ident() && tokens[i].text == name && free(i)).collect()
}

/// The last statement `NAME = EXPR;` of a block, and the tokens before it.
fn recomputed<'t>(tokens: &'t [Token], name: &str) -> Option<(&'t [Token], Tokens)> {
    let parts = split_top(tokens, ";");
    let last = parts.iter().rposition(|p| !p.is_empty())?;
    let assigned = &parts[last];
    let matches = assigned.len() > 2 && assigned[0].text == name && assigned[1].is("=");
    let before: usize = parts[..last].iter().map(|p| p.len() + 1).sum();
    matches.then(|| (&tokens[..before], assigned[2..].to_vec()))
}

fn definition(program: &Program, blocks: &[(Option<usize>, Tokens)], name: &str) -> Option<Tokens> {
    let expr = blocks.iter().find_map(|(_, b)| recomputed(b, name))?.1;
    let is_aux = |n: &str| program.auxes.iter().any(|a| a.name == n);
    let free: Vec<String> = crate::sema::free_identifiers(&expr).into_iter().map(|t| t.text.clone()).collect();
    let sources: BTreeSet<&String> = free.iter().filter(|n| is_aux(n)).collect();
    let fixed = |n: &str| {
        program.params.iter().any(|p| p.name == n)
            || program.variants.iter().any(|v| v.name == n)
            || program.rust_items.iter().any(|i| i.name.as_deref() == Some(n))
    };
    if sources.is_empty() || sources.iter().any(|s| *s == name) || free.iter().any(|n| !is_aux(n) && !fixed(n)) {
        return None;
    }
    if sources.iter().any(|s| mentions(&expr, s).iter().any(|&i| !only_read(&expr, i))) {
        return None;
    }
    for (_, block) in blocks {
        let rest = match recomputed(block, name) {
            Some((_, other)) if render(&other) != render(&expr) => return None,
            Some((before, _)) => {
                if !mentions(before, name).is_empty() {
                    return None;
                }
                continue;
            }
            None => block,
        };
        let read = |n: &str| mentions(rest, n).iter().all(|&i| only_read(rest, i));
        if !read(name) || sources.iter().any(|s| !read(s)) {
            return None;
        }
    }
    Some(expr)
}

impl Sets {
    pub fn of(program: &Program, world: &World, terms: &Terms) -> Self {
        let blocks = aux_blocks(program);
        let mut out = Self::default();
        let sets = program.auxes.iter().filter(|a| matches!(super::eval::parse_ty(&render(&a.ty)), Ty::Set(_)));
        for aux in sets {
            if let Some(expr) = definition(program, &blocks, &aux.name) {
                out.derived.insert(aux.name.clone(), expr);
            } else if let Some(domains) = inserted(program, world, terms, &blocks, &aux.name) {
                out.domains.insert(aux.name.clone(), domains);
            }
        }
        out
    }

    /// `aux` code without trailing statements that recompute derived sets, plus their expressions
    /// in execution order.
    pub fn stripped<'t>(&self, tokens: &'t [Token]) -> (&'t [Token], Vec<Tokens>) {
        let mut exprs = Vec::new();
        let mut rest = tokens;
        while let Some((before, expr)) = self.derived.keys().find_map(|name| recomputed(rest, name)) {
            exprs.push(expr);
            rest = before;
        }
        exprs.reverse();
        (rest, exprs)
    }

    /// `aux` code without the statement that recomputes a derived set.
    #[allow(dead_code)]
    pub fn strip<'t>(&self, tokens: &'t [Token]) -> &'t [Token] {
        self.stripped(tokens).0
    }
}

/// The range of each part of the elements that the program inserts into `set`.
fn inserted(
    program: &Program,
    world: &World,
    terms: &Terms,
    blocks: &[(Option<usize>, Tokens)],
    set: &str,
) -> Option<Vec<Option<(u64, u64)>>> {
    let mut out: Option<Vec<Option<(u64, u64)>>> = None;
    for (proc, block) in blocks {
        for i in mentions(block, set) {
            if only_read(block, i) {
                continue;
            }
            let is = |k: usize, text: &str| block.get(i + k).is_some_and(|t| t.is(text));
            if !(is(1, ".") && is(2, "insert") && is(3, "(")) {
                return None;
            }
            let mut depth = 0;
            let close = (i + 3..block.len()).find(|&j| {
                depth += i32::from(block[j].is("(")) - i32::from(block[j].is(")"));
                depth == 0
            })?;
            let mut item = &block[i + 4..close];
            if item.first().is_some_and(|t| t.is("(")) && item.last().is_some_and(|t| t.is(")")) {
                item = &item[1..item.len() - 1];
            }
            let ranges: Vec<Option<(u64, u64)>> = split_top(item, ",")
                .iter()
                .map(|part| {
                    let proc = (*proc)?;
                    let (var, _, _) = program.procs[proc].index.as_ref()?;
                    let shape = &world.procs[proc];
                    let own = part.len() == 1 && part[0].text == *var && !shape.symbolic;
                    own.then(|| Some((terms.as_bv(shape.lo)?, terms.as_bv(shape.hi)?)))?
                })
                .collect();
            out = Some(match out {
                None => ranges,
                Some(before) if before.len() == ranges.len() => {
                    before.into_iter().zip(ranges).map(|(a, b)| a.zip(b).map(|(a, b)| (a.0.min(b.0), a.1.max(b.1)))).collect()
                }
                Some(_) => return None,
            });
        }
    }
    out
}

fn conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &*e.kind {
        ExprKind::Binary(op, a, b) if op == "&&" => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        ExprKind::Block(b) if b.stmts.is_empty() => {
            if let Some(e) = &b.value {
                conjuncts(e, out);
            }
        }
        _ => out.push(e),
    }
}

fn bare(e: &Expr) -> Option<&str> {
    match &*e.kind {
        ExprKind::Name(n) => Some(n),
        ExprKind::Unary('*' | '&', e) => bare(e),
        _ => None,
    }
}

/// An element of a sequence, with the condition for it to be there and where computing it fails.
struct Element {
    there: T,
    value: Val,
    fails: Vec<Site>,
    /// Whether `there` is just what decides that a run computes the element.
    exact: bool,
}

/// Some elements of a sequence, in its order if they are exact.
struct Elements {
    all: Vec<Element>,
    /// Whether no other element is possible.
    exact: bool,
}

const MANY: u64 = 64;
/// What a quantifier says of one member.
type Holds<'h, 'w> = dyn FnMut(&mut Eval<'w>, Val) -> Result<T> + 'h;

impl Captured {
    /// Whether `body` may read a name bound around the closure, or one that its parameter hides.
    fn told(&self, body: &Expr) -> bool {
        let bound = |n: &str| self.scopes.iter().any(|s| s.contains_key(n));
        let mut out = false;
        visit(body, &mut |e| match &*e.kind {
            ExprKind::Name(n) => out |= bound(n),
            ExprKind::Macro(_, tokens) => out |= tokens.iter().any(|t| t.is_ident() && bound(&t.text)),
            _ => {}
        });
        out
    }
}

/// A condition on a process, by its index.
#[derive(Clone, Debug)]
pub struct Filter {
    pattern: Pattern,
    body: Expr,
    /// Whether the filter reads global/aux state in addition to the process's own slot.
    pub uses_globals: bool,
}

impl Filter {
    /// Whether the process in `slot` passes, if that is certain and nothing can fail on the way.
    pub fn passes(&self, world: &World, terms: &mut Terms, state: &State, slot: usize) -> Result<T> {
        let (exists, index) = (state.slots[slot].exists, state.slots[slot].index);
        let shape = &world.procs[state.slots[slot].set];
        let within = [terms.cmp("bvule", shape.lo, index), terms.cmp("bvult", index, shape.hi)];
        let mut e = Eval::new(world, terms, state.clone());
        e.path.push(exists);
        e.path.extend(within);
        let mut bound = Vals::new();
        let fits = e.fits(&self.pattern, &Val::Int { signed: false, t: index }, &mut bound, self.body.line)?;
        e.scopes.push(bound);
        let v = e.expr(&self.body)?;
        let t = e.truth(v, self.body.line)?;
        if super::cover::exact(&e) && e.terms.as_bool(fits) == Some(true) { Ok(t) } else { refuse(self.body.line, UNKEPT) }
    }

    /// The source text of the closure in `tokens` that is this filter.
    fn text(&self, tokens: &[Token]) -> Option<String> {
        let key = filter_key(&self.pattern, &self.body);
        (1..tokens.len()).filter(|k| tokens[*k - 1].is("filter") && tokens[*k].is("(")).find_map(|k| {
            let mut depth = 0;
            let len = tokens[k..].iter().position(|t| {
                depth += i32::from(t.is("(")) - i32::from(t.is(")"));
                depth == 0
            })?;
            let inner = &tokens[k + 1..k + len];
            let e = super::syntax::expression(inner, tokens[k].line).ok()?;
            let same = match &*e.kind {
                ExprKind::Closure(var, body) => filter_key(&Pattern::Bind(var.clone()), body) == key,
                ExprKind::Lambda(pattern, body) => filter_key(pattern, body) == key,
                _ => false,
            };
            same.then(|| crate::lexer::render(inner))
        })
    }
}

const UNKEPT: &str = "a count over a set of any size that asks for more than the state of each process";

/// What tells one filter from another.
fn filter_key(pattern: &Pattern, body: &Expr) -> String {
    format!("{pattern:?} {body:?}")
}

/// The filters in `e` whose elements are counted, and whether they are only told from none or one.
fn filters(e: &Expr) -> Vec<(Pattern, Expr, bool)> {
    let mut out = Vec::new();
    let mut counted = |e: &Expr, few: bool| {
        let ExprKind::Method(on, name, none) = &*e.kind else { return };
        let ExprKind::Method(_, filter, args) = &*on.kind else { return };
        if name == "count" && none.is_empty() && filter == "filter" {
            match args.first().map(|a| &*a.kind) {
                Some(ExprKind::Closure(var, body)) => out.push((Pattern::Bind(var.clone()), body.clone(), few)),
                Some(ExprKind::Lambda(pattern, body)) => out.push((pattern.clone(), body.clone(), few)),
                _ => {}
            }
        }
    };
    let number = |e: &Expr| match &*e.kind {
        ExprKind::Int(n, _) => Some(*n),
        _ => None,
    };
    visit(e, &mut |e| match &*e.kind {
        ExprKind::Cast(a, _) => counted(a, false),
        ExprKind::Binary(op, a, b) => {
            counted(a, few(op, number(b)).is_some());
            counted(b, few(mirrored(op), number(a)).is_some());
        }
        _ => {}
    });
    out
}

/// The comparison that says of `b` and `a` what `op` says of `a` and `b`.
fn mirrored(op: &str) -> &str {
    match op {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        op => op,
    }
}

/// The most that a count is said to be by `op` and `n`, and whether that is denied, where a
/// statement about each element or each pair says it.
fn few(op: &str, n: Option<i128>) -> Option<(u64, bool)> {
    match (op, n) {
        ("==" | "<=", Some(0)) | ("<", Some(1)) => Some((0, false)),
        ("!=" | ">", Some(0)) | (">=", Some(1)) => Some((0, true)),
        ("<=", Some(1)) | ("<", Some(2)) => Some((1, false)),
        (">", Some(1)) | (">=", Some(2)) => Some((1, true)),
        _ => None,
    }
}

/// A count of the processes of a set that pass a filter.
pub struct Placed {
    pub set: usize,
    pub key: String,
    pub by: By,
}

/// What a filter asks of a process.
pub enum By {
    /// To be at one of these places.
    Place(BTreeSet<u64>),
    /// Something about its locals. This is its source text.
    State(Filter, String),
}

/// Those counts in `asked`, and why the other filters are not such. The two states are arbitrary, so
/// what depends on neither depends on the place alone, and what is the same in the second with a
/// process of the first depends on that process alone.
pub fn placed(world: &World, terms: &mut Terms, [state, other]: [&State; 2], init: &State, locations: &[Vec<u64>], asked: &[&[Token]]) -> (Vec<Placed>, BTreeMap<String, String>) {
    let (mut out, mut refused): (Vec<Placed>, _) = (Vec::new(), BTreeMap::new());
    for tokens in asked.iter().filter(|t| t.iter().any(|t| t.is("count"))) {
        let Ok(e) = super::syntax::expression(tokens, tokens[0].line) else { continue };
        for (pattern, body, few) in filters(&e) {
            let key = filter_key(&pattern, &body);
            for set in (0..world.procs.len()).filter(|set| world.procs[*set].symbolic) {
                let ends = [world.procs[set].lo, world.procs[set].hi];
                if few && ends.iter().all(|t| terms.as_bv(*t).is_some()) {
                    continue;
                }
                if out.iter().any(|p| (p.set, &p.key) == (set, &key)) {
                    continue;
                }
                let Some(slot) = state.slots.iter().position(|s| s.set == set) else { continue };
                let mut filter = Filter { pattern: pattern.clone(), body: body.clone(), uses_globals: false };
                let mut inside = |at: u64| {
                    let mut state = state.clone();
                    state.slots[slot].pc = terms.bv(16, at);
                    let t = filter.passes(world, terms, &state, slot)?;
                    Ok(terms.as_bool(t))
                };
                let every: Result<Vec<Option<bool>>> = locations[set].iter().map(|at| inside(*at)).collect();
                let by = match every {
                    Ok(every) if every.iter().all(Option::is_some) => {
                        Ok(By::Place(locations[set].iter().zip(every).filter(|(_, is)| *is == Some(true)).map(|(at, _)| *at).collect()))
                    }
                    Ok(_) => alone(world, terms, &filter, [state, other], init, slot).and_then(|uses_globals| {
                        filter.uses_globals = uses_globals;
                        match filter.text(tokens) {
                            Some(text) => Ok(By::State(filter, text)),
                            None => refuse(body.line, UNKEPT),
                        }
                    }),
                    Err(why) => Err(why),
                };
                match by {
                    Ok(by) => out.push(Placed { set, key: key.clone(), by }),
                    Err(why) => drop(refused.insert(key.clone(), why.what)),
                }
            }
        }
    }
    (out, refused)
}

/// Whether nothing but the process in `slot` (and optionally globals/auxes) decides `filter`, and
/// at the start not even which one it is. Returns whether `filter` depends on globals.
fn alone(world: &World, terms: &mut Terms, filter: &Filter, [state, other]: [&State; 2], init: &State, slot: usize) -> Result<bool> {
    let mut apart = other.clone();
    apart.slots[slot] = state.slots[slot].clone();
    let one = filter.passes(world, terms, state, slot)?;
    let uses_globals = if one == filter.passes(world, terms, &apart, slot)? {
        false
    } else {
        apart.globals = state.globals.clone();
        if one != filter.passes(world, terms, &apart, slot)? {
            return refuse(filter.body.line, UNKEPT);
        }
        true
    };
    let set = state.slots[slot].set;
    let slots: Vec<usize> = (0..init.slots.len()).filter(|k| init.slots[*k].set == set).collect();
    let starts: Result<BTreeSet<T>> = slots.iter().map(|k| filter.passes(world, terms, init, *k)).collect();
    if starts?.len() > 1 {
        return refuse(filter.body.line, "a count over a set of any size that starts with only some of the processes");
    }
    Ok(uses_globals)
}

impl<'w> Eval<'w> {
    fn captured(&self) -> Captured {
        Captured { scopes: self.scopes.clone(), in_function: self.in_function }
    }

    fn inside<X>(&mut self, with: &Captured, bound: Vals, run: impl FnOnce(&mut Self) -> X) -> X {
        let mut scopes = with.scopes.clone();
        scopes.push(bound);
        let scopes = std::mem::replace(&mut self.scopes, scopes);
        let depth = std::mem::replace(&mut self.in_function, with.in_function);
        let out = run(self);
        self.scopes = scopes;
        self.in_function = depth;
        out
    }

    pub fn derived(&mut self, name: &str, line: u32) -> Result<Val> {
        let world = self.world;
        let scopes = std::mem::take(&mut self.scopes);
        let out = self.tokens(&world.sets.derived[name], line);
        self.scopes = scopes;
        out
    }

    /// Checks a stripped derived-set recomputation for panics, overflows, or unreadable code,
    /// forcing any lazy iterator chain over an arbitrary element of each source set.
    pub fn check_derived(&mut self, expr: &[Token], line: u32) {
        let (state, scopes, sites) = (self.state.clone(), std::mem::take(&mut self.scopes), self.sites.len());
        let flags = (self.stop, self.skip, self.returned, self.value.clone(), self.positive, self.depth, self.ghost);
        self.ghost = true;
        self.positive = None;
        let ran = self.tokens(expr, line).and_then(|v| self.force_seq_sites(&v, line));
        self.scopes = scopes;
        self.positive = flags.4;
        self.ghost = flags.6;
        if ran.is_err() {
            self.state = state;
            (self.stop, self.skip, self.returned, self.value, self.depth) = (flags.0, flags.1, flags.2, flags.3, flags.5);
            self.sites.truncate(sites);
            let yes = self.terms.bool(true);
            self.ghost = true;
            self.site(yes, line, Kind::Panic);
            self.unread(yes, line);
            self.ghost = flags.6;
        }
    }

    fn force_seq_sites(&mut self, v: &Val, line: u32) -> Result<()> {
        if !matches!(v, Val::Seq(_)) {
            return Ok(());
        }
        let found = self.elements(v, true, line)?;
        for e in found.all {
            self.sites.extend(e.fails);
        }
        Ok(())
    }

    /// Whether the set `name` is empty both as declared and as its definition computes it.
    pub fn starts_empty(&mut self, name: &str, init: &[Token], line: u32) -> Result<bool> {
        let declared = init.len() == 5 && init[1].is("::") && (init[2].is("new") || init[2].is("default"));
        let v = self.derived(name, line)?;
        let positive = self.positive.replace(true);
        let found = self.elements(&v, true, line);
        self.positive = positive;
        Ok(declared && found?.all.is_empty())
    }

    /// `take()` on an `Option`, and `insert(x)` on a set.
    pub fn mutate(&mut self, base: &Expr, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        match (self.used(base)?, args) {
            (Val::Option { some, inner }, []) => {
                let none = self.terms.bool(false);
                self.assign(base, Val::Option { some: none, inner: inner.clone() })?;
                Ok(Val::Option { some, inner })
            }
            (Val::Set { name: set, key, map }, [item]) => {
                let v = self.typed(item, &key)?;
                let mut at = Vec::new();
                self.flatten(&v, &key, &mut at, line)?;
                for (part, range) in at.iter().zip(self.world.sets.domains.get(&set).into_iter().flatten()) {
                    let inside = |(lo, hi): (u64, u64)| self.terms.as_bv(*part).is_some_and(|n| lo <= n && n < hi);
                    if range.is_some_and(|r| !inside(r)) {
                        return refuse(line, format!("this insert into `{set}`"));
                    }
                }
                let (had, yes) = (self.terms.get(map, &at), self.terms.bool(true));
                let map = self.terms.put(map, &at, yes);
                self.assign(base, Val::Set { name: set, key, map })?;
                Ok(Val::Bool(self.terms.not(had)))
            }
            (seq @ Val::Seq(_), [item]) if name == "insert" => {
                let v = self.unsigned(|s| s.expr(item))?;
                self.assign(base, Val::Seq(Arc::new(Seq::Insert(seq, v))))?;
                self.drawn = true;
                Ok(Val::Bool(self.terms.fresh("inserted", Sort::Scalar(Scalar::Bool))))
            }
            (Val::Opaque(what), _) => refuse(line, what),
            _ => refuse(line, format!("the method `{name}`")),
        }
    }

    pub fn chained(&mut self, on: Val, name: &str, args: &[Expr], line: u32) -> Result<Val> {
        let seq = |s: Seq| Ok(Val::Seq(Arc::new(s)));
        fn mapped(v: &Val) -> bool {
            match v {
                Val::Seq(s) => match &**s {
                    Seq::Map(..) | Seq::MapBy(..) => true,
                    Seq::Filter(inner, ..) | Seq::Insert(inner, _) => mapped(inner),
                    Seq::Choice(_, a, b) => mapped(a) || mapped(b),
                    _ => false,
                },
                _ => false,
            }
        }
        let closure = |e: &Expr| match &*e.kind {
            ExprKind::Closure(var, body) => Some((Pattern::Bind(var.clone()), body.clone())),
            ExprKind::Lambda(pattern, body) => Some((pattern.clone(), body.clone())),
            _ => None,
        };
        match (name, args) {
            ("filter", [f]) => match closure(f) {
                Some((p, body)) => seq(Seq::Filter(on, p, body, self.captured())),
                None => refuse(line, "`.filter(..)` without a closure"),
            },
            ("map", [f]) => match (closure(f), bare(f)) {
                (Some((p, body)), _) => seq(Seq::Map(on, p, body, self.captured())),
                (_, Some(name)) if self.world.functions.contains_key(name) => {
                    crate::slice::record_call(name);
                    seq(Seq::MapBy(on, name.to_owned()))
                }
                _ => refuse(line, "`.map(..)` without a closure"),
            },
            ("collect", []) => seq(Seq::Collected(on)),
            ("count", []) if !mapped(&on) => self.count(on, line),
            ("len", []) if !matches!(&on, Val::Range(..)) && !mapped(&on) => self.count(on, line),
            (sum, []) if sum.starts_with("sum::") => self.added(&on, &parse_ty(&sum[5..]), line),
            ("is_empty", []) => {
                let count = self.count(on, line)?;
                self.binary("==", count, Val::lit(0), line)
            }
            ("contains", [x]) => {
                if let Val::Set { key, map, .. } = &on {
                    let (key, map) = (key.clone(), *map);
                    let v = self.unsigned(|s| s.typed(x, &key))?;
                    let mut at = Vec::new();
                    self.flatten(&v, &key, &mut at, line)?;
                    return Ok(Val::Bool(self.terms.get(map, &at)));
                }
                let v = self.unsigned(|s| s.expr(x))?;
                if let Val::Range(lo, hi, inclusive) = &on {
                    let above = self.binary("<=", (**lo).clone(), v.clone(), line)?;
                    let below = self.binary(if *inclusive { "<=" } else { "<" }, v, (**hi).clone(), line)?;
                    let (above, below) = (self.truth(above, line)?, self.truth(below, line)?);
                    return Ok(Val::Bool(self.terms.and(&[above, below])));
                }
                let hint = self.projected_column(&on, &v, line);
                let prev = hint.map(|h| self.reached.replace(h));
                let out = self.quantify(&on, false, line, &mut |s, e| s.equal(e, v.clone(), line));
                if let Some(prev) = prev {
                    self.reached = prev;
                }
                out
            }
            _ => refuse(line, format!("the method `{name}`")),
        }
    }

    /// When checking `derived.contains(&v)` where `derived` projects one tuple column of a `BTreeSet`,
    /// pins that scalar offset in `Reach` for existential witness search.
    fn projected_column(&mut self, domain: &Val, value: &Val, line: u32) -> Option<Reach> {
        let mut at = domain;
        let (mut field_name, mut pattern_parts) = (None, None);
        while let Val::Seq(seq) = at {
            match &**seq {
                Seq::Collected(inner) | Seq::Filter(inner, ..) => at = inner,
                Seq::Map(inner, Pattern::Tuple(parts), body, _) if field_name.is_none() => {
                    field_name = bare(body).map(str::to_owned);
                    pattern_parts = Some(parts);
                    at = inner;
                }
                _ => return None,
            }
        }
        let (name, parts) = (field_name?, pattern_parts?);
        let k = parts.iter().position(|p| matches!(p, Pattern::Bind(b) if b == &name))?;
        let Val::Set { key: Ty::Tuple(types), .. } = at else { return None };
        let ty = types.get(k)?;
        let offset = if k == 0 { 0 } else { scalars(self.world, &Ty::Tuple(types[..k].to_vec()))?.len() };
        let t = match (value, ty) {
            (Val::Int { t, .. }, Ty::Int(w, _)) if self.terms.width(*t) == *w => *t,
            (Val::Bool(t), Ty::Bool) => *t,
            (Val::Lit(n, _), Ty::Int(w, _)) => self.terms.bv(*w, *n as u64),
            _ => return None,
        };
        let _ = line;
        let mut reach = self.reached.clone().unwrap_or_else(|| self.reach(domain, None));
        reach.words.insert(t);
        reach.fixed.insert(offset, t);
        Some(reach)
    }

    /// `forall` or `exists` over a set, an array or a chain.
    pub fn over(&mut self, domain: Val, all: bool, pattern: &Pattern, body: &Expr, line: u32) -> Result<Val> {
        self.quantify_near(&domain, Some(body), all, line, &mut |s, e| {
            let mut bound = Vals::new();
            let fits = s.fits(pattern, &e, &mut bound, line)?;
            if s.terms.as_bool(fits) != Some(true) {
                return refuse(line, "a pattern here that not every element fits");
            }
            s.scopes.push(bound);
            let v = s.expr(body);
            s.scopes.pop();
            let v = v?;
            s.truth(v, line)
        })
    }

    /// Whether a quantifier speaks of an arbitrary element, rather than of those that are known.
    pub fn arbitrary(&self, all: bool) -> Option<bool> {
        self.positive.map(|positive| match self.reading {
            Reading::Claim(_) | Reading::Seen => all == positive,
            Reading::Assume(_) => all != positive,
        })
    }

    fn quantify(&mut self, domain: &Val, all: bool, line: u32, holds: &mut Holds<'_, 'w>) -> Result<Val> {
        self.quantify_near(domain, None, all, line, holds)
    }

    /// [`Eval::quantify`], where `body` may name members to look at.
    fn quantify_near(&mut self, domain: &Val, body: Option<&Expr>, all: bool, line: u32, holds: &mut Holds<'_, 'w>) -> Result<Val> {
        let generic = self.arbitrary(all);
        let reach_prev = (generic == Some(false) && matches!(self.reading, Reading::Seen) && self.reached.is_none()).then(|| {
            let reach = self.reach(domain, body);
            self.reached.replace(reach)
        });
        let hazy = self.hazy;
        let needed = self.needed;
        self.needed = false;
        let found = self.kept(domain, all, generic.unwrap_or(false), line);
        self.needed = needed;
        if let Some(prev) = reach_prev {
            self.reached = prev;
        }
        let found = found?;
        if generic.is_none() && !found.exact {
            let reach = self.reach(domain, body);
            let around = self.reached.replace(reach);
            let holds = std::cell::RefCell::new(holds);
            let mut any = |s: &mut Self| {
                let path = s.path.len();
                for e in s.kept(domain, all, true, line)?.all {
                    s.part(e, (all, false), path, *holds.borrow_mut())?;
                }
                Ok(())
            };
            let mut read = |s: &mut Self| s.quantify(domain, all, line, *holds.borrow_mut());
            let out = self.either(line, &mut any, &mut read);
            self.reached = around;
            return out;
        }
        let looked = !found.exact && generic == Some(false);
        self.hazy += usize::from(!found.exact);
        self.seeking += usize::from(looked);
        let (path, sure) = (self.path.len(), self.sure.len());
        let mut parts = Vec::new();
        for e in found.all {
            let t = self.part(e, (all, found.exact), path, holds)?;
            if found.exact {
                self.goes_on(all, t, self.hazy == hazy);
            }
            parts.push(t);
        }
        self.path.truncate(path);
        self.sure.truncate(sure);
        if looked && matches!(self.reading, Reading::Claim(_)) {
            let around = std::mem::replace(&mut self.probing, true);
            for e in self.kept(domain, all, true, line)?.all {
                self.part(e, (all, false), path, holds)?;
            }
            self.probing = around;
        } else if looked && matches!(self.reading, Reading::Seen) {
            for e in self.kept(domain, all, true, line)?.all {
                self.part(e, (all, false), path, holds)?;
            }
        }
        self.seeking -= usize::from(looked);
        Ok(Val::Bool(if all { self.terms.and(&parts) } else { self.terms.or(&parts) }))
    }

    /// The words that a proof may name in the elements of `domain`: those in scope, and the numbers in
    /// `body` and in what filters or maps `domain`.
    fn reach(&self, domain: &Val, body: Option<&Expr>) -> Reach {
        let mut out = Reach::default();
        let mut bodies: Vec<&Expr> = body.into_iter().collect();
        let mut work = vec![domain];
        while let Some(Val::Seq(seq)) = work.pop() {
            match &**seq {
                Seq::Filter(inner, _, body, _) | Seq::Map(inner, _, body, _) => {
                    bodies.push(body);
                    work.push(inner);
                }
                Seq::MapBy(inner, _) | Seq::Collected(inner) | Seq::Insert(inner, _) | Seq::Count(inner) => work.push(inner),
                Seq::Choice(_, a, b) => {
                    work.push(a);
                    work.push(b);
                }
            }
        }
        for body in bodies {
            visit(body, &mut |e| {
                if let ExprKind::Int(n, _) = &*e.kind {
                    out.numbers.insert(*n as u64);
                }
            });
        }
        let locals = self.me.into_iter().flat_map(|me| {
            self.state.slots[me]
                .locals
                .iter()
                .filter(|(n, _)| !n.starts_with("__") && !super::steps::witness::ghostly(n))
                .map(|(_, v)| v)
        });
        for v in self.scopes.iter().rev().flat_map(|scope| scope.values()).chain(locals) {
            match v {
                Val::Int { t, .. } => drop(out.words.insert(*t)),
                Val::Pid { set, index } => out.words.extend([*set, *index]),
                _ => {}
            }
        }
        out
    }

    /// The elements that `reach` can write for the scalars of a key, a few of them.
    fn within_reach(&mut self, reach: &Reach, key: &[Scalar], domains: Option<&[Option<(u64, u64)>]>) -> Vec<Vec<T>> {
        let mut out = vec![Vec::new()];
        for (part, scalar) in key.iter().enumerate() {
            let options: Vec<T> = match scalar {
                Scalar::Bool => vec![self.terms.bool(false), self.terms.bool(true)],
                Scalar::Bv(w) => {
                    if let Some((lo, _)) = domains.and_then(|d| d.get(part)).copied().flatten().filter(|(lo, hi)| hi - lo <= MANY) {
                        vec![self.terms.bv(*w, lo)]
                    } else if let Some(&t) = reach.fixed.get(&part).filter(|&&t| self.terms.width(t) == *w) {
                        vec![t]
                    } else {
                        let words: Vec<T> = reach.words.iter().copied().filter(|t| self.terms.width(*t) == *w).take(8).collect();
                        let numbers: BTreeSet<T> = reach.numbers.iter().take(4).map(|n| self.terms.bv(*w, *n)).collect();
                        words.into_iter().chain(numbers).collect()
                    }
                }
                Scalar::Int => Vec::new(),
            };
            out = out.iter().flat_map(|key: &Vec<T>| options.iter().map(move |o| [key.as_slice(), &[*o]].concat())).take(64).collect();
        }
        out
    }

    /// The outcome of a quantifier that a proof knows only in part, where nothing may err. It is either
    /// true or false, each with what that implies: what an assumption of it says, and one of the
    /// opposite. `any` evaluates a member as a run may, and only where that fails is kept.
    pub(super) fn either(&mut self, line: u32, any: &mut dyn FnMut(&mut Self) -> Result<()>, read: &mut dyn FnMut(&mut Self) -> Result<Val>) -> Result<Val> {
        if self.settling >= 2 {
            return refuse(line, "a set, or a count, that a proof knows only in part, where its value has to be exact");
        }
        self.drawn = true;
        let found = self.terms.fresh("found", Sort::Scalar(Scalar::Bool));
        let (lenient, positive, needed) = (self.lenient, self.positive, self.needed);
        (self.lenient, self.needed) = (false, false);
        self.settling += 1;
        self.seeking += 1;
        let ran = any(self);
        self.seeking -= 1;
        let reading = self.reading.clone();
        self.reading = Reading::Assume(match &reading {
            Reading::Claim(known) | Reading::Assume(known) => known.clone(),
            Reading::Seen => Vec::new(),
        });
        let kept = (self.sites.len(), self.risks.len(), self.spared.len());
        let sides = ran.and_then(|()| {
            for side in [true, false] {
                self.positive = Some(side);
                let v = read(self)?;
                let t = self.truth(v, line)?;
                let fact = if side { self.terms.implies(found, t) } else { self.terms.implies(t, found) };
                self.facts.push(fact);
            }
            Ok(())
        });
        self.settling -= 1;
        self.sites.truncate(kept.0);
        self.risks.truncate(kept.1);
        self.spared.truncate(kept.2);
        (self.reading, self.lenient, self.positive, self.needed) = (reading, lenient, positive, needed);
        self.hazy += 1;
        sides?;
        Ok(Val::Bool(found))
    }

    /// The elements of what a quantifier goes through, whose filters err on its safe side.
    fn kept(&mut self, domain: &Val, all: bool, generic: bool, line: u32) -> Result<Elements> {
        let positive = self.positive;
        self.positive = positive.map(|p| p != all);
        let found = self.elements(domain, generic, line);
        self.positive = positive;
        found
    }

    /// What a quantifier says of one element. Computing the element fails only in a run that gets to
    /// it, past what `path` has gathered since the quantifier began.
    fn part(&mut self, e: Element, (all, whole): (bool, bool), path: usize, holds: &mut Holds<'_, 'w>) -> Result<T> {
        let mut over = Vec::new();
        for mut site in e.fails {
            let mut when = self.path[path..].to_vec();
            when.push(site.when);
            site.when = self.terms.and(&when);
            site.reached = match () {
                () if self.path.len() > self.sure.len() || !whole && !(all && self.needed) => Reached::Maybe,
                () if !whole => site.reached.max(Reached::IfTrue),
                () => site.reached,
            };
            match (self.lenient && site.kind == Kind::Overflow, self.positive) {
                (true, Some(_)) => over.push(site),
                _ => self.sites.push(site),
            }
        }
        let t = self.through(all, whole, |s| s.under(e.there, e.exact, |s| holds(s, e.value)))?;
        let t = if all { self.terms.implies(e.there, t) } else { self.terms.and(&[e.there, t]) };
        let mut any: Vec<T> = over.iter().map(|s| s.when).collect();
        self.spared.extend(over);
        if self.positive == Some(true) {
            any.push(t);
            return Ok(self.terms.or(&any));
        }
        let any = self.terms.or(&any);
        let fine = self.terms.not(any);
        Ok(self.terms.and(&[t, fine]))
    }

    /// Computes a part of `e`, and keeps where that fails with it.
    fn computed<X>(&mut self, e: &mut Element, run: impl FnOnce(&mut Self) -> Result<X>) -> Result<X> {
        let (from, hazy) = (self.sites.len(), self.hazy);
        let out = self.under(e.there, e.exact, run);
        e.exact &= self.hazy == hazy;
        e.fails.extend(self.sites.drain(from..));
        out
    }

    fn elements(&mut self, of: &Val, generic: bool, line: u32) -> Result<Elements> {
        let yes = self.terms.bool(true);
        match of {
            Val::Array(parts) => Ok(Elements { all: parts.iter().map(|p| Element { there: yes, value: p.clone(), fails: Vec::new(), exact: true }).collect(), exact: true }),
            Val::Range(lo, hi, inclusive) => {
                let (ty, lo, hi) = self.range((**lo).clone(), (**hi).clone(), line)?;
                let Ty::Int(w, signed) = ty else { unreachable!() };
                if let (Some(a), Some(b)) = (self.constant(lo, signed), self.constant(hi, signed)) {
                    let b = b + i128::from(*inclusive);
                    if b - a <= 256 {
                        let need = unwritten(of).then(|| span(of));
                        let value = |s: &mut Self, n: i128| need.map_or_else(|| Val::Int { signed, t: s.terms.bv(w, n as u64) }, |need| Val::Lit(n, need));
                        let all = (a..b).map(|n| Element { there: yes, value: value(self, n), fails: Vec::new(), exact: true }).collect();
                        return Ok(Elements { all, exact: true });
                    }
                }
                refuse(line, "a chain over a range whose bounds are not literal")
            }
            Val::Set { name, key, map } => self.members(name, key, *map, generic, line),
            Val::Opaque(what) => refuse(line, what.clone()),
            Val::Seq(seq) => match &**seq {
                Seq::Collected(inner) => self.elements(inner, generic, line),
                Seq::Insert(inner, item) => {
                    let mut found = self.elements(inner, generic, line)?;
                    found.all.push(Element { there: yes, value: item.clone(), fails: Vec::new(), exact: true });
                    Ok(found)
                }
                Seq::Choice(c, a, b) => {
                    let c = *c;
                    let nc = self.terms.not(c);
                    let mut fa = self.under(c, true, |s| s.elements(a, generic, line))?;
                    let mut fb = self.under(nc, true, |s| s.elements(b, generic, line))?;
                    for e in &mut fa.all {
                        e.there = self.terms.and(&[c, e.there]);
                    }
                    for e in &mut fb.all {
                        e.there = self.terms.and(&[nc, e.there]);
                    }
                    fa.all.append(&mut fb.all);
                    Ok(Elements { all: fa.all, exact: fa.exact && fb.exact })
                }
                Seq::Filter(inner, pattern, body, captured) => {
                    let mut found = self.elements(inner, generic, line)?;
                    for e in &mut found.all {
                        let mut bound = Vals::new();
                        self.fits(pattern, &e.value, &mut bound, line)?;
                        let v = self.computed(e, |s| {
                            s.inside(captured, bound, |s| {
                                let v = s.expr(body)?;
                                s.truth(v, line)
                            })
                        })?;
                        e.there = self.terms.and(&[e.there, v]);
                    }
                    Ok(found)
                }
                Seq::Map(inner, pattern, body, captured) => {
                    let mut found = self.elements(inner, generic, line)?;
                    for e in &mut found.all {
                        let mut bound = Vals::new();
                        self.fits(pattern, &e.value, &mut bound, line)?;
                        e.value = self.computed(e, |s| s.inside(captured, bound, |s| s.unsigned(|s| s.expr(body))))?;
                    }
                    Ok(found)
                }
                Seq::MapBy(inner, function) => {
                    let mut found = self.elements(inner, generic, line)?;
                    for e in &mut found.all {
                        let arg = Expr { line, kind: Box::new(ExprKind::Name("__element".into())) };
                        let call = Expr { line, kind: Box::new(ExprKind::Call(function.clone(), vec![arg])) };
                        let value = e.value.clone();
                        e.value = self.computed(e, |s| s.unsigned(|s| s.bind("__element", value, &call)))?;
                    }
                    Ok(found)
                }
                Seq::Count(_) => refuse(line, "a count here"),
            },
            _ => refuse(line, "a chain over this value"),
        }
    }

    fn members(&mut self, name: &str, key: &Ty, map: T, generic: bool, line: u32) -> Result<Elements> {
        let world = self.world;
        let domains = world.sets.domains.get(name);
        let before = self.partial;
        self.partial |= !generic && !matches!(self.reading, Reading::Assume(_));
        let mut keys = if generic {
            vec![self.arbitrary_key(key, name, line)?]
        } else {
            let mut keys = self.known.at(name);
            if let (Some(reach), Some(key)) = (self.reached.clone(), scalars(world, key)) {
                keys.extend(self.within_reach(&reach, &key, domains.map(Vec::as_slice)));
                let mut seen = BTreeSet::new();
                keys.retain(|k| seen.insert(k.clone()));
            }
            keys
        };
        let mut exact = false;
        if let Some(domains) = domains.filter(|d| keys.first().is_none_or(|k| k.len() == d.len())) {
            exact = domains.iter().all(|d| d.is_some_and(|(lo, hi)| hi - lo <= MANY));
            if exact {
                self.partial = before;
                let blank = self.arbitrary_key(key, name, line)?;
                keys = vec![blank];
            }
            for (part, range) in domains.iter().enumerate() {
                let Some((lo, hi)) = range.filter(|(lo, hi)| hi - lo <= MANY) else { continue };
                let mut spread = BTreeSet::new();
                for key in keys {
                    let w = self.terms.width(key[part]);
                    for n in lo..hi {
                        let mut key = key.clone();
                        key[part] = self.terms.bv(w, n);
                        spread.insert(key);
                    }
                }
                keys = spread.into_iter().collect();
            }
            let terms = &self.terms;
            keys.sort_by_key(|key| key.iter().map(|t| terms.as_bv(*t)).collect::<Vec<_>>());
        }
        let mut all = Vec::new();
        for at in keys {
            let there = self.terms.get(map, &at);
            if self.terms.as_bool(there) == Some(false) {
                continue;
            }
            let whole = self.canonical(&at, key, line)?;
            let v = self.unflatten(key, &mut at.iter().copied(), line)?;
            all.push(Element { there: self.terms.and(&[there, whole]), value: v, fails: Vec::new(), exact: true });
        }
        Ok(Elements { all, exact })
    }

    /// How many elements there are: a number where the candidates are finitely many, and otherwise
    /// something that [`Eval::counted`] can compare with zero or one.
    fn count(&mut self, of: Val, line: u32) -> Result<Val> {
        if let Some(there) = self.candidates(&of, line)? {
            return Ok(self.sum(&there));
        }
        Ok(Val::Seq(Arc::new(Seq::Count(of))))
    }

    /// Whether `v` filters a range with an end that is not known.
    fn open(&self, v: &Val) -> bool {
        let Val::Seq(seq) = v else { return false };
        let Seq::Filter(Val::Range(lo, hi, _), ..) = &**seq else { return false };
        [lo, hi].iter().any(|end| matches!(&***end, Val::Int { t, .. } if self.terms.as_bv(*t).is_none()))
    }

    /// The number that `v` is, if it is a count: the word in which the steps keep it.
    pub fn number(&mut self, v: Val, line: u32) -> Result<Val> {
        let Val::Seq(seq) = &v else { return Ok(v) };
        let Seq::Count(of) = &**seq else { return Ok(v) };
        if !self.stated && self.gathers(of).is_some() {
            return self.size(&v, line);
        }
        let unknown = "a count of unknown candidates compared with something other than zero or one";
        let Val::Seq(seq) = of else { return refuse(line, unknown) };
        let Seq::Filter(Val::Range(lo, hi, false), pattern, body, captured) = &**seq else { return refuse(line, unknown) };
        if captured.in_function != 0 || captured.told(body) {
            return refuse(line, unknown);
        }
        let (_, lo, hi) = self.range((**lo).clone(), (**hi).clone(), line)?;
        let key = filter_key(pattern, body);
        let world = self.world;
        let same = |set: usize| (world.procs[set].lo, world.procs[set].hi) == (lo, hi);
        let kept = world.counted.iter().find(|k| k.filter == key && same(k.set));
        match kept.and_then(|k| self.state.globals.get(&k.word)) {
            Some(n) => Ok(n.clone()),
            None => refuse(line, world.uncounted.get(&key).map_or(unknown, String::as_str)),
        }
    }

    /// The set whose elements the chain `v` counts, each at most once.
    fn gathers<'v>(&self, v: &'v Val) -> Option<&'v Ty> {
        match v {
            Val::Set { key, .. } => Some(key),
            Val::Seq(seq) => match &**seq {
                Seq::Filter(inner, ..) => self.gathers(inner),
                _ => None,
            },
            _ => None,
        }
    }

    /// The count `v` in a step, where a proof knows only some of the elements: a number that is 0, or
    /// at most 1, just when that many elements are possible, and no more than the values of a key.
    fn size(&mut self, v: &Val, line: u32) -> Result<Val> {
        let n = self.terms.fresh("count", Sort::Scalar(Scalar::Bv(64)));
        for most in [0, 1] {
            let few = self.unsigned(|s| s.counted("<=", v.clone(), Val::lit(most), line))?;
            let few = self.truth(few, line)?;
            let bound = self.terms.bv(64, most as u64);
            let below = self.terms.cmp("bvule", n, bound);
            let same = self.terms.eq(few, below);
            self.facts.push(same);
        }
        let Val::Seq(seq) = v else { unreachable!() };
        let Seq::Count(of) = &**seq else { unreachable!() };
        let bits: u32 = match self.gathers(of).and_then(|key| scalars(self.world, key)) {
            Some(all) => all.iter().map(|s| if let Scalar::Bv(w) = s { *w } else { 1 }).sum(),
            None => 64,
        };
        if bits < 63 {
            let bound = self.terms.bv(64, 1 << bits);
            let fits = self.terms.cmp("bvule", n, bound);
            self.facts.push(fits);
        }
        self.drawn = true;
        Ok(Val::Int { signed: false, t: n })
    }

    /// The number of true conditions, as a `usize`.
    pub fn sum(&mut self, of: &[T]) -> Val {
        let w = if of.len() < 256 { 8 } else { 64 };
        let (one, zero) = (self.terms.bv(w, 1), self.terms.bv(w, 0));
        let mut sum = zero;
        for t in of {
            let bit = self.terms.ite(*t, one, zero);
            sum = self.terms.bin("bvadd", sum, bit);
        }
        Val::Int { signed: false, t: self.terms.resize(sum, 64, false) }
    }

    /// The sum of a chain with finitely many known candidates.
    fn added(&mut self, of: &Val, ty: &Ty, line: u32) -> Result<Val> {
        let Ty::Int(w, signed) = *ty else { return refuse(line, "a sum of something other than integers") };
        let positive = self.positive.take();
        let found = self.elements(of, false, line);
        self.positive = positive;
        let found = found?;
        if !found.exact {
            return refuse(line, "a sum over candidates that are not known");
        }
        let zero = self.terms.bv(w, 0);
        let mut sum = Val::Int { signed, t: zero };
        for Element { there, value, fails, .. } in found.all {
            self.sites.extend(fails);
            let Val::Int { t, .. } = self.coerce(value, ty, line)? else { return refuse(line, "a sum of something other than integers") };
            let t = self.terms.ite(there, t, zero);
            sum = self.binary("+", sum, Val::Int { signed, t }, line)?;
        }
        Ok(sum)
    }

    /// The conditions for each of finitely many candidates to be in a chain, if it has no others.
    fn candidates(&mut self, of: &Val, line: u32) -> Result<Option<Vec<T>>> {
        let distinct = |v: &Val| !matches!(v, Val::Seq(s) if matches!(&**s, Seq::Collected(_)));
        if let Val::Seq(seq) = of {
            if let Seq::Filter(set @ Val::Set { name, key, map }, pattern, body, captured) = &**seq {
                if let Some(keys) = self.pinned(name, key, pattern, body, captured, line)? {
                    let mut out = Vec::new();
                    for at in keys {
                        let v = self.unflatten(key, &mut at.iter().copied(), line)?;
                        let mut bound = Vals::new();
                        self.fits(pattern, &v, &mut bound, line)?;
                        let positive = self.positive.take();
                        let there = self.terms.get(*map, &at);
                        let kept = self.under(there, true, |s| {
                            s.inside(captured, bound, |s| {
                                let v = s.expr(body)?;
                                s.truth(v, line)
                            })
                        });
                        self.positive = positive;
                        out.push(self.terms.and(&[there, kept?]));
                    }
                    return Ok(Some(out));
                }
                let _ = set;
            }
        }
        if !distinct(of) || !self.finite(of) {
            return Ok(None);
        }
        let positive = self.positive.take();
        let found = self.elements(of, false, line);
        self.positive = positive;
        let found = found?;
        if !found.exact {
            return Ok(None);
        }
        let mut out = Vec::new();
        for e in found.all {
            self.sites.extend(e.fails);
            out.push(e.there);
        }
        Ok(Some(out))
    }

    fn finite(&self, of: &Val) -> bool {
        match of {
            Val::Array(_) => true,
            Val::Range(lo, hi, _) => {
                let known = |v: &Val| match v {
                    Val::Lit(..) => true,
                    Val::Int { t, .. } => self.terms.as_bv(*t).is_some(),
                    _ => false,
                };
                known(lo) && known(hi)
            }
            Val::Set { name, .. } => self.world.sets.domains.get(name).is_some_and(|d| d.iter().all(Option::is_some)),
            Val::Seq(seq) => match &**seq {
                Seq::Filter(inner, ..) => self.finite(inner),
                _ => false,
            },
            _ => false,
        }
    }

    /// The only keys that a filter over a set can keep, where its equations and the set's domains
    /// leave finitely many.
    fn pinned(&mut self, name: &str, key: &Ty, pattern: &Pattern, body: &Expr, captured: &Captured, line: u32) -> Result<Option<Vec<Vec<T>>>> {
        let world = self.world;
        let (Ty::Tuple(types), Pattern::Tuple(parts)) = (key, pattern) else { return Ok(None) };
        let mut binders = BTreeSet::new();
        names(pattern, &mut |n| {
            binders.insert(n.to_owned());
        });
        let mut facts = Vec::new();
        conjuncts(body, &mut facts);
        let domains = world.sets.domains.get(name).filter(|d| d.len() == types.len());
        let mut keys = vec![Vec::new()];
        for (k, (ty, part)) in types.iter().zip(parts).enumerate() {
            let fixed = facts.iter().find_map(|f| {
                let (ExprKind::Binary(op, a, b), Pattern::Bind(binder)) = (&*f.kind, part) else { return None };
                let other = [(a, b), (b, a)].into_iter().find(|(x, _)| bare(x) == Some(binder.as_str())).map(|(_, y)| y)?;
                let mut free = true;
                visit(other, &mut |e| free &= !matches!(&*e.kind, ExprKind::Name(n) if binders.contains(n)));
                (op == "==" && free).then_some(other)
            });
            let options: Vec<Vec<T>> = if let Some(e) = fixed {
                let v = self.inside(captured, Vals::new(), |s| s.typed(e, ty))?;
                let mut at = Vec::new();
                self.flatten(&v, ty, &mut at, line)?;
                vec![at]
            } else if let (Some((lo, hi)), Ty::Int(w, _)) = (domains.and_then(|d| d[k]).filter(|(lo, hi)| hi - lo <= MANY), ty) {
                (lo..hi).map(|n| vec![self.terms.bv(*w, n)]).collect()
            } else {
                return Ok(None);
            };
            keys = keys.iter().flat_map(|key| options.iter().map(move |o| [key.as_slice(), o].concat())).collect();
        }
        Ok(Some(keys))
    }

    /// Compares a count of unknown candidates with zero or one.
    pub fn counted(&mut self, op: &str, a: Val, b: Val, line: u32) -> Result<Val> {
        let left = matches!(a, Val::Seq(_));
        let (of, bound) = if left { (&a, &b) } else { (&b, &a) };
        let Val::Seq(seq) = of else { unreachable!() };
        let Seq::Count(of) = &**seq else { return refuse(line, format!("`{op}` on a chain")) };
        let n = match bound {
            Val::Lit(n, _) => Some(*n),
            Val::Int { t, .. } => self.terms.as_bv(*t).map(i128::from),
            _ => None,
        };
        let told = few(if left { op } else { mirrored(op) }, n).filter(|_| !self.open(of));
        let Some((most, negated)) = told else {
            let (a, b) = (self.number(a.clone(), line)?, self.number(b.clone(), line)?);
            return self.binary(op, a, b, line);
        };
        if negated {
            self.positive = self.positive.map(|p| !p);
        }
        let no = self.terms.bool(false);
        let out = if most == 0 {
            self.quantify(of, true, line, &mut |_, _| Ok(no))
        } else {
            self.quantify(of, true, line, &mut |s, x| {
                let v = s.quantify(of, true, line, &mut |s, y| s.equal(x.clone(), y, line))?;
                s.truth(v, line)
            })
        };
        if negated {
            self.positive = self.positive.map(|p| !p);
        }
        let v = out?;
        let t = self.truth(v, line)?;
        Ok(Val::Bool(if negated { self.terms.not(t) } else { t }))
    }
}
