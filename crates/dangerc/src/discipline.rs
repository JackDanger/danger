//! The lock discipline of a model of a host process: what a `shared` lock says beyond its level, and
//! `danger locks`, which ties the discipline to a C++ build.
//!
//! - `shared parts: [Mutex<T>; N] level 4 ascending = ..;` lets a thread hold several elements of
//!   one array at once, taken in ascending index order. Without `ascending`, a leveled array is held
//!   one element at a time, as two locks of one level are.
//! - `shared lanes: Semaphore level 3 = 16;` is a count of free units under a lock. `acquire lanes
//!   { .. }` (or `acquire lanes(K) { .. }`) waits for K units, holds them for the block and gives them
//!   back. The wait is a leveled acquisition: legal under locks of higher levels only.
//! - `effect put(..) by S3.put blocking;` says the host's call may take unbounded time. No leveled
//!   lock or semaphore is held across it, unless the lock lists it:
//!   `shared merge: Mutex<()> level 9 held across put "a merge uploads its part under it" = ();`.
//! - `#[host("partition->mutex")]` names the C++ object a lock stands for, in the header that
//!   `danger locks --header` writes.
//!
//! `sema` checks these rules at compile time. The order of every acquisition is then a strictly
//! decreasing key `(level, -index)` along each thread's held set, so no set of threads waits for one
//! another, for any number of threads, elements or units (the argument is in `docs/syntax-v3.md`,
//! S6). `danger locks FILE.dg --trace T.jsonl` holds what a host build did against the same rules.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

use crate::ast::{Program, Rhs, Shared, SharedKind, Stmt, StmtKind, Tokens};
use crate::diag::{Error, Result};
use crate::lexer::{render, Kind, Token};
use crate::sugar::toks;

/// The guard of the lock that takes a semaphore's units, and of the one that gives them back.
pub const ACQUIRE: &str = "__dg_acquire_";
pub const RELEASE: &str = "__dg_release_";
/// The local that holds how many units an `acquire` takes.
const UNITS: &str = "__dg_units_";
/// The local that says whether the process holds the units of that `acquire`: true from the step
/// that takes them to the step that gives them back. [`conservation`] counts them.
const HOLDS: &str = "__dg_holds_";

/// `held across E, .. "WHY"`: the blocking effects a lock may be held across, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Across {
    pub effects: Vec<String>,
    pub reason: String,
    pub line: u32,
}

/// What one `shared` declaration says after its level.
#[derive(Debug, Default)]
pub struct Rules {
    ascending: bool,
    across: Option<Across>,
    semaphore: bool,
    /// `gated by CV`: every release of the lock notifies the condition variable `CV` after it.
    gated: Option<String>,
    pub host: Option<Host>,
}

/// `#[host("NAME")]`, or `#[host(class = "C", name = "M")]`: the C++ object a lock stands for. A
/// lock with a class is the member `M` of `C` (by default the lock's own name), `C::M` in a trace,
/// and the header orders it against the other members of `C` by their own names, and against
/// those of other classes by qualified names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Host {
    pub name: String,
    pub class: Option<String>,
}

impl Rules {
    /// The words between `level N` and `=`.
    pub fn read(tokens: &[Token], line: u32) -> Result<Rules> {
        let bad = || {
            Error::at(line, "after its level a lock takes `ascending` (an array whose elements nest in ascending index order), `gated by CV` (each release notifies the condition variable CV) or `held across EFFECT, .. \"WHY\"` (the blocking effects it may be held across)")
        };
        let mut rules = Rules::default();
        let mut i = 0;
        while i < tokens.len() {
            if tokens[i].is("ascending") && !rules.ascending {
                rules.ascending = true;
                i += 1;
            } else if tokens[i].is("gated") && rules.gated.is_none() {
                let Some(cv) = tokens.get(i + 2).filter(|t| t.is_ident() && tokens[i + 1].is("by")) else {
                    return Err(Error::at(line, "`gated by CV` names the condition variable that each release of the lock notifies: `gated by partition_free`"));
                };
                rules.gated = Some(cv.text.clone());
                i += 3;
            } else if tokens[i].is("held") && tokens.get(i + 1).is_some_and(|t| t.is("across")) && rules.across.is_none() {
                i += 2;
                let mut effects = Vec::new();
                loop {
                    let Some(name) = tokens.get(i).filter(|t| t.is_ident()) else { return Err(bad()) };
                    effects.push(name.text.clone());
                    i += 1;
                    if !tokens.get(i).is_some_and(|t| t.is(",")) {
                        break;
                    }
                    i += 1;
                }
                let reason = tokens.get(i).filter(|t| t.kind == Kind::Literal && t.text.starts_with('"')).ok_or_else(|| {
                    Error::at(line, "`held across` ends with a string that says why the lock is held across those effects: `held across put \"a merge uploads under it\"`")
                })?;
                let reason = reason.text.trim_matches('"').to_string();
                if reason.trim().is_empty() {
                    return Err(Error::at(line, "the reason after `held across` is empty: say why the lock is held across those effects"));
                }
                rules.across = Some(Across { effects, reason, line });
                i += 1;
            } else {
                return Err(bad());
            }
        }
        Ok(rules)
    }

    /// Whether the type is `Semaphore`, which notes it.
    pub fn semaphore(&mut self, ty: &[Token]) -> bool {
        self.semaphore = matches!(ty, [t] if t.is("Semaphore"));
        self.semaphore
    }
}

/// `#[host("NAME")]` or `#[host(class = "C"[, name = "M"])]`: the C++ name of a lock. `Some(Err)` is
/// a `#[host(..)]` written wrong.
pub fn host_attribute(group: &[Token]) -> Option<std::result::Result<Host, String>> {
    let [hash, open, word, l, inner @ .., r, close] = group else { return None };
    if !(hash.is("#") && open.is("[") && word.is("host") && l.is("(") && r.is(")") && close.is("]")) {
        return None;
    }
    let string = |t: &Token| t.text.starts_with('"').then(|| t.text.trim_matches('"').to_string());
    if let [name] = inner {
        return Some(string(name).map(|name| Host { name, class: None }).ok_or_else(|| "`#[host(\"NAME\")]` names the C++ object in a string".to_string()));
    }
    let (mut class, mut member) = (None, None);
    for part in crate::sugar::split_top(inner, ",") {
        match part.as_slice() {
            [key, eq, value] if eq.is("=") && key.is("class") && string(value).is_some() => class = string(value),
            [key, eq, value] if eq.is("=") && key.is("name") && string(value).is_some() => member = string(value),
            _ => return Some(Err("a lock's host is `#[host(\"NAME\")]` or `#[host(class = \"CLASS\", name = \"MEMBER\")]`".to_string())),
        }
    }
    let Some(class) = class else { return Some(Err("`#[host(name = ..)]` needs its `class = \"CLASS\"`: or write `#[host(\"NAME\")]`".to_string())) };
    Some(Ok(Host { name: member.unwrap_or_default(), class: Some(class) }))
}

/// The discipline of every lock of a program.
#[derive(Debug, Clone, Default)]
pub struct Discipline {
    /// The arrays of locks whose elements nest in ascending index order.
    pub ascending: BTreeSet<String>,
    /// The locks that may be held across some blocking effects.
    pub across: BTreeMap<String, Across>,
    /// Each `Semaphore`, with its capacity.
    pub semaphores: BTreeMap<String, Tokens>,
    /// The C++ name of a lock, where it is not the lock's own.
    pub host: BTreeMap<String, String>,
    /// The C++ class and member of a lock that `#[host(class = ..)]` names.
    pub class: BTreeMap<String, (String, String)>,
    /// `gated by CV`: the condition variable each release of the lock notifies.
    pub gated: BTreeMap<String, String>,
    /// Each `CV_lost_wakeup` that says too little to be settled (src/parser/wakeups.rs).
    pub unheard: Vec<Unheard>,
}

/// A claim that holds in every run although a wakeup may be lost, so neither a search nor a proof settles it.
#[derive(Debug, Clone)]
pub struct Unheard {
    pub claim: String,
    pub why: String,
    /// What to do about it.
    pub next: String,
}

impl Discipline {
    pub fn declare(&mut self, shared: &Shared, rules: Rules) -> Result<()> {
        let name = &shared.name;
        let array = matches!(shared.kind, SharedKind::Mutex { len: Some(_), .. });
        if rules.ascending {
            if !array || rules.semaphore {
                return Err(Error::at(shared.line, format!("`{name}`: only an array of locks is `ascending`")));
            }
            if shared.level.is_none() {
                return Err(Error::at(shared.line, format!("`{name}`: `ascending` orders the elements within a level: give the array a level first")));
            }
            self.ascending.insert(name.clone());
        }
        if let Some(cv) = rules.gated {
            if rules.semaphore || !matches!(shared.kind, SharedKind::Mutex { .. }) {
                return Err(Error::at(shared.line, format!("`{name}`: only a `Mutex` or an array of them is `gated by` a condition variable")));
            }
            self.gated.insert(name.clone(), cv);
        }
        if let Some(across) = rules.across {
            if shared.level.is_none() {
                return Err(Error::at(shared.line, format!("`{name}` has no level, so no rule keeps it from being held across a blocking effect: `held across` needs a level")));
            }
            self.across.insert(name.clone(), across);
        }
        if rules.semaphore {
            if shared.init.is_empty() {
                return Err(Error::at(shared.line, format!("`{name}`: a `Semaphore` starts with its capacity: `= 16;`")));
            }
            if let Some(cap) = literal(&shared.init) {
                if cap == 0 {
                    return Err(Error::at(shared.line, format!("`{name}`: a `Semaphore` of no units can never be acquired")));
                }
            }
            self.semaphores.insert(name.clone(), shared.init.clone());
        }
        if let Some(host) = rules.host {
            match host.class {
                Some(class) => {
                    let member = if host.name.is_empty() { name.clone() } else { host.name };
                    self.host.insert(name.clone(), format!("{class}::{member}"));
                    self.class.insert(name.clone(), (class, member));
                }
                None => {
                    self.host.insert(name.clone(), host.name);
                }
            }
        }
        Ok(())
    }

    /// Whether `lock` may be held across the blocking effect `effect`.
    pub fn held_across(&self, lock: &str, effect: &str) -> bool {
        self.across.get(lock).is_some_and(|a| a.effects.iter().any(|e| e == effect))
    }
}

/// The value of an integer literal, or of one in parentheses.
pub fn literal(tokens: &[Token]) -> Option<u64> {
    match tokens {
        [t] if t.kind == Kind::Literal => {
            let digits: String = t.text.chars().take_while(|c| c.is_ascii_digit() || *c == '_').filter(|c| *c != '_').collect();
            digits.parse().ok()
        }
        [open, inner @ .., close] if open.is("(") && close.is(")") => literal(inner),
        _ => None,
    }
}

fn plain(line: u32, source: &str, kind: StmtKind) -> Stmt {
    Stmt { line, source: source.into(), kind }
}

/// `acquire POOL(UNITS) { BODY }` as the statements the rest of the compiler knows: a lock that waits
/// until the units are free and takes them, the body, and a lock that gives them back. `sema` knows
/// the pair by its guards' names.
///
/// `taken`: a timed acquire took the units already, in the step that set this local of it to `true`, so
/// the first lock only marks where they are held, and the release clears the local in the step that
/// gives the units back: the local says when the units are out, which [`conservation`] counts.
/// `hook`: the function that wakes the semaphore's timed acquirers, called at the release.
pub fn acquire(pool: &str, units: Tokens, body: Vec<Stmt>, n: usize, line: u32, taken: Option<&str>, hook: Option<&str>) -> Result<Vec<Stmt>> {
    if units.is_empty() {
        return Err(Error::at(line, format!("`acquire {pool}()` takes no units: write `acquire {pool} {{ .. }}` for one")));
    }
    let (take, give, count, holds) = (format!("{ACQUIRE}{n}"), format!("{RELEASE}{n}"), format!("{UNITS}{n}"), format!("{HOLDS}{n}"));
    // Units of literals and names alone (a param, or a local, which no other thread writes) are the
    // same when the lock takes them as at the `let`: the lock reads them as they are written, so that
    // a proof knows them there without a fact about the local.
    let plain_units = units.iter().all(|t| t.kind == Kind::Literal || (t.is_ident() && !matches!(t.text.as_str(), "load" | "fetch" | "cas" | "swap")) || matches!(t.text.as_str(), "(" | ")" | "+" | "-"));
    let mut cast = toks("(", line);
    cast.extend(units);
    cast.extend(toks(") as u64", line));
    let amount = if plain_units { render(&cast) } else { count.clone() };
    let count_let = plain(line, "", StmtKind::Let { name: count.clone(), ty: Some(toks("u64", line)), mutable: false, aux: false, rhs: Rhs::Expr(cast) });
    let rust = |text: &str| plain(line, "", StmtKind::Rust(toks(text, line)));
    let positive = rust(&format!("assert!({count} > 0, \"`acquire {pool}` takes no units\");"));
    let holds_let = plain(line, "", StmtKind::Let { name: holds.clone(), ty: Some(toks("bool", line)), mutable: true, aux: false, rhs: Rhs::Expr(toks("false", line)) });
    let (until, took) = if taken.is_some() { ("true".to_string(), vec![rust(&format!("{holds} = true;"))]) } else { (format!("*{take} >= ({amount})"), vec![rust(&format!("*{take} -= {amount}; {holds} = true;"))]) };
    let taking = plain(line, &format!("acquire {pool}"), StmtKind::Lock { guard: take.clone(), lock: pool.into(), index: None, until: Some(toks(&until, line)), body: took });
    let out = taken.map(|flag| format!(" {flag} = false;")).unwrap_or_default();
    let mut back = vec![rust(&format!("*{give} += {amount}; {holds} = false;{out}"))];
    if let Some(hook) = hook {
        back.push(plain(line, "", StmtKind::Lock { guard: "__h".into(), lock: "__host".into(), index: None, until: None, body: vec![rust(&format!("{hook}(&mut *__h);"))] }));
    }
    let given = plain(line, &format!("release {pool}"), StmtKind::Lock { guard: give.clone(), lock: pool.into(), index: None, until: None, body: back });
    Ok(vec![count_let, positive, holds_let, plain(line, "", StmtKind::Block(vec![taking, plain(line, "", StmtKind::Block(body)), given]))])
}

/// The pool and the units of a block that `acquire` wrote, with its body.
pub fn acquired(body: &[Stmt]) -> Option<(&str, &str, &[Stmt])> {
    let [Stmt { kind: StmtKind::Lock { guard, lock, until: Some(_), .. }, .. }, Stmt { kind: StmtKind::Block(held), .. }, Stmt { kind: StmtKind::Lock { guard: back, .. }, .. }] = body else { return None };
    let n = guard.strip_prefix(ACQUIRE)?;
    (back.strip_prefix(RELEASE) == Some(n)).then_some((lock.as_str(), n, held.as_slice()))
}

/// The local of a timed acquire that its release clears (see [`acquire`]), read from the release.
fn taken_flag(inner: &[Stmt]) -> Option<String> {
    let Some(Stmt { kind: StmtKind::Lock { body, .. }, .. }) = inner.last() else { return None };
    body.iter().find_map(|s| match &s.kind {
        StmtKind::Rust(t) => t.windows(3).find(|w| w[0].text.starts_with("__ta") && w[1].is("=") && w[2].is("false")).map(|w| w[0].text.clone()),
        _ => None,
    })
}

/// Each `acquire` of a semaphore in `body` and in the blocks inside it: its number, its units, and
/// the local of a timed acquire that says when the units are out.
fn sites<'b>(body: &'b [Stmt], pool: &str, out: &mut Vec<(String, &'b Tokens, Option<String>)>) {
    for s in body {
        if let StmtKind::Block(inner) = &s.kind {
            if let Some((taken, n, hold)) = acquired(inner) {
                if taken == pool {
                    let units = body.iter().find_map(|u| match &u.kind {
                        StmtKind::Let { name, rhs: Rhs::Expr(e), .. } if *name == units_local(n) => Some(e),
                        _ => None,
                    });
                    if let Some(units) = units {
                        out.push((n.to_owned(), units, taken_flag(inner)));
                    }
                }
                sites(hold, pool, out);
                continue;
            }
        }
        for child in s.children() {
            sites(child, pool, out);
        }
    }
}

/// Whether `tokens` name nothing but literals and params: a value the same in every state.
fn constant(program: &Program, tokens: &[Token]) -> bool {
    const TYPES: [&str; 6] = ["u8", "u16", "u32", "u64", "usize", "as"];
    tokens.iter().all(|t| !t.is_ident() || TYPES.contains(&t.text.as_str()) || program.params.iter().any(|p| p.name == t.text))
}

/// `lemma POOL_conserved`, for each semaphore whose every `acquire` takes a constant number of units:
/// the free units and those that each process holds make the capacity. `acquire` takes and gives back
/// its units in the steps that set and clear its `__dg_holds_` local, and nothing else writes the
/// semaphore (sema), so the lemma is inductive, and `danger prove` proves `*POOL <= CAP` from it for
/// every number of processes. The rank argument of S6 (`proofs/src/LockRanks.antt`,
/// `short_means_held`) rests on the same sum.
pub fn conservation(program: &Program) -> Vec<crate::ast::Invariant> {
    let mut out = Vec::new();
    for (pool, capacity) in &program.discipline.semaphores {
        let name = format!("{pool}_conserved");
        let taken = program.invariants.iter().chain(&program.lemmas).any(|c| c.name == name);
        // A timed acquire takes its units in its wait, before the lock that sets `__dg_holds_`: its
        // own local, set in the wait's step and cleared in the release's, counts them (see [`acquire`]).
        if taken || !constant(program, capacity) {
            continue;
        }
        let line = program.shared.iter().find(|s| &s.name == pool).map_or(0, |s| s.line);
        let mut sum = format!("(*{pool} as u64)");
        let mut fits = true;
        for proc in &program.procs {
            let mut found = Vec::new();
            sites(&proc.body, pool, &mut found);
            for (n, units, flag) in found {
                if !constant(program, units) {
                    fits = false;
                }
                let (units, holds) = (render(units), flag.unwrap_or_else(|| format!("{HOLDS}{n}")));
                let term = match &proc.index {
                    Some((_, lo, hi)) => format!("(({}..{}).filter(|i| {}[*i].{holds}).count() as u64) * ({units})", render(lo), render(hi), proc.name),
                    None => format!("(if {}[0].{holds} {{ {units} }} else {{ 0 }})", proc.name),
                };
                write!(sum, " + {term}").unwrap();
            }
        }
        if fits {
            let expr = toks(&format!("{sum} == (({}) as u64)", render(capacity)), line);
            out.push(crate::ast::Invariant { name, expr, when: Vec::new(), by: None, pre: Default::default() });
        }
    }
    out
}

/// Why the rank argument of S6 settles `deadlock` for a program, or the first thing in the way.
///
/// `proofs/src/LockRanks.antt` proves `no_stuck_set`: when what each waiter holds is above the key
/// `(level, -index)` it waits for, and each waiter is blocked by a thread of the set (the holder of
/// its lock, or for a semaphore some holder of units, `short_means_held`), the set is empty. That
/// covers a state in which nothing can step when every wait is for a leveled lock or for the units of
/// a semaphore: a thread that holds something and does not wait could step, a finished thread holds
/// nothing, sema makes the keys a thread holds decrease and the one it waits for lie below them, and
/// [`acquire`] keeps free plus held units at the capacity. So `Ok` carries the conditions on the
/// params that the argument needs, if any, and `Err` the line and what breaks it.
pub fn ranked(program: &Program) -> std::result::Result<Vec<String>, (u32, String)> {
    let spec = |lock: &str| program.effects.iter().any(|e| e.spec == lock);
    let mut leveled = false;
    for s in &program.shared {
        if let SharedKind::Mutex { .. } = s.kind {
            if spec(&s.name) {
                continue;
            }
            match s.level {
                Some(_) => leveled = true,
                None => return Err((s.line, format!("`{}` has no level, so no rank orders it", s.name))),
            }
        }
    }
    if !leveled {
        return Err((0, "the program has no leveled lock".into()));
    }
    let constraints: Vec<String> = program.models.iter().flat_map(|m| &m.constraints).map(|c| render(c)).collect();
    let mut needs = Vec::new();
    for proc in &program.procs {
        if proc.dormant {
            return Err((proc.line, format!("`{}` is dormant: it waits to be started, which is no lock", proc.name)));
        }
        if proc.mailbox.is_some() {
            return Err((proc.line, format!("`{}` has a mailbox: a `receive` waits for a message, which is no lock", proc.name)));
        }
        waits(program, proc, &proc.body, 0)?;
        // Each lock that takes a semaphore's units, with the units its local holds. Found by name, since
        // the prover's copy of the program has split the block that `acquire` wrote.
        let mut units_of: BTreeMap<String, Tokens> = BTreeMap::new();
        let mut taking: Vec<(String, String, u32)> = Vec::new();
        crate::ast::walk(&proc.body, &mut |st| match &st.kind {
            StmtKind::Let { name, rhs: Rhs::Expr(e), .. } if name.starts_with(UNITS) => {
                units_of.insert(name[UNITS.len()..].to_owned(), uncast(e));
            }
            // A timed acquire's wait (src/parser/host.rs) ends with the clock; the units it takes are
            // those of the `acquire` it then marks as held.
            StmtKind::Lock { guard, lock, .. } if guard.starts_with(ACQUIRE) && !guard[ACQUIRE.len()..].starts_with('t') => taking.push((lock.clone(), guard[ACQUIRE.len()..].to_owned(), st.line)),
            _ => {}
        });
        let mut acquires = Vec::new();
        for (pool, n, line) in taking {
            let units = units_of.get(&n).cloned().ok_or_else(|| (line, format!("`acquire {pool}`: its units are not known")))?;
            acquires.push((pool, units));
        }
        for (pool, units) in acquires {
            let Some(capacity) = program.discipline.semaphores.get(&pool) else { continue };
            let line = program.shared.iter().find(|s| s.name == pool).map_or(0, |s| s.line);
            if same(&units, capacity) {
                continue;
            }
            let (Some(k), cap) = (literal(&units), literal(capacity)) else {
                return Err((line, format!("an `acquire {pool}({})` takes units that are not a literal: the ranks need them at most the capacity in every state", render(&units))));
            };
            if cap.is_some_and(|c| k <= c) {
                continue;
            }
            let name = render(capacity);
            let enough = constraints.iter().find(|c| {
                let c = c.replace(' ', "");
                (1..=k).any(|m| c == format!("{name}>={m}") && m >= k) || (0..k).any(|m| c == format!("{name}>{m}") && m + 1 >= k)
            });
            match enough {
                Some(c) => needs.push(c.clone()),
                None => {
                    return Err((line, format!("`acquire {pool}({k})` and nothing keeps `{name}` at {k} or more: state `constraint {name} >= {k};` in the model")));
                }
            }
        }
    }
    needs.sort();
    needs.dedup();
    Ok(needs)
}

/// The waits of `body` that are not for a lock or for units, where `held` locks and semaphores are
/// held around it. A `daemon` may wait for a condition while it holds nothing, as the host's own
/// threads wait for work or a tick: it blocks nobody, and a daemon that waits for ever is no deadlock.
fn waits(program: &Program, proc: &crate::ast::Proc, body: &[Stmt], mut held: usize) -> std::result::Result<(), (u32, String)> {
    use crate::ast::Op;
    let spec = |lock: &str| program.effects.iter().any(|e| e.spec == lock);
    for st in body {
        match &st.kind {
            StmtKind::Receive { .. } => return Err((st.line, "a `receive` waits for a message, which is no lock".into())),
            StmtKind::OpStmt(Op::Load { until: Some(_), .. }) | StmtKind::Assign { op: Op::Load { until: Some(_), .. }, .. } | StmtKind::Let { rhs: Rhs::Op(Op::Load { until: Some(_), .. }), .. } => {
                return Err((st.line, "a `load .. until` waits for a value, which is no lock".into()))
            }
            // The host's waits for the clock (src/parser/host.rs): a `sleep`, a `blocking for D` call's
            // ticks, a timed condition wait, a semaphore's timed acquire. Each thread there has a timer
            // armed or has been woken, and the clock, an idle daemon that holds nothing but the host's
            // leaf, ticks whenever no other thread can step: such a thread is never in a stuck set.
            StmtKind::Lock { guard, lock, until: Some(_), .. } if lock == "__host" && (guard.starts_with("__hb_") || guard == "__hs" || guard == "__hq") => {}
            // `__jobs_end` of the host, which is there only when a job, a task or a callback waits for a condition.
            StmtKind::Lock { guard, lock, until: Some(_), .. } if lock == "__host" && guard == "__he" => {
                return Err((st.line, "a job, a task or a callback waits for a condition (`wait`, `join`, `deactivate`, `until`), which no rank orders, and it must end".into()));
            }
            StmtKind::Lock { guard, lock, until: Some(_), .. } if !guard.starts_with(ACQUIRE) => {
                let what = if spec(lock) { "an effect that `waits`" } else { "a `lock .. until`" };
                if !proc.daemon {
                    return Err((st.line, format!("{what} waits for a condition on `{lock}`, which no rank orders, in `{}`, which is no daemon", proc.name)));
                }
                if held > 0 {
                    return Err((st.line, format!("{what} waits for a condition on `{lock}` while `{}` holds a lock or units", proc.name)));
                }
            }
            _ => {}
        }
        // The units an `acquire` takes are held until the lock that gives them back.
        if let StmtKind::Lock { guard, .. } = &st.kind {
            if guard.starts_with(ACQUIRE) {
                held += 1;
            } else if guard.starts_with(RELEASE) {
                held = held.saturating_sub(1);
            }
        }
        let inner = match &st.kind {
            StmtKind::Lock { guard, .. } if !guard.starts_with(ACQUIRE) && !guard.starts_with(RELEASE) => held + 1,
            _ => held,
        };
        for child in st.children() {
            waits(program, proc, child, inner)?;
        }
    }
    Ok(())
}

/// The units local of the `acquire` numbered `n`.
pub fn units_local(n: &str) -> String {
    format!("{UNITS}{n}")
}

/// Each `held across` names effects of the program that are `blocking`, and each `#[host]` a lock.
pub fn check_declarations(program: &Program) -> Result<()> {
    for (lock, across) in &program.discipline.across {
        for name in &across.effects {
            // `sleep`: time passing under the lock, in `sleep for D` and `wait .. for D`.
            if name == "sleep" && !program.effects.iter().any(|e| e.name == "sleep") {
                continue;
            }
            match program.effects.iter().find(|e| &e.name == name) {
                None => return Err(Error::at(across.line, format!("`{lock}` is `held across {name}`, and no effect of that name is declared"))),
                Some(e) if !e.blocking => {
                    return Err(Error::at(across.line, format!("`{lock}` is `held across {name}`, which is not `blocking`: nothing needs the exception")))
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

/// `(EXPR) as usize` (or `as u64`) as `EXPR`.
pub fn uncast(tokens: &[Token]) -> Tokens {
    match tokens {
        [open, inner @ .., close, r#as, _] if open.is("(") && close.is(")") && r#as.is("as") && crate::rename::group_end(tokens, 0) == tokens.len() - 2 => inner.to_vec(),
        _ => tokens.to_vec(),
    }
}

/// The conjuncts of a condition, split at each `&&` outside brackets. A `let` condition has none.
pub fn conjuncts(cond: &[Token]) -> Vec<Tokens> {
    if cond.first().is_some_and(|t| t.is("let")) || cond.iter().any(|t| t.is("||")) {
        return Vec::new();
    }
    crate::sugar::split_top(cond, "&&").into_iter().filter(|c| !c.is_empty()).collect()
}

fn same(a: &[Token], b: &[Token]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.text == y.text)
}

/// Whether `inner` is evidently greater than `outer`: two literals, `OUTER + K` with a literal
/// `K > 0`, or a fact `OUTER < INNER` (or `INNER > OUTER`) of an `if` around both.
pub fn evidently_below(outer: &[Token], inner: &[Token], facts: &[Tokens]) -> bool {
    if let (Some(a), Some(b)) = (literal(outer), literal(inner)) {
        return a < b;
    }
    if let [head @ .., plus, k] = inner {
        if plus.is("+") && same(head, outer) && literal(std::slice::from_ref(k)).is_some_and(|k| k > 0) {
            return true;
        }
    }
    let strip = |t: &[Token]| -> Tokens {
        match t {
            [open, inner @ .., close] if open.is("(") && close.is(")") && crate::rename::group_end(t, 0) == t.len() => inner.to_vec(),
            _ => t.to_vec(),
        }
    };
    facts.iter().any(|fact| {
        let at = |op: &str| fact.iter().position(|t| t.is(op) && t.kind == Kind::Punct);
        match (at("<"), at(">")) {
            (Some(k), None) => same(&strip(&fact[..k]), &strip(outer)) && same(&strip(&fact[k + 1..]), &strip(inner)),
            (None, Some(k)) => same(&strip(&fact[..k]), &strip(inner)) && same(&strip(&fact[k + 1..]), &strip(outer)),
            _ => false,
        }
    })
}

/// Whether a statement of `body` may change a name that `expr` reads: it assigns it, binds it again,
/// or lends it mutably. Conservative: it does not ask where.
pub fn rebinds(body: &[Stmt], expr: &[Token]) -> bool {
    let names: BTreeSet<&str> = expr.iter().filter(|t| t.is_ident()).map(|t| t.text.as_str()).collect();
    if names.is_empty() {
        return false;
    }
    let mut changed = false;
    crate::ast::walk(body, &mut |s| {
        let mut bound: Vec<String> = Vec::new();
        match &s.kind {
            StmtKind::Let { name, .. } | StmtKind::Assign { name, .. } | StmtKind::For { var: name, .. } | StmtKind::Lock { guard: name, .. } => bound.push(name.clone()),
            StmtKind::Match { arms, .. } => bound.extend(arms.iter().flat_map(|(head, _)| crate::rename::binders(head))),
            StmtKind::Receive { arms, .. } => bound.extend(arms.iter().flat_map(|a| crate::rename::binders(&a.pattern))),
            _ => {}
        }
        if bound.iter().any(|b| names.contains(b.as_str())) {
            changed = true;
        }
        for tokens in s.tokens() {
            for (i, t) in tokens.iter().enumerate() {
                if !t.is_ident() || !names.contains(t.text.as_str()) {
                    continue;
                }
                let before = i.checked_sub(1).map(|j| tokens[j].text.as_str());
                let after = tokens.get(i + 1).map(|n| n.text.as_str());
                let assigned = after.is_some_and(|a| ["=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<=", ">>="].contains(&a));
                let rebound = matches!(before, Some("let" | "mut" | "|" | "for" | "ref" | "@"))
                    || tokens.iter().take(i).any(|t| t.is("let") || t.is("|"));
                if (assigned && !matches!(before, Some("." | "::"))) || rebound {
                    changed = true;
                }
            }
        }
    });
    changed
}

// ---------------------------------------------------------------------------------------------
// The exceptions in every answer.

fn exceptions() -> &'static std::sync::Mutex<Vec<(String, String, Across)>> {
    static STORE: std::sync::OnceLock<std::sync::Mutex<Vec<(String, String, Across)>>> = std::sync::OnceLock::new();
    STORE.get_or_init(|| std::sync::Mutex::new(Vec::new()))
}

/// Notes each `held across` of a program that a command reads: on stderr once, and in its JSON.
pub(crate) fn record(file: &str, program: &Program) {
    let mut list = exceptions().lock().unwrap_or_else(|e| e.into_inner());
    for (lock, across) in &program.discipline.across {
        if list.iter().any(|(f, l, a)| f == file && l == lock && a == across) {
            continue;
        }
        eprintln!("note: {file}:{}: `{lock}` may be held across blocking {}: {}", across.line, across.effects.iter().map(|e| format!("`{e}`")).collect::<Vec<_>>().join(", "), across.reason);
        list.push((file.to_owned(), lock.clone(), across.clone()));
    }
}

/// `report` with `"held_across":[..]`, the exceptions of the programs read, when there are any.
pub(crate) fn inject_json(report: &str) -> String {
    let list = exceptions().lock().unwrap_or_else(|e| e.into_inner());
    let trimmed = report.trim();
    if list.is_empty() || !trimmed.starts_with('{') || !trimmed.ends_with('}') || trimmed.contains("\"held_across\":") {
        return report.to_owned();
    }
    let q = crate::cli::quoted;
    let entries: Vec<String> = list.iter().map(|(file, lock, a)| exception_json(Some(file), lock, a)).collect();
    let _ = q;
    let sep = if trimmed == "{}" { "" } else { "," };
    format!("{}{sep}\"held_across\":[{}]}}", &trimmed[..trimmed.len() - 1], entries.join(","))
}

fn exception_json(file: Option<&str>, lock: &str, a: &Across) -> String {
    let q = crate::cli::quoted;
    let file = file.map(|f| format!("\"file\":{},", q(f))).unwrap_or_default();
    format!(
        "{{{file}\"line\":{},\"lock\":{},\"effects\":[{}],\"reason\":{}}}",
        a.line,
        q(lock),
        a.effects.iter().map(|e| q(e)).collect::<Vec<_>>().join(","),
        q(&a.reason)
    )
}

// ---------------------------------------------------------------------------------------------
// The table: every lock, its rules, and what the processes do with them.

/// One lock as `danger locks` lists it.
#[derive(Debug, Clone)]
pub struct Lock {
    pub name: String,
    pub kind: &'static str,
    pub level: Option<u32>,
    pub ascending: bool,
    pub capacity: Option<String>,
    pub across: Option<Across>,
    pub host: String,
    /// `#[host(class = ..)]`: the C++ class and member.
    pub class: Option<(String, String)>,
    /// `gated by CV`: the condition variable each release notifies, and the emitted type is a `GatedMutex`.
    pub gate: Option<String>,
    pub line: u32,
}

/// What the processes of a model do with the locks, read from their code.
#[derive(Debug, Default)]
pub struct Uses {
    /// A lock taken while another is held: outer, inner, the process and the line.
    pub nested: BTreeSet<(String, String, String, u32)>,
    /// A blocking effect called while a lock is held that says `held across` it.
    pub across: BTreeSet<(String, String, String, u32)>,
    /// Each `acquire`: the semaphore, the process, its units as written, and the line.
    pub acquires: Vec<(String, String, String, u32)>,
}

pub fn locks(program: &Program) -> Vec<Lock> {
    let d = &program.discipline;
    program
        .shared
        .iter()
        .filter_map(|s| {
            let SharedKind::Mutex { len, .. } = &s.kind else { return None };
            let semaphore = d.semaphores.contains_key(&s.name);
            let kind = if semaphore { "semaphore" } else if len.is_some() { "array" } else { "mutex" };
            Some(Lock {
                name: s.name.clone(),
                kind,
                level: s.level,
                ascending: d.ascending.contains(&s.name),
                capacity: d.semaphores.get(&s.name).map(|c| render(c)),
                across: d.across.get(&s.name).cloned(),
                host: d.host.get(&s.name).cloned().unwrap_or_else(|| s.name.clone()),
                class: d.class.get(&s.name).cloned(),
                gate: d.gated.get(&s.name).cloned(),
                line: s.line,
            })
        })
        // The lock of a spec's state is the checker's, not the host's, and so are the compiler's
        // own (`__host`, src/parser/host.rs).
        .filter(|l| !program.effects.iter().any(|e| e.spec == l.name) && !l.name.starts_with("__"))
        .collect()
}

pub fn uses(program: &Program) -> Uses {
    let mut uses = Uses::default();
    for proc in &program.procs {
        let mut held = Vec::new();
        visit(program, &proc.name, &proc.body, &mut held, &mut uses);
    }
    uses
}

fn visit(program: &Program, proc: &str, body: &[Stmt], held: &mut Vec<String>, uses: &mut Uses) {
    for s in body {
        if let StmtKind::Block(inner) = &s.kind {
            if let Some((pool, n, hold)) = acquired(inner) {
                let units = body.iter().find_map(|u| match &u.kind {
                    StmtKind::Let { name, rhs: Rhs::Expr(e), .. } if *name == units_local(n) => Some(render(&uncast(e))),
                    _ => None,
                });
                uses.acquires.push((pool.to_owned(), proc.to_owned(), units.unwrap_or_else(|| "1".into()), s.line));
                if let Some(outer) = held.last() {
                    uses.nested.insert((outer.clone(), pool.to_owned(), proc.to_owned(), s.line));
                }
                held.push(pool.to_owned());
                visit(program, proc, hold, held, uses);
                held.pop();
                continue;
            }
        }
        if let StmtKind::Lock { lock, body: inner, .. } = &s.kind {
            if let Some(effect) = program.effects.iter().find(|e| e.spec == *lock && mentions(inner, &format!("__dg_eff_{}_take", e.name))) {
                if effect.blocking {
                    for h in held.iter().filter(|h| program.discipline.held_across(h, &effect.name)) {
                        uses.across.insert((h.clone(), effect.name.clone(), proc.to_owned(), s.line));
                    }
                }
                continue;
            }
            // The compiler's own locks (`__host`) are no lock of the host's.
            if lock.starts_with("__") {
                continue;
            }
            if let Some(outer) = held.last() {
                uses.nested.insert((outer.clone(), lock.clone(), proc.to_owned(), s.line));
            }
            held.push(lock.clone());
            visit(program, proc, inner, held, uses);
            held.pop();
            continue;
        }
        for child in s.children() {
            visit(program, proc, child, held, uses);
        }
    }
}

fn mentions(body: &[Stmt], word: &str) -> bool {
    let mut found = false;
    crate::ast::walk(body, &mut |s| found |= s.tokens().iter().any(|t| t.iter().any(|t| t.is(word))));
    found
}

/// How many members a process set has at the model's sizes, when its range is constant.
fn members(program: &Program, proc: &crate::ast::Proc) -> Option<u64> {
    let Some((_, lo, hi)) = &proc.index else { return Some(1) };
    Some(count(program, hi)?.saturating_sub(count(program, lo)?))
}

/// The value of a constant count: an integer literal, or a `param` whose value is one.
pub fn count(program: &Program, tokens: &[Token]) -> Option<u64> {
    literal(tokens).or_else(|| match tokens {
        [name] => program.params.iter().find(|p| p.name == name.text).and_then(|p| literal(&p.value)),
        _ => None,
    })
}

/// The executor at `path`, whose `share lane` must name a semaphore of `program` with its capacity.
fn shared_lanes(program: &Program, path: &Path) -> std::result::Result<crate::plan::Lanes, String> {
    let lanes = crate::plan::lanes(path)?;
    let at = path.display();
    let name = lanes.semaphore.clone().ok_or_else(|| format!("{at}: its `share lane` names no semaphore of the model: add `semaphore(NAME)`"))?;
    let capacity = program.discipline.semaphores.get(&name).ok_or_else(|| format!("{at}: `semaphore({name})`, and the model has no `Semaphore` of that name"))?;
    match count(program, capacity) {
        Some(c) if c == lanes.capacity => Ok(lanes),
        Some(c) => Err(format!("{at}: its lanes have capacity({}), and the model's `{name}` has {c}: they are one set of lanes", lanes.capacity)),
        None => Err(format!("{at}: the capacity of `{name}`, `{}`, is not a constant to compare with capacity({})", render(capacity), lanes.capacity)),
    }
}

/// The most units of `pool` that the plans' statements hold at once: the whole capacity, since
/// any number of them may run, unless no plan value holds lanes.
fn planned(plans: &[crate::plan::Lanes], pool: &str) -> u64 {
    plans.iter().filter(|p| p.semaphore.as_deref() == Some(pool) && !p.held.is_empty()).map(|p| p.capacity).max().unwrap_or(0)
}

/// The most units of `pool` that all processes can hold at once, when every count is constant: each
/// member holds at most one `acquire` of a semaphore at a time, so it holds its largest.
pub fn demand(program: &Program, uses: &Uses, pool: &str) -> Option<u64> {
    let mut total = 0u64;
    for proc in &program.procs {
        let sites: Vec<&(String, String, String, u32)> = uses.acquires.iter().filter(|a| a.0 == pool && a.1 == proc.name).collect();
        if sites.is_empty() {
            continue;
        }
        let most = sites.iter().map(|a| count(program, &crate::lexer::lex(&a.2).ok()?)).collect::<Option<Vec<u64>>>()?.into_iter().max()?;
        total = total.checked_add(most.checked_mul(members(program, proc)?)?)?;
    }
    Some(total)
}

fn table_json(file: &str, program: &Program, plans: &[crate::plan::Lanes]) -> String {
    let q = crate::cli::quoted;
    let uses = uses(program);
    let all = locks(program);
    let lock_json: Vec<String> = all
        .iter()
        .map(|l| {
            let mut out = format!("{{\"name\":{},\"kind\":{},\"level\":{},\"host\":{},\"line\":{}", q(&l.name), q(l.kind), l.level.map_or("null".into(), |v| v.to_string()), q(&l.host), l.line);
            if l.kind == "array" {
                write!(out, ",\"order\":{}", q(if l.level.is_none() { "none" } else if l.ascending { "ascending" } else { "one" })).unwrap();
            }
            if let Some(c) = &l.capacity {
                let d = demand(program, &uses, &l.name).and_then(|d| d.checked_add(planned(plans, &l.name)));
                let cap = program.discipline.semaphores.get(&l.name).and_then(|c| count(program, c));
                let contended = match (d, cap) {
                    (Some(d), Some(c)) => if d > c { "true" } else { "false" }.to_string(),
                    _ => "null".into(),
                };
                let users: Vec<String> = uses.acquires.iter().filter(|a| a.0 == l.name).map(|a| format!("{{\"proc\":{},\"units\":{},\"line\":{}}}", q(&a.1), q(&a.2), a.3)).collect();
                let planned: Vec<String> = plans
                    .iter()
                    .filter(|p| p.semaphore.as_deref() == Some(l.name.as_str()))
                    .map(|p| {
                        let held: Vec<String> = p.held.iter().map(|(v, k, b)| format!("{{\"value\":{},\"lanes\":{k},\"blocked\":{b}}}", q(v))).collect();
                        let users: Vec<String> = p.users.iter().map(|(v, k, b)| format!("{{\"name\":{},\"lanes\":{k},\"blocked\":{b}}}", q(v))).collect();
                        format!("{{\"executor\":{},\"pool\":{},\"holds\":{},\"held\":[{}],\"users\":[{}]}}", q(&p.executor), p.pool, if p.held.is_empty() { 0 } else { p.capacity }, held.join(","), users.join(","))
                    })
                    .collect();
                write!(out, ",\"capacity\":{},\"demand\":{},\"contended\":{contended},\"users\":[{}],\"plans\":[{}]", q(c), d.map_or("null".into(), |d| d.to_string()), users.join(","), planned.join(",")).unwrap();
            }
            if let Some(cv) = &l.gate {
                write!(out, ",\"gated_by\":{}", q(cv)).unwrap();
            }
            if let Some(a) = &l.across {
                write!(out, ",\"held_across\":{}", exception_json(None, &l.name, a)).unwrap();
            }
            out.push('}');
            out
        })
        .collect();
    let effects: Vec<String> = program
        .effects
        .iter()
        .map(|e| format!("{{\"name\":{},\"blocking\":{},\"waits\":{},\"line\":{}}}", q(&e.name), e.blocking, e.waits, e.line))
        .collect();
    let nested: Vec<String> = uses.nested.iter().map(|(o, i, p, l)| format!("{{\"outer\":{},\"inner\":{},\"proc\":{},\"line\":{l}}}", q(o), q(i), q(p))).collect();
    let across: Vec<String> = uses.across.iter().map(|(o, e, p, l)| format!("{{\"lock\":{},\"effect\":{},\"proc\":{},\"line\":{l}}}", q(o), q(e), q(p))).collect();
    format!(
        "{{\"version\":1,\"command\":\"locks\",\"input\":{},\"exit_code\":0,\"locks\":[{}],\"effects\":[{}],\"nested\":[{}],\"held_across_uses\":[{}]}}",
        q(file),
        lock_json.join(","),
        effects.join(","),
        nested.join(","),
        across.join(",")
    )
}

fn table_text(program: &Program, plans: &[crate::plan::Lanes]) -> String {
    let uses = uses(program);
    let mut out = String::new();
    let mut all = locks(program);
    all.sort_by_key(|l| std::cmp::Reverse(l.level));
    for l in &all {
        let level = l.level.map_or("no level".to_string(), |v| format!("level {v}"));
        let order = match (l.kind, l.level, l.ascending) {
            ("array", Some(_), true) => ", elements in ascending index order",
            ("array", Some(_), false) => ", one element at a time",
            _ => "",
        };
        write!(out, "{}: {} {level}{order}", l.name, l.kind).unwrap();
        if let Some(cv) = &l.gate {
            write!(out, ", gated by {cv}").unwrap();
        }
        if let Some(c) = &l.capacity {
            let by_plans = planned(plans, &l.name);
            match demand(program, &uses, &l.name).and_then(|d| d.checked_add(by_plans)) {
                Some(d) => {
                    let over = program.discipline.semaphores.get(&l.name).and_then(|c| count(program, c)).is_some_and(|c| d > c);
                    let with = if by_plans > 0 { format!(" ({by_plans} of them by plan statements)") } else { String::new() };
                    write!(out, ", capacity {c}, its users hold at most {d}{with}{}", if over { ": contended, a user may wait" } else { ": no user waits" }).unwrap()
                }
                None => write!(out, ", capacity {c}").unwrap(),
            }
        }
        if let Some(a) = &l.across {
            write!(out, "; held across {} (line {}: {})", a.effects.join(", "), a.line, a.reason).unwrap();
        }
        out.push('\n');
    }
    for e in program.effects.iter().filter(|e| e.blocking) {
        writeln!(out, "effect {}: blocking", e.name).unwrap();
    }
    for (o, i, p, l) in &uses.nested {
        writeln!(out, "{p}:{l}: `{i}` inside `{o}`").unwrap();
    }
    for (o, e, p, l) in &uses.across {
        writeln!(out, "{p}:{l}: blocking `{e}` under `{o}`, which says `held across` it").unwrap();
    }
    for p in plans {
        let held: Vec<String> = p.held.iter().map(|(v, k, _)| format!("`{v}` lane({k})")).collect();
        let pool = p.semaphore.as_deref().unwrap_or("?");
        writeln!(out, "executor {}: plan statements hold units of `{pool}`: {}, at most {} in all", p.executor, if held.is_empty() { "none".into() } else { held.join(", ") }, p.capacity).unwrap();
    }
    out
}

// ---------------------------------------------------------------------------------------------
// The C++ header: the order for Clang's thread safety analysis, and the ids a host trace names.

fn ident_of(name: &str) -> String {
    name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

pub fn header(file: &str, program: &Program) -> String {
    let all = locks(program);
    let blocking: Vec<&crate::ast::Effect> = program.effects.iter().filter(|e| e.blocking).collect();
    let mut out = String::new();
    let stem = Path::new(file).file_name().map_or(file.to_string(), |f| f.to_string_lossy().into_owned());
    writeln!(out, "// Generated by `danger locks {stem} --header`. Do not edit: change the model and generate it again.").unwrap();
    out.push_str(
        "//
// DANGER_LOCK_ORDER_<lock> goes on the declaration of a mutex member, `std::mutex m DANGER_LOCK_ORDER_m;`:
// it says the mutex is acquired after every lock of a higher level of its own class (Clang:
// -Wthread-safety-beta checks it). A lock declared `#[host(class = \"C\", name = \"m\")]` is the member
// `m` of `C`; one with `#[host(\"NAME\")]` or none is in no class, and is named as written.
// DANGER_LOCK_AFTER_<lock>_<Class> and DANGER_LOCK_BEFORE_<lock>_<Class> order it against the locks of
// another class (GLOBAL: those in no class), by qualified names: put the one that names the class
// declared earlier on the member of the class declared later, since Clang needs the class it names
// complete. DANGER_EXCLUDES_<effect> goes on the function that performs a blocking effect: no lock in
// no class that may not be held across it can be held at its call (Clang: -Wthread-safety), and
// DANGER_EXCLUDES_<effect>_IN_<Class> does the same for a method of that class and its own members.
// Clang cannot say that no member of another object is held at a call, nor order an array of locks or
// a semaphore: `danger locks --trace` checks those, and danger::locks::may_take is the order at run time.
// DANGER_BLOCKING_EFFECTS(X) and DANGER_HELD_ACROSS_<lock>(X) list the effects, and lock_names,
// lock_levels and effect_names are what a host lock trace writes.
#pragma once
#include <cstdint>

#if defined(__clang__)
#define DANGER_TSA_ACQUIRED_AFTER(...) __attribute__((acquired_after(__VA_ARGS__)))
#define DANGER_TSA_ACQUIRED_BEFORE(...) __attribute__((acquired_before(__VA_ARGS__)))
#define DANGER_TSA_EXCLUDES(...) __attribute__((locks_excluded(__VA_ARGS__)))
#else
#define DANGER_TSA_ACQUIRED_AFTER(...)
#define DANGER_TSA_ACQUIRED_BEFORE(...)
#define DANGER_TSA_EXCLUDES(...)
#endif

",
    );
    // A scalar mutex of the host: what an attribute can name. Its class, and its name in it and
    // outside it.
    let named: Vec<&Lock> = all.iter().filter(|l| l.kind == "mutex" && l.level.is_some()).collect();
    let class_of = |l: &Lock| l.class.as_ref().map(|c| c.0.clone());
    let inside = |l: &Lock| l.class.as_ref().map_or(l.host.clone(), |c| c.1.clone());
    let classes: BTreeSet<Option<String>> = named.iter().map(|l| class_of(l)).collect();
    let class_id = |c: &Option<String>| c.as_ref().map_or("GLOBAL".to_string(), |c| ident_of(c));
    for l in &all {
        let id = ident_of(&l.name);
        let level = l.level.map_or("no level".to_string(), |v| format!("level {v}"));
        let above: Vec<String> = named.iter().filter(|h| h.level > l.level && l.level.is_some() && class_of(h) == class_of(l)).map(|h| inside(h)).collect();
        if above.is_empty() || l.kind != "mutex" {
            writeln!(out, "#define DANGER_LOCK_ORDER_{id} /* {}, {level} */", l.kind).unwrap();
        } else {
            writeln!(out, "#define DANGER_LOCK_ORDER_{id} DANGER_TSA_ACQUIRED_AFTER({}) /* {level} */", above.join(", ")).unwrap();
        }
        if l.kind != "mutex" || l.level.is_none() {
            continue;
        }
        for other in classes.iter().filter(|c| **c != class_of(l)) {
            let theirs: Vec<&&Lock> = named.iter().filter(|h| class_of(h) == *other).collect();
            let higher: Vec<&str> = theirs.iter().filter(|h| h.level > l.level).map(|h| h.host.as_str()).collect();
            let lower: Vec<&str> = theirs.iter().filter(|h| h.level < l.level).map(|h| h.host.as_str()).collect();
            if !higher.is_empty() {
                writeln!(out, "#define DANGER_LOCK_AFTER_{id}_{} DANGER_TSA_ACQUIRED_AFTER({})", class_id(other), higher.join(", ")).unwrap();
            }
            if !lower.is_empty() {
                writeln!(out, "#define DANGER_LOCK_BEFORE_{id}_{} DANGER_TSA_ACQUIRED_BEFORE({})", class_id(other), lower.join(", ")).unwrap();
            }
        }
    }
    out.push('\n');
    let list = |items: Vec<String>| if items.is_empty() { String::new() } else { format!(" {}", items.join(" ")) };
    writeln!(out, "#define DANGER_BLOCKING_EFFECTS(X){}", list(blocking.iter().map(|e| format!("X({})", e.name)).collect())).unwrap();
    for l in &all {
        let effects = l.across.as_ref().map(|a| a.effects.iter().map(|e| format!("X({e})")).collect()).unwrap_or_default();
        writeln!(out, "#define DANGER_HELD_ACROSS_{}(X){}", ident_of(&l.name), list(effects)).unwrap();
    }
    for e in &blocking {
        for class in &classes {
            let excluded: Vec<String> = named.iter().filter(|l| class_of(l) == *class && !program.discipline.held_across(&l.name, &e.name)).map(|l| inside(l)).collect();
            let name = match class {
                None => format!("DANGER_EXCLUDES_{}", e.name),
                Some(c) => format!("DANGER_EXCLUDES_{}_IN_{}", e.name, ident_of(c)),
            };
            if excluded.is_empty() {
                writeln!(out, "#define {name}").unwrap();
            } else {
                writeln!(out, "#define {name} DANGER_TSA_EXCLUDES({})", excluded.join(", ")).unwrap();
            }
        }
        if !classes.contains(&None) {
            writeln!(out, "#define DANGER_EXCLUDES_{}", e.name).unwrap();
        }
    }
    let q = crate::cli::quoted;
    out.push_str("\nnamespace danger::locks\n{\n");
    // A C++ array has at least one element: an empty table is left out.
    let table = |out: &mut String, decl: &str, items: Vec<String>| {
        if !items.is_empty() {
            writeln!(out, "inline constexpr {decl}[] = {{ {} }};", items.join(", ")).unwrap();
        }
    };
    writeln!(out, "enum class Lock : std::uint32_t {{ {} }};", all.iter().enumerate().map(|(k, l)| format!("{} = {k}", ident_of(&l.name))).collect::<Vec<_>>().join(", ")).unwrap();
    table(&mut out, "const char * lock_names", all.iter().map(|l| q(&l.name)).collect());
    out.push_str("/// UINT32_MAX: no level.\n");
    table(&mut out, "std::uint32_t lock_levels", all.iter().map(|l| l.level.map_or("UINT32_MAX".to_string(), |v| v.to_string())).collect());
    let effects: Vec<&crate::ast::Effect> = program.effects.iter().collect();
    writeln!(out, "enum class Effect : std::uint32_t {{ {} }};", effects.iter().enumerate().map(|(k, e)| format!("{} = {k}", e.name)).collect::<Vec<_>>().join(", ")).unwrap();
    table(&mut out, "const char * effect_names", effects.iter().map(|e| q(&e.name)).collect());
    table(&mut out, "bool effect_blocking", effects.iter().map(|e| e.blocking.to_string()).collect());
    if !all.is_empty() {
        out.push_str(
            "/// Whether a thread that holds `held` may take `taken` and wait for it: a strictly lower level, as the\n\
             /// model's rules say, for locks of any class. A lock with no level is in no order. Two elements of an\n\
             /// array, and a `try` that never waits, are for `danger locks --trace` to judge.\n\
             inline constexpr bool may_take(Lock held, Lock taken)\n{\n    \
             auto outer = lock_levels[static_cast<std::uint32_t>(held)];\n    \
             auto inner = lock_levels[static_cast<std::uint32_t>(taken)];\n    \
             return outer == UINT32_MAX || (inner != UINT32_MAX && inner < outer);\n}\n",
        );
    }
    out.push_str("}\n");
    out
}

/// `--header OUT.h --guards`: the header, then each scalar mutex of the model as a C++ type. A
/// `danger::locks::Mutex<L, Host>` refuses, before it waits, an acquisition that the model's order
/// forbids against the locks its thread holds through such types, and `danger::locks::Blocking<E,
/// Host>` refuses a blocking effect under one that is not `held across` it. The check is the one the
/// trace replay makes, at the call, so hand code cannot take an emitted lock out of order or hold it
/// across a forbidden effect and go on. `Host` says what a refusal does and what a lock trace writes.
/// The emitted type of a lock `gated by CV` (`danger locks --guards`): the model's release that notifies CV after it.
const GATED_MUTEX: &str = "
/// A lock `gated by` a condition variable: a Mutex whose every unlock notifies its gate after the backing lock is
/// released, under the gate's mutex, so that a waiter of lock_unless, which tries the lock and checks its stop
/// predicate under the gate's mutex before it sleeps, cannot miss a release (the model's release that notifies the
/// condition variable after it). No tick wakes a waiter: a release, wake() or its deadline does. wake() is for whatever
/// else a stop predicate reads (a query's cancellation, a shutdown): change it, then call wake(). `Nests`: the
/// elements of an ascending array, which a thread may hold several of (the model orders them by index); Held checks
/// the other locks' order.
template <Lock L, class Host, class Backing = std::mutex, bool Nests = false>
class DANGER_TSA_CAPABILITY GatedMutex
{
public:
    static constexpr Lock lock_id = L;
    static constexpr std::uint32_t level = lock_levels[static_cast<std::uint32_t>(L)];

    GatedMutex() = default;
    GatedMutex(const GatedMutex &) = delete;
    GatedMutex & operator=(const GatedMutex &) = delete;

    void lock() DANGER_TSA_ACQUIRE()
    {
        admit();
        backing.lock();
        held(false);
    }

    bool try_lock() DANGER_TSA_TRY_ACQUIRE(true)
    {
        if (!backing.try_lock())
            return false;
        held(true);
        return true;
    }

    /// Takes the lock, or returns false once `stop()` holds or `deadline` passes, whichever comes first. `stop` is called
    /// under the gate's mutex, before each sleep and after each wakeup; it must not take this lock.
    template <class Stop, class Clock, class Duration>
    bool lock_unless(Stop && stop, const std::chrono::time_point<Clock, Duration> & deadline) DANGER_TSA_TRY_ACQUIRE(true)
    {
        admit();
        std::unique_lock<std::mutex> g(gate);
        while (!backing.try_lock())
        {
            if (stop())
                return false;
            if (gate_cv.wait_until(g, deadline) == std::cv_status::timeout)
            {
                if (backing.try_lock())
                    break;
                return false;
            }
        }
        held(false);
        return true;
    }

    void unlock() DANGER_TSA_RELEASE()
    {
        let_go();
        backing.unlock();
        wake();
    }

    /// Wakes every waiter of lock_unless to check its stop predicate again.
    void wake() noexcept
    {
        {
            std::lock_guard<std::mutex> g(gate);
        }
        gate_cv.notify_all();
    }

private:
    void admit()
    {
        if (const Held::Entry * outer = Held::forbids(L, Nests))
        {
            Host::template out_of_order<L>(state, this, outer->lock);
            std::abort();
        }
    }

    void held(bool tried) noexcept
    {
        Held::enter(L, this);
        Host::template acquired<L>(state, this, tried);
    }

    void let_go() noexcept
    {
        Host::template released<L>(state, this);
        Held::leave(this);
    }

    Backing backing;
    std::mutex gate;
    std::condition_variable gate_cv;
    typename Host::State state{};
};
";

pub fn guards(file: &str, program: &Program) -> String {
    let all = locks(program);
    let mut out = header(file, program);
    if all.is_empty() {
        return out;
    }
    let effects: Vec<&crate::ast::Effect> = program.effects.iter().collect();
    out.push_str(
        "
// --guards: the locks as types.
//
// danger::locks::Mutex<L, Host, Backing = std::mutex> is the model's lock L: it takes a Backing and
// is a Clang capability, so std::lock_guard, std::unique_lock, std::shared_lock and
// std::condition_variable_any work with it. Before it waits, lock() asks Held, the locks this thread
// holds through a Mutex of this header, whether may_take allows L under each of them; if one forbids
// it, Host::out_of_order<L>(state, identity, held) is called before anything is taken, and the thread
// aborts if it returns. try_lock never waits, so it is in no order. danger::locks::mutex::<lock><Host> names each
// scalar mutex, and DANGER_MUTEX_<lock>(Host[, Backing]) declares it as the member the model names,
// with its DANGER_LOCK_ORDER_<lock>: `mutable DANGER_MUTEX_m(Host);`, then any AFTER/BEFORE macro.
// danger::locks::Blocking<E, Host> (or blocking<Host>(E)) goes around a blocking effect: a held lock
// that the model does not hold across E calls Host::held_across(lock, E) and the thread aborts if it
// returns. A Host is a class with
//
//   struct State;                                              kept in each Mutex, from an acquire to its release
//   template <Lock L> static void acquired(State &, const void * identity, bool tried) noexcept;   once held
//   template <Lock L> static void released(State &, const void * identity) noexcept;   before it is let go
//   template <Lock L> static void out_of_order(State &, const void * identity, Lock held);   may throw: L is not taken
//   static void held_across(Lock held, Effect effect);         may throw: the effect has not begun
//
// danger::locks::Guard<M> holds one for a scope where Clang sees it with any standard library.
// `identity` is the Mutex's address. danger::locks::Untraced writes nothing, and a refusal aborts.
// Held sees only the locks taken through this header; other locks are for -Wthread-safety and
// `danger locks --trace`.
#include <cstddef>
#include <cstdlib>
#include <mutex>

#if defined(__clang__)
#define DANGER_TSA_CAPABILITY __attribute__((capability(\"mutex\")))
#define DANGER_TSA_SCOPED __attribute__((scoped_lockable))
#define DANGER_TSA_ACQUIRE(...) __attribute__((acquire_capability(__VA_ARGS__)))
#define DANGER_TSA_ACQUIRE_SHARED(...) __attribute__((acquire_shared_capability(__VA_ARGS__)))
#define DANGER_TSA_TRY_ACQUIRE(...) __attribute__((try_acquire_capability(__VA_ARGS__)))
#define DANGER_TSA_TRY_ACQUIRE_SHARED(...) __attribute__((try_acquire_shared_capability(__VA_ARGS__)))
#define DANGER_TSA_RELEASE(...) __attribute__((release_capability(__VA_ARGS__)))
#define DANGER_TSA_RELEASE_SHARED(...) __attribute__((release_shared_capability(__VA_ARGS__)))
#else
#define DANGER_TSA_CAPABILITY
#define DANGER_TSA_SCOPED
#define DANGER_TSA_ACQUIRE(...)
#define DANGER_TSA_ACQUIRE_SHARED(...)
#define DANGER_TSA_TRY_ACQUIRE(...)
#define DANGER_TSA_TRY_ACQUIRE_SHARED(...)
#define DANGER_TSA_RELEASE(...)
#define DANGER_TSA_RELEASE_SHARED(...)
#endif

namespace danger::locks
{
",
    );
    writeln!(out, "inline constexpr std::uint32_t lock_count = {};", all.len()).unwrap();
    writeln!(out, "inline constexpr std::uint32_t effect_count = {};", effects.len()).unwrap();
    if !effects.is_empty() {
        out.push_str("/// lock_held_across[lock * effect_count + effect]: the model holds the lock across the effect.\n");
        let cells: Vec<&str> = all
            .iter()
            .flat_map(|l| effects.iter().map(move |e| if program.discipline.held_across(&l.name, &e.name) { "true" } else { "false" }))
            .collect();
        writeln!(out, "inline constexpr bool lock_held_across[] = {{ {} }};", cells.join(", ")).unwrap();
        out.push_str(
            "/// Whether a thread may be in `effect` while it holds `held`: the effect does not block, the lock has no\n\
             /// level, or the lock says `held across` it.\n\
             inline constexpr bool may_hold_across(Lock held, Effect effect)\n{\n    \
             const auto l = static_cast<std::uint32_t>(held);\n    \
             const auto e = static_cast<std::uint32_t>(effect);\n    \
             return !effect_blocking[e] || lock_levels[l] == UINT32_MAX || lock_held_across[l * effect_count + e];\n}\n",
        );
    }
    out.push_str(
        "
/// The locks this thread holds through a Mutex of this header, in the order it took them. Every waited
/// acquisition is strictly below all of them, so a thread holds at most one per level, plus its tries.
class Held
{
public:
    struct Entry
    {
        Lock lock;
        const void * identity;
    };
    static constexpr std::size_t capacity = 64;

    /// The first held lock under which `taken` may not be waited for, or nullptr. `nests`: `taken` is an element of an
    /// ascending array, which may be taken under its other elements (the model orders them by index).
    static const Entry * forbids(Lock taken, bool nests = false) noexcept
    {
        const Stack & s = stack();
        for (std::size_t i = 0; i < s.size; ++i)
            if (!may_take(s.entries[i].lock, taken) && !(nests && s.entries[i].lock == taken))
                return &s.entries[i];
        return nullptr;
    }
",
    );
    if !effects.is_empty() {
        out.push_str(
            "
    /// The first held lock that may not be held across `effect`, or nullptr.
    static const Entry * forbids(Effect effect) noexcept
    {
        const Stack & s = stack();
        for (std::size_t i = 0; i < s.size; ++i)
            if (!may_hold_across(s.entries[i].lock, effect))
                return &s.entries[i];
        return nullptr;
    }
",
        );
    }
    out.push_str(
        "
    static std::size_t depth() noexcept { return stack().size; }

    /// The first held lock with a level, other than the one at `identity`, or nullptr: a wait with no deadline, which
    /// may not end, is not under it (danger host's waits).
    static const Entry * leveled_besides(const void * identity) noexcept
    {
        const Stack & s = stack();
        for (std::size_t i = 0; i < s.size; ++i)
            if (s.entries[i].identity != identity && lock_levels[static_cast<std::uint32_t>(s.entries[i].lock)] != UINT32_MAX)
                return &s.entries[i];
        return nullptr;
    }

    /// Whether this thread holds the lock at `identity` through this header.
    static bool holds(const void * identity) noexcept
    {
        const Stack & s = stack();
        for (std::size_t i = 0; i < s.size; ++i)
            if (s.entries[i].identity == identity)
                return true;
        return false;
    }

    /// After the lock is held. More than `capacity` at once is no order the model has: abort.
    static void enter(Lock lock, const void * identity) noexcept
    {
        Stack & s = stack();
        if (s.size == capacity)
            std::abort();
        s.entries[s.size++] = Entry{lock, identity};
    }

    /// Before the lock is let go: the latest entry of `identity`. Release order is free, as a
    /// std::unique_lock may unlock out of nesting order.
    static void leave(const void * identity) noexcept
    {
        Stack & s = stack();
        for (std::size_t i = s.size; i-- > 0;)
        {
            if (s.entries[i].identity == identity)
            {
                for (std::size_t j = i + 1; j < s.size; ++j)
                    s.entries[j - 1] = s.entries[j];
                --s.size;
                return;
            }
        }
        /// A lock released by a thread that does not hold it: std::mutex says that is undefined.
        std::abort();
    }

private:
    struct Stack
    {
        Entry entries[capacity];
        std::size_t size = 0;
    };

    static Stack & stack() noexcept
    {
        thread_local Stack s;
        return s;
    }
};

/// A Host that writes no trace; a refusal aborts.
struct Untraced
{
    struct State
    {
    };
    template <Lock>
    static void acquired(State &, const void *, bool) noexcept
    {
    }
    template <Lock>
    static void released(State &, const void *) noexcept
    {
    }
    template <Lock>
    static void out_of_order(State &, const void *, Lock) noexcept
    {
    }
",
    );
    if !effects.is_empty() {
        out.push_str("    static void held_across(Lock, Effect) noexcept\n    {\n    }\n");
    }
    out.push_str(
        "};

/// `Nests`: an element of an ascending array, which a thread may hold several of (the model orders them by index, and
/// `danger locks --trace` judges that order); Held checks its order against the other locks.
template <Lock L, class Host, class Backing = std::mutex, bool Nests = false>
class DANGER_TSA_CAPABILITY Mutex
{
public:
    static constexpr Lock lock_id = L;
    static constexpr std::uint32_t level = lock_levels[static_cast<std::uint32_t>(L)];

    Mutex() = default;
    Mutex(const Mutex &) = delete;
    Mutex & operator=(const Mutex &) = delete;

    void lock() DANGER_TSA_ACQUIRE()
    {
        admit();
        backing.lock();
        held(false);
    }

    bool try_lock() DANGER_TSA_TRY_ACQUIRE(true)
    {
        if (!backing.try_lock())
            return false;
        held(true);
        return true;
    }

    void unlock() DANGER_TSA_RELEASE()
    {
        let_go();
        backing.unlock();
    }

    /// A Backing with shared ownership (std::shared_mutex): instantiated only where it is called.
    void lock_shared() DANGER_TSA_ACQUIRE_SHARED()
    {
        admit();
        backing.lock_shared();
        held(false);
    }

    bool try_lock_shared() DANGER_TSA_TRY_ACQUIRE_SHARED(true)
    {
        if (!backing.try_lock_shared())
            return false;
        held(true);
        return true;
    }

    void unlock_shared() DANGER_TSA_RELEASE_SHARED()
    {
        let_go();
        backing.unlock_shared();
    }

private:
    void admit()
    {
        if (const Held::Entry * outer = Held::forbids(L, Nests))
        {
            Host::template out_of_order<L>(state, this, outer->lock);
            std::abort();
        }
    }

    void held(bool tried) noexcept
    {
        Held::enter(L, this);
        Host::template acquired<L>(state, this, tried);
    }

    void let_go() noexcept
    {
        Host::template released<L>(state, this);
        Held::leave(this);
    }

    Backing backing;
    typename Host::State state{};
};

/// Holds a Mutex of this header for a scope, as std::lock_guard does, but visible to Clang's analysis
/// whatever the standard library: `danger::locks::Guard lock(m);`.
template <class M>
class DANGER_TSA_SCOPED Guard
{
public:
    explicit Guard(M & mutex_) DANGER_TSA_ACQUIRE(mutex_) : mutex(mutex_) { mutex.lock(); }
    ~Guard() DANGER_TSA_RELEASE() { mutex.unlock(); }
    Guard(const Guard &) = delete;
    Guard & operator=(const Guard &) = delete;

private:
    M & mutex;
};

/// `danger::locks::Guard lock(m);` deduces M; the guide says so, as `-Wctad-maybe-unsupported` asks.
template <class M>
Guard(M &) -> Guard<M>;
",
    );
    let gated: Vec<&Lock> = all.iter().filter(|l| l.gate.is_some()).collect();
    if !gated.is_empty() {
        out = out.replacen("#include <mutex>\n", "#include <chrono>\n#include <condition_variable>\n#include <mutex>\n", 1);
        out.push_str(GATED_MUTEX);
    }
    if !effects.is_empty() {
        out.push_str(
            "
/// Refuses `effect` under a held lock that may not be held across it.
template <class Host>
void blocking(Effect effect)
{
    if (const Held::Entry * held = Held::forbids(effect))
    {
        Host::held_across(held->lock, effect);
        std::abort();
    }
}

/// Around one blocking effect E: blocking<Host>(E) when it begins.
template <Effect E, class Host>
class Blocking
{
public:
    Blocking() { blocking<Host>(E); }
    Blocking(const Blocking &) = delete;
    Blocking & operator=(const Blocking &) = delete;
};
",
        );
    }
    out.push_str("\n/// Each scalar mutex of the model, by its name: `danger::locks::mutex::NAME<Host>`.\nnamespace mutex\n{\n");
    let scalar: Vec<&Lock> = all.iter().filter(|l| l.kind == "mutex").collect();
    for l in &scalar {
        let id = ident_of(&l.name);
        let level = l.level.map_or("no level".to_string(), |v| format!("level {v}"));
        let across = l.across.as_ref().map_or("no blocking effect".to_string(), |a| a.effects.join(", "));
        writeln!(out, "/// `{}` ({}): {level}, held across {across}.", l.name, l.host).unwrap();
        let ty = if l.gate.is_some() { "GatedMutex" } else { "Mutex" };
        writeln!(out, "template <class Host, class Backing = std::mutex>\nusing {id} = {ty}<Lock::{id}, Host, Backing>;").unwrap();
    }
    out.push_str("}\n");
    let arrays: Vec<&Lock> = all.iter().filter(|l| l.kind == "array" && l.gate.is_none()).collect();
    if !arrays.is_empty() {
        out.push_str("\n/// The element type of each array of mutexes, by its name: `danger::locks::element::NAME<Host>`, one lock of\n/// the array (a C++ object per element, such as a member of a per-partition struct).\nnamespace element\n{\n");
        for l in &arrays {
            let id = ident_of(&l.name);
            let level = l.level.map_or("no level".to_string(), |v| format!("level {v}"));
            let nests = l.ascending;
            let order = if nests { "its elements nested in ascending index order" } else { "one element at a time" };
            writeln!(out, "/// `{}` ({}): {level}, {order}.", l.name, l.host).unwrap();
            writeln!(out, "template <class Host, class Backing = std::mutex>\nusing {id} = Mutex<Lock::{id}, Host, Backing, {nests}>;").unwrap();
        }
        out.push_str("}\n");
    }
    if !gated.is_empty() {
        out.push_str("\n/// Each lock `gated by` a condition variable, by its name: `danger::locks::gated::NAME<Host>`, the type of the\n/// lock (of each element, for an array).\nnamespace gated\n{\n");
        for l in &gated {
            let id = ident_of(&l.name);
            let level = l.level.map_or("no level".to_string(), |v| format!("level {v}"));
            let nests = l.kind == "array" && l.ascending;
            writeln!(out, "/// `{}` ({}): {} {level}, gated by `{}`{}.", l.name, l.host, l.kind, l.gate.as_deref().unwrap_or(""), if nests { ", its elements nested in ascending index order" } else { "" }).unwrap();
            writeln!(out, "template <class Host, class Backing = std::mutex>\nusing {id} = GatedMutex<Lock::{id}, Host, Backing, {nests}>;").unwrap();
        }
        out.push_str("}\n");
    }
    out.push_str("}\n\n");
    for l in all.iter().filter(|l| l.kind == "mutex" || l.kind == "array") {
        let member = l.class.as_ref().map_or(l.host.clone(), |c| c.1.clone());
        // A member is declared by name: a host name that is an expression (`sync->mutex`) has no macro.
        if member.is_empty() || !member.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') || member.starts_with(|c: char| c.is_ascii_digit()) {
            continue;
        }
        let id = ident_of(&l.name);
        if l.kind == "array" {
            // One element: the member of the per-element object (`PartitionSync::mutex`). An array in no class is a
            // C++ array, which no one member declares.
            if l.class.is_none() {
                continue;
            }
            let ns = if l.gate.is_some() { "gated" } else { "element" };
            writeln!(out, "#define DANGER_MUTEX_{id}(...) ::danger::locks::{ns}::{id}<__VA_ARGS__> {member} DANGER_LOCK_ORDER_{id}").unwrap();
            continue;
        }
        let ty = if l.gate.is_some() { "GatedMutex" } else { "Mutex" };
        writeln!(out, "#define DANGER_MUTEX_{id}(...) ::danger::locks::{ty}<::danger::locks::Lock::{id}, __VA_ARGS__> {member} DANGER_LOCK_ORDER_{id}").unwrap();
    }
    out
}

// ---------------------------------------------------------------------------------------------
// A host's lock trace against the rules.

/// A lock or units a thread of the trace holds.
#[derive(Debug, Clone)]
struct Taken {
    lock: String,
    index: Option<u64>,
    units: u64,
    line: usize,
}

impl Taken {
    fn named(&self) -> String {
        match self.index {
            Some(i) => format!("{}[{i}]", self.lock),
            None => self.lock.clone(),
        }
    }
}

/// What a replay found.
#[derive(Debug)]
pub enum Replayed {
    /// Every event keeps the rules: the events, the threads, and what is still held at the end.
    Kept { events: usize, threads: usize, open: usize },
    /// The first event that breaks a rule, its rule, why, and what its thread holds.
    Broken { line: usize, thread: String, rule: &'static str, message: String, held: Vec<(String, usize)> },
}

/// Replays `text`, one JSON object per line, against the locks and effects of `program`. An error is
/// a line that is not an event of the program's words.
pub fn replay(program: &Program, text: &str) -> std::result::Result<Replayed, String> {
    replay_with(program, text, None)
}

/// `replay`, and with `host` (`danger trace check`) also the events of the model's cells, waits, tasks, jobs,
/// anchors and stops (`{"op": "transition", "name": "drop_state.tomb"}`), each of which must name one the model
/// declares, and an effect's `begin` gives its `args` as the model declares them.
pub fn replay_with(program: &Program, text: &str, host: Option<&crate::parser::cells::Emitted>) -> std::result::Result<Replayed, String> {
    use crate::cargo::json::Json;
    let all = locks(program);
    let mut held: BTreeMap<String, Vec<Taken>> = BTreeMap::new();
    let mut busy: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
    let mut used: BTreeMap<String, u64> = BTreeMap::new();
    let mut events = 0;
    for (k, raw) in text.lines().enumerate() {
        let line = k + 1;
        if raw.trim().is_empty() {
            continue;
        }
        let event = Json::parse(raw).map_err(|e| format!("line {line}: {e}"))?;
        let thread = match event.get("thread") {
            Json::Str(s) => s.clone(),
            Json::Number(n) => format!("{n}"),
            _ => return Err(format!("line {line}: an event names its `thread`, a string or a number")),
        };
        let number = |key: &str| -> std::result::Result<Option<u64>, String> {
            match event.get(key) {
                Json::Null => Ok(None),
                Json::Number(n) if *n >= 0.0 && n.fract() == 0.0 => Ok(Some(*n as u64)),
                _ => Err(format!("line {line}: `{key}` is a whole number")),
            }
        };
        let op = event.get("op").text().to_owned();
        events += 1;
        let mine = held.entry(thread.clone()).or_default();
        let broken = |rule: &'static str, message: String, mine: &[Taken]| Replayed::Broken { line, thread: thread.clone(), rule, message, held: mine.iter().map(|t| (t.named(), t.line)).collect() };
        match op.as_str() {
            "acquire" | "release" => {
                let name = event.get("lock").text();
                let Some(lock) = all.iter().find(|l| l.name == name || l.host == name) else {
                    if host.is_some() {
                        return Ok(broken("undeclared", format!("thread {thread} takes or lets go `{name}`, and the model declares no such lock"), mine));
                    }
                    return Err(format!("line {line}: no lock `{name}` in the model"));
                };
                let index = number("index")?;
                if (lock.kind == "array") != index.is_some() {
                    return Err(format!("line {line}: `{}` {}", lock.name, if index.is_some() { "is not an array: an event of it has no `index`" } else { "is an array of locks: its event gives the `index`" }));
                }
                let units = number("n")?.unwrap_or(1);
                if op == "release" {
                    let Some(at) = mine.iter().rposition(|t| t.lock == lock.name && t.index == index) else {
                        let what = Taken { lock: lock.name.clone(), index, units, line }.named();
                        return Ok(broken("release", format!("thread {thread} releases `{what}`, which it does not hold"), mine));
                    };
                    let t = mine.remove(at);
                    if lock.kind == "semaphore" {
                        *used.entry(lock.name.clone()).or_default() -= t.units.min(used[&lock.name]);
                    }
                    continue;
                }
                let taken = Taken { lock: lock.name.clone(), index, units, line };
                let tried = matches!(event.get("try"), Json::Bool(true));
                if let Some(same) = mine.iter().find(|t| t.lock == lock.name && t.index == index) {
                    if !tried {
                        return Ok(broken("self", format!("thread {thread} takes `{}` again, which it took at line {}: it would wait for itself", taken.named(), same.line), mine));
                    }
                }
                if lock.kind != "semaphore" {
                    let other = held.iter().find(|(t, h)| **t != thread && h.iter().any(|h| h.lock == lock.name && h.index == index));
                    if let Some((other, h)) = other {
                        let at = h.iter().find(|h| h.lock == lock.name && h.index == index).map_or(0, |h| h.line);
                        let mine = &held[&thread];
                        return Ok(broken("exclusive", format!("thread {thread} takes `{}`, which thread {other} holds since line {at}: the trace has two holders of one lock", taken.named()), mine));
                    }
                }
                let mine = held.get_mut(&thread).unwrap();
                // A try never waits, so it is in no order; what it takes is held as any lock is.
                if !tried {
                    if let Some((message, rule)) = out_of_order(program, &all, lock, index, mine) {
                        return Ok(broken(rule, message, mine));
                    }
                    if let Some((effect, began)) = busy.get(&thread).and_then(|b| b.last()) {
                        return Ok(broken("inside-effect", format!("thread {thread} takes `{}` inside the effect `{effect}` that began at line {began}: an effect is one step of the model", taken.named()), mine));
                    }
                }
                if lock.kind == "semaphore" {
                    let cap = program.discipline.semaphores.get(&lock.name).and_then(|c| count(program, c));
                    let now = used.entry(lock.name.clone()).or_default();
                    *now += units;
                    if let Some(cap) = cap {
                        if *now > cap {
                            let total = *now;
                            return Ok(broken("capacity", format!("thread {thread} takes {units} of `{}`, and {total} are then out of {cap}: the host has more units than the model", lock.name), mine));
                        }
                    }
                }
                mine.push(taken);
            }
            "begin" | "end" => {
                let name = event.get("effect").text();
                let Some(effect) = program.effects.iter().find(|e| e.name == name) else {
                    if host.is_some() {
                        return Ok(broken("undeclared", format!("thread {thread} performs `{name}`, and the model declares no such effect"), mine));
                    }
                    return Err(format!("line {line}: no effect `{name}` in the model"));
                };
                if op == "begin" && (host.is_some() || !event.get("args").is_null()) {
                    if let Err(why) = effect_args(effect, event.get("args")) {
                        if host.is_some() {
                            return Ok(broken("undeclared", format!("thread {thread}: {why}"), mine));
                        }
                        return Err(format!("line {line}: {why}"));
                    }
                }
                let open = busy.entry(thread.clone()).or_default();
                if op == "end" {
                    match open.iter().rposition(|(e, _)| e == name) {
                        Some(at) => {
                            open.remove(at);
                        }
                        None => return Ok(broken("end", format!("thread {thread} ends the effect `{name}`, which it did not begin"), mine)),
                    }
                    continue;
                }
                open.push((name.to_owned(), line));
                let leveled = |t: &&Taken| all.iter().find(|l| l.name == t.lock).is_some_and(|l| l.level.is_some());
                if effect.waits {
                    if let Some(t) = mine.iter().rev().find(leveled) {
                        return Ok(broken("wait", format!("thread {thread} begins `{name}`, which waits, while holding `{}` (line {}): a leveled lock is not held across a wait", t.named(), t.line), mine));
                    }
                }
                if effect.blocking {
                    if let Some(t) = mine.iter().rev().filter(leveled).find(|t| !program.discipline.held_across(&t.lock, name)) {
                        return Ok(broken(
                            "blocking",
                            format!("thread {thread} begins the blocking effect `{name}` while holding `{}` (line {}), which does not say `held across {name}`", t.named(), t.line),
                            mine,
                        ));
                    }
                }
            }
            other => match host {
                Some(emitted) => {
                    if let Err(why) = host_event(emitted, other, &event) {
                        return Ok(broken("undeclared", format!("thread {thread}: {why}"), mine));
                    }
                }
                None => return Err(format!("line {line}: `op` is acquire, release, begin or end, not `{other}`")),
            },
        }
    }
    Ok(Replayed::Kept { events, threads: held.len().max(busy.len()), open: held.values().map(Vec::len).sum() })
}

/// The `args` of an effect's `begin`: one value per argument the model declares, each of its type.
fn effect_args(effect: &crate::ast::Effect, args: &crate::cargo::json::Json) -> std::result::Result<(), String> {
    use crate::cargo::json::Json;
    let declared: Vec<String> = effect.params.iter().map(|(n, t)| format!("{n}: {}", crate::lexer::render(t))).collect();
    let Json::Array(values) = args else {
        return Err(format!("the begin of `{}` gives its `args`, [..] of ({}) as the model declares them", effect.name, declared.join(", ")));
    };
    if values.len() != effect.params.len() {
        return Err(format!("`{}` takes {} argument{} ({}), and the event gives {}", effect.name, effect.params.len(), if effect.params.len() == 1 { "" } else { "s" }, declared.join(", "), values.len()));
    }
    for ((n, t), v) in effect.params.iter().zip(values) {
        let ty = crate::lexer::render(t);
        let ok = match (crate::parser::cells::Ty::read(&ty), v) {
            (Some(crate::parser::cells::Ty::Bool), Json::Bool(_)) => true,
            (Some(crate::parser::cells::Ty::Bool), Json::Number(x)) => *x == 0.0 || *x == 1.0,
            (Some(crate::parser::cells::Ty::Int(bits)), Json::Number(x)) => *x >= 0.0 && x.fract() == 0.0 && (bits == 64 || *x < (1u64 << bits) as f64),
            (Some(_), _) => false,
            (None, _) => true,
        };
        if !ok {
            return Err(format!("`{}`'s argument `{n}` is a `{ty}`, and the event gives {}", effect.name, shown(v)));
        }
    }
    Ok(())
}

/// A JSON value, as a message names it.
fn shown(v: &crate::cargo::json::Json) -> String {
    use crate::cargo::json::Json;
    match v {
        Json::Null => "nothing".into(),
        Json::Bool(b) => b.to_string(),
        Json::Number(n) => n.to_string(),
        Json::Str(t) => crate::cli::quoted(t),
        Json::Array(_) => "an array".into(),
        Json::Object(_) => "an object".into(),
    }
}

/// The ops of the events of `danger host`'s types, and the names each may take.
pub const HOST_OPS: [&str; 12] = ["transition", "refused", "wait", "woke", "notify", "activate", "schedule", "deactivate", "job_start", "job_end", "anchor_release", "stop"];

/// An event of a cell, wait, task, job, anchor or stop: its `name` must be one the model declares.
fn host_event(e: &crate::parser::cells::Emitted, op: &str, event: &crate::cargo::json::Json) -> std::result::Result<(), String> {
    let (what, names): (&str, Vec<String>) = match op {
        "transition" | "refused" => ("transition", e.cells.iter().flat_map(|c| c.transitions.iter().map(move |t| format!("{}.{}", c.name, t.name))).collect()),
        // The wait's own name (`CELL.W`, as `wait_names` writes it), or its cell's.
        "wait" | "woke" => ("wait", e.cells.iter().flat_map(|c| c.waits.iter().map(move |w| format!("{}.{}", c.name, w.name)).chain(c.has_condvar().then(|| c.name.clone()))).collect()),
        "notify" => ("cell with a condition variable", e.cells.iter().filter(|c| c.has_condvar()).map(|c| c.name.clone()).collect()),
        "activate" | "schedule" | "deactivate" => ("task", e.works.iter().filter(|w| w.task).map(|w| w.name.clone()).collect()),
        "job_start" | "job_end" => ("job", e.works.iter().filter(|w| !w.task).map(|w| w.name.clone()).collect()),
        "anchor_release" => ("anchor", e.anchors.iter().map(|a| a.name.clone()).collect()),
        "stop" => ("stop", e.stops.iter().map(|s| s.name.clone()).collect()),
        other => return Err(format!("`op` is acquire, release, begin, end or one of {}, not `{other}`", HOST_OPS.join(", "))),
    };
    let name = event.get("name").text();
    if !names.iter().any(|n| n == name) {
        let known = if names.is_empty() { "none".to_string() } else { names.join(", ") };
        return Err(format!("the model declares no {what} `{name}` (it has {known})"));
    }
    if op == "woke" && !event.get("how").is_null() && !["ready", "timed_out", "stopped"].contains(&event.get("how").text()) {
        return Err(format!("a wait ends `ready`, `timed_out` or `stopped`, not {}", shown(event.get("how"))));
    }
    Ok(())
}

/// Why taking `lock` (at `index`) while holding `mine` breaks the order, if it does.
fn out_of_order(program: &Program, all: &[Lock], lock: &Lock, index: Option<u64>, mine: &[Taken]) -> Option<(String, &'static str)> {
    let level_of = |name: &str| all.iter().find(|l| l.name == name).and_then(|l| l.level);
    for t in mine.iter().rev() {
        let Some(outer) = level_of(&t.lock) else { continue };
        let what = Taken { lock: lock.name.clone(), index, units: 0, line: 0 }.named();
        match lock.level {
            None => return Some((format!("`{what}` has no level, and is taken while holding `{}` (level {outer}, line {})", t.named(), t.line), "order")),
            Some(inner) if inner < outer => {}
            Some(inner) if inner == outer && t.lock == lock.name && lock.kind == "array" => {
                if !program.discipline.ascending.contains(&lock.name) {
                    return Some((format!("`{what}` is taken while holding `{}` (line {}): the elements of `{}` are held one at a time", t.named(), t.line, lock.name), "order"));
                }
                if index <= t.index {
                    return Some((format!("`{what}` is taken while holding `{}` (line {}): `{}` is `ascending`, so a later element has a higher index", t.named(), t.line, lock.name), "order"));
                }
            }
            Some(inner) => {
                return Some((format!("`{what}` (level {inner}) is taken while holding `{}` (level {outer}, line {}): a nested lock must have a strictly lower level", t.named(), t.line), "order"))
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------------------------
// `danger locks`.

pub(crate) fn run(options: &[std::ffi::OsString]) -> std::result::Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let usage = "usage: danger locks FILE.dg [--plan EXECUTOR.dg] [--trace TRACE.jsonl] [--header OUT.h | --header -] [--guards] [--json]";
    let (mut file, mut trace, mut header_to, mut json, mut with_guards) = (None, None, None, false, false);
    let mut plans: Vec<String> = Vec::new();
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--trace" => trace = Some(it.next().ok_or("--trace takes a file of host lock events, one JSON object per line")?.clone()),
            "--header" => header_to = Some(it.next().ok_or("--header takes the file to write, or - for stdout")?.clone()),
            "--plan" => plans.push(it.next().ok_or("--plan takes an executor whose `share lane .. semaphore(NAME)` names a semaphore of the model")?.clone()),
            "--json" | "--brief" => json = true,
            "--guards" => with_guards = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help locks`.")),
            a => {
                if file.replace(a.to_owned()).is_some() {
                    return Err("danger locks takes one .dg file".into());
                }
            }
        }
    }
    let file: String = file.ok_or(usage)?;
    if with_guards && header_to.is_none() {
        return Err("--guards adds the locks as C++ types to the header: give it --header OUT.h (or -)".into());
    }
    let path = Path::new(&file);
    let program = crate::gates::load(path)?;
    // The rules are the compiler's: a program that breaks them has no table to hold a trace against.
    // At the model's sizes: a `model` block's values count the members of each process.
    let mut model = program.for_model();
    model.apply_model(None).map_err(|e| format!("{file}: {}", e.message))?;
    crate::sema::analyze(&model).map_err(|e| format!("{file}: line {}: {}", e.line, e.message))?;
    let plans = plans.iter().map(|p| shared_lanes(&model, Path::new(p))).collect::<std::result::Result<Vec<_>, String>>()?;
    if let Some(to) = &header_to {
        let text = if with_guards { guards(&file, &program) } else { header(&file, &program) };
        if to == "-" {
            print!("{text}");
        } else {
            std::fs::write(to, text).map_err(|e| format!("cannot write {to}: {e}"))?;
            if !json {
                eprintln!("danger: wrote {to}");
            }
        }
        if trace.is_none() {
            return Ok(ExitCode::SUCCESS);
        }
    }
    let q = crate::cli::quoted;
    let Some(trace) = trace else {
        if json {
            crate::cli::brief::emit(&table_json(&file, &model, &plans));
        } else {
            print!("{}", table_text(&model, &plans));
        }
        return Ok(ExitCode::SUCCESS);
    };
    let text = std::fs::read_to_string(&trace).map_err(|e| format!("cannot read {trace}: {e}"))?;
    let found = match replay(&model, &text) {
        Ok(found) => found,
        Err(why) if json => {
            crate::cli::brief::emit(&format!("{{\"version\":1,\"command\":\"locks\",\"input\":{},\"trace\":{},\"exit_code\":4,\"outcome\":\"invalid\",\"reason\":{}}}", q(&file), q(&trace), q(&why)));
            return Ok(ExitCode::from(4));
        }
        Err(why) => return Err(format!("{trace}: {why}")),
    };
    match found {
        Replayed::Kept { events, threads, open } => {
            if json {
                crate::cli::brief::emit(&format!(
                    "{{\"version\":1,\"command\":\"locks\",\"input\":{},\"trace\":{},\"exit_code\":0,\"outcome\":\"kept\",\"events\":{events},\"threads\":{threads},\"held_at_end\":{open}}}",
                    q(&file),
                    q(&trace)
                ));
            } else {
                println!("KEPT: {events} events of {threads} threads keep the lock order and the blocking rules{}", if open > 0 { format!("; {open} still held at the end") } else { String::new() });
            }
            Ok(ExitCode::SUCCESS)
        }
        Replayed::Broken { line, thread, rule, message, held } => {
            if json {
                let held: Vec<String> = held.iter().map(|(n, l)| format!("{{\"lock\":{},\"line\":{l}}}", q(n))).collect();
                crate::cli::brief::emit(&format!(
                    "{{\"version\":1,\"command\":\"locks\",\"input\":{},\"trace\":{},\"exit_code\":1,\"outcome\":\"broken\",\"line\":{line},\"thread\":{},\"rule\":{},\"message\":{},\"held\":[{}]}}",
                    q(&file),
                    q(&trace),
                    q(&thread),
                    q(rule),
                    q(&message),
                    held.join(",")
                ));
            } else {
                println!("BROKEN: line {line}: {message}");
                for (name, at) in &held {
                    println!("  thread {thread} holds `{name}`, taken at line {at}");
                }
            }
            Ok(ExitCode::from(1))
        }
    }
}
