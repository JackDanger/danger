//! The execution machinery of a host process, written as Danger: the model clock, condition
//! variables, scheduled tasks, thread pools, and callbacks that a foreign thread delivers
//! (docs/host.md).
//!
//! ```text
//! clock;                                       time: `sleep for D;`, `wait .. for D`, `schedule T after D;`
//! condvar NAME [spurious N];                   a condition variable; N wakeups without a notify in a run
//! pool NAME threads T [queue Q];               T threads; with jobs, at most Q of them queued
//! task NAME [on POOL] { .. }                   a BackgroundSchedulePool task
//! job NAME[(x: u64)] on POOL { .. }            what a job submitted to POOL runs
//! events NAME capacity C;                      a foreign thread that runs callbacks in order
//! callback NAME[(x: u64)] on EVENTS { .. }     code that EVENTS' thread, or any thread inline, runs
//! ```
//!
//! Statements: `sleep for D;`, `wait CV [once] until COND [for D];` as a statement of a `lock`
//! block (also `let ok = wait ..;`), `notify_one CV;`, `notify_all CV;`, `schedule T [after D];`,
//! `deactivate T;`, `activate T;`, `activate_and_schedule T;`, `submit JOB(e);`,
//! `let ok = submit JOB(e);`, `join POOL;`, `fire CB(e) [inline];`, `acquire S(K) for D { .. } else
//! { .. }`, and `__dg_busy E ID for T;`, the ticks of a `blocking for D` call (src/parser/effects.rs).
//! The guard of a wait on `__host` says to `sema` what it waits for: `__hs` the clock, `__hb_E` an
//! effect's ticks, `__hq` a timed acquire, `__hj_POOL` a join, `__hw` a worker's next job,
//! `__he` the end of every job, `__h` anything else. In claims: `T.scheduled()`,
//! `T.running()`, `T.active()`, `CV.waiters()`, `POOL.free()`, `POOL.queued()`, `POOL.busy()`,
//! `EVENTS.queued()`.
//!
//! Everything is one `shared __host: Mutex<[u64; N]> level 0`, a word per thread and per object,
//! taken only for one step and never while waiting on another lock, so that it may be taken under
//! any lock of level 1 or more, as an effect's spec is. A thread waits on its own word. The clock is
//! the proc `clock`, `idle`: it moves only when no fair process can, so local work takes no time.
//! Each of its steps is one tick, which counts down every armed timer and wakes the threads and
//! tasks whose timer ran out. When nothing at all can move and no timer is armed, a tick wakes each
//! thread that waits on a condition variable without a timeout, which then reports a lost wakeup
//! if its condition holds, and otherwise stays asleep for ever.

use crate::diag::{Error, Result};
use crate::lexer::{render, Token};
use crate::sugar::toks;

type Tokens = Vec<Token>;

/// Names, beside a `wait`, its condition as a claim reads it, for `wakeups::judge`, which takes it out.
pub(super) const ASKED: &str = "__dg_asked";

struct Cv {
    name: String,
    spurious: Option<Tokens>,
    line: u32,
    /// The condition variable of a semaphore's timed acquires (`__sem_S`): no claims of its own.
    hidden: bool,
}

struct Task {
    name: String,
    pool: Option<String>,
    body: Tokens,
    line: u32,
}

struct Pool {
    name: String,
    threads: Tokens,
    queue: Option<Tokens>,
    line: u32,
}

struct Job {
    name: String,
    param: Option<(String, Tokens)>,
    /// `where E`: what every argument the job is submitted with keeps, which `submit` asserts and the
    /// proof of the pool's queue then knows of each queued job.
    bound: Option<Tokens>,
    pool: String,
    body: Tokens,
    line: u32,
}

struct Events {
    name: String,
    capacity: Tokens,
    line: u32,
}

struct Callback {
    name: String,
    param: Option<(String, Tokens)>,
    events: String,
    body: Tokens,
    line: u32,
}

#[derive(Default)]
struct Host {
    clock: Option<u32>,
    cvs: Vec<Cv>,
    tasks: Vec<Task>,
    pools: Vec<Pool>,
    jobs: Vec<Job>,
    events: Vec<Events>,
    callbacks: Vec<Callback>,
    /// How many threads each user `proc` or `machine` set has.
    sizes: Vec<String>,
    /// The name of each of those sets, and the low end of its range if it has one.
    users: Vec<(String, Option<String>)>,
    /// The condition variables that some wait with a timeout waits on.
    timed: std::cell::RefCell<std::collections::BTreeSet<String>>,
    /// Fresh names for the locals of each `wait`.
    fresh: std::cell::Cell<usize>,
    /// `shared L: .. gated by CV ..;`: the lock, the condition variable each release of it notifies,
    /// and the line.
    gated: Vec<(String, String, u32)>,
    /// The word of the thread whose code is being written: its number among all threads, from its
    /// process set's place and its index, so that no statement needs `me`, which the prover does
    /// not read. A `machine`'s handlers keep `me.index()`.
    me: std::cell::RefCell<String>,
    /// How many user `proc` and `machine` items the writing has passed.
    passed: std::cell::Cell<usize>,
    /// The functions that take a step of their own, so that no claim can call them.
    stepping: std::collections::BTreeSet<String>,
    /// The functions whose bodies wait for a condition.
    waiting: std::collections::BTreeSet<String>,
}

fn deeper(t: &Token) -> i32 {
    match t.text.as_str() {
        "(" | "[" | "{" => 1,
        ")" | "]" | "}" => -1,
        _ => 0,
    }
}

/// Where the bracket that `tokens[open]` opens closes.
fn close_of(tokens: &[Token], open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(open) {
        depth += deeper(t);
        if depth == 0 {
            return Some(k);
        }
    }
    None
}

/// The first `{` at the depth of `from`, or a `;` there, whichever comes first.
fn next_at_depth(tokens: &[Token], from: usize, what: &[&str]) -> Option<usize> {
    let mut depth = 0i32;
    for (k, t) in tokens.iter().enumerate().skip(from) {
        if depth == 0 && what.iter().any(|w| t.is(w)) {
            return Some(k);
        }
        depth += deeper(t);
        if depth < 0 {
            return None;
        }
    }
    None
}

fn is_item_start(tokens: &[Token], i: usize) -> bool {
    i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "]")
}

fn is_stmt_start(tokens: &[Token], i: usize) -> bool {
    i == 0 || matches!(tokens[i - 1].text.as_str(), ";" | "}" | "{")
}

fn text(tokens: &[Token]) -> String {
    render(tokens)
}

/// A thread's wait for `ticks` of the clock on its own word, under the guard `guard`, which says to
/// `sema` what the wait is. `effect`, when not 0, marks the word as inside that effect (`p.in_effect(E)`)
/// until the wait ends.
fn timer(guard: &str, ticks: &str, effect: u64, me: &str) -> String {
    let mark = if effect == 0 { String::new() } else { format!(" {guard}[{me}] |= {effect}u64 << 17;") };
    format!(
        "{{ lock {guard} = __host {{ __host_sleep(&mut *{guard}, {me}, ({ticks}) as u64);{mark} }} lock {guard} = __host until ({guard}[{me}] & 255) != 0 {{ {guard}[{me}] = 0; }} }}"
    )
}

/// `(x: T)` after a name: the parameter, if there is one, and where the tokens go on.
fn param(tokens: &[Token], at: usize, line: u32, what: &str) -> Result<(Option<(String, Tokens)>, usize)> {
    if !tokens.get(at).is_some_and(|t| t.is("(")) {
        return Ok((None, at));
    }
    let close = close_of(tokens, at).ok_or_else(|| Error::at(line, format!("{what}: `(` without its `)`")))?;
    let inner = &tokens[at + 1..close];
    if inner.is_empty() {
        return Ok((None, close + 1));
    }
    match inner {
        [name, colon, ty @ ..] if name.is_ident() && colon.is(":") && !ty.is_empty() => {
            let unsigned = matches!(text(ty).as_str(), "u8" | "u16" | "u32" | "u64" | "usize");
            if !unsigned {
                return Err(Error::at(line, format!("{what}: its one parameter is an unsigned integer, `x: u64`, which a queue entry carries")));
            }
            Ok((Some((name.text.clone(), ty.to_vec())), close + 1))
        }
        _ => Err(Error::at(line, format!("{what} takes at most one parameter, written `(x: u64)`"))),
    }
}

/// `expr` with each `x` of it, but for a field or a path named so, written `with`.
fn substituted(expr: &[Token], x: &str, with: &str) -> String {
    let mut out: Vec<String> = Vec::new();
    for (k, t) in expr.iter().enumerate() {
        let qualified = k > 0 && (expr[k - 1].is(".") || expr[k - 1].is("::"));
        out.push(if t.is(x) && !qualified { format!("({with})") } else { t.text.clone() });
    }
    out.join(" ")
}

/// Whether `body` binds `x` again, in a `let`, a `for`, a match arm or a closure's parameters, or
/// sets it.
fn binds(body: &[Token], x: &str) -> bool {
    let within = |from: usize, ends: &[&str]| body[from..].iter().take_while(|t| !ends.iter().any(|e| t.is(e))).any(|t| t.is(x));
    body.iter().enumerate().any(|(k, t)| {
        let next = body.get(k + 1);
        (t.is("let") && within(k + 1, &["=", ";"]))
            || (t.is("for") && within(k + 1, &["in"]))
            || (t.is("=>") && body[..k].iter().rev().take_while(|b| !(b.is(",") || b.is("{") || b.is("}") || b.is(";"))).any(|b| b.is(x)))
            || (t.is("|") && body[k + 1..].iter().take(8).take_while(|b| !b.is("|")).all(|b| b.is_ident() || b.is(",") || b.is(":") || b.is("&")) && within(k + 1, &["|"]))
            || (t.is(x) && next.is_some_and(|n| ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="].iter().any(|b| n.is(b))))
    })
}

/// Whether `body` leaves the code it is copied into: a `return`, or a `break` or `continue` that
/// no loop of its own takes.
fn escapes(body: &[Token]) -> Option<&'static str> {
    // Each open brace, and whether it is a loop's body.
    let mut braces: Vec<bool> = Vec::new();
    let mut loop_head: Vec<i32> = Vec::new();
    let mut depth = 0i32;
    for t in body {
        if t.is("loop") || t.is("while") || t.is("for") {
            loop_head.push(depth);
        }
        if t.is("{") {
            let is_loop = loop_head.last() == Some(&depth);
            if is_loop {
                loop_head.pop();
            }
            braces.push(is_loop);
        }
        if t.is("}") {
            braces.pop();
        }
        depth += deeper(t);
        if t.is("return") {
            return Some("return");
        }
        if (t.is("break") || t.is("continue")) && !braces.iter().any(|&l| l) {
            return Some(if t.is("break") { "break" } else { "continue" });
        }
    }
    None
}

impl Host {
    fn any(&self) -> bool {
        self.clock.is_some() || !self.cvs.is_empty() || !self.tasks.is_empty() || !self.pools.is_empty() || !self.events.is_empty()
    }

    fn cv(&self, name: &str) -> Option<usize> {
        self.cvs.iter().position(|c| c.name == name)
    }

    fn task(&self, name: &str) -> Option<usize> {
        self.tasks.iter().position(|t| t.name == name)
    }

    fn pool(&self, name: &str) -> Option<usize> {
        self.pools.iter().position(|p| p.name == name)
    }

    fn job(&self, name: &str) -> Option<usize> {
        self.jobs.iter().position(|j| j.name == name)
    }

    fn event(&self, name: &str) -> Option<usize> {
        self.events.iter().position(|e| e.name == name)
    }

    fn callback(&self, name: &str) -> Option<usize> {
        self.callbacks.iter().position(|c| c.name == name)
    }

    fn has_workers(&self, pool: usize) -> bool {
        self.jobs.iter().any(|j| j.pool == self.pools[pool].name)
    }

    /// Whether `body` waits for a condition that may never come. A lock counts as a wait where it is
    /// taken, the clock ticks, and a semaphore's units come back, since no thread that holds some may wait
    /// for a condition.
    fn waits(&self, body: &[Token], nested: usize) -> bool {
        body.iter().enumerate().any(|(k, t)| {
            let next = body.get(k + 1);
            let names = |found: fn(&Host, &str) -> Option<usize>| next.and_then(|n| found(self, &n.text));
            let start = is_stmt_start(body, k);
            if t.is("until") {
                // `wait CV until COND for D` ends with the clock.
                let timed = k >= 2 && self.cv(&body[if body[k - 1].is("once") { k - 2 } else { k - 1 }].text).is_some() && next_at_depth(body, k, &["for", ";"]).is_some_and(|e| body[e].is("for"));
                return !timed;
            }
            t.is("receive")
                || start && (t.is("join") && names(Host::pool).is_some() || t.is("deactivate") && names(Host::task).is_some())
                || start && nested <= 16 && t.is("fire") && names(Host::callback).is_some_and(|c| self.waits(&self.callbacks[c].body, nested + 1))
                || next.is_some_and(|n| n.is("(")) && self.waiting.contains(&t.text)
        })
    }

    /// The condition of a `wait` as a claim reads it: each `load x` is `x`. None when it does more than read.
    fn claimed(&self, cond: &[Token]) -> Option<Tokens> {
        const STEPS: [&str; 10] = ["store", "swap", "fetch", "cas", "cas_weak", "fence", "choose", "lock", "until", "me"];
        let mut out = Tokens::new();
        let mut k = 0;
        while k < cond.len() {
            let t = &cond[k];
            if STEPS.iter().any(|w| t.is(w)) || self.stepping.contains(&t.text) {
                return None;
            }
            if t.is("load") {
                k += if cond.get(k + 1).is_some_and(|n| n.is("@")) { 3 } else { 1 };
                continue;
            }
            out.push(t.clone());
            k += 1;
        }
        Some(out)
    }

    /// Whether some callback of an events thread waits.
    fn callbacks_wait(&self, events: &Events) -> bool {
        self.callbacks.iter().any(|c| c.events == events.name && self.waits(&c.body, 0))
    }

    /// The word that says whether events thread `e` is in a callback: after all others, and only for
    /// a thread whose callbacks wait.
    fn callback_word(&self, e: usize) -> String {
        let before = self.events[..e].iter().filter(|o| self.callbacks_wait(o)).count();
        format!("({} + {before})", self.events_word(self.events.len()))
    }

    fn needs_clock(&self) -> bool {
        self.clock.is_some() || !self.cvs.is_empty()
    }

    /// The number of threads, as an expression: every user thread, then the host's own. Their words
    /// are for `sleep` and `wait`, which need the clock: without it there are none, and the array's
    /// length is the same for every number of threads.
    fn threads(&self) -> String {
        if !self.needs_clock() {
            return "(0)".into();
        }
        let mut parts: Vec<String> = self.sizes.clone();
        parts.push(format!("{}", usize::from(self.needs_clock()) + self.tasks.len() + self.events.len()));
        for (k, pool) in self.pools.iter().enumerate() {
            if self.has_workers(k) {
                parts.push(format!("({})", text(&pool.threads)));
            }
        }
        format!("({})", parts.join(" + "))
    }

    fn task_word(&self, i: usize) -> String {
        format!("({} + {i})", self.threads())
    }

    fn spurious_word(&self, c: usize) -> String {
        format!("({} + {} + {c})", self.threads(), self.tasks.len())
    }

    /// What a queued job of pool `pool`, read as `kind` and `arg`, is: none, or a job of the pool
    /// with an argument of its parameter's type that its `where` allows.
    fn entry_fact(&self, pool: &str, kind: &str, arg: &str) -> String {
        let mut cases = vec![format!("({kind} == 0 && {arg} == 0)")];
        for (k, job) in self.jobs.iter().filter(|j| j.pool == pool).enumerate() {
            let mut holds = vec![format!("{kind} == {}", k + 1)];
            match &job.param {
                Some((x, ty)) => {
                    let most = match text(ty).as_str() {
                        "u8" => Some(u8::MAX as u64),
                        "u16" => Some(u16::MAX as u64),
                        "u32" => Some(u32::MAX as u64),
                        _ => None,
                    };
                    if let Some(most) = most {
                        holds.push(format!("{arg} <= {most}"));
                    }
                    if let Some(bound) = &job.bound {
                        holds.push(format!("({})", substituted(bound, x, &format!("{arg} as {}", text(ty)))));
                    }
                }
                None => holds.push(format!("{arg} == 0")),
            }
            cases.push(format!("({})", holds.join(" && ")));
        }
        cases.join(" || ")
    }

    fn queue_len(&self, pool: usize) -> String {
        match &self.pools[pool].queue {
            Some(q) if self.has_workers(pool) => format!("({})", text(q)),
            _ => "0".into(),
        }
    }

    /// Whether an argument of one of `params` may fill a whole word. An entry of an `events` queue holds the
    /// number of the callback in its low 8 bits and the argument above it. Then a second word holds the high 8
    /// bits of the argument, after the entries. (A pool's entry is two words, its job and its argument.)
    fn wide<'a>(mut params: impl Iterator<Item = &'a Option<(String, Tokens)>>) -> bool {
        params.any(|p| p.as_ref().is_some_and(|(_, ty)| !["u8", "u16", "u32"].contains(&text(ty).trim())))
    }

    fn wide_callbacks(&self, events: usize) -> bool {
        Self::wide(self.callbacks.iter().filter(|c| c.events == self.events[events].name).map(|c| &c.param))
    }

    /// The code that puts argument `arg` of a `wide` queue in the local `sent`, the argument to pass, and the
    /// code that keeps the high bits once the entry is in the queue at `at`.
    fn sent(wide: bool, sent: &str, arg: &str, at: &str, capacity: &str) -> (String, String, String) {
        match wide {
            true => (format!("let {sent}: u64 = ({arg}) as u64; "), sent.to_owned(), format!("__host_set_high(&mut *__h, {at}, {capacity}, {sent} >> 56);")),
            false => (String::new(), arg.to_owned(), String::new()),
        }
    }

    /// The first word of pool `p`: its threads in use, its running jobs, then its queue's head and
    /// length, and the queue: two words an entry, the job's kind (0 for none) and its argument.
    fn pool_word(&self, p: usize) -> String {
        let mut at = format!("{} + {} + {}", self.threads(), self.tasks.len(), self.cvs.len());
        for k in 0..p {
            at = format!("{at} + 3 + 2 * {}", self.queue_len(k));
        }
        format!("({at})")
    }

    fn events_word(&self, e: usize) -> String {
        let mut at = self.pool_word(self.pools.len());
        for (k, ev) in self.events.iter().enumerate().take(e) {
            at = format!("{at} + 1 + {}({})", if self.wide_callbacks(k) { "2 * " } else { "" }, text(&ev.capacity));
        }
        format!("({at})")
    }

    fn len(&self) -> String {
        let all = self.events_word(self.events.len());
        match self.events.iter().filter(|e| self.callbacks_wait(e)).count() {
            0 => all,
            marked => format!("({all} + {marked})"),
        }
    }

    /// The word of the user thread `proc NAME[i in LO..HI]` (the `passed`-th set) at index `i`.
    fn user_word(&self, index: Option<(String, String)>) -> String {
        let k = self.passed.get();
        let before = if k == 0 { "0".to_string() } else { self.sizes[..k].join(" + ") };
        match index {
            Some((var, lo)) => format!("(({before}) + (({var}) - ({lo})))"),
            None => format!("({before})"),
        }
    }

    /// The word of the host thread that runs the host's own proc numbered `k`: the clock, then
    /// each task, then each events thread, then the workers of each pool.
    fn host_word(&self, k: &str) -> String {
        let users = if self.sizes.is_empty() { "0".to_string() } else { self.sizes.join(" + ") };
        format!("(({users}) + {k})")
    }

    /// `P` or `P[i]`, a user process: where its set's words begin, and its index less the low end of
    /// the range (no tokens for a lone process).
    fn thread_of(&self, who: &[Token]) -> Option<(String, Tokens)> {
        let name = who.first().filter(|t| t.is_ident())?;
        let k = self.users.iter().position(|(n, _)| *n == name.text)?;
        let at = if k == 0 { "0".to_string() } else { self.sizes[..k].join(" + ") };
        match (&who[1..], &self.users[k].1) {
            ([], _) => Some((at, Vec::new())),
            ([open, inner @ .., close], low) if open.is("[") && close.is("]") => {
                let mut index = toks("(", name.line);
                index.extend(inner.iter().cloned());
                index.extend(toks(&format!(") - ({})", low.as_deref().unwrap_or("0")), name.line));
                Some((at, index))
            }
            _ => None,
        }
    }

    /// Whether the host array's length is a sum of literals, which a `const` may hold.
    fn literal_len(&self) -> bool {
        crate::lexer::lex(&self.len()).is_ok_and(|all| all.iter().all(|t| !t.is_ident()))
    }

    fn me(&self) -> String {
        self.me.borrow().clone()
    }

    fn fresh(&self) -> usize {
        let n = self.fresh.get();
        self.fresh.set(n + 1);
        n
    }

    fn need_clock(&self, line: u32, what: &str) -> Result<()> {
        if self.clock.is_none() {
            return Err(Error::at(line, format!("{what} needs the model clock: declare `clock;`")));
        }
        Ok(())
    }
}

/// Reads the host items out of `tokens`, the declarations that all of them need.
fn declarations(tokens: &[Token]) -> Result<(Host, Tokens)> {
    let mut host = Host::default();
    let mut rest = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let next = tokens.get(i + 1);
        let named = next.is_some_and(Token::is_ident);
        let top = depth == 0 && is_item_start(tokens, i);
        let line = t.line;
        if top && (t.is("proc") || t.is("machine")) && named {
            let mut low = None;
            let size = match tokens.get(i + 2) {
                Some(open) if open.is("[") => {
                    let close = close_of(tokens, i + 2).ok_or_else(|| Error::at(line, "a process set's `[` without its `]`"))?;
                    let inner = &tokens[i + 3..close];
                    let range = inner.iter().position(|t| t.is("in")).map(|k| &inner[k + 1..]).unwrap_or_default();
                    let dots = range.iter().position(|t| t.is("..") || t.is("..="));
                    low = dots.map(|k| text(&range[..k]));
                    match dots {
                        Some(k) if range[k].is("..=") => format!("(({}) - ({}) + 1)", text(&range[k + 1..]), text(&range[..k])),
                        Some(k) => format!("(({}) - ({}))", text(&range[k + 1..]), text(&range[..k])),
                        None => return Err(Error::at(line, "a process set is indexed `[i in LO..HI]`")),
                    }
                }
                _ => "1".into(),
            };
            host.sizes.push(size);
            host.users.push((tokens[i + 1].text.clone(), low));
        }
        if top && t.is("clock") && next.is_some_and(|n| n.is(";")) {
            if host.clock.is_some() {
                return Err(Error::at(line, "a program has one clock: one `clock;` item"));
            }
            host.clock = Some(line);
            i += 2;
            continue;
        }
        if top && t.is("condvar") && named {
            let end = next_at_depth(tokens, i, &[";"]).ok_or_else(|| Error::at(line, "`condvar NAME;` ends with `;`"))?;
            let name = tokens[i + 1].text.clone();
            let spurious = match &tokens[i + 2..end] {
                [] => None,
                [word, n @ ..] if word.is("spurious") && !n.is_empty() => Some(n.to_vec()),
                _ => return Err(Error::at(line, "the item is `condvar NAME;` or `condvar NAME spurious N;`")),
            };
            host.cvs.push(Cv { name, spurious, line, hidden: false });
            i = end + 1;
            continue;
        }
        if top && t.is("pool") && named && tokens.get(i + 2).is_some_and(|t| t.is("threads")) {
            let end = next_at_depth(tokens, i, &[";"]).ok_or_else(|| Error::at(line, "`pool NAME threads T;` ends with `;`"))?;
            let body = &tokens[i + 3..end];
            let queue_at = body.iter().position(|t| t.is("queue"));
            let threads = body[..queue_at.unwrap_or(body.len())].to_vec();
            let queue = queue_at.map(|q| body[q + 1..].to_vec());
            if threads.is_empty() || queue.as_ref().is_some_and(Vec::is_empty) {
                return Err(Error::at(line, "the item is `pool NAME threads T;` or `pool NAME threads T queue Q;`"));
            }
            host.pools.push(Pool { name: tokens[i + 1].text.clone(), threads, queue, line });
            i = end + 1;
            continue;
        }
        if top && t.is("events") && named && tokens.get(i + 2).is_some_and(|t| t.is("capacity")) {
            let end = next_at_depth(tokens, i, &[";"]).ok_or_else(|| Error::at(line, "`events NAME capacity C;` ends with `;`"))?;
            let capacity = tokens[i + 3..end].to_vec();
            if capacity.is_empty() {
                return Err(Error::at(line, "the item is `events NAME capacity C;`"));
            }
            host.events.push(Events { name: tokens[i + 1].text.clone(), capacity, line });
            i = end + 1;
            continue;
        }
        if top && (t.is("task") || t.is("job") || t.is("callback")) && named {
            let kind = t.text.clone();
            let name = tokens[i + 1].text.clone();
            let what = format!("{kind} `{name}`");
            let (param, at) = if kind == "task" { (None, i + 2) } else { param(tokens, i + 2, line, &what)? };
            let open = next_at_depth(tokens, at, &["{", ";"]).filter(|&k| tokens[k].is("{")).ok_or_else(|| Error::at(line, format!("{what} needs a body in braces")))?;
            let mut head = &tokens[at..open];
            let mut bound = None;
            if kind == "job" {
                if let Some(w) = head.iter().position(|t| t.is("where")) {
                    if param.is_none() || w + 1 == head.len() {
                        return Err(Error::at(line, format!("{what}: `where E` bounds the job's parameter, as `job {name}(x: u64) on POOL where x < K {{ .. }}`")));
                    }
                    bound = Some(head[w + 1..].to_vec());
                    head = &head[..w];
                }
            }
            let on = match head {
                [] if kind == "task" => None,
                [word, place] if word.is("on") && place.is_ident() => Some(place.text.clone()),
                _ if kind == "task" => return Err(Error::at(line, format!("the item is `task {name} {{ .. }}` or `task {name} on POOL {{ .. }}`"))),
                _ => return Err(Error::at(line, format!("the item is `{kind} {name}(x: u64) on {} {{ .. }}`", if kind == "job" { "POOL" } else { "EVENTS" }))),
            };
            let close = close_of(tokens, open).ok_or_else(|| Error::at(line, format!("{what}: `{{` without its `}}`")))?;
            let body = tokens[open + 1..close].to_vec();
            if let Some(how) = escapes(&body) {
                return Err(Error::at(line, format!("{what}: a `{how}` would leave the thread that runs it, not the {kind}: end the body instead")));
            }
            match kind.as_str() {
                "task" => host.tasks.push(Task { name, pool: on, body, line }),
                "job" => host.jobs.push(Job { name, param, bound, pool: on.expect("a job has a pool"), body, line }),
                _ => host.callbacks.push(Callback { name, param, events: on.expect("a callback has its events"), body, line }),
            }
            i = close + 1;
            continue;
        }
        depth += deeper(t);
        rest.push(t.clone());
        i += 1;
    }
    // `shared L: .. gated by CV ..;`: every release of L notifies CV after it (src/discipline.rs
    // reads the rule for the lock table and the emitted `GatedMutex`).
    for (k, t) in tokens.iter().enumerate() {
        if !(t.is("shared") && is_item_start(tokens, k) && tokens.get(k + 1).is_some_and(Token::is_ident)) {
            continue;
        }
        let Some(end) = next_at_depth(tokens, k, &["=", ";"]) else { continue };
        if let Some(g) = (k + 2..end).find(|&g| tokens[g].is("gated") && tokens.get(g + 1).is_some_and(|b| b.is("by"))) {
            if let Some(cv) = tokens.get(g + 2).filter(|c| c.is_ident()) {
                host.gated.push((tokens[k + 1].text.clone(), cv.text.clone(), t.line));
            }
        }
    }
    for (lock, cv, line) in &host.gated {
        if !host.cvs.iter().any(|c| &c.name == cv && !c.hidden) {
            return Err(Error::at(*line, format!("`{lock}` is `gated by {cv}`, and there is no `condvar {cv};`")));
        }
    }
    // `acquire S(K) for D { .. }`: each semaphore that a timed acquire waits on has a condition
    // variable that every release of it notifies (src/discipline.rs).
    for (k, t) in tokens.iter().enumerate() {
        if t.is("acquire") && is_stmt_start(tokens, k) && tokens.get(k + 1).is_some_and(Token::is_ident) {
            let open = next_at_depth(tokens, k + 1, &["{", ";"]);
            let timed = open.is_some_and(|o| tokens[o].is("{") && tokens[k + 2..o].iter().any(|t| t.is("for")));
            let name = format!("__sem_{}", tokens[k + 1].text);
            if timed && !host.cvs.iter().any(|c| c.name == name) {
                host.cvs.push(Cv { name, spurious: None, line: t.line, hidden: true });
            }
        }
    }
    loop {
        let mut more = false;
        for (k, t) in tokens.iter().enumerate() {
            let Some(name) = tokens.get(k + 1).filter(|n| t.is("fn") && n.is_ident()) else { continue };
            let Some(open) = next_at_depth(tokens, k, &["{", ";"]).filter(|&o| tokens[o].is("{")) else { continue };
            let body = &tokens[open + 1..close_of(tokens, open).unwrap_or(tokens.len())];
            if host.waits(body, 0) {
                more |= host.waiting.insert(name.text.clone());
            }
            if body.iter().any(|t| t.is("load")) || host.claimed(body).is_none() {
                more |= host.stepping.insert(name.text.clone());
            }
        }
        if !more {
            break;
        }
    }
    let mut names = std::collections::BTreeSet::new();
    let all = host
        .cvs
        .iter()
        .map(|c| (&c.name, c.line))
        .chain(host.tasks.iter().map(|t| (&t.name, t.line)))
        .chain(host.pools.iter().map(|p| (&p.name, p.line)))
        .chain(host.jobs.iter().map(|j| (&j.name, j.line)))
        .chain(host.events.iter().map(|e| (&e.name, e.line)))
        .chain(host.callbacks.iter().map(|c| (&c.name, c.line)));
    for (name, line) in all {
        if !names.insert(name.clone()) {
            return Err(Error::at(line, format!("`{name}` names two host objects")));
        }
    }
    for task in &host.tasks {
        if let Some(pool) = &task.pool {
            if host.pool(pool).is_none() {
                return Err(Error::at(task.line, format!("task `{}` runs on `{pool}`, and there is no `pool {pool} threads T;`", task.name)));
            }
        }
    }
    for job in &host.jobs {
        match host.pool(&job.pool) {
            None => return Err(Error::at(job.line, format!("job `{}` runs on `{}`, and there is no `pool {} threads T;`", job.name, job.pool, job.pool))),
            Some(p) if host.pools[p].queue.is_none() => {
                return Err(Error::at(job.line, format!("pool `{}` runs jobs, so it needs a bound on its queue: `pool {} threads T queue Q;`", job.pool, job.pool)))
            }
            Some(_) => {}
        }
    }
    for cb in &host.callbacks {
        if host.event(&cb.events).is_none() {
            return Err(Error::at(cb.line, format!("callback `{}` runs on `{}`, and there is no `events {} capacity C;`", cb.name, cb.events, cb.events)));
        }
    }
    // An entry of a queue names its job in 8 bits, and no job has the number 0.
    const MOST: usize = 255;
    for pool in &host.pools {
        if let Some(job) = host.jobs.iter().filter(|j| j.pool == pool.name).nth(MOST) {
            return Err(Error::at(job.line, format!("pool `{}` has more than {MOST} jobs: `{}` is one too many", pool.name, job.name)));
        }
    }
    // Nor has a condition variable, which the word of a thread that waits names in 8 bits.
    if let Some(cv) = host.cvs.get(MOST) {
        return Err(Error::at(cv.line, format!("a program has at most {MOST} condition variables: `{}` is one too many", cv.name)));
    }
    for events in &host.events {
        if let Some(cb) = host.callbacks.iter().filter(|c| c.events == events.name).nth(MOST) {
            return Err(Error::at(cb.line, format!("events `{}` has more than {MOST} callbacks: `{}` is one too many", events.name, cb.name)));
        }
    }
    Ok((host, rest))
}

/// The tokens with every host item and statement written out, and the items they need.
pub fn expand(tokens: Vec<Token>) -> Result<Vec<Token>> {
    let (host, rest) = declarations(&tokens)?;
    if !host.any() {
        if let Some(t) = rest.iter().enumerate().find(|&(i, t)| is_stmt_start(&rest, i) && t.is("sleep") && rest.get(i + 1).is_some_and(|n| n.is("for"))).map(|(_, t)| t) {
            return Err(Error::at(t.line, "`sleep for D;` needs the model clock: declare `clock;`"));
        }
        if let Some((i, _)) = rest.iter().enumerate().find(|&(i, t)| is_stmt_start(&rest, i) && t.is("__dg_busy")) {
            return Err(Error::at(rest[i].line, format!("effect `{}` is `blocking for D`, and its ticks need the model clock: declare `clock;`", rest.get(i + 1).map_or("", |t| t.text.as_str()))));
        }
        return Ok(rest);
    }
    host.me.replace("me.index()".into());
    let mut out = host.rewrite(&rest, 0)?;
    out.extend(host.items()?);
    Ok(out)
}

impl Host {
    /// Writes out the host statements of `tokens`.
    fn rewrite(&self, tokens: &[Token], nested: usize) -> Result<Tokens> {
        if nested > 16 {
            let line = tokens.first().map_or(0, |t| t.line);
            return Err(Error::at(line, "callbacks fired inline call each other more than 16 deep: is one firing itself?"));
        }
        let mut out = Vec::new();
        let mut i = 0;
        let mut depth = 0i32;
        while i < tokens.len() {
            let t = &tokens[i];
            let line = t.line;
            let start = is_stmt_start(tokens, i);
            // A user thread's code: its word is known from where it stands among the sets.
            if nested == 0 && depth == 0 && is_item_start(tokens, i) && (t.is("proc") || t.is("machine")) && tokens.get(i + 1).is_some_and(Token::is_ident) {
                let index = match tokens.get(i + 2) {
                    Some(open) if open.is("[") && t.is("proc") => {
                        let close = close_of(tokens, i + 2).unwrap_or(i + 2);
                        let inner = &tokens[i + 3..close];
                        match (inner.first(), inner.iter().position(|t| t.is("in")), inner.iter().position(|t| t.is("..") || t.is("..="))) {
                            (Some(var), Some(at), Some(dots)) if var.is_ident() && at < dots => Some((var.text.clone(), text(&inner[at + 1..dots]))),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let word = if t.is("machine") { "me.index()".to_string() } else { self.user_word(index) };
                self.me.replace(word);
                self.passed.set(self.passed.get() + 1);
            }
            let name_at = |k: usize| tokens.get(k).filter(|n| n.is_ident()).map(|n| n.text.as_str());
            let semi = || next_at_depth(tokens, i, &[";"]).ok_or_else(|| Error::at(line, format!("`{}` ends with `;`", t.text)));
            // `lock g = L[..] { .. }` of a lock `gated by CV`: the release notifies CV after it, as the
            // emitted `GatedMutex::unlock` does, so a waiter on CV that checks the lock's state again
            // is woken by every release. The body runs to its end: an early exit would release the
            // lock where no notify follows.
            if start && t.is("lock") && name_at(i + 1).is_some() && tokens.get(i + 2).is_some_and(|n| n.is("=")) {
                if let Some((lock, cv, _)) = name_at(i + 3).and_then(|l| self.gated.iter().find(|g| g.0 == l)) {
                    if let Some(open) = next_at_depth(tokens, i + 3, &["{"]) {
                        let close = close_of(tokens, open).ok_or_else(|| Error::at(line, "a `lock` block's `{` without its `}`"))?;
                        let body = &tokens[open + 1..close];
                        if let Some(how) = escapes(body) {
                            return Err(Error::at(line, format!("`{lock}` is `gated by {cv}`: a `{how}` out of its block would release it with no notify after: end the block instead")));
                        }
                        if self.top_wait(body)?.is_some() {
                            return Err(Error::at(line, format!("`{lock}` is `gated by {cv}`: a `wait` in its block releases it with no notify: wait under another lock")));
                        }
                        out.extend(self.rewrite(&tokens[i..open], nested)?);
                        out.push(tokens[open].clone());
                        out.extend(self.rewrite(body, nested)?);
                        out.push(tokens[close].clone());
                        out.extend(self.rewrite(&toks(&format!("notify_all {cv};"), line), nested)?);
                        i = close + 1;
                        continue;
                    }
                }
            }
            // `lock g = m { .. wait cv until c; .. }`
            if start && t.is("lock") && name_at(i + 1).is_some() && tokens.get(i + 2).is_some_and(|n| n.is("=")) {
                if let Some(open) = next_at_depth(tokens, i + 3, &["{"]) {
                    let close = close_of(tokens, open).ok_or_else(|| Error::at(line, "a `lock` block's `{` without its `}`"))?;
                    let body = &tokens[open + 1..close];
                    if let Some((at, end)) = self.top_wait(body)? {
                        out.extend(self.split(&tokens[i..open], body, at, end, nested)?);
                        i = close + 1;
                        continue;
                    }
                }
            }
            if start && t.is("sleep") && tokens.get(i + 1).is_some_and(|n| n.is("for")) {
                self.need_clock(line, "`sleep for D;`")?;
                let end = semi()?;
                let d = self.rewrite(&tokens[i + 2..end], nested)?;
                out.extend(toks(&timer("__hs", &text(&d), 0, &self.me()), line));
                i = end + 1;
                continue;
            }
            // `__dg_busy E ID for T;`: the ticks a call of a `blocking for D` effect takes (src/parser/effects.rs).
            if start && t.is("__dg_busy") {
                let end = semi()?;
                let (Some(effect), Some(id)) = (name_at(i + 1), tokens.get(i + 2)) else { return Err(Error::at(line, "`__dg_busy` is the compiler's")) };
                self.need_clock(line, &format!("effect `{effect}` is `blocking for D`, and its ticks"))?;
                let d = text(&tokens[i + 4..end]);
                let id: u64 = id.text.parse().map_err(|_| Error::at(line, "`__dg_busy` is the compiler's"))?;
                out.extend(toks(&timer(&format!("__hb_{effect}"), &d, id, &self.me()), line));
                i = end + 1;
                continue;
            }
            // `acquire S(K) for D { HELD } [else { TIMEOUT }]`: a semaphore's acquire that gives up after D ticks.
            if start && t.is("acquire") && name_at(i + 1).is_some_and(|n| self.cv(&format!("__sem_{n}")).is_some()) {
                if let Some(open) = next_at_depth(tokens, i + 1, &["{", ";"]).filter(|&o| tokens[o].is("{")) {
                    if let Some(at) = tokens[i + 2..open].iter().position(|t| t.is("for")).map(|k| i + 2 + k) {
                        let (code, next) = self.timed_acquire(tokens, i, at, open, nested)?;
                        out.extend(code);
                        i = next;
                        continue;
                    }
                }
            }
            if start && (t.is("notify_one") || t.is("notify_all")) {
                if let Some(c) = name_at(i + 1).and_then(|n| self.cv(n)) {
                    if !tokens.get(i + 2).is_some_and(|n| n.is(";")) {
                        return Err(Error::at(line, format!("`{} {};` takes nothing else", t.text, self.cvs[c].name)));
                    }
                    let nt = self.threads();
                    let code = if t.is("notify_all") {
                        format!("lock __h = __host {{ __host_notify(&mut *__h, {nt}, {c}, true, 0); }}")
                    } else {
                        format!(
                            "lock __h = __host {{ let __n: u64 = __host_waiters(&*__h, {nt}, {c}); if __n > 0 {{ let __pick: u64 = choose(0..__n); __host_notify(&mut *__h, {nt}, {c}, false, __pick); }} }}"
                        )
                    };
                    out.extend(toks(&code, line));
                    i += 3;
                    continue;
                }
            }
            if start && (t.is("schedule") || t.is("deactivate") || t.is("activate") || t.is("activate_and_schedule")) {
                if let Some(k) = name_at(i + 1).and_then(|n| self.task(n)) {
                    let word = self.task_word(k);
                    let end = semi()?;
                    let tail = &tokens[i + 2..end];
                    let code = match (t.text.as_str(), tail) {
                        ("schedule", []) => format!("lock __h = __host {{ __host_schedule(&mut *__h, {word}); }}"),
                        ("schedule", [after, d @ ..]) if after.is("after") && !d.is_empty() => {
                            self.need_clock(line, "`schedule TASK after D;`")?;
                            let d = self.rewrite(d, nested)?;
                            format!("lock __h = __host {{ __host_schedule_after(&mut *__h, {word}, ({}) as u64); }}", text(&d))
                        }
                        ("deactivate", []) => format!("lock __h = __host until (__h[{word}] & 4) == 0 {{ __host_deactivate(&mut *__h, {word}); }}"),
                        ("activate", []) => format!("lock __h = __host {{ __h[{word}] &= !2u64; }}"),
                        ("activate_and_schedule", []) => format!("lock __h = __host {{ __h[{word}] &= !2u64; __host_schedule(&mut *__h, {word}); }}"),
                        _ => return Err(Error::at(line, format!("`{} {}` takes nothing else{}", t.text, self.tasks[k].name, if t.is("schedule") { " but `after D`" } else { "" }))),
                    };
                    out.extend(toks(&code, line));
                    i = end + 1;
                    continue;
                }
            }
            if start && t.is("join") {
                if let Some(p) = name_at(i + 1).and_then(|n| self.pool(n)) {
                    let w = self.pool_word(p);
                    // Its guard names the pool: under a leveled lock `sema` holds its jobs' locks against the held ones.
                    let g = format!("__hj_{}", self.pools[p].name);
                    out.extend(toks(&format!("lock {g} = __host until ({g}[{w} + 2] & 4294967295) == 0 && {g}[{w} + 1] == 0 {{ }}"), line));
                    i = semi()? + 1;
                    continue;
                }
            }
            // `submit JOB(e);` and `let ok[: bool] = submit JOB(e);`
            if start && (t.is("submit") || t.is("let")) {
                let (result, at) = if t.is("let") {
                    let eq = next_at_depth(tokens, i, &["=", ";"]);
                    match eq {
                        Some(eq) if tokens[eq].is("=") && tokens.get(eq + 1).is_some_and(|n| n.is("submit")) => (Some(&tokens[i + 1..eq]), eq + 1),
                        _ => (None, usize::MAX),
                    }
                } else {
                    (None, i)
                };
                if at != usize::MAX {
                    if let Some(j) = name_at(at + 1).and_then(|n| self.job(n)) {
                        let end = semi()?;
                        let args = &tokens[at + 2..end];
                        let arg = match args {
                            [open, inner @ .., close] if open.is("(") && close.is(")") => self.rewrite(inner, nested)?,
                            _ => return Err(Error::at(line, format!("`submit {}(e);` passes the job's argument in parentheses", self.jobs[j].name))),
                        };
                        let job = &self.jobs[j];
                        if arg.is_empty() == job.param.is_some() {
                            return Err(Error::at(line, format!("job `{}` takes {}", job.name, if job.param.is_some() { "one argument" } else { "no argument" })));
                        }
                        let p = self.pool(&job.pool).expect("checked");
                        let (w, q) = (self.pool_word(p), self.queue_len(p));
                        let kind = self.jobs.iter().filter(|o| o.pool == job.pool).position(|o| o.name == job.name).expect("its own pool") + 1;
                        let n = self.fresh();
                        // The argument, of the parameter's own type, and what its `where` says of it.
                        // The bound is asserted in the step that queues the job, so that the queued
                        // entry is known to keep it. A literal is bound in that step too, as it reads
                        // nothing another thread writes; any other argument is read before the lock.
                        let (mut before, mut bounded) = (String::new(), String::new());
                        let arg = match &job.param {
                            Some((x, ty)) => {
                                let literal = matches!(arg.as_slice(), [t] if t.text.starts_with(|c: char| c.is_ascii_digit()));
                                let bind = format!("let __a{n}: {} = {}; ", text(ty), text(&arg));
                                if literal {
                                    bounded.push_str(&bind);
                                } else {
                                    before.push_str(&bind);
                                }
                                if let Some(bound) = &job.bound {
                                    let said = text(bound).replace('"', "'");
                                    bounded.push_str(&format!("assert!({}, \"job `{}`: its argument breaks `where {said}`\"); ", substituted(bound, x, &format!("__a{n}")), job.name));
                                }
                                format!("(__a{n} as u64)")
                            }
                            None => "0".to_string(),
                        };
                        let entry = format!("{kind} as u64, {arg}");
                        let code = match result {
                            Some(binding) => {
                                let name = binding.first().filter(|b| b.is_ident()).map(|b| b.text.clone()).ok_or_else(|| Error::at(line, "`let NAME = submit ..;` binds one name"))?;
                                format!("{before}let mut {name}: bool = false; lock __h = __host {{ {bounded}{name} = __host_submit(&mut *__h, {w}, {q}, {entry}); }}")
                            }
                            None => format!(
                                "{before}lock __h = __host {{ {bounded}let __sub{n}: bool = __host_submit(&mut *__h, {w}, {q}, {entry}); assert!(__sub{n}, \"CANNOT_SCHEDULE_TASK: the queue of pool `{}` is full\"); }}",
                                job.pool
                            ),
                        };
                        out.extend(toks(&code, line));
                        i = end + 1;
                        continue;
                    }
                }
            }
            if start && t.is("fire") {
                if let Some(c) = name_at(i + 1).and_then(|n| self.callback(n)) {
                    let end = semi()?;
                    let mut rest = &tokens[i + 2..end];
                    let inline = rest.last().is_some_and(|l| l.is("inline"));
                    if inline {
                        rest = &rest[..rest.len() - 1];
                    }
                    let arg = match rest {
                        [] => Vec::new(),
                        [open, inner @ .., close] if open.is("(") && close.is(")") => self.rewrite(inner, nested)?,
                        _ => return Err(Error::at(line, format!("the statement is `fire {}(e);` or `fire {}(e) inline;`", self.callbacks[c].name, self.callbacks[c].name))),
                    };
                    let cb = &self.callbacks[c];
                    if arg.is_empty() == cb.param.is_some() {
                        return Err(Error::at(line, format!("callback `{}` takes {}", cb.name, if cb.param.is_some() { "one argument" } else { "no argument" })));
                    }
                    if inline {
                        out.extend(toks("{", line));
                        if let Some((x, ty)) = &cb.param {
                            out.extend(toks(&format!("let {x}: {} = {};", text(ty), text(&arg)), line));
                        }
                        out.extend(self.rewrite(&cb.body, nested + 1)?);
                        out.extend(toks("}", line));
                    } else {
                        let e = self.event(&cb.events).expect("checked");
                        let w = self.events_word(e);
                        let cap = text(&self.events[e].capacity);
                        let arg = if arg.is_empty() { "0".to_string() } else { text(&arg) };
                        let n = self.fresh();
                        let id = self.callbacks.iter().filter(|o| o.events == cb.events).position(|o| o.name == cb.name).expect("its own events") + 1;
                        let (sent, arg, high) = Self::sent(self.wide_callbacks(e), &format!("__sent{n}"), &arg, &w, &format!("({cap}) as u64"));
                        let kept = if high.is_empty() { String::new() } else { format!(" if __fire{n} {{ {high} }}") };
                        out.extend(toks(
                            &format!(
                                "let mut __fire{n}: bool = false; lock __h = __host {{ {sent}__fire{n} = __host_push(&mut *__h, {w}, ({cap}) as u64, ({id} as u64) | ((({arg}) as u64) << 8));{kept} }} assert!(__fire{n}, \"events `{}`: more than its capacity of callbacks queued at once: raise it\");",
                                cb.events
                            ),
                            line,
                        ));
                    }
                    i = end + 1;
                    continue;
                }
            }
            // `CV.sleeping(P)`, `CV.sleeping(P[i])`: the thread sleeps on `CV`, registered and not woken.
            // `CV.timed(P)`: it waits on `CV` with its timeout still to run out.
            if t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is(".")) && tokens.get(i + 2).is_some_and(|n| n.is("sleeping") || n.is("timed")) && tokens.get(i + 3).is_some_and(|n| n.is("(")) && (i == 0 || !tokens[i - 1].is(".")) {
                if let Some(c) = self.cv(&t.text) {
                    let close = close_of(tokens, i + 3).ok_or_else(|| Error::at(line, "`CV.sleeping(P)` without its `)`"))?;
                    let who = &tokens[i + 4..close];
                    let word = self.thread_of(who).ok_or_else(|| Error::at(line, format!("`{}.sleeping(P)` names a user process, `P` or `P[i]`", t.text)))?;
                    let index = self.rewrite(&word.1, nested)?;
                    let w = match (&word.0, index.is_empty()) {
                        (at, true) => format!("({at})"),
                        (at, false) => format!("(({at}) + ({}))", text(&index)),
                    };
                    let what = if tokens[i + 2].is("timed") { "((__host[{w}] & 65536) != 0)" } else { "((__host[{w}] & 255) == 0)" }.replace("{w}", &w);
                    out.extend(toks(&format!("((((__host[{w}] >> 8) & 255) == {}) && {what})", c + 1), line));
                    i = close + 1;
                    continue;
                }
            }
            // A claim's view of a host object: `T.running()`.
            if t.is_ident() && tokens.get(i + 1).is_some_and(|n| n.is(".")) && tokens.get(i + 3).is_some_and(|n| n.is("(")) && tokens.get(i + 4).is_some_and(|n| n.is(")")) && (i == 0 || !tokens[i - 1].is(".")) {
                if let Some(code) = self.accessor(&t.text, &tokens[i + 2].text) {
                    out.extend(toks(&format!("({code})"), line));
                    i += 5;
                    continue;
                }
            }
            if t.is("wait") && name_at(i + 1).is_some_and(|n| self.cv(n).is_some()) {
                return Err(Error::at(
                    line,
                    "`wait CV ..;` is a statement of the body of the `lock` it releases, not nested in an `if`, a loop or a block, and the only `wait` there",
                ));
            }
            depth += deeper(t);
            out.push(t.clone());
            i += 1;
        }
        Ok(out)
    }

    fn accessor(&self, name: &str, what: &str) -> Option<String> {
        if let Some(k) = self.task(name) {
            let w = self.task_word(k);
            return match what {
                "scheduled" => Some(format!("(__host[{w}] & 1) != 0")),
                "running" => Some(format!("(__host[{w}] & 4) != 0")),
                "active" => Some(format!("(__host[{w}] & 2) == 0")),
                "delayed" => Some(format!("(__host[{w}] & 8) != 0")),
                _ => None,
            };
        }
        if let Some(c) = self.cv(name) {
            return (what == "waiters").then(|| format!("__host_waiters(&__host{}, {}, {c})", if self.literal_len() { "" } else { "[..]" }, self.threads()));
        }
        if let Some(p) = self.pool(name) {
            let w = self.pool_word(p);
            return match what {
                "free" => Some(format!("({}) as u64 - __host[{w}]", text(&self.pools[p].threads))),
                "queued" => Some(format!("__host[{w} + 2] & 4294967295")),
                "busy" => Some(format!("__host[{w} + 1]")),
                _ => None,
            };
        }
        if let Some(e) = self.event(name) {
            return (what == "queued").then(|| format!("__host[{}] & 4294967295", self.events_word(e)));
        }
        None
    }

    /// `acquire S(K) for D { HELD } [else { TIMEOUT }]` from `tokens[i]` (the word), with `for` at `at` and
    /// the body's `{` at `open`: a wait on `__sem_S` under the semaphore's lock that gives up after D ticks
    /// and, when it got the units, takes them, then `HELD` as an `acquire` whose units are taken
    /// (src/discipline.rs). Gives the code and where the tokens go on.
    fn timed_acquire(&self, tokens: &[Token], i: usize, at: usize, open: usize, nested: usize) -> Result<(Tokens, usize)> {
        let line = tokens[i].line;
        let sem = &tokens[i + 1].text;
        self.need_clock(line, &format!("`acquire {sem} for D`"))?;
        let units = match &tokens[i + 2..at] {
            [] => toks("1", line),
            [l, inner @ .., r] if l.is("(") && r.is(")") && !inner.is_empty() && close_of(tokens, i + 2) == Some(at - 1) => inner.to_vec(),
            _ => return Err(Error::at(line, format!("the statement is `acquire {sem}(K) for D {{ .. }} else {{ .. }}`"))),
        };
        let d = &tokens[at + 1..open];
        if d.is_empty() {
            return Err(Error::at(line, format!("`acquire {sem} for D`: the most ticks it waits")));
        }
        let close = close_of(tokens, open).ok_or_else(|| Error::at(line, "an `acquire` block's `{` without its `}`"))?;
        let held = &tokens[open + 1..close];
        let (timeout, next) = match (tokens.get(close + 1), tokens.get(close + 2)) {
            (Some(e), Some(b)) if e.is("else") && b.is("{") => {
                let end = close_of(tokens, close + 2).ok_or_else(|| Error::at(line, "an `else` block's `{` without its `}`"))?;
                (&tokens[close + 3..end], end + 1)
            }
            _ => (&tokens[0..0], close + 1),
        };
        let n = self.fresh();
        let (k, g, ok, got) = (format!("(({}) as u64)", text(&units)), format!("__dg_acquire_t{n}"), format!("__tw{n}"), format!("__ta{n}"));
        let mut code = toks(&format!("{{ let mut {got}: bool = false; lock {g} = {sem} {{ let {ok}: bool = wait __sem_{sem} until *{g} >= {k} for ("), line);
        code.extend(d.iter().cloned());
        code.extend(toks(&format!("); if {ok} {{ *{g} -= {k}; {got} = true; }} }} if {got} {{ acquire {sem}({}) __dg_taken {got} {{", text(&units)), line));
        code.extend(held.iter().cloned());
        code.extend(toks("} } else {", line));
        code.extend(timeout.iter().cloned());
        code.extend(toks("} }", line));
        Ok((self.rewrite(&code, nested)?, next))
    }

    /// The `wait` statement at the top of a lock's body, from its first token to its `;`.
    fn top_wait(&self, body: &[Token]) -> Result<Option<(usize, usize)>> {
        let mut depth = 0i32;
        let mut found = None;
        for (k, t) in body.iter().enumerate() {
            if depth == 0 && is_stmt_start(body, k) {
                let at_wait = |j: usize| body.get(j).is_some_and(|w| w.is("wait")) && body.get(j + 1).is_some_and(|c| c.is_ident() && self.cv(&c.text).is_some());
                let starts = if at_wait(k) {
                    true
                } else if t.is("let") {
                    next_at_depth(body, k, &["=", ";"]).is_some_and(|eq| body[eq].is("=") && at_wait(eq + 1))
                } else {
                    false
                };
                if starts {
                    if found.is_some() {
                        return Err(Error::at(t.line, "one `wait` in a `lock` block: write the code after it as its own block"));
                    }
                    let end = next_at_depth(body, k, &[";"]).ok_or_else(|| Error::at(t.line, "`wait CV until COND;` ends with `;`"))?;
                    found = Some((k, end));
                }
            }
            depth += deeper(t);
        }
        Ok(found)
    }

    /// `lock g = m [until c0] { A; [let ok =] wait cv [once] until COND [for D]; B }`.
    fn split(&self, head: &[Token], body: &[Token], at: usize, end: usize, nested: usize) -> Result<Tokens> {
        let line = body[at].line;
        let (before, statement, after) = (&body[..at], &body[at..end], &body[end + 1..]);
        let (result, statement) = if statement[0].is("let") {
            let eq = statement.iter().position(|t| t.is("=")).expect("found by `top_wait`");
            let name = statement.get(1).filter(|n| n.is_ident() && !n.is("mut")).map(|n| n.text.clone());
            let name = match name {
                Some(n) => n,
                None => statement.get(2).filter(|n| n.is_ident()).map(|n| n.text.clone()).ok_or_else(|| Error::at(line, "`let NAME = wait ..;` binds one name"))?,
            };
            (Some(name), &statement[eq + 1..])
        } else {
            (None, statement)
        };
        let cv = self.cv(&statement[1].text).expect("found by `top_wait`");
        let cv_name = &self.cvs[cv].name;
        let mut rest = &statement[2..];
        let once = rest.first().is_some_and(|t| t.is("once"));
        if once {
            rest = &rest[1..];
        }
        if !rest.first().is_some_and(|t| t.is("until")) {
            return Err(Error::at(line, format!("`wait {cv_name} until COND;`: the condition it waits for, under the lock; `until false` waits for a notify only")));
        }
        rest = &rest[1..];
        let mut depth = 0;
        let mut for_at = None;
        for (k, t) in rest.iter().enumerate() {
            if depth == 0 && t.is("for") {
                for_at = Some(k);
            }
            depth += deeper(t);
        }
        let (cond, timeout) = match for_at {
            Some(k) => (&rest[..k], Some(&rest[k + 1..])),
            None => (rest, None),
        };
        if cond.is_empty() || timeout.is_some_and(<[Token]>::is_empty) {
            return Err(Error::at(line, format!("the statement is `wait {cv_name} until COND;` or `wait {cv_name} until COND for D;`")));
        }
        if timeout.is_some() {
            self.need_clock(line, "a `wait .. for D`")?;
            self.timed.borrow_mut().insert(cv_name.clone());
        }
        for (k, t) in before.iter().enumerate() {
            if t.is("let") && is_stmt_start(before, k) {
                return Err(Error::at(t.line, "a `let` before a `wait` in its `lock` block ends with the first wakeup: declare it before the `lock`"));
            }
        }
        if let Some(how) = escapes(after) {
            return Err(Error::at(line, format!("a `{how}` after a `wait` in its `lock` block: the wait is a loop of its own; set a flag and leave after the block")));
        }
        let (guard_head, until) = match head.iter().position(|t| t.is("until")) {
            Some(u) => (&head[..u], Some(&head[u + 1..])),
            None => (head, None),
        };
        let before = self.rewrite(before, nested)?;
        let after = self.rewrite(after, nested)?;
        let cond = self.rewrite(cond, nested)?;
        let n = self.fresh();
        let (w, r, c) = (format!("__w{n}"), format!("__r{n}"), format!("__c{n}"));
        let asked = self.claimed(&cond).map(|claim| format!("aux {{ {ASKED}({}); }} ", text(&claim))).unwrap_or_default();
        let timed = timeout.is_some();
        let ticks = match timeout {
            Some(d) => format!("({}) as u64", text(&self.rewrite(d, nested)?)),
            None => "0".into(),
        };
        let spurious = match &self.cvs[cv].spurious {
            Some(budget) => {
                let sw = self.spurious_word(cv);
                format!(" if __h[{sw}] < ({}) as u64 {{ if choose(0..2usize) == 1 {{ __h[{sw}] += 1; __h[{me}] |= 8; }} }}", text(budget), me = self.me())
            }
            None => String::new(),
        };
        // A timed wait always ends, so its guard says so: `sema` lets a lock that says `held across
        // sleep` be held across it; a semaphore's timed acquire is ordered by the semaphore's level.
        let g = if self.cvs[cv].hidden { "__hq" } else if timed { "__hs" } else { "__h" };
        let mut s = String::new();
        use std::fmt::Write;
        if let Some(ok) = &result {
            write!(s, "let mut {ok}: bool = false; ").unwrap();
        }
        write!(s, "{{ let mut {w}: u64 = 0; let mut {r}: u64 = 0; loop {{ ").unwrap();
        let me = self.me();
        write!(s, "if {w} == 1 {{ lock {g} = __host until ({g}[{me}] & 255) != 0 {{ {r} = {g}[{me}] & 255; {g}[{me}] &= !65535u64; }} }} ").unwrap();
        let mut out = toks(&s, line);
        out.extend(guard_head.iter().cloned());
        if let Some(until) = until {
            out.extend(toks(&format!("until ({w} != 0) || ("), line));
            out.extend(self.rewrite(until, nested)?);
            out.extend(toks(")", line));
        }
        out.extend(toks(&format!("{{ if {w} == 0 {{"), line));
        out.extend(before);
        out.extend(toks(&format!("}} let {c}: bool = "), line));
        out.extend(cond);
        let ok = result.as_ref().map(|ok| format!("{ok} = {c}; ")).unwrap_or_default();
        let s = format!(
            "; {asked}if {w} == 1 && ({r} & 4) != 0 {{ {lost}{w} = 3; }} \
             else if {c} || ({w} == 1 && ({once} || ({r} & 2) != 0)) {{ \
               {backstop}{ok}if {w} == 1 || {timed} {{ lock __h = __host {{ __h[{me}] = 0; }} }} {w} = 2; }} \
             else {{ lock __h = __host {{ __host_wait(&mut *__h, {me}, {cv}, {w} == 0, {timed}, {ticks});{spurious} }} {w} = 1; }} \
             if {w} == 2 {{",
            lost = if self.cvs[cv].hidden { String::new() } else { format!("aux {{ if {c} {{ __lw_{cv_name} = true; }} }} ") },
            backstop = if timed && !self.cvs[cv].hidden { format!("if {w} == 1 && {c} && ({r} & 2) != 0 && ({r} & 1) == 0 {{ aux {{ __bs_{cv_name} = true; }} }} ") } else { String::new() },
        );
        out.extend(toks(&s, line));
        out.extend(after);
        out.extend(toks(&format!("}} }} if {w} == 2 {{ break; }} if {w} == 3 {{ lock {g} = __host until false {{ }} }} }} }}"), line));
        Ok(out)
    }

    /// The process that waits for every job, task and callback to end, when one of them waits itself.
    /// The threads that run them are daemons, which may wait for ever, but only for their next
    /// job. This process is no daemon, and it steps only where no other process can and no thread is in the
    /// middle of one. So a run that stops with a job in the middle is a deadlock.
    fn jobs_end(&self) -> String {
        let mut idle = Vec::new();
        for (k, _) in self.tasks.iter().enumerate().filter(|(_, t)| self.waits(&t.body, 0)) {
            idle.push(format!("(__he[{}] & 4) == 0", self.task_word(k)));
        }
        for (p, _) in self.pools.iter().enumerate().filter(|(_, p)| self.jobs.iter().any(|j| j.pool == p.name && self.waits(&j.body, 0))) {
            idle.push(format!("__he[{} + 1] == 0", self.pool_word(p)));
        }
        for (e, _) in self.events.iter().enumerate().filter(|(_, e)| self.callbacks_wait(e)) {
            idle.push(format!("__he[{}] == 0", self.callback_word(e)));
        }
        if idle.is_empty() {
            return String::new();
        }
        if self.needs_clock() {
            idle.push(format!("!__host_ready(&*__he, {}, {}, danger_rt::quiet())", self.threads(), self.tasks.len()));
        }
        format!("#[model] proc __jobs_end idle {{ lock __he = __host until danger_rt::quiet() && {} {{ }} }}\n", idle.join(" && "))
    }

    /// The items that the host statements use.
    fn items(&self) -> Result<Tokens> {
        use std::fmt::Write;
        let line = [self.clock]
            .into_iter()
            .flatten()
            .chain(self.cvs.iter().map(|c| c.line))
            .chain(self.tasks.iter().map(|t| t.line))
            .chain(self.pools.iter().map(|p| p.line))
            .chain(self.events.iter().map(|e| e.line))
            .min()
            .unwrap_or(1);
        let nt = self.threads();
        let len = self.len();
        let ntasks = self.tasks.len();
        let mut s = String::new();
        // With sizes that are literals the helpers take the array by its type, which the prover reads.
        // A param differs between builds, so no `const` may read one: then they take a slice.
        if self.literal_len() {
            writeln!(s, "const __HOST_LEN: usize = {len};\nshared __host: Mutex<[u64; __HOST_LEN]> level 0 = [0; __HOST_LEN];").unwrap();
            s.push_str(HELPERS);
        } else {
            writeln!(s, "shared __host: Mutex<[u64; {len}]> level 0 = [0; {len}];").unwrap();
            s.push_str(&HELPERS.replace("[u64; __HOST_LEN]", "[u64]"));
        }
        if self.needs_clock() {
            writeln!(
                s,
                "#[model] proc clock idle daemon {{ loop {{ lock __h = __host until __host_ready(&*__h, {nt}, {ntasks}, danger_rt::quiet()) {{ __host_tick(&mut *__h, {nt}, {ntasks}); }} }} }}"
            )
            .unwrap();
        }
        for (c, cv) in self.cvs.iter().enumerate() {
            if let Some(sem) = cv.name.strip_prefix("__sem_").filter(|_| cv.hidden) {
                // Every release of the semaphore wakes its timed acquirers (src/discipline.rs).
                let word = if self.literal_len() { "[u64; __HOST_LEN]" } else { "[u64]" };
                writeln!(s, "fn __host_released_{sem}(h: &mut {word}) {{ __host_notify(h, {nt}, {c}, true, 0); }}").unwrap();
                continue;
            }
            writeln!(s, "aux __lw_{0}: bool = false;\ninvariant {0}_lost_wakeup: !__lw_{0};", cv.name).unwrap();
            if self.timed.borrow().contains(&cv.name) {
                writeln!(s, "aux __bs_{0}: bool = false;\ncover {0}_backstop: __bs_{0};", cv.name).unwrap();
            }
        }
        s.push_str(&self.jobs_end());
        let mut out = toks(&s, line);
        let clock = usize::from(self.needs_clock());
        for (k, task) in self.tasks.iter().enumerate() {
            let w = self.task_word(k);
            self.me.replace(self.host_word(&format!("{}", clock + k)));
            let free = match &task.pool {
                Some(p) => {
                    let p = self.pool(p).expect("checked");
                    format!("{}, ({}) as u64", self.pool_word(p), text(&self.pools[p].threads))
                }
                None => "usize::MAX, 0".into(),
            };
            out.extend(toks(
                &format!(
                    "proc {} daemon {{ loop {{ lock __h = __host until __host_task_ready(&*__h, {w}, {free}) {{ __host_task_start(&mut *__h, {w}, {free}); }} {{",
                    task.name
                ),
                task.line,
            ));
            out.extend(self.rewrite(&task.body, 0)?);
            out.extend(toks(&format!("}} lock __h = __host {{ __host_task_end(&mut *__h, {w}, {free}); }} }} }}"), task.line));
        }
        for (p, pool) in self.pools.iter().enumerate() {
            if !self.has_workers(p) {
                continue;
            }
            let (w, q) = (self.pool_word(p), self.queue_len(p));
            let mut before = format!("{}", clock + self.tasks.len() + self.events.len());
            for (o, other) in self.pools.iter().enumerate().take(p) {
                if self.has_workers(o) {
                    before = format!("{before} + ({})", text(&other.threads));
                }
            }
            self.me.replace(self.host_word(&format!("({before}) + __i")));
            // A job's parameter that no other job of the pool names and no body binds or sets again
            // is a local of the worker, set in the step that takes the job, so that a proof knows
            // it is the argument the worker holds (`POOL_JOB_argument`). Any other is bound at the
            // start of its job's body.
            let jobs: Vec<&Job> = self.jobs.iter().filter(|j| j.pool == pool.name).collect();
            let held: Vec<bool> = jobs
                .iter()
                .map(|job| {
                    job.param.as_ref().is_some_and(|(x, _)| {
                        let named = jobs.iter().any(|o| o.name != job.name && o.param.as_ref().is_some_and(|(y, _)| y == x));
                        !named && !binds(&job.body, x)
                    })
                })
                .collect();
            let (mut locals, mut taken, mut ended) = (String::new(), String::new(), String::new());
            for (kind, job) in jobs.iter().enumerate() {
                if let (true, Some((x, ty))) = (held[kind], &job.param) {
                    locals.push_str(&format!("let mut {x}: {} = 0; let mut __has{}: bool = false; ", text(ty), kind + 1));
                    taken.push_str(&format!("if __kind == {0} {{ {x} = __arg as {1}; __has{0} = true; }} ", kind + 1, text(ty)));
                    ended.push_str(&format!("__has{} = false; ", kind + 1));
                }
            }
            out.extend(toks(
                &format!(
                    "proc {0}_worker[__i in 0..({1})] daemon {{ let mut __busy: bool = false; loop {{ let mut __kind: u64 = 0; let mut __arg: u64 = 0; {locals}lock __hw = __host until __host_job_ready(&*__hw, {w}, ({1}) as u64) {{ let __s: usize = __host_job_take(&mut *__hw, {w}, {q}); __kind = __hw[__s]; __arg = __hw[__s + 1]; __hw[__s] = 0; __hw[__s + 1] = 0; __busy = true; {taken}}}",
                    pool.name,
                    text(&pool.threads)
                ),
                pool.line,
            ));
            let mut first = true;
            for (kind, job) in jobs.iter().enumerate() {
                let open = if first { "" } else { "else " };
                first = false;
                out.extend(toks(&format!("{open}if __kind == {} {{", kind + 1), job.line));
                if let (false, Some((x, ty))) = (held[kind], &job.param) {
                    out.extend(toks(&format!("let {x}: {} = __arg as {};", text(ty), text(ty)), job.line));
                }
                out.extend(self.rewrite(&job.body, 0)?);
                out.extend(toks("}", job.line));
            }
            out.extend(toks(&format!("lock __h = __host {{ if __busy {{ __host_job_end(&mut *__h, {w}); }} __busy = false; {ended}}} }} }}"), pool.line));
            // What the pool's words hold, proved with the model, so that a claim about jobs need
            // not state the host's own accounting: the threads in use and the running jobs are the
            // workers that hold a job, and the queue's head and length fit in the queue.
            let threads = text(&pool.threads);
            let mut facts = format!(
                "lemma {0}_busy_counted: __host[{w}] == (0..({threads})).filter(|i| {0}_worker[*i].__busy).count() as u64 && __host[{w} + 1] == __host[{w}];\n",
                pool.name
            );
            if q != "0" {
                facts.push_str(&format!(
                    "lemma {0}_queue_fits: (__host[{w} + 2] & 4294967295) <= ({q}) as u64 && (__host[{w} + 2] >> 32) < ({q}) as u64;\n",
                    pool.name
                ));
                // Each entry of the queue, and the job each worker holds, is none or one that a
                // `submit` makes: a job of this pool with an argument its `where` allows.
                let slot = |k: usize| format!("__host[{w} + 3 + 2 * (__k as usize) + {k}]");
                facts.push_str(&format!("lemma {0}_queued_jobs: forall __k in 0..({q}) {{ {1} }};\n", pool.name, self.entry_fact(&pool.name, &slot(0), &slot(1))));
                // A job's parameter that its worker holds is one its `where` allows, from the queued
                // entry it was taken from. The lemma names the worker's flag of the job, not the kind
                // it branches on, so the branch stays in the step that takes the job.
                for (kind, job) in jobs.iter().enumerate() {
                    if let (true, Some((x, ty)), Some(bound)) = (held[kind], &job.param, &job.bound) {
                        facts.push_str(&format!(
                            "lemma {0}_{1}_argument: forall __k in 0..({threads}) {{ !{0}_worker[__k].__has{2} || ({3}) }};\n",
                            pool.name,
                            job.name,
                            kind + 1,
                            substituted(bound, x, &format!("{}_worker[__k].{x} as {}", pool.name, text(ty)))
                        ));
                    }
                }
            }
            out.extend(toks(&facts, pool.line));
        }
        for (e, events) in self.events.iter().enumerate() {
            let w = self.events_word(e);
            self.me.replace(self.host_word(&format!("{}", clock + self.tasks.len() + e)));
            let cap = text(&events.capacity);
            let (begin, end) = if self.callbacks_wait(events) {
                (format!(" __h[{}] = 1;", self.callback_word(e)), format!("lock __h = __host {{ __h[{}] = 0; }}", self.callback_word(e)))
            } else {
                (String::new(), String::new())
            };
            let (high, take, arg) = match self.wide_callbacks(e) {
                true => ("let mut __high: u64 = 0; ", format!("__high = __host_take_high(&mut *__h, {w}, ({cap}) as u64); "), "(__event >> 8) | (__high << 56)"),
                false => ("", String::new(), "__event >> 8"),
            };
            out.extend(toks(
                &format!(
                    "proc {} daemon {{ loop {{ let mut __event: u64 = 0; {high}lock __h = __host until (__h[{w}] & 4294967295) != 0 {{ {take}__event = __host_pop(&mut *__h, {w}, ({cap}) as u64);{begin} }} let __arg: u64 = {arg};",
                    events.name
                ),
                events.line,
            ));
            let mut first = true;
            for (id, cb) in self.callbacks.iter().filter(|c| c.events == events.name).enumerate() {
                let open = if first { "" } else { "else " };
                first = false;
                out.extend(toks(&format!("{open}if (__event & 255) == {} {{", id + 1), cb.line));
                if let Some((x, ty)) = &cb.param {
                    out.extend(toks(&format!("let {x}: {} = __arg as {};", text(ty), text(ty)), cb.line));
                }
                out.extend(self.rewrite(&cb.body, 0)?);
                out.extend(toks("}", cb.line));
            }
            out.extend(toks(&format!("{end} }} }}"), events.line));
        }
        Ok(out)
    }
}

/// The host's words, as plain functions over the array: see the module's comment.
const HELPERS: &str = r#"
const __HOST_WAKE: u64 = 255;
const __HOST_TIMED: u64 = 1 << 16;
const __HOST_LOW: u64 = 4294967295;
fn __host_waiting(w: u64) -> bool { ((w >> 8) & 255) != 0 && (w & __HOST_WAKE) == 0 }
fn __host_timers(h: &[u64; __HOST_LEN], threads: usize, tasks: usize) -> bool {
    let mut any = false;
    for k in 0..threads { if (h[k] & __HOST_TIMED) != 0 { any = true; } }
    for i in 0..tasks { if (h[threads + i] & 8) != 0 { any = true; } }
    any
}
fn __host_ready(h: &[u64; __HOST_LEN], threads: usize, tasks: usize, quiet: bool) -> bool {
    if __host_timers(h, threads, tasks) { return true; }
    let mut stalled = false;
    for k in 0..threads { if __host_waiting(h[k]) && (h[k] & __HOST_TIMED) == 0 { stalled = true; } }
    quiet && stalled
}
fn __host_tick(h: &mut [u64; __HOST_LEN], threads: usize, tasks: usize) {
    if !__host_timers(h, threads, tasks) {
        for k in 0..threads { if __host_waiting(h[k]) && (h[k] & __HOST_TIMED) == 0 { h[k] |= 4; } }
        return;
    }
    for k in 0..threads {
        let w = h[k];
        if (w & __HOST_TIMED) != 0 {
            let left = w >> 32;
            if left <= 1 { h[k] = (w & __HOST_LOW & !__HOST_TIMED) | 2; } else { h[k] = (w & __HOST_LOW) | ((left - 1) << 32); }
        }
    }
    for i in 0..tasks {
        let w = h[threads + i];
        if (w & 8) != 0 {
            let left = w >> 32;
            if left <= 1 {
                let mut next = w & __HOST_LOW & !8u64;
                if (next & 2) == 0 { next |= 1; }
                h[threads + i] = next;
            } else {
                h[threads + i] = (w & __HOST_LOW) | ((left - 1) << 32);
            }
        }
    }
}
fn __host_sleep(h: &mut [u64; __HOST_LEN], k: usize, ticks: u64) {
    h[k] = if ticks == 0 { 2 } else { __HOST_TIMED | (ticks << 32) };
}
fn __host_in_effect(h: &[u64], base: usize, count: usize, effect: u64) -> bool {
    let mut any = false;
    for k in base..base + count { if ((h[k] >> 17) & 32767) == effect { any = true; } }
    any
}
fn __host_wait(h: &mut [u64; __HOST_LEN], k: usize, cv: usize, first: bool, timed: bool, ticks: u64) {
    // A timeout that ran out while the thread was awake, as it took the lock again, stays: the
    // wait it goes back to ends at once with it, as `wait_for`'s deadline does.
    let mut w = (h[k] & !((__HOST_WAKE & !2u64) | (255u64 << 8))) | (((cv as u64) + 1) << 8);
    if first && timed {
        if ticks == 0 { w |= 2; } else { w = (w & __HOST_LOW) | __HOST_TIMED | (ticks << 32); }
    }
    h[k] = w;
}
fn __host_waiters(h: &[u64; __HOST_LEN], threads: usize, cv: usize) -> u64 {
    let mut n = 0u64;
    for k in 0..threads { if __host_waiting(h[k]) && ((h[k] >> 8) & 255) == (cv as u64) + 1 { n += 1; } }
    n
}
fn __host_notify(h: &mut [u64; __HOST_LEN], threads: usize, cv: usize, all: bool, pick: u64) {
    let mut seen = 0u64;
    for k in 0..threads {
        if __host_waiting(h[k]) && ((h[k] >> 8) & 255) == (cv as u64) + 1 {
            if all || seen == pick { h[k] |= 1; }
            seen += 1;
        }
    }
}
fn __host_schedule(h: &mut [u64; __HOST_LEN], t: usize) {
    if (h[t] & 3) == 0 { h[t] = (h[t] & !8u64 & __HOST_LOW) | 1; }
}
fn __host_schedule_after(h: &mut [u64; __HOST_LEN], t: usize, ticks: u64) {
    if (h[t] & 11) == 0 {
        if ticks == 0 { h[t] |= 1; } else { h[t] = (h[t] & __HOST_LOW) | 8 | (ticks << 32); }
    }
}
fn __host_deactivate(h: &mut [u64; __HOST_LEN], t: usize) {
    h[t] = (h[t] & 4) | 2;
}
fn __host_task_ready(h: &[u64; __HOST_LEN], t: usize, pool: usize, threads: u64) -> bool {
    (h[t] & 7) == 1 && (pool == usize::MAX || h[pool] < threads)
}
fn __host_task_start(h: &mut [u64; __HOST_LEN], t: usize, pool: usize, _threads: u64) {
    h[t] = (h[t] & !1u64) | 4;
    if pool != usize::MAX { h[pool] += 1; }
}
fn __host_task_end(h: &mut [u64; __HOST_LEN], t: usize, pool: usize, _threads: u64) {
    h[t] &= !4u64;
    if pool != usize::MAX { h[pool] -= 1; }
}
fn __host_push(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64, entry: u64) -> bool {
    let (head, len) = (h[at] >> 32, h[at] & __HOST_LOW);
    if len >= capacity { return false; }
    h[at + 1 + ((head + len) % capacity) as usize] = entry;
    h[at] = (head << 32) | (len + 1);
    true
}
fn __host_pop(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64) -> u64 {
    let (head, len) = (h[at] >> 32, h[at] & __HOST_LOW);
    let entry = h[at + 1 + head as usize];
    h[at + 1 + head as usize] = 0;
    h[at] = (((head + 1) % capacity) << 32) | (len - 1);
    entry
}
fn __host_set_high(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64, high: u64) {
    let (head, len) = (h[at] >> 32, h[at] & __HOST_LOW);
    h[at + 1 + (capacity + (head + len - 1) % capacity) as usize] = high;
}
fn __host_take_high(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64) -> u64 {
    let slot = at + 1 + (capacity + (h[at] >> 32)) as usize;
    let high = h[slot];
    h[slot] = 0;
    high
}
fn __host_queue(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64, kind: u64, arg: u64) -> bool {
    let (head, len) = (h[at] >> 32, h[at] & __HOST_LOW);
    if len >= capacity { return false; }
    let slot = at + 1 + 2 * (((head + len) % capacity) as usize);
    h[slot] = kind;
    h[slot + 1] = arg;
    h[at] = (head << 32) | (len + 1);
    true
}
fn __host_dequeue(h: &mut [u64; __HOST_LEN], at: usize, capacity: u64) -> usize {
    let (head, len) = (h[at] >> 32, h[at] & __HOST_LOW);
    h[at] = (((head + 1) % capacity) << 32) | (len - 1);
    at + 1 + 2 * (head as usize)
}
fn __host_submit(h: &mut [u64; __HOST_LEN], pool: usize, queue: u64, kind: u64, arg: u64) -> bool {
    __host_queue(h, pool + 2, queue, kind, arg)
}
fn __host_job_ready(h: &[u64; __HOST_LEN], pool: usize, threads: u64) -> bool {
    (h[pool + 2] & __HOST_LOW) != 0 && h[pool] < threads
}
fn __host_job_take(h: &mut [u64; __HOST_LEN], pool: usize, queue: u64) -> usize {
    h[pool] += 1;
    h[pool + 1] += 1;
    __host_dequeue(h, pool + 2, queue)
}
fn __host_job_end(h: &mut [u64; __HOST_LEN], pool: usize) {
    h[pool] -= 1;
    h[pool + 1] -= 1;
}
"#;
