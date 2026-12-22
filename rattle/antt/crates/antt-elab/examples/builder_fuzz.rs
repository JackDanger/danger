// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A random driver of the surface builder (`antt_elab::build`), for anyone who changes the builder or the session's checks.
//!
//! ```text
//! cargo run -p antt-elab --example builder_fuzz -- --seed 7 --sequences 2000
//! cargo run -p antt-elab --example builder_fuzz -- --seed 7 --only 1311     # replay one
//! cargo run -p antt-elab --example builder_fuzz -- --self-test              # must FAIL
//! ```
//!
//! A SEQUENCE opens one session entry and submits a few declaration groups to it, each made by a
//! random run of calls on the builder. A group is of one of three kinds, a third each:
//!
//! - TYPED: one of a few small well-typed programs built bottom-up (a universe, an identity, a
//!   projection, a `let`);
//! - CAREFUL: random, but well-scoped by construction (the generator mentions only what it has
//!   bound or declared and places each node once), and seldom well-typed;
//! - CARELESS: one thing done wrong (a variable nothing binds, a node of another group, an
//!   occurrence bound again in its own scope, a product of one component, a written `_` said to be
//!   a name, a constructor line given to a function, a repeated binder with nothing before it, a nesting
//!   past a builder's limit, `where` blocks nested past their cap); for the five mistakes the
//!   builder records as they are made, the rest of the group is built AFTER the mistake, on a
//!   group that already holds a misuse.
//!
//! What is held, and what a failure therefore means:
//!
//! 1. no call, careful or careless, panics in the builder;
//! 2. a closer returns a group or a `Misuse`; for a typed or careful group it returns a group;
//! 3. every group a closer returns is submitted, and neither the session's check nor the
//!    elaboration behind it panics, and no declaration carries an error that only a bug in antt
//!    produces on what is built here (the elaborator's `Internal` and `ClauseNotConfirmed`, the
//!    kernel's `Internal`), whatever else it carries;
//! 4. the session's check does not refuse a typed or careful group (`Submitted::refused` is
//!    `None`), and a careless group IS refused, by its closer or by the session, in words;
//! 5. a typed group is admitted, and later groups mention what it declared.
//!
//! Everything is a function of the seed and the sequence's number, so a failure is replayed with
//! `--only`; the names of the calls the failing sequence made, up to the failure, are printed.
//! The last line counts sequences, groups closed, groups refused by their closer, groups the
//! session refused, and declarations by verdict; the exit status is 1 on any failure. `--self-test`
//! makes the harness wrong on purpose (it holds careless groups to what careful ones are held
//! to, and panics in its third sequence): it must print FAILED lines with their replays and end
//! with exit status 1. That shows two of the checks firing, a caught panic and a refusal of a
//! group held careful, and the reporting and the exit status that all of them share; the others
//! (a careless group let through, a typed program not admitted or without a report, an internal
//! error, an entry that does not open) have not been seen to fire, since nothing is known that
//! would make them.

use antt_elab::ast::{BinderKind, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Cof, Dim, Face, Group, LamBind, Let, LetBind, Level,
    Lhs, Misuse, Node, Pat, Var,
};
use antt_elab::names::{Brand, NameRef, NameTable, branded};
use antt_elab::session::entry::testing::RecordingSession;
use antt_elab::session::entry::{Built, Entry};
use antt_elab::session::{CheckOptions, NoModules, Status};
use antt_elab::span::Span;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

/// xorshift64*: no dependency, the same on every machine.
struct Rng(u64);

impl Rng {
    fn new(seed: u64, sequence: u64) -> Rng {
        // (splitmix64 of the seed, then of that with the sequence's number; never zero)
        let mix = |mut z: u64| {
            z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        Rng(mix(mix(seed) ^ sequence) | 1)
    }

    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, one_in: usize) -> bool {
        self.below(one_in) == 0
    }
}

/// The "front end's text": a run of names and blanks, each occurrence handed out once in a
/// sequence (it holds more than six groups of the hungriest kind, the `where`-nesting one, can
/// take; `Seq::name` stops the run if it ever ran out). A name's place is where it stands here, so
/// every place the harness gives the builder lies in this text.
struct Text {
    src: String,
    names: Vec<(String, Span)>,
    blanks: Vec<Span>,
}

impl Text {
    fn new() -> Text {
        let mut src = String::new();
        let (mut names, mut blanks) = (Vec::new(), Vec::new());
        for k in 0..9000 {
            let at = src.len();
            if k % 9 == 8 {
                src.push('_');
                blanks.push(Span::new(at, at + 1));
            } else {
                let n = format!("{}{k}", ["x", "f", "T", "a"][k % 4]);
                src.push_str(&n);
                names.push((n, Span::new(at, src.len())));
            }
            src.push(' ');
        }
        Text { src, names, blanks }
    }
}

/// One sequence's state: the text's occurrences not yet handed out, and the calls made so far.
struct Seq<'s, 't> {
    rng: Rng,
    text: &'s Text,
    table: NameTable<'s, 't>,
    next_name: usize,
    next_blank: usize,
    /// the ids earlier groups of this sequence declared, admitted or not
    declared: Vec<GlobalId>,
    /// the names of the calls made so far: the caller's, so that a panic does not lose them
    calls: &'s mut Vec<String>,
}

impl<'t> Seq<'_, 't> {
    fn say(&mut self, call: impl Into<String>) {
        self.calls.push(call.into());
    }

    fn name(&mut self) -> (NameRef<'t>, Span) {
        // (no wrapping: an occurrence handed out twice could be declared twice in one module)
        let (text, at) = self
            .text
            .names
            .get(self.next_name)
            .expect("the text has more names than a sequence can take");
        self.next_name += 1;
        let n = self
            .table
            .name(&nm(text), *at)
            .expect("a name of the text at its place");
        (n, *at)
    }

    fn var(&mut self) -> Var<'t> {
        let (n, _) = self.name();
        Var::of(&self.table, n)
    }

    fn blank(&mut self) -> Blank<'t> {
        let at = *self
            .text
            .blanks
            .get(self.next_blank)
            .expect("the text has more blanks than a sequence can take");
        self.next_blank += 1;
        Blank::at(&mut self.table, at).expect("a blank of the text at its place")
    }

    fn place(&mut self) -> Span {
        self.text.names[self.rng.below(self.text.names.len())].1
    }
}

/// A random term over the variables in `env`, each node made once and placed once.
fn term<'t>(
    s: &mut Seq<'_, 't>,
    g: &mut Group<'t>,
    env: &mut Vec<Var<'t>>,
    own: NameRef<'t>,
    fuel: u32,
) -> Node {
    let at = s.place();
    let leaf = fuel == 0 || s.rng.chance(4);
    let pick = s.rng.below(if leaf { 6 } else { 16 });
    match pick {
        0 if !env.is_empty() => {
            let x = env[s.rng.below(env.len())];
            s.say(format!(
                "local(#{})",
                x.id().place().expect("a written binder")
            ));
            g.local(x, at)
        }
        1 if !s.declared.is_empty() => {
            let d = s.declared[s.rng.below(s.declared.len())];
            s.say(format!("global({})", d.0));
            g.global(d, at)
        }
        0..=2 => {
            let k = s.rng.below(3) as u32;
            s.say(format!("universe({k})"));
            g.universe(Level::num(k), at)
        }
        3 => {
            s.say("sibling(own)");
            g.sibling(own, at)
        }
        4 => {
            s.say("placeholder");
            g.placeholder(at)
        }
        5 => {
            s.say("interval");
            g.interval(at)
        }
        6 | 7 => {
            let x = s.var();
            let ty = term(s, g, env, own, fuel - 1);
            env.push(x);
            let cod = term(s, g, env, own, fuel - 1);
            env.pop();
            s.say(format!(
                "pi(#{})",
                x.id().place().expect("a written binder")
            ));
            let binds = vec![Bind::Named {
                name: x,
                kind: if s.rng.chance(3) {
                    BinderKind::Implicit
                } else {
                    BinderKind::Explicit
                },
                ty,
            }];
            g.pi(binds, cod, at)
        }
        8 | 9 => {
            let bind = if s.rng.chance(4) {
                LamBind::Anon(s.blank())
            } else {
                let x = s.var();
                env.push(x);
                LamBind::Name(x)
            };
            let pushed = matches!(bind, LamBind::Name(_));
            let body = term(s, g, env, own, fuel - 1);
            if pushed {
                env.pop();
            }
            s.say("lam");
            g.lam(vec![bind], body, at)
        }
        10 | 11 => {
            let f = term(s, g, env, own, fuel - 1);
            let a = term(s, g, env, own, fuel - 1);
            s.say("app");
            g.app(f, Argument::Explicit(a), at)
        }
        12 => {
            let a = term(s, g, env, own, fuel - 1);
            let b = term(s, g, env, own, fuel - 1);
            s.say("tuple");
            g.tuple(vec![a, b], at)
        }
        13 => {
            let a = term(s, g, env, own, fuel - 1);
            let b = term(s, g, env, own, fuel - 1);
            let m = s.place();
            s.say("times");
            let dom = |ty, marker| Bind::Domain {
                kind: BinderKind::Explicit,
                ty,
                marker,
            };
            g.times(vec![dom(a, m), dom(b, m)], at)
        }
        14 => {
            let x = s.var();
            let value = term(s, g, env, own, fuel - 1);
            env.push(x);
            let body = term(s, g, env, own, fuel - 1);
            env.pop();
            s.say(format!(
                "let(#{})",
                x.id().place().expect("a written binder")
            ));
            g.let_(
                Let {
                    pat: LetBind::Name(x),
                    ty: None,
                    value,
                    body,
                },
                at,
            )
        }
        _ => {
            // a partial element over one face, with a dimension variable bound around it
            let i = s.var();
            let ity = g.interval(at);
            env.push(i);
            let body = term(s, g, env, own, fuel - 1);
            let cof = Cof::eq(
                Dim::var(i),
                if s.rng.chance(2) { Dim::ZERO } else { Dim::ONE },
            );
            let sys = g.sys(vec![Face { cof, at, body }], at);
            env.pop();
            s.say(format!(
                "lam(#{} : I). sys",
                i.id().place().expect("a written binder")
            ));
            g.lam(vec![LamBind::Typed { name: i, ty: ity }], sys, at)
        }
    }
}

/// One careful group: a function with an alias clause or a clause of variable patterns.
fn careful<'t>(
    s: &mut Seq<'_, 't>,
    b: &mut Builder<'t>,
) -> (Result<Built<'t>, Misuse>, NameRef<'t>) {
    let (own, own_at) = s.name();
    let mut g = b.group(&[], &[]);
    let mut env = Vec::new();
    let ty = term(s, &mut g, &mut env, own, 4);
    let at = s.place();
    if s.rng.chance(2) {
        let body = term(s, &mut g, &mut env, own, 5);
        s.say("clause(alias)");
        g.clause(Lhs::Alias, body, Vec::new(), at);
    } else {
        let n = 1 + s.rng.below(3);
        let mut pats = Vec::new();
        for _ in 0..n {
            if s.rng.chance(5) {
                pats.push(ArgPat::explicit(Pat::anon(s.blank())));
            } else {
                let x = s.var();
                env.push(x);
                pats.push(ArgPat::explicit(Pat::var(x)));
            }
        }
        let body = term(s, &mut g, &mut env, own, 5);
        s.say(format!("clause({n} patterns)"));
        g.clause(
            Lhs::Patterns {
                pats,
                head_parts: vec![own_at],
            },
            body,
            Vec::new(),
            at,
        );
    }
    s.say("function");
    (g.function(own, ty), own)
}

/// One careful group that is also WELL-TYPED, so that something is admitted and later groups have
/// admitted globals to mention: one of a few small programs, built bottom-up.
fn typed<'t>(s: &mut Seq<'_, 't>, b: &mut Builder<'t>) -> (Result<Built<'t>, Misuse>, NameRef<'t>) {
    let (own, own_at) = s.name();
    let mut g = b.group(&[], &[]);
    let at = s.place();
    let k = s.rng.below(2) as u32;
    match s.rng.below(4) {
        0 => {
            // f : Type (k+1) ; f = Type k
            s.say(format!("TYPED: f : Type {} ; f = Type {k}", k + 1));
            let body = g.universe(Level::num(k), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.universe(Level::num(k + 1), at);
            (g.function(own, ty), own)
        }
        1 => {
            // f : (A : Type k) → A → A ; f A x = x      (the body before the patterns that bind it)
            s.say(format!("TYPED: the identity at Type {k}, by patterns"));
            let (a, a2, x) = (s.var(), s.var(), s.var());
            let body = g.local(x, at);
            let pats = vec![
                ArgPat::explicit(Pat::var(a2)),
                ArgPat::explicit(Pat::var(x)),
            ];
            g.clause(
                Lhs::Patterns {
                    pats,
                    head_parts: vec![own_at],
                },
                body,
                Vec::new(),
                at,
            );
            let (cod, dom) = (g.local(a, at), g.local(a, at));
            let arrow = g.pi(
                vec![Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: dom,
                    marker: at,
                }],
                cod,
                at,
            );
            let tk = g.universe(Level::num(k), at);
            let ty = g.pi(
                vec![Bind::Named {
                    name: a,
                    kind: BinderKind::Explicit,
                    ty: tk,
                }],
                arrow,
                at,
            );
            (g.function(own, ty), own)
        }
        2 => {
            // f : (A B : Type k) → A → B → A ; f = λ A B a b. a
            s.say(format!("TYPED: the first projection at Type {k}, by a λ"));
            let (a, bb) = (s.var(), s.var());
            let (la, lb, va, vb) = (s.var(), s.var(), s.var(), s.var());
            let body = g.local(va, at);
            let lam = g.lam(
                vec![
                    LamBind::Name(la),
                    LamBind::Name(lb),
                    LamBind::Name(va),
                    LamBind::Name(vb),
                ],
                body,
                at,
            );
            g.clause(Lhs::Alias, lam, Vec::new(), at);
            let (cod, d1, d2) = (g.local(a, at), g.local(a, at), g.local(bb, at));
            let dom = |ty| Bind::Domain {
                kind: BinderKind::Explicit,
                ty,
                marker: at,
            };
            let arrows = g.pi(vec![dom(d1), dom(d2)], cod, at);
            let tk = g.universe(Level::num(k), at);
            let ty = g.pi(
                vec![
                    Bind::Named {
                        name: a,
                        kind: BinderKind::Explicit,
                        ty: tk,
                    },
                    Bind::Again { name: bb },
                ],
                arrows,
                at,
            );
            (g.function(own, ty), own)
        }
        _ => {
            // f : Type (k+1) ; f = let t = Type k in t
            s.say(format!(
                "TYPED: f : Type {} ; f = let t = Type {k} in t",
                k + 1
            ));
            let t = s.var();
            let value = g.universe(Level::num(k), at);
            let body = g.local(t, at);
            let l = g.let_(
                Let {
                    pat: LetBind::Name(t),
                    ty: None,
                    value,
                    body,
                },
                at,
            );
            g.clause(Lhs::Alias, l, Vec::new(), at);
            let ty = g.universe(Level::num(k + 1), at);
            (g.function(own, ty), own)
        }
    }
}

/// One careless group: a careful one with one thing done wrong on the way.
fn careless<'t>(
    s: &mut Seq<'_, 't>,
    b: &mut Builder<'t>,
) -> (Result<Built<'t>, Misuse>, NameRef<'t>) {
    let (own, _) = s.name();
    let mut g = b.group(&[], &[]);
    let mut other = b.group(&[], &[]);
    let at = s.place();
    let body = match s.rng.below(9) {
        0 => {
            s.say("CARELESS: a variable nothing binds");
            let x = s.var();
            g.local(x, at)
        }
        1 => {
            s.say("CARELESS: a node of another group");
            let stray = other.interval(at);
            g.in_s(stray, at)
        }
        2 => {
            s.say("CARELESS: one occurrence bound again in its own scope");
            let x = s.var();
            let inner_body = g.local(x, at);
            let inner = g.lam(vec![LamBind::Name(x)], inner_body, at);
            g.lam(vec![LamBind::Name(x)], inner, at)
        }
        3 => {
            s.say("CARELESS: a product of one component");
            let a = g.interval(at);
            g.times(
                vec![Bind::Domain {
                    kind: BinderKind::Explicit,
                    ty: a,
                    marker: at,
                }],
                at,
            )
        }
        4 => {
            s.say("CARELESS: a written _ said to be a name");
            let blank = s.blank();
            let inner = g.interval(at);
            g.lam(vec![LamBind::Name(blank.var())], inner, at)
        }
        5 => {
            s.say("CARELESS: a constructor line given to a function");
            let cty = g.interval(at);
            let (c, _) = s.name();
            g.constructor_decl(&[c], cty);
            g.interval(at)
        }
        6 => {
            s.say("CARELESS: a repeated binder with nothing before it");
            let x = s.var();
            let cod = g.interval(at);
            g.pi(vec![Bind::Again { name: x }], cod, at)
        }
        7 => {
            // (a builder of its own with the smallest stack a budget may have: about a thousand
            // levels, so that the limit is met in a thousand calls and not a million; it is another
            // session's, and nothing of it reaches the entry: its one group does not close)
            s.say("CARELESS: a nesting past a small builder's limit");
            let small =
                antt_terms::StackBudget::at_thread_entry(2 * antt_terms::StackBudget::MARGIN);
            let mut tiny = RecordingSession::on_stack(small).builder();
            g = tiny.group(&[], &[]);
            let mut t = g.interval(at);
            for _ in 0..1100 {
                t = g.in_s(t, at);
            }
            t
        }
        _ => {
            s.say("CARELESS: where blocks nested past their cap");
            let mut inner: Vec<antt_elab::build::WhereFunction<'t>> = Vec::new();
            for _ in 0..=antt_elab::build::WHERE_DEPTH_LIMIT {
                let mut w = b.group(&[], &[]);
                let wbody = w.interval(at);
                w.clause(Lhs::Alias, wbody, std::mem::take(&mut inner), at);
                let wty = w.interval(at);
                let (wname, _) = s.name();
                match w.where_function(wname, wty) {
                    Ok(f) => inner.push(f),
                    // (the refusal is the last one made's own closer's: each is one deeper than the
                    // deepest it holds)
                    Err(m) => return (Err(m), own),
                }
            }
            // (not refused: close the group over them, so that the sequence sees a group that
            // its closer let through)
            let t = g.interval(at);
            g.clause(Lhs::Alias, t, inner, at);
            g.interval(at)
        }
    };
    // the rest of the group is built AFTER the mistake: for the five mistakes the builder records
    // as they are made, these are formers on a group that holds a misuse
    let mut env = Vec::new();
    let ty = term(s, &mut g, &mut env, own, 3);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    let _ = other;
    s.say("function");
    (g.function(own, ty), own)
}

#[derive(Default)]
struct Tally {
    sequences: u64,
    closed: u64,
    misuses: u64,
    refused: u64,
    admitted: u64,
    rejected: u64,
    other: u64,
}

/// Whether any error of `d` is of a kind that, on the groups built here, only a bug in antt produces.
fn internal_error(d: &antt_elab::session::DeclReport) -> bool {
    use antt_elab::elab::error::ElabErrorKind;
    d.errors.iter().any(|e| {
        matches!(
            e.kind,
            ElabErrorKind::Internal
                | ElabErrorKind::ClauseNotConfirmed
                | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::Internal)
        )
    })
}

fn errors_of(d: &antt_elab::session::DeclReport) -> String {
    d.errors
        .iter()
        .map(|e| e.message.finding())
        .collect::<Vec<_>>()
        .join(" | ")
}

/// What one run is asked: the seed, and whether the harness is made wrong on purpose.
#[derive(Clone, Copy)]
struct Run {
    seed: u64,
    self_test: bool,
}

/// One sequence; `Err` says what failed. `log` takes the names of the calls as they are made.
fn sequence(
    brand: Brand<'_>,
    text: &Text,
    run: Run,
    number: u64,
    stack: antt_terms::StackBudget,
    tally: &mut Tally,
    log: &mut Vec<String>,
) -> Result<(), String> {
    tally.sequences += 1;
    let mut s = Seq {
        rng: Rng::new(run.seed, number),
        text,
        table: NameTable::new(&text.src, brand),
        next_name: 0,
        next_blank: 0,
        declared: Vec::new(),
        calls: log,
    };
    let opts = CheckOptions::on(stack);
    let mut entry = Entry::open("Fuzz", &[], &mut NoModules, opts)
        .map_err(|e| format!("the entry did not open: {e}"))?;
    let mut b = entry.builder();
    let groups = 1 + s.rng.below(6);
    let mut failed = None;
    for k in 0..groups {
        let kind = s.rng.below(3);
        // (the self-test holds a careless group to what a careful one is held to)
        let is_careful = kind != 2 || run.self_test;
        s.say(format!(
            "--- group {k} ({})",
            ["typed", "careful", "careless"][kind]
        ));
        if run.self_test && number == 2 && k == 0 {
            panic!("the self-test's panic");
        }
        let (built, _own) = match kind {
            0 => typed(&mut s, &mut b),
            1 => careful(&mut s, &mut b),
            _ => careless(&mut s, &mut b),
        };
        match built {
            Err(m) => {
                tally.misuses += 1;
                s.say(format!("closer: Misuse: {m}"));
                if is_careful {
                    failed = Some(format!(
                        "a typed or careful group was refused by its closer: {m}"
                    ));
                }
            }
            Ok(built) => {
                tally.closed += 1;
                let out = entry.submit(&s.table, &built);
                for (_, id) in &out.minted {
                    s.declared.push(*id);
                }
                match &out.refused {
                    Some(e) => {
                        tally.refused += 1;
                        s.say(format!("submit: refused: {}", e.message.finding()));
                        if is_careful {
                            failed = Some(format!(
                                "the session refused a typed or careful group: {}",
                                e.message.finding()
                            ));
                        }
                    }
                    None if kind == 2 => {
                        failed = Some(
                            "a careless group was refused neither by its closer nor by the session"
                                .to_string(),
                        );
                    }
                    None => {}
                }
                if kind == 0 && out.reports.is_empty() {
                    failed = Some("a typed group came back with no report".to_string());
                }
                for d in &out.reports {
                    match d.status {
                        Status::Admitted => tally.admitted += 1,
                        Status::Rejected => tally.rejected += 1,
                        _ => tally.other += 1,
                    }
                    if kind == 0 && d.status != Status::Admitted {
                        failed = Some(format!(
                            "a small well-typed program was not admitted: `{}`: {}",
                            d.name,
                            errors_of(d)
                        ));
                    }
                    if internal_error(d) {
                        failed = Some(format!(
                            "`{}` carries an internal error of antt's: {}",
                            d.name,
                            errors_of(d)
                        ));
                    }
                }
            }
        }
        if failed.is_some() {
            break;
        }
    }
    let _ = entry.finish(&s.table);
    failed.map_or(Ok(()), Err)
}

fn usage() -> ! {
    eprintln!(
        "usage: builder_fuzz [--seed N] [--sequences N] [--only N] [--self-test]   (N a number)"
    );
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut seed, mut sequences, mut only, mut self_test) = (1u64, 200u64, None, false);
    let mut k = 0;
    while k < args.len() {
        let number = |k: usize| -> u64 {
            args.get(k + 1)
                .and_then(|v| v.parse().ok())
                .unwrap_or_else(|| usage())
        };
        match args[k].as_str() {
            "--seed" => seed = number(k),
            "--sequences" => sequences = number(k),
            "--only" => only = Some(number(k)),
            "--self-test" => {
                self_test = true;
                k += 1;
                continue;
            }
            _ => usage(),
        }
        k += 2;
    }
    let run = Run { seed, self_test };
    let failures = antt_terms::with_large_stack(move |stack| {
        let text = Text::new();
        let mut tally = Tally::default();
        let mut failures = 0u64;
        let range = match only {
            Some(k) => k..k + 1,
            None => 0..sequences,
        };
        for number in range {
            let mut log = Vec::new();
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                branded(|brand| sequence(brand, &text, run, number, stack, &mut tally, &mut log))
            }));
            let what = match outcome {
                Ok(Ok(())) => {
                    if only.is_some() {
                        println!("{}", log.join("\n"));
                    }
                    continue;
                }
                Ok(Err(what)) => what,
                Err(p) => format!(
                    "PANIC: {}",
                    p.downcast_ref::<String>()
                        .map(String::as_str)
                        .or_else(|| p.downcast_ref::<&str>().copied())
                        .unwrap_or("(no message)")
                ),
            };
            failures += 1;
            println!("FAILED: seed {seed} sequence {number}: {what}");
            println!(
                "replay: cargo run -p antt-elab --example builder_fuzz -- --seed {seed} --only {number}{}",
                if self_test { " --self-test" } else { "" }
            );
            println!("{}", log.join("\n"));
        }
        println!(
            "builder_fuzz: seed {seed}: {} sequences, {} groups closed, {} groups refused by their closer, {} groups the session refused, declarations: {} admitted, {} rejected, {} other; {failures} FAILED{}",
            tally.sequences,
            tally.closed,
            tally.misuses,
            tally.refused,
            tally.admitted,
            tally.rejected,
            tally.other,
            if self_test {
                " (a self-test: failures are what it must show)"
            } else {
                ""
            }
        );
        failures
    });
    if failures > 0 {
        std::process::exit(1);
    }
}
