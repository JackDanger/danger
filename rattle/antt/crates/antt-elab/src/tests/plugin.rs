// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Plug-in namespaces and syntax imports (`crate::plugin`), with a toy plug-in
//! that owns the root `Sample`.
//!
//! The toy's language is sums of numerals:
//!
//! ```text
//! e ::= 'let' x '=' e 'in' e | t ('+' t)*
//! t ::= digits | x | '(' e ')' | '⟦' e '⟧' | '{' antt term '}' | '⌜' antt term '⌝'
//!     | '?' | 'Type' | 'oops' | 'alien' | 'const' t | 'despite' '{' antt term '}' t
//!     | 'nowhere' | 'beyond' | 'unbound' | 'notcon' | 'astray'
//!     | 'first' | 'keeps' | 'kept' | 'cap' | 'peeks' | 'forged' | 'poly' | 'helped' | 'takes' | 'panics'
//!     | 'away' t | 'back' t | 'reading' '{' antt term '}' t | 'calling' word '{' text '}' t
//! ```
//!
//! A numeral is built from `Sample.Nat`'s constructors and a sum from its `◌+◌`. A name is one that
//! the toy's own `let` binds. `{…}` is handed back to antt; `⌜…⌝`
//! too, delimiters and all. `?` is a hole; `Type` builds a universe, which is ill-typed where a number
//! is wanted; `oops` is refused by the plug-in at the word; `alien` misuses the builder; `const t` is
//! `λ a b c. t`, three binders that stand for nothing written. The last five are a plug-in's bugs that
//! the builder cannot see: a global that is no row, a node placed past the text, a variable that
//! nothing binds, a function among a constructor's candidates, and a term asked for past the text.
//! `cap` names a variable at the place of the `n` of the text's first `λ n`, and `peeks` asks for the term
//! at that place: both outside the use. `forged` names that variable through a name table of its own.
//! `keeps` remembers the node that it builds, and `kept` returns that node
//! again, wherever it stands. `first` is `Sample.Pair.both.first`, its label a name that stands
//! nowhere in the text. `poly` is the type `{A : Type 0} → A → A`, whose `A` stands nowhere in the text either.
//! `helped` adds a clause to the declaration around the use, with a `where`-function that the test has
//! laid ready, which is not a plug-in's to do. `takes` puts a group that the test has laid ready in the
//! place of the group that it is lent, closes the lent one itself as a `where`-function over the
//! `where`-function laid ready, and lays the result ready for `helped`. `away t` puts that group in the place
//! of the lent one too, keeps the lent one, and is `t`; `back t` puts the kept one back in its place and is `t`.
//! `despite {…} t` asks antt for the term in the braces, drops what comes of that, a refusal or a panic too,
//! and is `t`. `reading {…} t` asks antt where the braces' text ends, has antt read it if it is told, drops every refusal, and is `t`. `calling CALL {…} t` makes the
//! call CALL of its scope, drops what it is told, leaves the braces' text unread, and is `t`. `panics` panics.
//!
//! Its modules: `Sample.Nat` (ordinary exports only); `Sample.Arith` (an ordinary export, `⟦◌⟧`, and
//! `⌜◌⌝`, whose body is ANTT, and at which the brackets inside it are bound: each becomes a variable,
//! and the term is wrapped in a `let` for each); `Sample.Twice` (`⟦◌⟧`, each numeral doubled);
//! `Sample.Skeleton` (a text of names whose terms are all built); `Sample.Broken` (a skeleton with a
//! declaration that is rejected); `Sample.Wild` (a skeleton with a malformed node).

use super::nm;
use crate::build::{Argument, Bind, Group, LamBind, Let, LetBind, Level, Node, Var};
use crate::elab::error::ElabErrorKind as EK;
use crate::fmt::{FmtScope, Place};
use crate::hash::Map;
use crate::plugin::{
    Bracket, BuiltModule, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins, body_end,
    delimiters, pair_end,
};
use crate::session::{
    Cache, CheckOptions, Checked, LibraryChecked, MemoryModules, ModuleOrigin, Status,
    check_modules, check_with,
};
use crate::span::Span;
use crate::token::{TokKind, lex};
use antt_text::digest::Hashed as _;
use std::sync::Arc;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";

const ARITH: &str =
    "from Sample.Nat use ℕ, zero, suc\n\nabbrev pub three : ℕ\nthree = suc (suc (suc zero))\n";

const PAIR: &str = "from Sample.Nat use ℕ, zero, suc\n\npub record Pair : Type 0 where\n  pub first : ℕ\n  pub second : ℕ\n\nabbrev pub both : Pair\nboth = record { first = suc zero; second = zero }\n";

const SKELETON: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub five : ℕ\nfive = ⟦2 + 3⟧\n";

const BROKEN: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub fine : ℕ\nfine = ⟦1⟧\n\nabbrev pub five : ℕ\nfive = ⟦Type⟧\n";

const WILD: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub fine : ℕ\nfine = ⟦1⟧\n\nabbrev pub wild : ℕ\nwild = ⟦nowhere⟧\n";

/// The toy. `scale` multiplies every numeral and is part of each module's identity, so a test can
/// change what the plug-in says under a text that stays the same.
pub(crate) struct Toy {
    pub(crate) scale: u32,
    /// whether the identity says what `scale` is: a plug-in that forgets to is at fault
    pub(crate) honest: bool,
    /// how many times `build` was called, and how deep in one another at most
    pub(crate) calls: crate::tests::cells::Cell<(u32, u32)>,
    depth: crate::tests::cells::Cell<u32>,
    /// while set: a `⟦…⟧` is not built where it stands. It becomes a use of a variable minted at its
    /// opener, which is left with the group, with its body's place, for whoever set this to bind
    pub(crate) hoisting: crate::tests::cells::Cell<bool>,
    /// [`Bracket::file`] of each call of `build`
    pub(crate) files: crate::tests::cells::RefCell<Vec<Option<String>>>,
}

thread_local! {
    /// the handles of the nodes that the word `keeps` has built, in whatever session of this thread, less those that `kept` has taken, the last
    /// first. (A file's text is read twice, with nothing elaborated and then for its check, so each word of it is met twice.)
    static KEPT: std::cell::RefCell<Vec<Node>> = const { std::cell::RefCell::new(Vec::new()) };
    /// what the word `helped` gives to the clause that it adds: a `where`-function, and the name that
    /// declares it
    static HELPER: std::cell::RefCell<Option<(crate::build::WhereFunction<'static>, crate::names::NameRef<'static>)>> =
        const { std::cell::RefCell::new(None) };
    /// the groups that the words `takes` and `away` leave in the place of the one that they are lent, one each time
    static SPARE: std::cell::RefCell<Vec<Group<'static>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// the lent group that the word `away` took out of its place
    static AWAY: std::cell::RefCell<Option<Group<'static>>> = const { std::cell::RefCell::new(None) };
    /// the call of its scope that first told the word `reading` of a limit, on this thread
    static FIRST_LIMIT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

impl Toy {
    pub(crate) fn new(scale: u32) -> Toy {
        Toy {
            scale,
            honest: true,
            calls: Default::default(),
            depth: Default::default(),
            hoisting: Default::default(),
            files: Default::default(),
        }
    }
}

/// A reader of one body: the text, where it stands, and where the body ends.
struct Reader<'s, 'c, 'x, 'a, 't> {
    src: &'s str,
    at: usize,
    end: usize,
    factor: u32,
    /// what the toy's own `let`s bind, innermost last
    bound: Vec<(&'s str, Var<'t>)>,
    cx: &'c mut Scope<'x, 'a, 't>,
}

impl<'s> Reader<'s, '_, '_, '_, '_> {
    fn skip(&mut self) {
        while self.at < self.end && self.src[self.at..].starts_with([' ', '\n']) {
            self.at += 1;
        }
    }

    fn eat(&mut self, word: &str) -> bool {
        self.skip();
        let found = self.src[self.at..self.end].starts_with(word);
        if found {
            self.at += word.len();
        }
        found
    }

    fn global(&mut self, name: &str, at: Span) -> Result<Node, Refusal> {
        let found = self.cx.export("Sample.Nat", &nm(name));
        let [g] = found.as_slice() else {
            return Err(Refusal::new(
                at,
                format!("Sample.Nat exports no one `{name}`"),
            ));
        };
        let is_con = (self.cx.global(*g))
            .is_some_and(|e| matches!(e.kind, crate::scope::GlobalKind::Con { .. }));
        Ok(match is_con {
            true => self.cx.group().constructor_ref(found, at),
            false => self.cx.group().global(*g, at),
        })
    }

    /// The word that stands next.
    fn word(&mut self) -> (&'s str, Span) {
        self.skip();
        let word = &self.src[self.at..self.end];
        let word = &word[..word.find([' ', '\n', '+', '=', ')']).unwrap_or(word.len())];
        let at = Span::new(self.at, self.at + word.len());
        self.at += word.len();
        (word, at)
    }

    fn sum(&mut self) -> Result<Node, Refusal> {
        self.skip();
        let start = self.at;
        if self.eat("let ") {
            let (x, at) = self.word();
            let var = (self.cx.var(&nm(x), at)).map_err(|e| Refusal::new(e.at, e.why))?;
            if !self.eat("=") {
                return Err(Refusal::new(Span::at(self.at), "the toy expected `=`"));
            }
            let val = self.sum()?;
            if !self.eat("in") {
                return Err(Refusal::new(Span::at(self.at), "the toy expected `in`"));
            }
            self.bound.push((x, var));
            let body = self.sum();
            self.bound.pop();
            let parts = Let {
                pat: LetBind::Name(var),
                ty: None,
                value: val,
                body: body?,
            };
            return Ok(self.cx.group().let_(parts, Span::new(start, self.at)));
        }
        let mut left = self.term()?;
        while self.eat("+") {
            let right = self.term()?;
            let at = Span::new(start, self.at);
            let plus = self.global("◌+◌", at)?;
            let g = self.cx.group();
            let half = g.app(plus, Argument::Explicit(left), at);
            left = g.app(half, Argument::Explicit(right), at);
        }
        Ok(left)
    }

    /// What stands between `open`, just read, and its `close`.
    fn inside(&mut self, open: &str, close: &str) -> Result<Span, Refusal> {
        let from = self.at;
        let to = body_end(&self.src[..self.end], from, open, close)
            .ok_or_else(|| Refusal::new(Span::new(from - open.len(), from), "not closed"))?;
        self.at = to + close.len();
        Ok(Span::new(from, to))
    }

    fn term(&mut self) -> Result<Node, Refusal> {
        self.skip();
        let start = self.at;
        if self.eat("(") {
            let e = self.sum()?;
            return match self.eat(")") {
                true => Ok(e),
                false => Err(Refusal::new(Span::at(self.at), "the toy expected `)`")),
            };
        }
        if self.eat("⟦") {
            let within = self.inside("⟦", "⟧")?;
            let (at, end) = (self.at, self.end);
            (self.at, self.end) = (within.start as usize, within.end as usize);
            let e = self.whole();
            (self.at, self.end) = (at, end);
            return e;
        }
        if self.eat("{") {
            let within = self.inside("{", "}")?;
            return self.cx.term(within);
        }
        if self.eat("⌜") {
            self.inside("⌜", "⌝")?;
            return self.cx.term(Span::new(start, self.at));
        }
        let (word, at) = self.word();
        if let Some((_, var)) = self.bound.iter().rev().find(|(x, _)| *x == word) {
            return Ok(self.cx.group().local(*var, at));
        }
        match word {
            "?" => Ok(self.cx.group().hole(None, None, at)),
            "Type" => Ok(self.cx.group().universe(Level::num(0), at)),
            "oops" => Err(Refusal::new(at, "the toy does not like `oops`")),
            // (a constructor with no candidates: the builder refuses the shape)
            "alien" => Ok(self.cx.group().constructor_ref(Vec::new(), at)),
            "nowhere" => Ok((self.cx.group()).global(crate::ast::GlobalId(9_999_999), at)),
            "beyond" => {
                let past = Span::new(self.src.len() + 5, self.src.len() + 9);
                Ok(self.cx.group().universe(Level::num(0), past))
            }
            "unbound" => {
                let x = self.cx.generated(&nm("x"), at).expect("a name, at a place");
                Ok(self.cx.group().local(x, at))
            }
            "notcon" => {
                let plus = self.cx.export("Sample.Nat", &nm("◌+◌"));
                Ok(self.cx.group().constructor_ref(plus, at))
            }
            "astray" => (self.cx).term(Span::new(self.src.len() + 5, self.src.len() + 9)),
            "cap" | "peeks" | "forged" => {
                let n = self.src.find("λ n").expect("a λ") + "λ ".len();
                let n = Span::new(n, n + 1);
                if word == "forged" {
                    let mut own = crate::names::NameTable::unbranded(self.src);
                    let var = Var::named(&mut own, &nm("n"), n).expect("a name");
                    return Ok(self.cx.group().local(var.of_any_table(), at));
                }
                // (What the plug-in is handed has the place and the use in hand as data. The report has neither: told at that place, the refusal is blamed on the plug-in.)
                let is_the_use = |start: u32, end: u32| {
                    let used = &self.src[start as usize..end as usize];
                    used.starts_with('⟦') && used.ends_with('⟧') && used.contains(word)
                };
                if word == "peeks" {
                    let refused = self.cx.term(n);
                    use crate::matter::{Matter, scope::Finding};
                    let found = refused.as_ref().err().and_then(|r| r.message.matter());
                    let Some(Matter::Scope(found)) = found else {
                        panic!("no matter: {refused:?}")
                    };
                    assert!(
                        matches!(**found, Finding::OutsideTheUseInHand { start, end, use_start, use_end }
                            if (start, end) == (n.start, n.end) && is_the_use(use_start, use_end)),
                        "{found:?}"
                    );
                    return refused;
                }
                let var = (self.cx.var(&nm("n"), n)).map_err(|e| {
                    assert!(
                        matches!(*e.why, crate::names::WhyNoName::OutsideTheUseInHand { start, end, use_start, use_end }
                            if (start, end) == (n.start, n.end) && is_the_use(use_start, use_end)),
                        "{e:?}"
                    );
                    Refusal::new(e.at, e.why)
                })?;
                Ok(self.cx.group().local(var, at))
            }
            "keeps" => {
                let kept = self.global("zero", at)?;
                KEPT.with(|k| k.borrow_mut().push(kept));
                self.global("zero", at)
            }
            "kept" => Ok(KEPT
                .with(|k| k.borrow_mut().pop())
                .expect("`keeps` came first")),
            "helped" => {
                let (helper, go) = HELPER.with(|h| h.take()).expect("the test laid one ready");
                let g = self.cx.group();
                let body = g.where_ref(go.of_any_table(), at);
                g.clause(
                    crate::build::Lhs::Alias,
                    body,
                    vec![helper.of_any_table()],
                    at,
                );
                self.global("zero", at)
            }
            "takes" => {
                let (helper, go) = HELPER.with(|h| h.take()).expect("the test laid one ready");
                let taken = SPARE
                    .with(|s| s.borrow_mut().pop())
                    .expect("the test laid one ready");
                let mut taken =
                    std::mem::replace(self.cx.group(), taken.of_any_table()).of_any_table();
                let body = taken.placeholder(at);
                taken.clause(crate::build::Lhs::Alias, body, vec![helper], at);
                let ty = taken.placeholder(at);
                if let Ok(over) = taken.where_function(go, ty) {
                    HELPER.with(|h| h.replace(Some((over, go))));
                }
                Ok(self.cx.group().placeholder(at))
            }
            "despite" => {
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let within = self.inside("{", "}")?;
                let cx = &mut *self.cx;
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| cx.term(within)));
                self.term()
            }
            // `reading {text} rest`: the toy asks its scope where the antt text behind the `{` ends. If it is told, it has antt read that text, and drops
            // what comes of that. If it is refused, it drops the refusal and leaves the text unread. Then it goes on with `rest`.
            "reading" => {
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let from = self.at;
                self.inside("{", "}")?;
                let refused = match self.cx.antt(from, "}") {
                    Ok(end) => (self.cx.term(Span::new(from, end)).err()).map(|r| ("term", r)),
                    Err(refusal) => Some(("antt", refusal)),
                };
                if let Some((call, refusal)) = refused
                    && refusal.kind == crate::scope::ScopeErrorKind::ResourceLimit
                {
                    FIRST_LIMIT.with(|first| first.set(first.get().or(Some(call))));
                }
                self.term()
            }
            // `calling CALL {text} rest`: the toy makes the call CALL of its scope, drops what it is told, leaves `text` unread and goes on with
            // `rest`. A CALL that begins `ok-` is made so that antt accepts it, every other so that antt refuses it.
            "calling" => {
                let (call, _) = self.word();
                if !self.eat("{") {
                    return Err(Refusal::new(Span::at(self.at), "the toy expected `{`"));
                }
                let within = self.inside("{", "}")?;
                // (before the use in hand; past the end of the text)
                let (outside, beyond) = (
                    Span::new(0, 1),
                    Span::new(self.src.len() + 5, self.src.len() + 9),
                );
                let (from, written) = (within.start as usize, nm(within.text(self.src)));
                let (other, cx) = (nm("other"), &mut *self.cx);
                let refused = match call {
                    "ok-antt" => cx.antt(from, "}").is_err(),
                    "ok-name" => cx.name(&written, within).is_err(),
                    // (the same door, handed the one atom of those characters)
                    "ok-atom" => {
                        let atom =
                            crate::names::Name::atom(within.text(self.src)).expect("an atom");
                        cx.name(&atom, within).is_err()
                    }
                    "ok-generated" => cx.generated(&other, within).is_err(),
                    "ok-given" => cx.given(&other, within).is_err(),
                    "ok-given_var" => cx.given_var(&other, within).is_err(),
                    "antt-outside" => cx.antt(0, "}").is_err(),
                    // (at the `}`, which closes nothing, before the word comes)
                    "antt-unended" => cx.antt(from, "never").is_err(),
                    "name-outside" => cx.name(&other, outside).is_err(),
                    "name-elsewhere" => cx.name(&other, within).is_err(),
                    "var" => cx.var(&other, within).is_err(),
                    "generated" => cx.generated(&other, beyond).is_err(),
                    "given" => cx.given(&other, beyond).is_err(),
                    "given_var" => cx.given_var(&other, beyond).is_err(),
                    _ => panic!("the toy knows no call `{call}`"),
                };
                assert_eq!(
                    refused,
                    !call.starts_with("ok-"),
                    "whether antt refused the toy's call `{call}`"
                );
                self.term()
            }
            "away" => {
                let other = SPARE
                    .with(|s| s.borrow_mut().pop())
                    .expect("the test laid one ready");
                let lent = std::mem::replace(self.cx.group(), other.of_any_table());
                AWAY.with(|a| a.replace(Some(lent.of_any_table())));
                self.term()
            }
            "back" => {
                let lent = AWAY.with(|a| a.take()).expect("`away` came first");
                *self.cx.group() = lent.of_any_table();
                self.term()
            }
            "panics" => panic!("the toy panics at the word `panics`"),
            "first" => {
                let [both] = self.cx.export("Sample.Pair", &nm("both"))[..] else {
                    return Err(Refusal::new(at, "Sample.Pair exports no one `both`"));
                };
                let label = self.cx.given(&nm("first"), at).expect("a name, at a place");
                let g = self.cx.group();
                let both = g.global(both, at);
                Ok(g.proj(both, label, at))
            }
            "poly" => {
                let a = self.cx.given_var(&nm("A"), at).expect("a name, at a place");
                let g = self.cx.group();
                let implicit = Bind::Named {
                    name: a,
                    kind: crate::ast::BinderKind::Implicit,
                    ty: g.universe(Level::num(0), at),
                };
                let domain = Bind::Domain {
                    kind: crate::ast::BinderKind::Explicit,
                    ty: g.local(a, at),
                    marker: at,
                };
                let cod = g.local(a, at);
                Ok(g.pi(vec![implicit, domain], cod, at))
            }
            "const" => {
                let body = self.term()?;
                let at = Span::new(start, self.at);
                let binds = ["a", "b", "c"].map(|hint| {
                    LamBind::Name(
                        self.cx
                            .generated(&nm(hint), at)
                            .expect("a name, at a place"),
                    )
                });
                Ok(self.cx.group().lam(binds.into(), body, at))
            }
            _ => match word.parse::<u32>() {
                Ok(n) => {
                    let mut e = self.global("zero", at)?;
                    for _ in 0..n * self.factor {
                        let suc = self.global("suc", at)?;
                        e = self.cx.group().app(suc, Argument::Explicit(e), at);
                    }
                    Ok(e)
                }
                Err(_) => Err(Refusal::new(at, format!("the toy cannot read `{word}`"))),
            },
        }
    }

    fn whole(&mut self) -> Result<Node, Refusal> {
        let e = self.sum()?;
        self.skip();
        match self.at == self.end {
            true => Ok(e),
            false => Err(Refusal::new(
                Span::new(self.at, self.end),
                "the toy expected the end of the body",
            )),
        }
    }
}

impl Plugin for Toy {
    fn root(&self) -> &str {
        "Sample"
    }

    fn describe(&self) -> String {
        "the toy of antt's tests, version 1".into()
    }

    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(TOYS_MODULES, name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let Some((_, syntax)) = toys_module(name) else {
            return Err(format!("the toy has no module `{name}`"));
        };
        Ok(PluginModule {
            built: None,
            syntax: syntax.iter().map(|s| s.to_string()).collect(),
            identity: match self.honest {
                true => format!("scale {}", self.scale),
                false => String::new(),
            },
            keeps_its_imports: false,
        })
    }

    /// The body of `⌜◌⌝` is antt's own text, so a delimiter in a comment of antt's there does not count.
    fn extent(
        &self,
        at: &crate::plugin::Opening<'_>,
        cx: &mut crate::plugin::LexScope<'_>,
    ) -> Result<usize, Refusal> {
        match at.export {
            "⌜◌⌝" => cx.pair_in_antt(),
            _ => cx.pair(),
        }
    }

    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        let depth = self.depth.get() + 1;
        self.depth.set(depth);
        let (calls, deepest) = self.calls.get();
        self.calls.set((calls + 1, deepest.max(depth)));
        self.files.borrow_mut().push(at.file.map(str::to_string));
        let built = match at.export {
            "⌜◌⌝" => self.quoted(at, cx),
            // (the export's own name, whatever it was renamed to)
            // (no borrow is held across `read`, which may come back here)
            "⟦◌⟧" if !self.hoisting.get() => self.read(at, at.body, cx),
            "calc {◌}" | "sum [◌]" | "tot ⟪◌⟫" => self.read(at, at.body, cx),
            "⟦◌⟧" => {
                let opener = Span::new(at.whole.start as usize, at.body.start as usize);
                (cx.var(&nm(opener.text(at.src)), opener))
                    .map_err(|e| Refusal::new(e.at, e.why))
                    .map(|x| {
                        cx.group().hoist(x, at.body);
                        cx.group().local(x, at.whole)
                    })
            }
            other => panic!("the toy exports no `{other}`"),
        };
        self.depth.set(depth - 1);
        built
    }

    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
        let place = cx.place();
        match (at.export, at.text()) {
            (_, "unbalanced") => Ok("⟦".into()),
            (_, "closes") => Ok("1⟧ 2".into()),
            (_, "unseen") => Ok("1\u{200b}".into()),
            (_, "astray") => cx.term(Span::new(at.src.len() + 5, at.src.len() + 9), place),
            ("⌜◌⌝", _) => Ok(format!(
                " {} ",
                cx.term(
                    at.body,
                    Place {
                        column: place.column + 1,
                        ..place
                    }
                )?
            )),
            _ => lay_out(at.src, at.body, place.column, cx),
        }
    }
}

const TOYS_MODULES: [&str; 13] = [
    "Sample.Nat",
    "Sample.Arith",
    "Sample.Pair",
    "Sample.Pair.Below",
    "Sample.Labels",
    "Sample.Twice",
    "Sample.Skeleton",
    "Sample.Broken",
    "Sample.Wild",
    "Sample.Misshapen",
    "Sample.Ordinary",
    "Sample.Named",
    "Sample.Calcs",
];

/// The resolver that stands behind this file's plug-ins: `files`, and the texts of the modules that the plug-ins have and do not
/// build. (A plug-in is asked first, so a text here for a name that the plug-in in hand does not have, or builds, is never read.)
pub(super) fn behind(mut files: Map<String, String>) -> Box<MemoryModules> {
    const C: &str = "from Sample.Nat use ℕ, zero\n\nabbrev pub c : ℕ\nc = zero\n";
    let toys = TOYS_MODULES.map(|name| (name, toys_module(name).expect("the toy's").0));
    let others = [
        // (of `Sees`, which answers for every name)
        ("Sample", ""),
        ("Sample.S", ""),
        // (of `Reaching`)
        ("Sample.P", "from M use A\n\nabbrev pub T : Type 0\nT = A\n"),
        // (of `Filler`)
        ("Sample.R.B", C),
        (
            "Sample.P.c.X",
            "from Sample.Nat use ℕ, zero\n\nabbrev pub d : ℕ\nd = zero\n",
        ),
        ("Sample.Logic", LOGIC),
        ("Sample.Rec", REC),
    ];
    for (name, text) in toys.into_iter().chain(others) {
        if !files.contains_key(name) {
            files.insert(name.to_string(), text.to_string());
        }
    }
    Box::new(MemoryModules(files))
}

/// `Sample.Rec`, of `Filler`.
const REC: &str =
    "from Sample.Nat use ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n";

/// The module `name` of the toy, which builds none: its text, which the resolver behind the toy has ([`behind`]), and its syntax.
fn toys_module(name: &str) -> Option<(&'static str, &'static [&'static str])> {
    Some(match name {
        "Sample.Nat" => (NAT, &[]),
        "Sample.Arith" => (ARITH, &["⟦◌⟧", "⌜◌⌝", "calc {◌}", "sum [◌]", "tot ⟪◌⟫"]),
        "Sample.Pair" => (PAIR, &[]),
        // (a module below another of the toy's)
        "Sample.Pair.Below" => ("abbrev pub low : Type 1\nlow = Type 0\n", &[]),
        "Sample.Labels" => ("use Sample.Nat\nuse Sample.Pair\n", &["⟦◌⟧"]),
        "Sample.Twice" => ("use Sample.Nat\n", &["⟦◌⟧"]),
        "Sample.Skeleton" => (SKELETON, &[]),
        "Sample.Broken" => (BROKEN, &[]),
        "Sample.Wild" => (WILD, &[]),
        "Sample.Misshapen" => ("", &["copy_in"]),
        // (an ordinary operator spelled as the others' syntax is)
        "Sample.Ordinary" => (
            "from Sample.Nat use ℕ, suc\n\nabbrev pub ⟦◌⟧ : ℕ → ℕ\n⟦ n ⟧ = suc n\n",
            &[],
        ),
        // (a definition and a field that are called like the word of `Sample.Arith`'s `calc {◌}`)
        "Sample.Calcs" => (
            "from Sample.Nat use ℕ, zero\n\nabbrev pub calc : ℕ\ncalc = zero\n\npub record R : Type 0 where\n  pub calc : ℕ\n",
            &[],
        ),
        // (a binder that is called so)
        "Sample.Named" => (
            "from Sample.Nat use ℕ, zero\n\npub data At : ℕ → Type 0 where\n  at : At zero\n\npub takes : (calc : ℕ) → At calc → ℕ\ntakes n x = n\n",
            &[],
        ),
        _ => return None,
    })
}

/// The toy's layout: one space around `+`, `=` and the words, none inside brackets, and the antt in
/// `{…}` and `⌜…⌝` as antt lays it out.
fn lay_out(src: &str, body: Span, column: usize, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
    let (mut at, end) = (body.start as usize, body.end as usize);
    let mut out = String::new();
    let indent = cx.place().indent;
    while at < end {
        let rest = &src[at..end];
        let c = rest.chars().next().expect("not at the end");
        let pair = [("{", "}"), ("⌜", "⌝"), ("⟦", "⟧")]
            .into_iter()
            .find(|p| rest.starts_with(p.0));
        if c == ' ' || c == '\n' {
            at += 1;
            continue;
        }
        let tight = out.is_empty() || out.ends_with(['(', '⟦']) || c == ')';
        if !tight {
            out.push(' ');
        }
        if let Some((open, close)) = pair {
            let from = at + open.len();
            let to = body_end(&src[..end], from, open, close)
                .ok_or_else(|| Refusal::new(Span::new(at, from), "not closed"))?;
            out.push_str(open);
            let place = Place {
                column: column + out.chars().count(),
                indent,
            };
            out.push_str(&match open {
                "⟦" => lay_out(src, Span::new(from, to), place.column, cx)?,
                _ => cx.term(Span::new(from, to), place)?,
            });
            out.push_str(close);
            at = to + close.len();
        } else if matches!(c, '+' | '=' | '(' | ')') {
            out.push(c);
            at += 1;
        } else {
            let word = &rest[..rest
                .find([' ', '\n', '+', '=', '(', ')'])
                .unwrap_or(rest.len())];
            out.push_str(word);
            at += word.len();
        }
    }
    Ok(out)
}

impl Toy {
    /// The toy's reading of the stretch `body`.
    fn read(
        &self,
        at: &Bracket<'_>,
        body: Span,
        cx: &mut Scope<'_, '_, '_>,
    ) -> Result<Node, Refusal> {
        Reader {
            src: at.src,
            at: body.start as usize,
            end: body.end as usize,
            factor: self.scale * if at.module == "Sample.Twice" { 2 } else { 1 },
            bound: Vec::new(),
            cx,
        }
        .whole()
    }

    /// `⌜ antt ⌝`: the term, with each `⟦…⟧` in it bound here by a `let`.
    fn quoted(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (what a use around this one has hoisted is for that one to bind)
        let outer = (self.hoisting.replace(true), cx.group().hoisted());
        let term = cx.term(at.body);
        self.hoisting.set(false);
        let hoisted = cx.group().hoisted();
        let mut term = term;
        for (x, body) in hoisted.into_iter().rev() {
            let (val, inner) = (self.read(at, body, cx), term);
            term = val.and_then(|val| {
                let parts = Let {
                    pat: LetBind::Name(x),
                    ty: None,
                    value: val,
                    body: inner?,
                };
                Ok(cx.group().let_(parts, at.whole))
            });
        }
        self.hoisting.set(outer.0);
        for (x, body) in outer.1 {
            cx.group().hoist(x, body);
        }
        term
    }
}

/// A check's outcome, with the normal form of each definition that the file had admitted (computed
/// on the check's own thread) and the toy's count of calls.
struct Ran {
    checked: Checked,
    values: Map<String, String>,
    calls: (u32, u32),
}

impl std::ops::Deref for Ran {
    type Target = Checked;
    fn deref(&self) -> &Checked {
        &self.checked
    }
}

/// `entry` checked beside the library modules `files`, with `toy` registered.
fn run_with(toy: fn() -> Toy, files: &[(&str, &str)], entry: &str) -> Ran {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    super::with_large_stack(move |stack| {
        let toy = Arc::new(toy());
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve = WithPlugins::new(behind(map), plugins).expect("each root is a library");
        let checked = check_with(
            &entry,
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let values = (checked.decls.iter())
            .filter(|d| d.status == Status::Admitted)
            .filter_map(|d| Some((d.name.clone(), checked.normal_form(&d.name).ok()?)))
            .collect();
        Ran {
            checked,
            values,
            calls: toy.calls.get(),
        }
    })
}

fn run(entry: &str) -> Ran {
    run_with(|| Toy::new(1), &[], entry)
}

/// Every declaration admitted, nothing stopped.
#[track_caller]
fn all_admitted(c: &Checked) {
    assert!(c.stopped.is_none(), "stopped: {:?}", c.stopped);
    for m in &c.modules {
        assert!(
            m.accepted(),
            "module {}: {:?} {:?}",
            m.name,
            m.stopped,
            m.decls
        );
    }
    for d in &c.decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
}

/// `n` as the kernel prints it.
fn numeral(n: u32) -> String {
    numeral_as(n, "Sample.Nat.suc", "Sample.Nat.zero")
}

/// `n` with its two constructors written `suc` and `zero`: a file's normal form writes by its own name alone each that the
/// file's header brings.
fn numeral_as(n: u32, suc: &str, zero: &str) -> String {
    let mut s = zero.to_string();
    for _ in 0..n {
        s = format!("{suc} ({s})");
    }
    // (the innermost argument is a name, which takes no parentheses)
    s.replace(&format!("({zero})"), zero)
}

#[track_caller]
fn value(c: &Ran, name: &str) -> String {
    (c.values.get(name).cloned()).unwrap_or_else(|| panic!("`{name}` has no value"))
}

#[track_caller]
fn the_error<'c>(c: &'c Checked, decl: &str) -> &'c crate::elab::error::ElabError {
    let d = (c.decls.iter().find(|d| d.name == decl))
        .unwrap_or_else(|| panic!("no {decl}: {:?} {:?}", c.stopped, c.decls));
    (d.errors.first()).unwrap_or_else(|| panic!("{decl} has no error: {d:?}"))
}

/// A term in a use of syntax has the names that the `*` of a record's `open` line brings, and a path there is still a path.
#[test]
fn a_use_of_syntax_below_an_opened_field() {
    all_admitted(&run(
        "from Sample.Nat use ℕ, zero, suc, ◌+◌\nfrom Sample.Arith use syntax ⟦◌⟧\nuse Sample.Arith as A\n\ndata At (n : ℕ) : Type 0 where\n\n\
         record In : Type 0 where\n  three : ℕ\n\nrecord P : Type 0 where\n  n : ℕ\n  A : In\n\n\
         record R : Type 0 where\n  p : P\n  open p use *\n  x : At ⟦{n} + {A.three}⟧\n\n\
         read : (r : R) → At (r.n + suc (suc (suc zero)))\nread r = r.x\n",
    ));
}

/// A projection that touches the closer of a use of syntax is of the use's term, and binds tighter than application.
#[test]
fn a_use_of_syntax_takes_a_projection() {
    let head = "from Sample.Nat use suc, zero, ℕ, ◌+◌\nfrom Sample.Pair use Pair, both\nfrom Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝, syntax calc {◌}\n\n\
                abbrev t : Pair × ℕ\nt = (both, zero)\n\n";
    let text = format!(
        "{head}abbrev a : ℕ\na = suc ⟦{{both}}⟧.second\n\nabbrev b : ℕ\nb = suc (⟦{{both}}⟧).second\n\n\
         abbrev c : ℕ\nc = ⌜ t ⌝.0.second + ⟦1⟧\n\nabbrev d : ℕ\nd = suc calc {{{{both}}}}.second\n"
    );
    let ran = run(&text);
    all_admitted(&ran);
    assert_eq!(value(&ran, "a"), value(&ran, "b"));
    assert_eq!(value(&ran, "a"), value(&ran, "c"));
    assert_eq!(value(&ran, "a"), value(&ran, "d"));
    assert_eq!(fmt(&text), text);
    let spaced = run(&format!("{head}abbrev a : ℕ\na = ⟦{{both}}⟧ .second\n"));
    let why = spaced.stopped.as_ref().map(|e| e.words().into_owned());
    assert!(
        (why.as_ref()).is_some_and(|why| why.contains("with no space before the dot")),
        "{why:?}"
    );
}

// ------------------------------------------------------------------------ what needs no plug-in

#[test]
fn what_can_name_syntax() {
    assert_eq!(delimiters("⟦◌⟧"), Some(("⟦", "⟧")));
    assert_eq!(delimiters("⟪◌⟫"), Some(("⟪", "⟫")));
    assert_eq!(delimiters("<|◌|>"), Some(("<|", "|>")));
    for no in [
        "copy_in",
        "◌⟧",
        "⟦◌",
        "⟦◌⟧◌",
        "◌^⟦◌⟧",
        "⟦⟧",
        "⟦◌⟦",
        "⟦◌⟦|",
        "⟦|◌⟦",
        "[◌]",
        "?◌!",
        "--◌!",
        "a◌⟧",
        "⟦◌1",
    ] {
        assert_eq!(delimiters(no), None, "{no}");
    }
}

#[test]
fn a_body_ends_at_the_matching_closer_whatever_stands_between() {
    fn end(s: &str) -> Option<&str> {
        body_end(s, 0, "⟦", "⟧").map(|k| &s[..k])
    }
    assert_eq!(end("len⟧ x"), Some("len"));
    assert_eq!(end("⟧"), Some(""));
    assert_eq!(end("a ⟦b ⟦c⟧⟧ d⟧ e⟧"), Some("a ⟦b ⟦c⟧⟧ d"));
    // blind to strings and comments of either language: rule (c)
    assert_eq!(end("\"⟧\" + 1⟧"), Some("\""));
    assert_eq!(end("-- ⟧\n1⟧"), Some("-- "));
    assert_eq!(end("{- ⟦ -} 1⟧"), None);
    assert_eq!(end("no closer"), None);
    assert_eq!(body_end("a { b } c } d", 0, "{", "}"), Some(10));
}

/// The same texts, and more, by the count that a host is given for antt's own rule.
#[test]
fn a_body_ends_at_the_matching_closer_outside_comments_and_quoted_texts() {
    fn end(s: &str) -> Result<Option<&str>, usize> {
        Ok(pair_end(s, 0, "⟦", "⟧")?.map(|k| &s[..k]))
    }
    // where nothing is passed over, as `body_end`
    for s in ["len⟧ x", "⟧", "a ⟦b ⟦c⟧⟧ d⟧ e⟧", "no closer", ""] {
        assert_eq!(
            pair_end(s, 0, "⟦", "⟧"),
            Ok(body_end(s, 0, "⟦", "⟧")),
            "{s}"
        );
    }
    // a delimiter in a quoted text or in a comment does not count
    assert_eq!(end("\"⟧\" + 1⟧"), Ok(Some("\"⟧\" + 1")));
    assert_eq!(end("\"⟦\" + 1⟧"), Ok(Some("\"⟦\" + 1")));
    assert_eq!(end("\"\\\"⟧\" 1⟧"), Ok(Some("\"\\\"⟧\" 1")));
    assert_eq!(end("-- ⟧\n1⟧"), Ok(Some("-- ⟧\n1")));
    assert_eq!(end("{- ⟦ {- ⟧ -} -} 1⟧"), Ok(Some("{- ⟦ {- ⟧ -} -} 1")));
    assert_eq!(end("-- ⟧"), Ok(None));
    // what the rule takes for neither: a `"` that its line does not close, and dashes that go on with a name
    assert_eq!(end("\" ⟧ \n\""), Ok(Some("\" ")));
    assert_eq!(end("a-- ⟧"), Ok(Some("a-- ")));
    // in a quoted text nothing begins a comment, and in a comment nothing begins a quoted text
    assert_eq!(end("\"--\" ⟧"), Ok(Some("\"--\" ")));
    assert_eq!(end("\"{-\" ⟧"), Ok(Some("\"{-\" ")));
    assert_eq!(end("-- \"\n⟧\""), Ok(Some("-- \"\n")));
    // a `{-` that nothing closes, by its place; one that stands behind the closer is not met
    assert_eq!(end("ab {- ⟧"), Err(3));
    assert_eq!(end("⟧ {-"), Ok(Some("")));
    // from a place within the text, and with a host's own pair, of which `{` also begins `{-`
    let s = "requires { a \"}\" { b } -- }\n {- } -} c } d";
    let from = s.find('{').unwrap() + 1;
    assert_eq!(pair_end(s, from, "{", "}"), Ok(Some(s.len() - 3)));
    assert_eq!(body_end(s, from, "{", "}"), Some(s.find('}').unwrap()));
    // the closer is tried before the opener
    assert_eq!(pair_end("| a |", 1, "|", "|"), Ok(Some(4)));
    assert_eq!(pair_end("{ b'}' }", 1, "{", "}"), Ok(Some(7)));
}

/// The blind count is the one by which the lexer ends a use of imported syntax whose plug-in leaves `extent` alone.
#[test]
fn the_public_count_is_the_one_behind_the_lexers() {
    let head = "from Rattle.b use syntax ⟦◌⟧\nx = ⟦";
    for body in ["len", "a ⟦b⟧ c", "\" 1", " -- 1", "-- ", "{- 1", "\"--\" 1"] {
        let src = format!("{head}{body}⟧\n");
        let uses =
            crate::plugin::uses_in_file(&src).unwrap_or_else(|e| panic!("{}", e.render(&src)));
        let [one] = &uses[..] else {
            panic!("one use: {uses:?}")
        };
        let end = body_end(&src, one.body.start as usize, "⟦", "⟧");
        assert_eq!(end, Some(one.body.end as usize), "{body}");
        assert_eq!(&src[one.body.start as usize..one.body.end as usize], body);
    }
}

fn kinds(src: &str) -> Vec<(TokKind, &str)> {
    let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
    (toks.toks.iter())
        .filter(|t| t.kind != TokKind::Eof)
        .map(|t| (t.kind, t.span.text(src)))
        .collect()
}

/// A file that imports no syntax lexes as ever: `⟦len⟧` is a name, and so are the parts of
/// `◌^⟦◌⟧`. So does one that imports `⟦◌⟧` with no marker: then it is an operator.
#[test]
fn without_a_syntax_import_the_delimiters_are_name_characters() {
    use TokKind::Name;
    assert_eq!(
        kinds("⟦len⟧ x ^⟦ n ⟧ ⟦ y ⟧"),
        [
            (Name, "⟦len⟧"),
            (Name, "x"),
            (Name, "^⟦"),
            (Name, "n"),
            (Name, "⟧"),
            (Name, "⟦"),
            (Name, "y"),
            (Name, "⟧")
        ]
    );
    for header in [
        // (unmarked, it is an operator's name, whatever the module)
        "from Quot use ⟦◌⟧\n",
        "from Sample.Ordinary use ⟦◌⟧\n",
        "from Sample.Arith use three, copy_in\n",
        "use Sample.Arith\n",
        "use Sample.Arith as A\n",
        // (alone, `syntax` is a name like any other)
        "from M use syntax\n",
        "from M use syntax, ⟦◌⟧\n",
        "from M use syntax as ⟦◌⟧\n",
    ] {
        let src = format!("{header}x = ⟦len⟧");
        assert!(lex(&src).expect("lexes").syntax.is_empty(), "{header}");
        assert_eq!(kinds(&src).last(), Some(&(Name, "⟦len⟧")), "{header}");
        assert!(
            crate::parse_file(&src, antt_terms::StackBudget::UNLIMITED).is_ok(),
            "{header}"
        );
    }
}

#[test]
fn after_the_header_an_imported_pair_encloses_raw_text() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧, three\nx = f ⟦len⟧ (⟦ *src (\" ⟧)≤n ⟦⟧ ⟦a ⟦b⟧ c⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "f").expect("f");
    assert_eq!(
        toks[after..],
        [
            (Name, "f"),
            (Open, "⟦"),
            (Body, "len"),
            (Close, "⟧"),
            (TokKind::LParen, "("),
            (Open, "⟦"),
            (Body, " *src (\" "),
            (Close, "⟧"),
            (TokKind::RParen, ")"),
            (Name, "≤n"),
            (Open, "⟦"),
            (Body, ""),
            (Close, "⟧"),
            (Open, "⟦"),
            (Body, "a ⟦b⟧ c"),
            (Close, "⟧"),
        ]
    );
    // in the header itself the export's name is a name
    assert!(toks[..after].contains(&(Name, "⟦◌⟧")));
}

/// A quoted text is one token, so an opener or a closer in it is the text's. A body is raw text, so a quote in it is
/// the body's, and encloses nothing: not a closer in the body, where the use ends by the pair, and not what follows the body.
#[test]
fn a_quoted_text_and_imported_syntax_leave_each_other_alone() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open, Text};
    let src = "from Sample.Arith use syntax ⟦◌⟧\nx = f \"⟦\" \"a ⟧ b\" ⟦ \" ⟧ \"⟦⟧\" ⟦ \"a\" ⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "f").expect("f");
    assert_eq!(
        toks[after..],
        [
            (Name, "f"),
            (Text, "\"⟦\""),
            (Text, "\"a ⟧ b\""),
            (Open, "⟦"),
            (Body, " \" "),
            (Close, "⟧"),
            (Text, "\"⟦⟧\""),
            (Open, "⟦"),
            (Body, " \"a\" "),
            (Close, "⟧"),
        ]
    );
}

/// An opener is seen only where a token starts, and a closer with nothing open is a name: so the
/// operator `◌^⟦◌⟧` works beside an imported `⟦◌⟧`.
#[test]
fn an_operator_that_holds_the_delimiters_still_lexes() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧\ny = x ^⟦ ⟦2⟧ ⟧ f⟦x⟧ ◌^⟦◌⟧";
    let toks = kinds(src);
    let after = toks.iter().position(|t| t.1 == "x").expect("x");
    assert_eq!(
        toks[after..],
        [
            (Name, "x"),
            (Name, "^⟦"),
            (Open, "⟦"),
            (Body, "2"),
            (Close, "⟧"),
            (Name, "⟧"),
            (Name, "f⟦x⟧"),
            (Name, "◌^⟦◌⟧"),
        ]
    );
}

#[test]
fn a_rename_picks_other_delimiters_and_leaves_the_exports_own_alone() {
    use TokKind::{Name, SyntaxBody as Body, SyntaxClose as Close, SyntaxOpen as Open};
    let src = "from Sample.Arith use syntax ⟦◌⟧ as ⟪◌⟫\ny = ⟪1⟫ ⟦1⟧";
    let toks = kinds(src);
    assert_eq!(
        toks[toks.len() - 4..],
        [(Open, "⟪"), (Body, "1"), (Close, "⟫"), (Name, "⟦1⟧")]
    );
}

#[test]
fn what_the_lexer_refuses() {
    let refused = |src: &str| lex(src).expect_err(src).render(src);
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nx = ⟦ 1 + ⟦2⟧");
    assert!(
        e.starts_with("2:5: Parse: this `⟦` is not closed by a `⟧`"),
        "{e}"
    );
    let src = "from Sample.Arith use syntax ⟦◌⟧\nx = ⟦ 1 + ⟦2⟧";
    let wanted: serde_json::Value = serde_json::from_str(
        r#"{"code":"use-of-a-syntax-not-closed","counted":{"form":"wherever-they-stand"},"syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null}}"#,
    )
    .expect("it is JSON");
    assert_eq!(
        super::matter_syntax::of_a_syntax_error(&lex(src).expect_err(src), src),
        wanted
    );
    super::matter_syntax::says(
        &lex(src).expect_err(src),
        "this `⟦` is not closed by a `⟧`: it opens imported syntax here, whose body is the raw text up to the matching `⟧`, every `⟦` and `⟧` counted wherever it stands",
    );
    let e = refused("from Sample.Arith use syntax ⟦◌⟧ as quote\n");
    assert!(
        e.starts_with(
            "1:37: Parse: `quote` cannot name syntax: syntax is named by two delimiters around one `◌`"
        ),
        "{e}"
    );
    let e = refused("from Sample.Arith use syntax copy_in\n");
    assert!(
        e.starts_with("1:30: Parse: `copy_in` cannot name syntax"),
        "{e}"
    );
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nfrom Sample.Twice use syntax ⟦◌⟧\n");
    assert!(e.starts_with("2:30: Parse: `⟦` already opens the syntax imported at 1:30; import this one under another pair"), "{e}");
    // a body is held to what a comment is held to: no tab, nothing invisible
    let e = refused("from Sample.Arith use syntax ⟦◌⟧\nx = ⟦1\t⟧");
    assert!(e.starts_with("2:7: Parse:"), "{e}");
}

/// The import graph is built from the header, read by itself before a text is parsed. The
/// word `use` in a body is no token.
#[test]
fn the_word_use_in_a_body_is_no_line_of_the_header() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦ use Nothing ⟧\n\nb = ⟦\nuse Nothing\n⟧\n";
    let (scanned, parsed) =
        crate::session::header_scanned_and_parsed(src, antt_terms::StackBudget::UNLIMITED);
    let paths: Vec<&str> = scanned.paths.iter().map(|p| p.whole.as_str()).collect();
    assert_eq!(paths, ["Sample.Arith.⟦◌⟧"]);
    assert_eq!(Some(scanned), parsed);
}

/// A body may run over lines that stand anywhere, the closer too, and what follows the closer on its
/// line goes on with the declaration.
#[test]
fn a_body_of_several_lines_is_no_layout() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\nfrom Sample.Nat use ℕ, ◌+◌\n\nabbrev pub x : ℕ\nx = ⟦ 1 +\n2\n⟧ + ⟦3⟧\n\nabbrev pub y : ℕ\ny = x\n";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "x"), numeral(6));
}

/// A front end that must know every body before the first is built asks the lexer, which is what
/// decides what a use is: the outermost uses, in order, each with the module and the export's own
/// name. No plug-in is registered here.
#[test]
fn the_uses_of_syntax_are_listed_by_the_lexer_alone() {
    use crate::plugin::{uses_in_file, uses_in_term};
    let src = "\
from Rattle.a use syntax ⟦◌⟧ as ⟪◌⟫, f
from Rattle.b use syntax ⟦◌⟧
x = f ⟪p ⟪q⟫ ⟦r⟫ ⟦⟧ -- ⟦no⟧
y = ◌^⟦◌⟧ ⟦ {⟪s⟫}
  ⟧
";
    let listed = |uses: Vec<crate::plugin::Use>| -> Vec<(String, String, String, String)> {
        (uses.into_iter())
            .map(|u| {
                let (whole, body) = (u.whole.text(src).into(), u.body.text(src).into());
                (u.module, u.export, whole, body)
            })
            .collect()
    };
    let row =
        |m: &str, whole: &str, body: &str| (m.into(), "⟦◌⟧".into(), whole.into(), body.into());
    assert_eq!(
        listed(uses_in_file(src).expect("lexes")),
        [
            row("Rattle.a", "⟪p ⟪q⟫ ⟦r⟫", "p ⟪q⟫ ⟦r"),
            row("Rattle.b", "⟦⟧", ""),
            row("Rattle.b", "⟦ {⟪s⟫}\n  ⟧", " {⟪s⟫}\n  "),
        ]
    );
    assert_eq!(uses_in_file("x = ⟦y⟧\n"), Ok(Vec::new()));
    // (the module's name is given as it is spelled, however it is written)
    for path in ["Rattle.package.Met", "Rattle.«package».Met"] {
        let uses = uses_in_file(&format!("from {path} use syntax ⟦◌⟧\nx = ⟦y⟧\n")).expect("lexes");
        assert_eq!(uses[0].module, "Rattle.package.Met", "{path}");
    }
    assert!(uses_in_file("from Rattle.b use syntax ⟦◌⟧\nx = ⟦y\n").is_err());

    // a term of a text that is no file of antt's: here the inside of the last body's braces
    let syntax = lex(src).expect("lexes").syntax;
    let open = src.rfind('{').unwrap() + 1;
    let at = Span::new(open, body_end(src, open, "{", "}").unwrap());
    assert_eq!(
        uses_in_term(src, at, &syntax).map(listed),
        Ok(vec![row("Rattle.a", "⟪s⟫", "s")])
    );
    assert_eq!(uses_in_term(src, at, &[]).map(listed), Ok(Vec::new()));
    let outside = Span::new(0, src.len() + 1);
    assert!(
        uses_in_term(src, outside, &syntax)
            .is_err_and(|r| r.message.to_string().contains("not a range of the text"))
    );
}

// ------------------------------------------------------------------------------- the formatter

fn toys() -> Plugins {
    Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy")
}

fn fmt(src: &str) -> String {
    crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &toys())
        .unwrap_or_else(|e| e.render(src))
}

/// A body is laid out by its plug-in, the antt inside it by antt, the bodies inside that by the
/// plug-in again. Formatting again changes nothing, and neither does it change a verdict or a value.
#[test]
fn a_body_is_formatted_by_its_plugin_and_the_antt_in_it_by_antt() {
    let src = "\
from   Sample.Nat  use ℕ,suc,◌+◌
from Sample.Arith use syntax   ⟦◌⟧,three, syntax ⌜◌⌝
abbrev pub a :   ℕ
a = suc   ⟦1+2   +( 3 )⟧   + (⟦  1 ⟧)
abbrev pub b : ℕ → ℕ
b n = ⟦1+{  suc   ( ⟦2+{n   +  n}⟧ )  }  + ⟦ 1+1 ⟧⟧
abbrev pub c : ℕ
c = ⌜suc   ⟦1+1⟧⌝
abbrev pub d : ℕ
d = ⟦ let   x=1 in
  x+x ⟧
";
    let out = "\
from Sample.Nat use suc, ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧, three, syntax ⌜◌⌝

abbrev pub a : ℕ
a = suc ⟦1 + 2 + (3)⟧ + ⟦1⟧

abbrev pub b : ℕ → ℕ
b n = ⟦1 + {suc (⟦2 + {n + n}⟧)} + ⟦1 + 1⟧⟧

abbrev pub c : ℕ
c = ⌜ suc ⟦1 + 1⟧ ⌝

abbrev pub d : ℕ
d = ⟦let x = 1 in x + x⟧
";
    assert_eq!(fmt(src), out);
    assert_eq!(fmt(out), out, "idempotent");
    let (before, after) = (run(src), run(out));
    all_admitted(&before);
    all_admitted(&after);
    for name in ["a", "c", "d"] {
        assert_eq!(value(&before, name), value(&after, name), "{name}");
    }
}

/// The plug-in is told where the body will stand in the OUTPUT, and antt lays a term of several
/// lines out by the indentation it is told.
#[test]
fn a_formatter_is_told_where_it_stands() {
    struct Tells;
    impl Plugin for Tells {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that says where it stands".into()
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!("the formatter asks for no module")
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("the formatter builds nothing")
        }
        fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
            assert_eq!((at.module, at.export, at.file), ("Sample.M", "⟦◌⟧", None));
            let Place { column, indent } = cx.place();
            Ok(match at.text().trim() {
                "" => format!("{column},{indent}"),
                _ => cx.term(at.body, cx.place())?,
            })
        }
    }
    let plugins = Plugins::new(vec![Arc::new(Tells)]).expect("one");
    let src = "from Sample.M use syntax ⟦◌⟧ as ⟪◌⟫\nf   =   g    ⟪⟫\n  where\n     h = k -- c\n            ⟪ ⟫ ⟪f -- d\n x⟫\n";
    let out = "from Sample.M use syntax ⟦◌⟧ as ⟪◌⟫\n\nf = g ⟪7,0⟫\n  where\n    h =\n        k  -- c\n          ⟪11,10⟫\n          ⟪f  -- d\n              x⟫\n";
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    assert_eq!(
        crate::fmt::format_with(src, unlimited, &plugins).as_deref(),
        Ok(out)
    );
}

/// With no plug-in for a syntax import the formatter refuses, in the checker's words.
#[test]
fn with_no_plugin_the_formatter_refuses() {
    let src = "from Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma : P ⟦len⟧\n";
    for plugins in [Plugins::default(), toys()] {
        let e = crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &plugins)
            .expect_err("no plug-in owns `Rattle`");
        assert_eq!(e.span.text(src), "Rattle.hello.copy_in");
        assert_eq!(e.message.finding(), NOT_REGISTERED);
    }
}

#[test]
fn a_formatter_that_breaks_the_body_is_blamed() {
    let e = fmt("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦unbalanced⟧\n");
    assert!(e.starts_with("3:5: Parse: the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it is refused (\"this `⟦` is not closed by a `⟧`"), "{e}");
    assert!(e.contains("a bug in the plug-in"), "{e}");
    // (as data, every field: the three ways in which a body of `⟦◌⟧` is not read back)
    let mut wrong = Vec::new();
    for (k, (word, wanted)) in [
        ("unbalanced", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"form":"refused","saying":{"not_yet_data":"what-was-said-of-a-use-of-a-syntax"}}}"#),
        ("closes", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"after":1,"form":"ends-early","of":6}}"#),
        ("unseen", r#"{"code":"plug-in-formats-a-body-that-is-not-read-back","plugin":"the toy of antt's tests, version 1","syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null},"why":{"code_point":8203,"form":"holds-a-forbidden-character"}}"#),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦{word}⟧\n");
        let e = crate::fmt::format_with(&src, antt_terms::StackBudget::UNLIMITED, &toys())
            .expect_err("the toy is blamed");
        assert_eq!(e.span.text(&src), format!("⟦{word}⟧"));
        let found = super::matter_syntax::of_a_syntax_error(&e, &src);
        let wanted: serde_json::Value = serde_json::from_str(wanted).expect(wanted);
        if found != wanted {
            wrong.push(format!(
                "ROW {k} FOUND {found}\nROW {k} SAYS {}",
                e.message.finding()
            ));
        }
        super::matter_syntax::says(&e, ["the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it is refused (\"this `⟦` is not closed by a `⟧`: it opens imported syntax here, whose body is the raw text up to the matching `⟧`, every `⟦` and `⟧` counted wherever it stands\"): a bug in the plug-in (the toy of antt's tests, version 1), not in this text", "the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: read again, it ends at the `⟧` after 1 of its 6 bytes: a bug in the plug-in (the toy of antt's tests, version 1), not in this text", "the plug-in that formats `⟦◌⟧` gave a body that would not be read back as one: it holds the character U+200B: a bug in the plug-in (the toy of antt's tests, version 1), not in this text"][k]);
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
    let e = fmt("from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦1 + {suc )}⟧\n");
    assert!(
        e.starts_with("3:15: Parse:"),
        "an error of the antt inside lands at its place: {e}"
    );
}

/// A use of syntax is an atom to the layout around it: wherever a name can end an item of a list, a
/// use can, and the separator after it is written. Each text is laid out as the same text with a
/// name of the same width in the use's place.
#[test]
fn a_use_is_laid_out_as_a_name_in_its_place_is() {
    let header = "from Sample.Arith use syntax ⟦◌⟧\n\n";
    for body in [
        "p = (⟦1⟧, x)\n",
        "p = (x,⟦1⟧ , ⟦1⟧)\n",
        "p = (⟦1⟧,\n  x,\n ⟦1⟧)\n",
        "r = record { f = ⟦1⟧; g = y }\n",
        "r = record { f = ⟦1⟧ ;\n g = ⟦1⟧ }\n",
        "s = [ φ ↦ ⟦1⟧ | ψ ↦ ⟦1⟧ ]\n",
        "s = [ φ ↦ ⟦1⟧\n | ψ ↦ ⟦1⟧ ]\n",
        "t = (⟦1⟧ -- why\n  , x)\n",
        "u = f ⟦1⟧ (⟦1⟧)   ⟦1⟧\n",
        "data D : Type 0 where\n  c : P ⟦1⟧\n  d : P ⟦1⟧\n",
    ] {
        let (with_uses, with_names) = (format!("{header}{body}"), body.replace("⟦1⟧", "one"));
        assert_eq!(
            fmt(&with_uses).replace("⟦1⟧", "one"),
            fmt(&format!("{header}{with_names}")),
            "{body}"
        );
    }
    assert_eq!(
        fmt(&format!("{header}p = (⟦1⟧, x)\n")),
        format!("{header}p = (⟦1⟧, x)\n")
    );
}

/// The word `syntax` stays with the name that it marks.
#[test]
fn a_marked_item_of_a_list_of_several_lines_is_one_item() {
    let src = "from Sample.Arith use\n  syntax ⟦◌⟧,\n  three, -- c\n  syntax ⌜◌⌝ as <|◌|>\n";
    let out = fmt(src);
    assert_eq!(fmt(&out), out, "{out}");
    let lines: Vec<&str> = out.lines().map(str::trim).collect();
    assert!(
        lines.iter().any(|l| l.starts_with("syntax ⟦◌⟧"))
            && lines.iter().any(|l| l.starts_with("syntax ⌜◌⌝ as <|◌|>")),
        "{out}"
    );
    assert_eq!(
        lex(src).unwrap().syntax.len(),
        lex(&out).unwrap().syntax.len()
    );
}

/// A place that a plug-in's formatter asks antt for and that is none is the plug-in's bug.
#[test]
fn a_formatter_that_asks_for_a_term_past_the_text_is_blamed() {
    let src = "from Sample.Arith use syntax ⟦◌⟧\n\na = ⟦astray⟧\n";
    let e = crate::fmt::format_with(src, antt_terms::StackBudget::UNLIMITED, &toys())
        .expect_err("refused");
    assert_eq!(e.span.text(src), "⟦astray⟧");
    assert!(
        e.message.finding().contains("no place in the text")
            && e.message
                .finding()
                .contains("a bug in the plug-in (the toy of antt's tests, version 1)"),
        "{}",
        e.message.finding()
    );
    let wanted: serde_json::Value = serde_json::from_str(r#"{"code":"plug-in-refuses-to-format-at-no-place","end":66,"plugin":"the toy of antt's tests, version 1","saying":{"not_yet_data":"what-was-said-of-a-use-of-a-syntax"},"start":62,"syntax":{"close":"⟧","export":"⟦◌⟧","module":"Sample.Arith","open":"⟦","word":null}}"#).expect("it is JSON");
    assert_eq!(super::matter_syntax::of_a_syntax_error(&e, src), wanted);
    super::matter_syntax::says(
        &e,
        "the plug-in that formats `⟦◌⟧` refused this at bytes 62..66, which is no place in the text, saying \"bytes 62..66 are not a range of the text that starts and ends between characters, and antt was asked to read a term there\": a bug in the plug-in (the toy of antt's tests, version 1), not in this text",
    );
}

/// The mirror: another front end's formatter has antt lay out a term of its own text.
#[test]
fn antt_formats_a_term_of_another_front_ends_text() {
    use crate::session::entry::GuestScope;
    let src = "fn pre(len) requires {   ⟦len+1⟧   +  suc -- c\n ⟦ 2 ⟧ }";
    let open = src.find('{').unwrap() + 1;
    let at = Span::new(open, body_end(src, open, "{", "}").unwrap());
    let scope = GuestScope {
        uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
        ..GuestScope::default()
    };
    let place = Place {
        column: 23,
        indent: 2,
    };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let out = crate::fmt::format_term(src, at, &scope.syntax(), &toys(), place, unlimited);
    assert_eq!(out.as_deref(), Ok("⟦len + 1⟧ + suc  -- c\n      ⟦2⟧"));
}

/// A plug-in's formatter may put the words of a refusal of [`FmtScope::term`] into what it answers. They name a line of the host's text, and not one counted from the term.
#[test]
fn the_words_of_a_refusal_that_a_formatter_keeps_name_a_line_of_the_hosts_text() {
    use crate::session::entry::GuestScope;
    struct Keeps;
    impl Plugin for Keeps {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that keeps a refusal's words".into()
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!("the formatter asks for no module")
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("the formatter builds nothing")
        }
        fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal> {
            Ok(match cx.term(at.body, cx.place()) {
                Ok(laid_out) => laid_out,
                Err(refused) => refused.message.to_string(),
            })
        }
    }
    let plugins = Plugins::new(vec![Arc::new(Keeps)]).expect("one");
    let src = "one\ntwo\nrequires { f ⟦(a⟧ }";
    let open = src.find('{').unwrap() + 1;
    let at = Span::new(open, src.len() - 1);
    let scope = GuestScope {
        uses: super::leaves(&["Sample.M.{syntax ⟦◌⟧}"]),
        ..GuestScope::default()
    };
    let place = Place {
        column: 10,
        indent: 0,
    };
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let out = crate::fmt::format_term(src, at, &scope.syntax(), &plugins, place, unlimited)
        .map_err(|e| e.message.to_string())
        .expect("the plug-in answers");
    assert!(out.contains("3:15"), "{out}");
}

// ------------------------------------------------------------------------------ the happy path

#[test]
fn a_file_imports_ordinary_names_and_syntax_from_a_plugins_module() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
use Sample.Arith
from Sample.Arith use syntax ⟦◌⟧, three

abbrev pub a : ℕ
a = ⟦1 + 2⟧

abbrev pub b : ℕ
b = suc ⟦ 2 ⟧ + ⟦(1 + 1) + ⟦1 + ⟦1⟧⟧⟧

abbrev pub same : Id ℕ a three
same = refl

abbrev pub qualified : ℕ
qualified = Arith.three
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(3));
    assert_eq!(value(&c, "b"), numeral(7));
    // the plug-in's modules are modules of the session like any other, reported under its root
    let names: Vec<_> = (c.modules.iter())
        .map(|m| (m.name.as_str(), m.library.as_deref()))
        .collect();
    assert_eq!(
        names,
        [
            ("Sample.Nat", Some("Sample")),
            ("Sample.Arith", Some("Sample"))
        ]
    );
}

/// A plug-in's module is found by a path as a file's is:
/// by its whole path with no `use` line, and down from the qualifier of the module above it. The loader fetches it for the name. A term
/// that a front end hands over has only what its lines name, as before.
#[test]
fn a_path_with_no_use_line_reaches_a_plugins_module_in_a_file_and_not_in_a_hosts_term() {
    // beside a line that names the module
    let c = run("from Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = Sample.Nat.zero\n");
    all_admitted(&c);
    // a whole path alone
    let c = run("from Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = Sample.Arith.three\n");
    all_admitted(&c);
    assert!(
        c.modules.iter().any(|m| m.name == "Sample.Arith"),
        "it is fetched"
    );
    // down from the qualifier of a plug-in's module to the module below it, with a line for that module or without
    for header in [
        "use Sample.Pair",
        "use Sample.Pair\nfrom Sample.Pair.Below use low",
    ] {
        let c = run(&format!(
            "{header}\n\nabbrev pub a : Type 1\na = Pair.Below.low\n"
        ));
        all_admitted(&c);
        assert!(
            c.modules.iter().any(|m| m.name == "Sample.Pair.Below"),
            "it is fetched"
        );
    }
    // a term that a front end hands over, whose entry imports the plug-in's module for its own ends
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Arith".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let src = "Sample.Arith.three";
        let mut names = crate::names::NameTable::unbranded(src);
        let mut g = entry.builder().group(&[], &[]);
        let at = Span::new(0, src.len());
        (entry.term(&mut names, &mut g, at, &GuestScope::default()))
            .expect_err("no line of the scope names the module");
    });
}

/// A term inside a use of syntax in a FILE, which the plug-in's `build` has antt read (`Scope::term`), is a part of the file's text: antt reads it with the
/// file's own scope checker. So a path in it leads into a plug-in's module as anywhere else in the file, and the loader fetches the module: the
/// reading ahead runs `build`.
#[test]
fn a_path_inside_a_use_of_syntax_is_read_as_the_text_around_it_is() {
    let c = run(
        "from Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : Type 1\na = ⟦{Sample.Pair.Below.low}⟧\n",
    );
    all_admitted(&c);
    assert!(
        c.modules.iter().any(|m| m.name == "Sample.Pair.Below"),
        "it is fetched"
    );
    // The same use of syntax in a term that a front end hands over is read with that term's scope checker, which has only what the lines of the scope
    // name: the path is refused, though the entry imports the module for its own ends.
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let line = |module: &str| ImportLine {
            module: module.to_string(),
            at: Span::default(),
        };
        let lines = [line("Sample.Arith"), line("Sample.Pair.Below")];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let scope = GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        // (the control: the syntax is read there)
        for (src, read) in [("⟦{Type 0}⟧", true), ("⟦{Sample.Pair.Below.low}⟧", false)] {
            let mut names = crate::names::NameTable::unbranded(src);
            let mut g = entry.builder().group(&[], &[]);
            let at = Span::new(0, src.len());
            let term = entry.term(&mut names, &mut g, at, &scope);
            assert_eq!(term.is_ok(), read, "{src}");
        }
    });
}

/// So an item of a plug-in's module that no `use` line of the file names is printed with a line that has its whole path. The whole name is read, and so is the print under that line.
#[test]
fn an_item_of_a_plugins_module_that_no_line_names_is_printed_with_its_path_and_read_back() {
    use super::supposed_lines::{glued_with_lines, lines_and_text};
    // (the goal, and whether anything was refused)
    let goal = |header: &str, ty: &str| {
        let text = format!("from Sample.Arith use three\n{header}\nabbrev pub a : {ty}\na = ?\n");
        let c = run(&text);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let a = c.decls.iter().find(|d| d.name == "a").expect("a");
        (a.goals.first().map(glued_with_lines), a.errors.is_empty())
    };
    let read = |text: &str| (Some(text.to_string()), true);
    const WHOLE: &str = "Path ℕ three three | from Sample.Nat use ℕ";
    for (header, printed) in [
        ("", WHOLE),
        ("from Sample.Nat use zero\n", WHOLE),
        ("use Sample.Nat\n", "Path Nat.ℕ three three"),
    ] {
        for written in ["Prim.Path _ three three", "Path Sample.Nat.ℕ three three"] {
            assert_eq!(goal(header, written), read(printed), "{header}");
        }
        let (lines, printed) = lines_and_text(printed);
        assert_eq!(goal(&(lines + header), printed), read(printed), "{header}");
    }
}

/// An item of a module BELOW one that the header brings under a qualifier is printed behind that qualifier, down the children that the plug-in gives, as for a
/// file's module. That is pasted and read back.
#[test]
fn an_item_is_printed_down_from_a_qualifier_into_a_plugins_module() {
    // (the goal, and whether anything was refused)
    let goal = |header: &str, ty: &str| {
        let c = run(&format!("{header}\nabbrev pub a : {ty}\na = ?\n"));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let a = c.decls.iter().find(|d| d.name == "a").expect("a");
        let goal = a.goals.first().and_then(|g| g.goal.as_ref());
        (goal.map(|shown| shown.glued.clone()), a.errors.is_empty())
    };
    let read = |text: &str| (Some(text.to_string()), true);
    for (header, printed) in [
        ("use Sample.Pair\n", "Pair.Below.low"),
        ("use Sample.Pair as Q\n", "Q.Below.low"),
    ] {
        assert_eq!(
            goal(header, "Sample.Pair.Below.low"),
            read(printed),
            "{header}"
        );
        assert_eq!(goal(header, printed), read(printed), "{header}");
    }
}

#[test]
fn two_modules_syntax_under_two_pairs() {
    let src = "\
from Sample.Nat use ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧
from Sample.Twice use syntax ⟦◌⟧ as ⟪◌⟫

abbrev pub a : ℕ
a = ⟦2⟧ + ⟪2⟫
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(6));
}

/// In a file a plug-in builds its term in the scope checker's own group, whose builder counts no depth
/// ([`crate::scope::Scoper::new`]). So a term that nests very deep is not refused at the use, as
/// [`crate::session::entry::Entry::term`] refuses it. A later pass's stack probe refuses the declaration,
/// the process lives, and the file goes on.
#[test]
fn in_a_file_a_plugins_very_deep_term_is_refused_at_the_stack_limit_and_the_file_goes_on() {
    for n in [3_000_000u32, 4_000_000] {
        let src = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\n\
             abbrev pub deep : ℕ\ndeep = ⟦{n}⟧\n\nabbrev pub after : ℕ\nafter = ⟦1⟧\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{n}: {:?}", c.stopped);
        let why = format!("{:?}", the_error(&c, "deep").kind);
        assert!(why.contains("ResourceLimit"), "{n}: {why}");
        let said = the_error(&c, "deep").message.to_string();
        assert!(
            said.contains("deep recursion") || said.contains("deep nesting"),
            "{n}: {said}"
        );
        assert_eq!(value(&c, "after"), numeral(1), "{n}");
    }
}

/// The operator `◌^⟦◌⟧`, declared and used in a file that imports `⟦◌⟧`.
#[test]
fn an_operator_that_holds_the_delimiters_still_works() {
    let src = "\
from Sample.Nat use ℕ, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

infixl 20 ◌^⟦◌⟧
abbrev pub ◌^⟦◌⟧ : ℕ → ℕ → ℕ
x ^⟦ n ⟧ = x + n

abbrev pub a : ℕ
a = ⟦1⟧ ^⟦ ⟦2⟧ ⟧
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(3));
}

/// A plug-in's own module may be a skeleton: a text of names whose terms are all built, through
/// syntax that it imports from another module of the root.
#[test]
fn a_plugins_module_may_use_the_plugins_syntax() {
    let c =
        run("from Sample.Skeleton use five\nfrom Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = five\n");
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(5));
}

/// A library's module imports a plug-in's module as a file does.
#[test]
fn a_librarys_module_imports_syntax() {
    let lib = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub four : ℕ\nfour = ⟦2 + 2⟧\n";
    let c = run_with(
        || Toy::new(1),
        &[("Lib", lib)],
        "from Lib use four\nfrom Sample.Nat use ℕ\n\nabbrev pub a : ℕ\na = four\n",
    );
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(4));
}

/// A plug-in makes binders that stand for nothing written, any number at one place, in one
/// another's scope. No text names one: the `a` inside the body's antt is the file's own.
#[test]
fn binders_that_stand_for_nothing_written() {
    let src = "\
from Sample.Nat use ℕ, suc
from Sample.Arith use syntax ⟦◌⟧

abbrev pub k : ℕ → ℕ → ℕ → ℕ
k = ⟦const 2⟧

abbrev pub a : ℕ
a = k ⟦5⟧ ⟦6⟧ ⟦7⟧

abbrev pub not-captured : ℕ → ℕ → ℕ → ℕ
not-captured = ⟦const {suc a}⟧

abbrev pub b : ℕ
b = not-captured ⟦5⟧ ⟦6⟧ ⟦7⟧

abbrev pub nested : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
nested = ⟦const const 1⟧

abbrev pub holed : ℕ → ℕ → ℕ → ℕ
holed = ⟦const ?⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(2));
    assert_eq!(value(&c, "b"), numeral(3));
    let status = |name: &str| c.decls.iter().find(|d| d.name == name).unwrap().status;
    assert_eq!(status("nested"), Status::Admitted);
    // a goal shows them by their hints, told apart from the file's own `a` and `b` as any binder is
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    let shown: Vec<&str> = holed.goals[0]
        .context
        .iter()
        .map(|e| e.name.as_str())
        .collect();
    assert_eq!(shown, ["a'", "b'", "c"]);
}

/// A use of imported syntax inside a nested action `(← …)` of a `do` statement, the use that the action was asked for. The bracket is read as
/// any term is, with what is in scope at its statement's start: the variable of an earlier statement reaches the antt term in its braces. A goal beside
/// it quotes the action as it is written, bracket and all, in the line of the variable that stands for what it gave. Inside the bracket's own text nothing is
/// lifted: that text is the plug-in's.
#[test]
fn a_bracket_inside_a_nested_action_is_read_as_any_term() {
    let src = "\
from Sample.Nat use ℕ, zero, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ
◌>>=◌ m f = f m

abbrev pub lifted : ℕ
lifted = do
  a ← ⟦1⟧
  suc (← ⟦{a} + 2⟧) + (← ⟦3⟧)

abbrev pub named : ℕ
named = do
  a ← ⟦1⟧
  b ← ⟦{a} + 2⟧
  c ← ⟦3⟧
  suc b + c

abbrev pub holed : ℕ
holed = do suc (← ⟦2 + 2⟧) + ?

abbrev pub inside : ℕ
inside = do suc ⟦{(← zero)} + 1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let numeral = |n| numeral_as(n, "suc", "zero");
    assert_eq!(value(&c, "lifted"), numeral(7));
    assert_eq!(value(&c, "named"), numeral(7));
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    let shown: Vec<String> = (holed.goals[0].context.iter())
        .map(crate::report::entry_text)
        .collect();
    assert_eq!(
        shown,
        [
            "x : ℕ  (not in scope: what `(← ⟦2 + 2⟧)` gave; to name it, write `x ← ⟦2 + 2⟧` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place)"
        ]
    );
    let words = the_error(&c, "inside").words().into_owned();
    assert!(
        words.contains("a nested action `(← t)` runs just before the statement"),
        "{words}"
    );
}

/// With the marker in the import line, a plug-in's module may export an ordinary operator spelled as
/// syntax is, and a file may use it beside syntax under another pair.
#[test]
fn an_ordinary_operator_spelled_like_syntax() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Ordinary use ⟦◌⟧
from Sample.Arith use syntax ⟦◌⟧ as ⟪◌⟫

abbrev pub a : ℕ
a = ⟦ ⟪2⟫ ⟧
";
    let c = run(src);
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(3));
}

// -------------------------------------------------------------------------------- re-entrance

/// A body may hold antt again, which sees the binders around the use and the file's imports, and
/// may hold bodies again.
#[test]
fn a_body_holds_antt_that_holds_a_body() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧

abbrev pub add1 : ℕ → ℕ
add1 = λ n. ⟦1 + {n}⟧

abbrev pub deep : ℕ → ℕ
deep n = ⟦1 + {suc ⟦1 + {let m = n + n in ⟦{m} + 1⟧}⟧}⟧

abbrev pub a : ℕ
a = add1 ⟦2⟧

abbrev pub b : ℕ
b = deep ⟦1⟧

abbrev pub binds : ℕ
binds = ⟦{let k : ℕ = ⟦2⟧ in k + k}⟧
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(3));
    assert_eq!(value(&c, "b"), numeral(6));
    assert_eq!(value(&c, "binds"), numeral(4));
    // (each of the 8 uses twice: the text is read with nothing elaborated, and then checked)
    assert_eq!(
        c.calls,
        (16, 3),
        "calls of `build`, and how deep in one another"
    );
}

/// An error at any depth is reported at its own place in the one text.
#[test]
fn an_error_inside_a_nest_lands_at_its_place() {
    let src = "\
from Sample.Nat use ℕ, suc
from Sample.Arith use syntax ⟦◌⟧

abbrev pub a : ℕ → ℕ
a n = ⟦1 + {suc ⟦{nope} + oops⟧}⟧

abbrev pub b : ℕ
b = ⟦{suc )}⟧

abbrev pub c : ℕ
c = ⟦{}⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let e = the_error(&c, "a");
    assert_eq!(e.span.text(src), "nope");
    assert!(
        e.message.finding().contains("`nope` is not in scope"),
        "{}",
        e.message.finding()
    );
    let e = the_error(&c, "b");
    assert_eq!(
        (e.span.text(src), e.span.start as usize),
        (")", src.find(")}").unwrap())
    );
    let e = the_error(&c, "c");
    assert!(
        e.message.finding().contains("expected a term"),
        "{}",
        e.message.finding()
    );
}

/// A term inside a body is parsed from tokens of its own, which the tree numbers on from the text's
/// (`parse::parse_term`). So in the parser a token's number is not its place among the tokens in
/// hand: `Parser::pos_of` gives that, and `TokIx::ix` would point past them.
#[test]
fn the_parser_takes_no_tokens_number_for_its_place() {
    let parser = include_str!("../parse.rs");
    let slips: Vec<&str> = (parser.lines())
        .filter(|l| l.replace("self.ix()", "").contains(".ix()"))
        .collect();
    assert!(slips.is_empty(), "write `self.pos_of(t)`: {slips:#?}");
    // (each of these is refused at a token that the parser went back to)
    let header = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\n";
    // (with the text that the refusal starts at)
    for (body, at) in [
        ("a = ⟦{rw (p,) a}⟧\n", "(p,)"),
        ("a = ⟦{(a,)}⟧\n", "(a,)"),
        ("a = ⟦{(a}⟧\n", "}"),
        ("a = ⟦{coe a}⟧\n", "coe"),
    ] {
        let src = format!("{header}{body}");
        let c = run(&src);
        assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
        let e = the_error(&c, "a");
        // (the braces of the body)
        let braces = |c| header.len() + body.find(c).unwrap();
        let inside = braces('{')..=braces('}');
        assert!(inside.contains(&(e.span.start as usize)), "{src}: {e:?}");
        assert!(src[e.span.start as usize..].starts_with(at), "{src}: {e:?}");
        assert!(!e.message.finding().contains("end of file"), "{src}: {e:?}");
    }
}

/// Two syntax exports in one file, each nested in the other. The body of `⌜◌⌝` is antt, and the
/// brackets in it are bound there.
#[test]
fn two_pairs_nest_in_each_other_both_ways() {
    let src = "\
from Sample.Nat use ℕ, suc, ◌+◌
from Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝

abbrev pub a : ℕ
a = ⌜ suc ⟦1 + 1⟧ + ⟦2⟧ ⌝

abbrev pub b : ℕ
b = ⟦1 + ⌜ suc ⟦1⟧ ⌝⟧

abbrev pub c : ℕ
c = ⌜ ⟦1 + ⌜ suc ⟦1⟧ ⌝⟧ + ⌜⟦1⟧⌝ ⌝
";
    let c = run(src);
    all_admitted(&c);
    // (the header brings `suc`, and not `zero`)
    let numeral = |n| numeral_as(n, "suc", "Sample.Nat.zero");
    assert_eq!(value(&c, "a"), numeral(5));
    assert_eq!(value(&c, "b"), numeral(3));
    assert_eq!(value(&c, "c"), numeral(4));
}

/// Each body's end is found by its own pair alone. So of two pairs that cross, the outer one closes
/// where ITS closer stands, and the inner opener is then left open in what is read as the body.
#[test]
fn two_pairs_that_cross() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧, syntax ⌜◌⌝

abbrev pub a : ℕ
a = ⌜ ⟦ ⌝ ⟧
";
    assert_eq!(body_end("⌜ ⟦ ⌝ ⟧", "⌜".len(), "⌜", "⌝"), Some("⌜ ⟦ ".len()));
    let c = run(src);
    let e = the_error(&c, "a");
    assert_eq!(e.span.start as usize, src.find("⟦ ⌝").unwrap());
    assert!(
        e.message
            .finding()
            .starts_with("this `⟦` is not closed by a `⟧`"),
        "{}",
        e.message.finding()
    );
}

// ----------------------------------------------------------------------------- antt as the guest

/// Another front end's text, with antt terms in braces. The front end finds each term's end by the
/// one rule, has antt read the term into its own group, and binds what the brackets became.
#[test]
fn antt_reads_a_term_of_another_front_ends_text() {
    use crate::build::Lhs;
    use crate::names::NameTable;
    use crate::session::entry::{Entry, GuestScope, GuestUse, ImportLine};
    let src = "fn pre(len, src) : { ℕ → ℕ → ℕ } requires { ⟦len⟧ + suc ⟦src⟧ + k }\n\
               fn use : { Id ℕ (pre ⟦1⟧ ⟦2⟧) ⟦1 + 3 + 1⟧ } proof { refl }\n\
               fn bad : { ℕ } is { suc nope }\n";
    let statuses = antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let line = |module: &str| ImportLine {
            module: module.to_string(),
            at: Span::default(),
        };
        let opts = CheckOptions::on(stack);
        let lines = [line("Sample.Nat"), line("Sample.Arith")];
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let mut names = NameTable::unbranded(src);
        let mut builder = entry.builder();
        let mut scope = GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc, ◌+◌}", "Sample.Arith.{syntax ⟦◌⟧}"]),
            ..GuestScope::default()
        };
        // the k-th `{ … }` after `from`, by the rule that both sides share
        let braces = |from: usize, k: usize| {
            let mut at = from;
            let mut found = Span::default();
            for _ in 0..=k {
                let open = at + src[at..].find('{').expect("a brace") + 1;
                let close = body_end(src, open, "{", "}").expect("closed");
                (found, at) = (Span::new(open, close), close + 1);
            }
            found
        };
        let place = |what: &str| {
            let at = src.find(what).expect("in the text");
            Span::new(at, at + what.len())
        };

        // ---- `pre`: the clause's brackets are hoisted, and the front end binds them
        let mut g = builder.group(&[], &[]);
        let ty = entry
            .term(&mut names, &mut g, braces(0, 0), &scope)
            .expect("the type");
        // (a variable that the front end binds around the clause, lent under a spelling)
        let k = Var::named(&mut names, &nm("pre"), place("pre")).expect("a name");
        scope.locals = vec![(nm("k"), k)];
        toy.hoisting.set(true);
        let clause = braces(0, 1);
        let body = entry
            .term(&mut names, &mut g, clause, &scope)
            .expect("the clause");
        toy.hoisting.set(false);
        let hoisted = g.hoisted();
        scope.locals.clear();
        assert_eq!(
            hoisted.iter().map(|(_, b)| b.text(src)).collect::<Vec<_>>(),
            ["len", "src"]
        );
        // `let k = 1 in λ ⟦ ⟦. body`, each binder made AFTER its uses
        let binds = hoisted.iter().map(|(x, _)| LamBind::Name(*x)).collect();
        let lam = g.lam(binds, body, clause);
        let parts = Let {
            pat: LetBind::Name(k),
            ty: Some(
                entry
                    .term(&mut names, &mut g, place("ℕ"), &scope)
                    .expect("ℕ"),
            ),
            value: entry
                .term(&mut names, &mut g, place("⟦1⟧"), &scope)
                .expect("⟦1⟧"),
            body: lam,
        };
        let whole = g.let_(parts, clause);
        g.clause(Lhs::Alias, whole, Vec::new(), clause);
        let name = names.name(&nm("pre"), place("pre")).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let mut statuses = vec![(out.reports[0].name.clone(), out.reports[0].status)];
        scope.globals.push(crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "pre".into(),
            global: out.minted[0].1,
            fixity: None,
            public: true,
            unfold: true,
        });

        // ---- `use`: nothing hoisted; it names what the earlier group declared
        let from = src.find("fn use").expect("the second line");
        let mut g = builder.group(&[], &[]);
        let ty = entry
            .term(&mut names, &mut g, braces(from, 0), &scope)
            .expect("the type");
        let body = entry
            .term(&mut names, &mut g, braces(from, 1), &scope)
            .expect("refl");
        g.clause(Lhs::Alias, body, Vec::new(), braces(from, 1));
        let name = names.name(&nm("use"), place("use")).expect("a name");
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(
            out.reports[0].errors.is_empty(),
            "{:?}",
            out.reports[0].errors
        );
        statuses.push((out.reports[0].name.clone(), out.reports[0].status));

        // ---- an error lands at its place in the front end's text
        let from = src.find("fn bad").expect("the third line");
        let mut g = builder.group(&[], &[]);
        let e = entry
            .term(&mut names, &mut g, braces(from, 1), &scope)
            .expect_err("nope");
        assert_eq!(e.at.text(src), "nope");
        assert!(
            e.message.to_string().contains("`nope` is not in scope"),
            "{}",
            e.message
        );
        // and a leaf that is refused at the place that the front end gave for it
        scope.uses.push(GuestUse {
            places: vec![place("bad"); 3],
            ..super::leaves(&["Sample.Nat.{nothing}"]).remove(0)
        });
        let e = entry
            .term(&mut names, &mut g, braces(from, 0), &scope)
            .expect_err("nothing");
        assert_eq!(
            (e.at.text(src), e.message.to_string().as_str()),
            (
                "bad",
                "module `Sample.Nat` has no `nothing` that can be named from here"
            )
        );
        statuses
    });
    assert_eq!(
        statuses,
        [
            ("pre".to_string(), Status::Admitted),
            ("use".to_string(), Status::Admitted)
        ]
    );
}

/// A front end over `src` with the toy registered and the toy's modules imported.
struct Host<'s> {
    toy: Arc<Toy>,
    entry: crate::session::entry::Entry<'static>,
    names: crate::names::NameTable<'s, 'static>,
    builder: crate::build::Builder<'static>,
}

fn as_a_host<T: Send + 'static>(
    src: &'static str,
    f: impl FnOnce(&mut Host<'static>) -> T + Send + 'static,
) -> T {
    as_a_host_over(&[], src, f)
}

/// [`as_a_host`], whose entry also imports the hand-written modules `written`, each a name and a text.
fn as_a_host_over<T: Send + 'static>(
    written: &'static [(&'static str, &'static str)],
    src: &'static str,
    f: impl FnOnce(&mut Host<'static>) -> T + Send + 'static,
) -> T {
    use crate::session::entry::{Entry, ImportLine};
    antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let texts = (written.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect();
        let mut resolve = WithPlugins::new(behind(texts), plugins).expect("each root is a library");
        let lines: Vec<ImportLine> = (["Sample.Nat", "Sample.Arith", "Sample.Twice"].into_iter())
            .chain(written.iter().map(|(name, _)| *name))
            .map(|module| ImportLine {
                module: module.to_string(),
                at: Span::default(),
            })
            .collect();
        let opts = CheckOptions::on(stack);
        let entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let builder = entry.builder();
        f(&mut Host {
            toy,
            entry,
            names: crate::names::NameTable::unbranded(src),
            builder,
        })
    })
}

/// The leaves of the `use` tree `tree`, with every word of them placed at `at`.
fn leaves_at(tree: &str, at: Span) -> Vec<crate::session::entry::GuestUse> {
    let placed = |leaf: crate::session::entry::GuestUse| crate::session::entry::GuestUse {
        places: vec![at; leaf.path.len() + 1],
        rename_at: Some(at),
        ..leaf
    };
    super::leaves(&[tree]).into_iter().map(placed).collect()
}

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

/// Leaves given as data are read as written ones are: one export that two leaves bring is one
/// import.
#[test]
fn two_leaves_of_one_name_are_one_import() {
    let src = "{ ℕ → ℕ }";
    let lines =
        "from Sample.Nat use ℕ, suc\nfrom Sample.Nat use ℕ\n\nabbrev pub x : Type 0\nx = ℕ → ℕ\n";
    all_admitted(&run(lines));
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(src, "ℕ → ℕ"), &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
    });
}

/// What is refused of a word of a leaf is reported where the host's text writes the word, as it is in a file, if the leaf says where ([`crate::plugin::use_tree_at`] does). Of a
/// leaf that has no places, all is reported at the term.
#[test]
fn a_word_of_a_leaf_is_refused_where_it_stands() {
    let src = "use Sample.Nat.{ℕ, nope}; use Sample.Gone; use Sample.Arith as A; use Sample.Nat as A; { ℕ }";
    for (trees, word, said) in [
        (
            vec!["Sample.Nat.{ℕ, nope}"],
            "nope",
            "has no `nope` that can be named from here",
        ),
        (
            vec!["Sample.Gone"],
            "Sample.Gone",
            "no module that this path begins with is at hand for the term",
        ),
        (
            vec!["Sample.Arith as A", "Sample.Nat as A"],
            "A; {",
            "`A` already names module `Sample.Arith` here",
        ),
    ] {
        let term = place(src, "ℕ }").start as usize;
        let term = Span::new(term, term + "ℕ".len());
        for placed in [true, false] {
            let trees = trees.clone();
            let r = as_a_host(src, move |h| {
                let stack = antt_terms::StackBudget::UNLIMITED;
                let read = |tree: &&str| crate::plugin::use_tree_at(src, place(src, tree), stack);
                let uses = match placed {
                    true => (trees.iter().flat_map(|tree| read(tree).expect("reads"))).collect(),
                    false => super::leaves(&trees),
                };
                let scope = crate::session::entry::GuestScope {
                    uses,
                    ..Default::default()
                };
                let mut g = h.builder.group(&[], &[]);
                (h.entry)
                    .term(&mut h.names, &mut g, term, &scope)
                    .expect_err("refused")
            });
            assert!(
                r.message.to_string().contains(said),
                "{word}: {}",
                r.message
            );
            let at = match placed {
                // (the word alone, found by what follows it where it stands twice)
                true => {
                    let found = place(src, word).start as usize;
                    Span::new(found, found + word.trim_end_matches("; {").len())
                }
                false => term,
            };
            assert_eq!(r.at, at, "{word}, placed: {placed}");
        }
    }
}

/// An escape in a `use` tree counts in a host's text as it does in a file. A rename that is written escaped is not held to the rule for operator names, and the same rename
/// written bare is.
#[test]
fn an_escape_in_a_hosts_use_tree_counts_as_in_a_file() {
    all_admitted(&run(
        "from Sample.Nat use ℕ as a__b\n\nabbrev pub x : Type 0\nx = a__b\n",
    ));
    let src = "use «Sample».Nat.{ℕ as a__b}; use Sample.Nat.{ℕ as a◌◌b}; { a__b }";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let read = |tree: &str| crate::plugin::use_tree_at(src, place(src, tree), stack);
    // (the bare rename is refused as the tree is read: it is bound here, and no file binds such a word)
    let refused = read("Sample.Nat.{ℕ as a◌◌b}").expect_err("refused");
    let refused = refused.message.to_string();
    assert!(
        refused.contains("`a◌◌b` is no operator's name"),
        "{refused}"
    );
    let uses = read("«Sample».Nat.{ℕ as a__b}").expect("reads");
    let read = as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses,
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let term = place(src, "a__b }").start as usize;
        let term = Span::new(term, term + "a__b".len());
        (h.entry)
            .term(&mut h.names, &mut g, term, &scope)
            .map(|_| ())
    });
    assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
}

/// A guest's term is laid out by itself (spec §2.2 (5f)): a `do` block in it opens at its first
/// statement's column, in the middle of a line of the host's text, and what is refused in the block
/// is refused at its statement.
#[test]
fn a_guests_term_may_hold_a_do_block() {
    let src = "ensures { do a ← suc\n             b ← suc\n             suc }\nrequires { do suc }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(src, "do suc"), &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
        let block = Span::new(src.find("do a").unwrap(), src.find(" }\nrequires").unwrap());
        let refused = (h.entry)
            .term(&mut h.names, &mut g, block, &scope)
            .expect_err("the scope lends no `◌>>=◌`");
        assert!(
            refused
                .message
                .to_string()
                .contains("no `◌>>=◌` is in scope where this block stands"),
            "{}",
            refused.message
        );
        assert_eq!(refused.at, place(src, "a ← suc"));
    });
}

/// …and on one line (spec §2.2 (6)): no bracket of the host's is seen around the term, so each `;` stands
/// between two statements, also after a use of imported syntax.
#[test]
fn a_guests_do_block_may_stand_on_one_line() {
    let src = "requires { λ ◌>>=◌ ◌>>◌ k. do v ← ⟦1⟧ ; suc v ; k λ r. do w ← ⟦2⟧ ; suc w }\nensures { do a ← ⟦1⟧ ; suc suc ; suc }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{ℕ, suc}", "Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let term = Span::new(
            src.find("λ ◌>>=◌").unwrap(),
            src.find(" }\nensures").unwrap(),
        );
        let read = (h.entry).term(&mut h.names, &mut g, term, &scope);
        assert!(read.is_ok(), "{:?}", read.err().map(|e| e.message));
        // what is refused in a statement is refused at that statement, the `;` left out
        let block = Span::new(src.find("do a").unwrap(), src.len() - 2);
        let refused = (h.entry)
            .term(&mut h.names, &mut g, block, &scope)
            .expect_err("the scope lends neither name");
        assert_eq!(refused.at, place(src, "a ← ⟦1⟧"), "{}", refused.message);
    });
}

/// `Bracket::file` is the module that the entry is in, not the one that it was opened with.
#[test]
fn a_guests_bracket_is_told_the_module_in_force() {
    let src = "{ ⟦1⟧ }";
    let files = as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        for next in [None, Some("Host.Second"), Some("Third")] {
            if let Some(next) = next {
                h.entry.next_module(next).expect("a new module");
            }
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(src, "⟦1⟧"), &scope);
            assert!(read.is_ok());
        }
        h.toy.files.take()
    });
    let files: Vec<Option<&str>> = files.iter().map(|f| f.as_deref()).collect();
    assert_eq!(files, [Some("Host"), Some("Host.Second"), Some("Third")]);
}

/// So is a bracket in the text of a module that its plug-in has and does not build, which the resolver behind the plug-in gave.
#[test]
fn a_bracket_in_a_text_that_the_resolver_gave_is_told_its_module() {
    let files = super::with_large_stack(move |stack| {
        let toy = Arc::new(Toy::new(1));
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let roots = ["Sample.Skeleton".to_string()];
        let c = check_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("it opens");
        assert!(c.accepted());
        assert_eq!(
            super::computes_to(&c, "Sample.Skeleton", "five").ok(),
            Some(numeral(5))
        );
        toy.files.take()
    });
    // (`build` may be called any number of times for one use)
    let told = |file: &Option<String>| file.as_deref() == Some("Sample.Skeleton");
    assert!(!files.is_empty() && files.iter().all(told), "{files:?}");
}

/// Two leaves that bring one opener are refused when they are data as when they are written,
/// by each of the three doors that take them.
#[test]
fn two_leaves_with_one_opener_are_refused() {
    let src = "import here { ⟦1⟧ }";
    let scope = || {
        let first = super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]);
        let second = leaves_at("Sample.Twice.{syntax ⟦◌⟧}", place(src, "here"));
        crate::session::entry::GuestScope {
            uses: [first, second].concat(),
            ..Default::default()
        }
    };
    let at = place(src, "⟦1⟧");
    #[track_caller]
    fn refused(src: &str, door: &str, r: Refusal) {
        assert_eq!(r.at.text(src), "here", "{door}: {}", r.message);
        assert!(
            r.message
                .to_string()
                .contains("`⟦` already opens the syntax")
                && r.message
                    .to_string()
                    .contains("import this one under another pair of delimiters"),
            "{door}: {}",
            r.message
        );
    }
    let r = crate::plugin::uses_in_term(src, at, &scope().syntax()).expect_err("twice");
    refused(src, "uses_in_term", r);
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let place = Place {
        column: 0,
        indent: 0,
    };
    let r = crate::fmt::format_term(src, at, &scope().syntax(), &toys(), place, unlimited)
        .expect_err("twice");
    refused(src, "format_term", r);
    let r = as_a_host(src, move |h| {
        let mut g = h.builder.group(&[], &[]);
        let r = h.entry.term(&mut h.names, &mut g, at, &scope());
        (r.expect_err("twice"), h.toy.calls.get().0)
    });
    assert_eq!(r.1, 0, "nothing is built");
    refused(src, "Entry::term", r.0);
}

/// A name that stands in no text spells what its maker gave it, whoever asks and whatever antt adds
/// to the table afterward; and a name that antt read with an escape spells what the escape encloses.
#[test]
fn a_tables_names_spell_what_they_name() {
    let src = "{ λ «in». «in» }";
    as_a_host(src, move |h| {
        let given = (h.names)
            .given(&nm("made_up"), "the host", place(src, "λ"))
            .expect("a name");
        assert_eq!(h.names.text(given), "made_up");
        let mut g = h.builder.group(&[], &[]);
        let before = h.names.toks().tokens().end();
        let at = place(src, "λ «in». «in»");
        let read = (h.entry).term(&mut h.names, &mut g, at, &Default::default());
        assert!(read.is_ok());
        let spelled: Vec<String> = (before..h.names.toks().tokens().end())
            .map(|t| h.names.of_token(crate::token::TokIx(t)))
            .map(|n| h.names.text(n).to_string())
            .collect();
        assert!(spelled.contains(&"in".to_string()), "{spelled:?}");
        assert!(!spelled.contains(&"«in»".to_string()), "{spelled:?}");
        assert_eq!(h.names.text(given), "made_up");
    });
}

/// A misuse of the builder that the host made before it called antt stays the host's: no plug-in is
/// blamed for it, and the group's closer still refuses the group.
#[test]
fn a_hosts_own_misuse_stays_on_its_group() {
    let src = "fn f { ⟦1⟧ }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let ty = g.constructor_ref(Vec::new(), place(src, "fn"));
        let body = h
            .entry
            .term(&mut h.names, &mut g, place(src, "⟦1⟧"), &scope);
        if let Err(r) = &body {
            assert!(!r.message.to_string().contains("plug-in"), "{}", r.message);
        }
        if let Ok(body) = body {
            g.clause(
                crate::build::Lhs::Alias,
                body,
                Vec::new(),
                place(src, "⟦1⟧"),
            );
        }
        let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
        assert!(
            g.function(name, ty).is_err(),
            "the closer refuses the group"
        );
    });
    // a plug-in's own misuse in a host's group is still the plug-in's, and the group can be gone on with
    let src = "fn f { ⟦alien⟧ } { ⟦1⟧ } { ℕ }";
    as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let r = (h.entry)
            .term(&mut h.names, &mut g, place(src, "⟦alien⟧"), &scope)
            .expect_err("a misuse");
        assert!(r.message.to_string().ends_with(BLAME), "{}", r.message);
        let mut read = |what| {
            (h.entry)
                .term(&mut h.names, &mut g, place(src, what), &scope)
                .expect("reads")
        };
        let (ty, body) = (read("ℕ"), read("⟦1⟧"));
        g.clause(
            crate::build::Lhs::Alias,
            body,
            Vec::new(),
            place(src, "⟦1⟧"),
        );
        let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
        let out = h
            .entry
            .submit(&h.names, &g.function(name, ty).expect("closes"));
        assert_eq!(out.reports[0].status, Status::Admitted, "{:?}", out.reports);
    });
}

/// antt takes a plug-in's misuse off a host's group, and the host goes on with the group. So what the
/// plug-in's call was refused for must not have stayed there. The toy adds the clause `= go` to the host's
/// group, with a `where`-function `go` of another entry. That entry imports the same modules as the host's
/// and mints the same names in the same order, so every id and name in the function is one of the host's
/// too. The host then closes the group without a clause of its own.
#[test]
fn what_a_plugins_clause_is_refused_for_does_not_stay_in_the_hosts_group() {
    use crate::build::{Lhs, MisuseKind, WhereFunction};
    use crate::names::NameRef;
    const SRC: &str = "f go { ⟦helped⟧ } { ⟦panics⟧ }";
    fn scope() -> crate::session::entry::GuestScope<'static> {
        crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
            ..Default::default()
        }
    }
    /// `Sample.Nat`'s export `name`.
    fn nat(h: &Host<'_>, name: &str) -> crate::ast::GlobalId {
        let exports = h.entry.imports()[0].1.as_ref().expect("Sample.Nat");
        exports.named(name)[0].global
    }
    /// The names `f` and `go`, the first that the host mints, and `go : ℕ ; go = zero` by its builder.
    fn helper(h: &mut Host<'_>) -> (NameRef<'static>, NameRef<'static>, WhereFunction<'static>) {
        let [f, go] =
            ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
        let at = place(SRC, "go");
        let mut g = h.builder.group(&[], &[]);
        let body = g.constructor_ref(vec![nat(h, "zero")], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        let ty = g.global(nat(h, "ℕ"), at);
        (f, go, g.where_function(go, ty).expect("closes"))
    }
    let of_another_entry = || as_a_host(SRC, |h| helper(h).2);
    // the control: the host itself gives it to a clause
    let theirs = of_another_entry();
    as_a_host(SRC, move |h| {
        let (f, go, _own) = helper(h);
        let at = place(SRC, "f");
        let mut g = h.builder.group(&[], &[]);
        let body = g.where_ref(go, at);
        g.clause(Lhs::Alias, body, vec![theirs], at);
        let ty = g.global(nat(h, "ℕ"), at);
        let m = g.function(f, ty).expect_err("refused");
        assert_eq!(m.kind, MisuseKind::OtherEntry, "{m}");
    });
    // What `term` answers when the toy gives the function to its clause, whether the host's group then
    // holds a misuse, and what comes of closing the group and submitting it.
    let through_the_toy = |theirs: Option<WhereFunction<'static>>| {
        as_a_host(SRC, move |h| {
            let (f, go, own) = helper(h);
            HELPER.with(|k| k.replace(Some((theirs.unwrap_or(own), go))));
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦helped⟧"), &scope());
            let misused = g.misuse().is_some();
            let ty = g.global(nat(h, "ℕ"), place(SRC, "f"));
            let came = match g.function(f, ty) {
                Err(m) => m.to_string(),
                Ok(built) => format!("{:?}", h.entry.submit(&h.names, &built).reports[0].status),
            };
            let read = read.map(|_| ()).map_err(|r| r.message.to_string());
            (read, misused, came)
        })
    };
    let (read, misused, came) = through_the_toy(Some(of_another_entry()));
    let read = read.expect_err("a misuse");
    assert!(read.contains("a builder of another entry"), "{read}");
    assert!(read.ends_with(BLAME), "{read}");
    assert!(!misused);
    assert!(came.contains("a function with no clause"), "{came}");
    // the control: the host's own `where`-function
    assert_eq!(
        through_the_toy(None),
        (Ok(()), false, format!("{:?}", Status::Admitted))
    );
    // A panic that leaves `term` leaves another group in the host's hands than the one that it lent:
    // what the host made in that one is not placed there.
    as_a_host(SRC, |h| {
        let at = place(SRC, "f");
        let mut g = h.builder.group(&[], &[]);
        let before = g.placeholder(at);
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            (h.entry)
                .term(&mut h.names, &mut g, place(SRC, "⟦panics⟧"), &scope())
                .is_ok()
        }));
        assert!(unwound.is_err());
        g.clause(Lhs::Alias, before, Vec::new(), at);
        let kind = g.misuse().map(|m| m.kind.clone());
        assert_eq!(kind, Some(MisuseKind::OtherGroup));
    });
}

/// The cap on `where` blocks nested in one another holds in a host's group while antt reads a term into
/// it. The host lays a nest ready. The toy takes the group that it is lent out of its place and closes it
/// itself, as a `where`-function over that nest. At the next use it gives that function to a clause of
/// the host's next group, which the host closes. With a nest one level short of the cap laid ready, all of
/// that goes through, but for the blame for the swap. With a nest at the cap laid ready, the toy's function
/// would be one level past it, and the toy gets none.
#[test]
fn the_cap_on_where_blocks_holds_in_a_group_that_is_lent() {
    use crate::build::{Lhs, WHERE_DEPTH_LIMIT};
    const SRC: &str = "f go { ⟦takes⟧ } { ⟦helped⟧ }";
    // Whether the toy gets a function over a nest of so many levels, and whether the host's next group,
    // with that function in a clause, closes.
    let over_a_nest_of = |levels: u32| {
        as_a_host(SRC, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let [f, go] =
                ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
            let at = place(SRC, "go");
            let mut nest = Vec::new();
            for _ in 0..levels {
                let mut g = h.builder.group(&[], &[]);
                let body = g.placeholder(at);
                g.clause(Lhs::Alias, body, nest, at);
                let ty = g.placeholder(at);
                nest = vec![g.where_function(go, ty).expect("within the cap")];
            }
            HELPER.with(|k| k.replace(Some((nest.pop().expect("a level"), go))));
            SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(SRC, "⟦takes⟧"), &scope)
                .expect_err("the swap");
            assert!(r.message.to_string().ends_with(BLAME), "{}", r.message);
            if HELPER.with(|k| k.borrow().is_none()) {
                return (false, false);
            }
            let mut g = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦helped⟧"), &scope);
            let ty = g.placeholder(at);
            (true, read.is_ok() && g.function(f, ty).is_ok())
        })
    };
    assert_eq!(over_a_nest_of(WHERE_DEPTH_LIMIT - 1), (true, true));
    assert_eq!(over_a_nest_of(WHERE_DEPTH_LIMIT), (false, false));
}

/// In a host's group too a plug-in's malformed node is the plug-in's fault, but for a variable that
/// nothing binds: the host binds what a plug-in leaves to it, so that is taken for the host's.
#[test]
fn a_malformed_node_in_a_hosts_group() {
    for (word, plugins) in [
        ("nowhere", true),
        ("beyond", true),
        ("notcon", true),
        ("unbound", false),
    ] {
        let src: &'static str = format!("fn f {{ ⟦1 + {word}⟧ }} {{ ℕ }}").leak();
        let refused = as_a_host(src, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            let mut read = |what| {
                (h.entry)
                    .term(&mut h.names, &mut g, place(src, what), &scope)
                    .expect("reads")
            };
            let (ty, body) = (read("ℕ"), read(&format!("⟦1 + {word}⟧")));
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), place(src, "ℕ"));
            let name = h.names.name(&nm("f"), Span::new(3, 4)).expect("a name");
            let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
            assert_eq!(out.reports[0].status, Status::Rejected);
            out.refused.expect("refused")
        });
        match plugins {
            true => {
                assert_eq!(refused.span.text(src), format!("⟦1 + {word}⟧"));
                assert!(
                    refused.message.finding().ends_with(BLAME),
                    "{}",
                    refused.message.finding()
                );
            }
            false => assert!(
                refused
                    .message
                    .finding()
                    .contains("a bug in that front end"),
                "{}",
                refused.message.finding()
            ),
        }
    }
}

// ------------------------------------------------------------------------------ the three rules

/// Rule (a): a syntax import stands in the header. That is every `use` line's rule.
#[test]
fn a_syntax_import_after_a_declaration_is_refused() {
    let src = "\
from Sample.Nat use ℕ, zero

abbrev pub a : ℕ
a = zero

from Sample.Arith use syntax ⟦◌⟧
";
    let c = run(src);
    let e = c.stopped.as_ref().expect("stopped");
    assert_eq!(e.span.start as usize, src.rfind("from").unwrap());
    assert!(
        (e.message.finding()).starts_with("a `from` line stands at the top of its file"),
        "{}",
        e.message.finding()
    );
}

/// Rule (b): a syntax export is no term.
#[test]
fn a_syntax_export_is_not_first_class() {
    let src = "\
from Sample.Nat use ℕ
use Sample.Arith
from Sample.Arith use syntax ⟦◌⟧

abbrev pub app : (ℕ → ℕ) → ℕ → ℕ
app f x = f x

abbrev pub a : ℕ
a = app ⟦◌⟧ ⟦1⟧

abbrev pub b : ℕ
b = app Arith.⟦◌⟧ ⟦1⟧

abbrev pub f : ℕ → ℕ
f ⟦1⟧ = ⟦1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    for (decl, at) in [("a", "⟦◌⟧"), ("b", "Arith.⟦◌⟧")] {
        let e = the_error(&c, decl);
        assert_eq!(e.span.text(src), at);
        assert!(
            e.message.finding().starts_with("`⟦◌⟧` is syntax that module `Sample.Arith` exports, not a term: it cannot be named by itself, passed or applied in part"),
            "{}",
            e.message.finding()
        );
    }
    let e = the_error(&c, "f");
    assert!(
        e.message.finding().contains("it cannot stand in a pattern"),
        "{}",
        e.message.finding()
    );
    assert_eq!(
        super::matter_term::short(e, src),
        serde_json::json!({"code": "syntax-in-a-pattern", "syntax": "⟦◌⟧"})
    );
}

/// A name that begins syntax which a `use` line brought cannot be declared. (Bare it is refused as it is read: so it is escaped here.)
#[test]
fn a_name_that_begins_syntax_is_not_declared() {
    let src = "from Sample.Nat use ℕ, zero\nfrom Sample.Arith use syntax calc {◌}\n\n«calc» : ℕ\n«calc» = zero\n";
    let c = run(src);
    let e = (c.stopped.as_ref())
        .or_else(|| c.decls.iter().find_map(|d| d.errors.first()))
        .expect("refused");
    assert_eq!(
        e.message.finding(),
        "`calc` begins syntax that is brought in here, so nothing else is called so here, escaped or not; rename it"
    );
    assert_eq!(
        super::matter_term::short(e, src),
        serde_json::json!({"code": "name-begins-syntax", "name": "calc"})
    );
}

/// Rule (c): where a use ends by the pair, its body ends at the first unmatched closer, in a string of the foreign language too. The
/// error is then whatever the two readers make of the two halves.
#[test]
fn an_unmatched_closer_ends_the_body_wherever_it_stands() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

a : ℕ
a = ⟦1 + \"⟧
\"⟧
";
    let c = run(src);
    let e = c.stopped.as_ref().expect("the rest does not lex");
    assert!(
        e.message.finding().contains("no closing quote on its line"),
        "{}",
        e.message.finding()
    );
    let bodies = |line: &str| -> Vec<String> {
        let src = format!("from Sample.Arith use syntax ⟦◌⟧\na = {line}\n");
        let bodies = kinds(&src)
            .into_iter()
            .filter(|t| t.0 == TokKind::SyntaxBody);
        bodies.map(|t| t.1.to_string()).collect()
    };
    assert_eq!(bodies("⟦1 + '⟧'⟧"), ["1 + '"]);
    assert_eq!(bodies("⟦1 + \"⟧ x"), ["1 + \""]);
}

// --------------------------------------------------------------------- what a plug-in gets wrong

/// What a plug-in builds is elaborated where it stands: an ill-typed node is rejected there.
#[test]
fn an_ill_typed_node_is_rejected_at_its_place() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub a : ℕ
a = ⟦1 + Type⟧

abbrev pub b : ℕ
b = ⟦1⟧
";
    let c = run(src);
    let e = the_error(&c, "a");
    assert_eq!(e.span.text(src), "Type");
    assert_eq!(
        c.decls.iter().find(|d| d.name == "b").unwrap().status,
        Status::Admitted
    );
}

#[test]
fn a_hole_a_refusal_and_a_misuse() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub holed : ℕ
holed = ⟦1 + ?⟧

abbrev pub refused : ℕ
refused = ⟦1 + oops⟧

abbrev pub misused : ℕ
misused = ⟦alien⟧

abbrev pub unread : ℕ
unread = ⟦1 1⟧

abbrev pub probed : ℕ
probed = {! ⟦alien⟧ !}

abbrev pub within : ℕ
within = ⟦1 + {{! nosuch !}}⟧

abbrev pub fine : ℕ
fine = ⟦1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (a probe survives a scope error of its contents, but none that comes after a use of imported syntax in them: spec §4.7, the
    // limits)
    // (and a probe in a term that a plug-in has antt read is a probe like any other)
    let within = c.decls.iter().find(|d| d.name == "within").unwrap();
    assert_eq!(within.status, Status::HasHoles, "{:?}", within.errors);
    let refusal = (within.goals[0].probe.as_ref()).and_then(|p| p.refusal.as_ref());
    assert_eq!(refusal.expect("it does not fit").kind, EK::Scope);
    let e = the_error(&c, "probed");
    assert_eq!(e.span.text(src), "⟦alien⟧");
    assert!(
        e.message
            .finding()
            .starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder ("),
        "{}",
        e.message.finding()
    );
    let holed = c.decls.iter().find(|d| d.name == "holed").unwrap();
    assert_eq!(holed.status, Status::HasHoles);
    assert_eq!(holed.goals.len(), 1);
    assert_eq!(holed.goals[0].span.text(src), "?");
    let e = the_error(&c, "refused");
    assert_eq!((e.kind.clone(), e.span.text(src)), (EK::Scope, "oops"));
    assert_eq!(e.message.finding(), "the toy does not like `oops`");
    let e = the_error(&c, "misused");
    assert_eq!(e.span.text(src), "⟦alien⟧");
    assert!(
        e.message
            .finding()
            .starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder ("),
        "{}",
        e.message.finding()
    );
    assert!(
        e.message.finding().ends_with(
            "a bug in the plug-in (the toy of antt's tests, version 1), not in this text"
        ),
        "{}",
        e.message.finding()
    );
    assert_eq!(the_error(&c, "unread").span.text(src), "1");
    assert_eq!(
        c.decls.iter().find(|d| d.name == "fine").unwrap().status,
        Status::Admitted
    );
}

/// A plug-in can drop a term that it had antt read. A probe in that term leaves no goal, so nobody judges it, and a note says so.
#[test]
fn a_probe_in_a_term_that_a_plugin_drops_is_said_not_to_be_judged() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub dropped : ℕ
dropped = ⟦despite {{! nosuch !}} 1⟧
";
    let c = run(src);
    let d = c.decls.iter().find(|d| d.name == "dropped").unwrap();
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    let [(at, note)] = &d.notes[..] else {
        panic!("one note: {:?}", d.notes)
    };
    assert_eq!(at.text(src), "{! nosuch !}");
    assert_eq!(crate::report::note_kind(note), Some("probe-not-judged"));
    assert!(note.contains("never checked the text here"), "{note}");
}

#[test]
fn a_hole_in_a_term_that_a_plugin_drops_counts_for_nothing() {
    let src = "\
from Sample.Nat use ℕ
from Sample.Arith use syntax ⟦◌⟧

abbrev pub dropped : ℕ × ℕ
dropped = (⟦despite {(?, nosuch)} 1⟧, ?)
";
    let c = run(src);
    let d = c.decls.iter().find(|d| d.name == "dropped").unwrap();
    let ids: Vec<&str> = d.goals.iter().map(|g| g.id.as_str()).collect();
    assert_eq!(ids, ["dropped/?0"]);
}

#[test]
fn what_an_import_from_a_plugins_module_is_refused_for() {
    let stopped = |src: &str| {
        let c = run(src);
        let e = c.stopped.as_ref().expect(src);
        (e.span.text(src).to_string(), e.message.finding())
    };
    let (at, why) = stopped("from Sample.Nope use x\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "Sample.Nope",
            "module `Sample.Nope`: the toy has no module `Sample.Nope`; nor is `Nope` a name of module `Sample`, which has no text: the toy has no module `Sample`"
        )
    );
    let (at, why) = stopped("from Sample.Nat use syntax ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        ("⟦◌⟧", "module `Sample.Nat` exports no syntax")
    );
    let (at, why) = stopped("from Sample.Arith use syntax ⟪◌⟫\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟪◌⟫",
            "module `Sample.Arith` exports no syntax `⟪◌⟫`: its syntax is `⟦◌⟧`, `⌜◌⌝`, `calc {◌}`, `sum [◌]`, `tot ⟪◌⟫`"
        )
    );
    // marked and exported as ordinary, and the reverse: each is told which it is
    let (at, why) = stopped("from Sample.Ordinary use syntax ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟦◌⟧",
            "`⟦◌⟧` is an ordinary name that module `Sample.Ordinary` exports, not syntax: bring it in without the word `syntax`"
        )
    );
    let (at, why) = stopped("from Sample.Arith use ⟦◌⟧\n");
    assert_eq!(
        (at.as_str(), why.as_str()),
        (
            "⟦◌⟧",
            "`⟦◌⟧` is syntax that module `Sample.Arith` exports, not an ordinary name: bring it in as `syntax ⟦◌⟧`"
        )
    );
    // a library's module exports no syntax, and no plug-in owns its name
    let (at, why) = stopped("from Lib use syntax ⟦◌⟧\n");
    assert_eq!(at, "Lib");
    assert!(why.starts_with("module `Lib`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Lib` here"), "{why}");
    let (_, why) = stopped("use Sample.Misshapen\n");
    assert!(
        why.contains("its plug-in declares the syntax export `copy_in`, which cannot name syntax"),
        "{why}"
    );
}

/// The same refusals as data (`crate::matter::scope`): every field that no word prints is asserted. (The words: the test above.)
#[test]
fn what_an_import_of_syntax_is_refused_for_is_data() {
    use crate::matter::Matter;
    use crate::matter::scope::{Came, Finding, Leaf, ToBring};
    let found = |src: &str| {
        let c = run(src);
        let e = c.stopped.as_ref().expect(src);
        match e.message.matter() {
            Some(matter @ Matter::Scope(finding)) => (matter.code(), (**finding).clone()),
            _ => panic!("no matter: {}", e.words()),
        }
    };
    // (the module that it is taken from and the one that was asked are one; a name of syntax is spelled as the line gives it)
    let of = |leaf: &Leaf, module: &str, syntax: bool, whole: Option<&str>| {
        assert_eq!(
            (leaf.taken_from.0.whole(), leaf.taken_from.0.spelled()),
            (Some(module), module)
        );
        assert_eq!(
            (leaf.stood_in.0.whole(), leaf.stood_in.0.spelled()),
            (Some(module), module)
        );
        assert_eq!((leaf.path.spelled(), leaf.renamed.as_ref()), ("⟦◌⟧", None));
        assert_eq!((leaf.name.whole(), leaf.name.spelled()), (whole, "⟦◌⟧"));
        assert_eq!(
            (leaf.syntax, leaf.public, leaf.unfoldable, &leaf.to_bring),
            (syntax, false, false, &Some(ToBring::AnItem))
        );
        assert_eq!(leaf.came, Came::Written);
    };
    let (code, finding) = found("from Sample.Nat use syntax ⟦◌⟧\n");
    let Finding::NoSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "module-has-no-syntax");
    of(leaf, "Sample.Nat", true, None);
    // (a name of syntax with a word and braces is spelled as it is given: it is no set of names)
    let (_, finding) = found("from Sample.Nat use syntax calc {◌} as tally {◌}\n");
    let Finding::NoSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(
        (
            leaf.path.spelled(),
            leaf.renamed.as_ref().map(|new| new.spelled()),
            leaf.name.spelled()
        ),
        ("calc {◌}", Some("tally {◌}"), "calc {◌}")
    );
    let (code, finding) = found("from Sample.Ordinary use syntax ⟦◌⟧\n");
    let Finding::NameAsSyntax { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "name-brought-in-as-syntax");
    of(leaf, "Sample.Ordinary", true, Some("Sample.Ordinary.⟦◌⟧"));
    let (code, finding) = found("from Sample.Arith use ⟦◌⟧\n");
    let Finding::SyntaxAsAName { leaf } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "syntax-brought-in-as-a-name");
    of(leaf, "Sample.Arith", false, None);
    let (code, finding) = found("from Sample.Arith use syntax ⟪◌⟫\n");
    let Finding::NoSuchSyntax { leaf, has } = &finding else {
        panic!("{finding:?}")
    };
    assert_eq!(code, "module-has-no-such-syntax");
    assert_eq!(
        (leaf.stood_in.0.whole(), leaf.name.spelled(), leaf.syntax),
        (Some("Sample.Arith"), "⟪◌⟫", true)
    );
    let has: Vec<_> = has.iter().map(|s| (s.whole(), s.spelled())).collect();
    assert_eq!(
        has,
        ["⟦◌⟧", "⌜◌⌝", "calc {◌}", "sum [◌]", "tot ⟪◌⟫"].map(|s| (None, s))
    );
    // (of a written line the lexer asks this first: only a leaf that a host gives as data comes so far)
    use crate::session::entry::{Entry, GuestBrings, GuestScope, GuestUse, ImportLine};
    super::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Arith".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let src = "here Type 0";
        // (what has not the shape of a name of syntax is stated as a name is, unless it holds white space or a bracket)
        for (given, stated) in [("quote", "quote"), ("in", "«in»"), ("calc {x}", "calc {x}")] {
            let scope = GuestScope {
                uses: vec![GuestUse {
                    brings: GuestBrings::Syntax {
                        name: "⟦◌⟧".into(),
                        rename: Some(given.into()),
                    },
                    ..leaves_at("Sample.Arith.{syntax ⟦◌⟧}", Span::new(0, 4)).remove(0)
                }],
                ..GuestScope::default()
            };
            let mut names = crate::names::NameTable::unbranded(src);
            let mut g = entry.builder().group(&[], &[]);
            let refused = (entry.term(&mut names, &mut g, Span::new(5, 11), &scope))
                .expect_err("the new name has not the shape");
            let Some(Matter::Scope(finding)) = refused.message.matter() else {
                panic!("no matter: {}", refused.message)
            };
            let Finding::CannotNameSyntax { leaf, local } = &**finding else {
                panic!("{finding:?}")
            };
            assert_eq!((local.whole(), local.spelled()), (None, stated));
            assert_eq!(
                (
                    leaf.name.spelled(),
                    leaf.renamed.as_ref().map(|new| new.spelled()),
                    leaf.syntax,
                    &leaf.came,
                    leaf.module_at,
                    refused.at
                ),
                (
                    "⟦◌⟧",
                    Some(stated),
                    true,
                    &Came::Written,
                    Span::new(0, 4),
                    Span::new(0, 4)
                )
            );
            assert!(
                (refused.message.to_string()).starts_with(&format!(
                    "`{stated}` cannot name syntax: syntax is named by two delimiters"
                )),
                "{}",
                refused.message
            );
        }
    });
}

const BLAME: &str = "a bug in the plug-in (the toy of antt's tests, version 1), not in this text";

/// An implicit binder of a term that a plug-in makes up has a name that stands in no text, and text finds
/// it by its spelling ([`Scope::given_var`]).
#[test]
fn text_names_an_implicit_binder_that_a_plugin_made_up() {
    let header = "from Sample.Nat use ℕ, zero, suc\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub same : ⟦poly⟧\nsame x = x\n\nabbrev pub a : ℕ\n";
    let c = run(&format!("{header}a = same {{A = ℕ}} (suc zero)\n"));
    all_admitted(&c);
    // (the header brings both constructors)
    assert_eq!(value(&c, "a"), numeral_as(1, "suc", "zero"));
    let c = run(&format!("{header}a = same {{B = ℕ}} (suc zero)\n"));
    assert!(
        the_error(&c, "a").message.finding().contains("`B`"),
        "{:?}",
        the_error(&c, "a")
    );
}

/// A body sees nothing of the text around it. A written binder is known by its place, so a variable
/// named at the place of a binder around the use would be that binder.
#[test]
fn a_plugin_reads_and_names_nothing_outside_the_use() {
    for word in ["cap", "peeks", "1 + {⟦cap⟧}", "forged", "1 + forged"] {
        let src = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub g : ℕ → ℕ\ng = λ n. ⟦{word}⟧\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "g");
        // (the innermost use is the one at fault)
        let open = src.rfind('⟦').unwrap();
        let innermost = &src[open..open + src[open..].find('⟧').unwrap() + '⟧'.len_utf8()];
        assert_eq!(e.span.text(&src), innermost, "{e:?}");
        let said = match word.contains("forged") {
            true => "it mentions a variable from outside this use of the syntax",
            false => "lie outside the use of syntax",
        };
        assert!(
            e.message.finding().contains(said),
            "{}",
            e.message.finding()
        );
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// A variable that a host lends under a word with a `_` is no operator. Under a parameter `max_len` the words `max` and `len` are free, and antt's text cites
/// it bare or in marks.
#[test]
fn a_variable_that_a_host_lends_as_an_atom_is_no_operator() {
    use crate::session::entry::GuestScope;
    let src = "max_len { λ max. «max_len» } { λ max. max_len }";
    let read = |as_an_atom: bool, term: &'static str| {
        as_a_host(src, move |h| {
            let here = Span::new(0, "max_len".len());
            let name = match as_an_atom {
                true => crate::names::Name::atom("max_len").expect("an atom"),
                false => crate::names::Name::read("max_len").expect("the same name"),
            };
            let minted = h.names.name(&name, here).expect("it stands there");
            let var = Var::of(&h.names, minted);
            let scope = GuestScope {
                locals: vec![(name, var)],
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            (h.entry)
                .term(&mut h.names, &mut g, place(src, term), &scope)
                .map(|_| ())
                .map_err(|r| r.message.to_string())
        })
    };
    for as_an_atom in [true, false] {
        for term in ["λ max. «max_len»", "«max_len»", "λ max. max_len"] {
            assert_eq!(read(as_an_atom, term), Ok(()), "{term}");
        }
    }
    // a variable and an item that are lent as `copy_in`
    let cited = "copy_in { copy_in } { «copy_in» }";
    for (term, as_a_variable) in [
        ("copy_in }", true),
        ("«copy_in»", true),
        ("copy_in }", false),
        ("«copy_in»", false),
    ] {
        let read = as_a_host(cited, move |h| {
            let here = Span::new(0, "copy_in".len());
            let mut scope = GuestScope::default();
            match as_a_variable {
                true => {
                    let name = h.names.name(&nm("copy_in"), here).expect("a name");
                    (scope.locals).push((nm("copy_in"), Var::of(&h.names, name)));
                }
                false => {
                    let nat = h.entry.imports()[0].1.as_ref().expect("Sample.Nat");
                    let zero = nat.named("zero")[0].global;
                    (scope.globals).push(crate::scope::Import::lent(&nm("copy_in"), zero, None));
                }
            }
            let at = place(cited, term);
            let at = Span::new(
                at.start as usize,
                at.start as usize + term.trim_end_matches(" }").len(),
            );
            let mut g = h.builder.group(&[], &[]);
            (h.entry)
                .term(&mut h.names, &mut g, at, &scope)
                .map(|_| ())
                .map_err(|r| r.message.to_string())
        });
        assert_eq!(read, Ok(()), "{term}, as a variable: {as_a_variable}");
    }
    let mut names = crate::names::NameTable::unbranded(src);
    let atom = crate::names::Name::atom("max_len").expect("an atom");
    // (the atom may stand where antt's notation writes it, too)
    assert!(names.name(&atom, place(src, "«max_len»")).is_ok());
    assert!(crate::names::Name::atom("«max_len»").is_err());
}

/// A written `_` that a host lends to a text under a name: the text reads, and the group that uses it so is refused when it is submitted, as a term, as an operator, as
/// a dimension and as a cofibration. (The session admitted such a group, and the printer, which has no name to write for the binder, stopped at the use.)
#[test]
fn a_written_underscore_that_a_host_lends_is_refused_where_it_is_used() {
    use crate::build::{Blank, LamBind, Level, Lhs};
    use crate::session::entry::GuestScope;
    const SRC: &str = "_ x ⌜ x ⌝ (x = 0) (x ∨ x)";
    for (lent_as, term) in [
        ("x", "x"),
        ("⌜◌⌝", "⌜ x ⌝"),
        ("x", "(x = 0)"),
        ("x", "(x ∨ x)"),
    ] {
        let said = as_a_host(SRC, move |h| {
            let blank = Blank::at(&mut h.names, place(SRC, "_")).expect("a blank");
            let other = Var::generated(&mut h.names, &nm("y"), "the host", place(SRC, "_"));
            let other = other.expect("a hint");
            // (the operator's operand is another variable)
            let locals = match lent_as {
                "x" => vec![(nm("x"), blank.var())],
                _ => vec![(nm("x"), other), (nm(lent_as), blank.var())],
            };
            let scope = GuestScope {
                locals,
                ..Default::default()
            };
            let at = place(SRC, "_");
            let mut g = h.builder.group(&[], &[]);
            let body = (h.entry).term(&mut h.names, &mut g, place(SRC, term), &scope);
            let body = body.expect("the text reads");
            let body = g.lam(vec![LamBind::Anon(blank), LamBind::Name(other)], body, at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.universe(Level::num(0), at);
            let name = h.names.given(&nm("f"), "the host", at).expect("a name");
            let out = (h.entry).submit(&h.names, &g.function(name, ty).expect("closes"));
            format!("{:?}", out.refused)
        });
        let why = "it uses the variable of a written `_` (`Blank::var`), which nothing can mention";
        assert!(said.contains(why), "{term}: {said}");
    }
}

/// What a host hands over with a term is held before it is used: nothing of it ends the program.
#[test]
fn what_a_host_lends_is_held() {
    use crate::session::entry::GuestScope;
    let src = "here { zero }";
    let refusal = |scope: fn(&mut Host<'static>) -> GuestScope<'static>| {
        as_a_host(src, move |h| {
            let scope = scope(h);
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(src, "zero"), &scope)
                .expect_err("refused");
            let mut found = serde_json::json!({});
            crate::report::matter_json(&mut found, &r.message, &|at| at.text(src).into());
            (
                r.at.text(src).to_string(),
                r.message.to_string(),
                found["matter"].clone(),
            )
        })
    };
    let past = |given: &str, name: &str| serde_json::json!({"code": "variable-of-a-host-past-the-name-table", "given": {"form": given}, "name": {"spelled": name}});
    let (at, why, matter) = refusal(|_| {
        let long = "a b c d e f g h i j k l m n o p q r s t u v w x y z";
        let mut other = crate::names::NameTable::unbranded(long);
        let mut var = None;
        for k in 0..26 {
            var = Some(Var::named(
                &mut other,
                &nm(&long[2 * k..2 * k + 1]),
                Span::new(2 * k, 2 * k + 1),
            ));
        }
        GuestScope {
            locals: vec![(nm("x"), var.expect("26 of them").expect("a name"))],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    let lent = "the variable lent as `x` has a number past the end of the name table that came with the term";
    assert!(why.starts_with(lent), "{why}");
    assert_eq!(matter, past("lent-as", "x"));
    // (that is asked first: what is said of a variable's spelling is reported at the variable's place, which such a one has not)
    let (at, why, matter) = refusal(|_| {
        let mut other = crate::names::NameTable::unbranded("a b c d e f g h");
        let vars = (0..8).map(|k| {
            let at = Span::new(2 * k, 2 * k + 1);
            Var::named(&mut other, &nm(&"a b c d e f g h"[2 * k..2 * k + 1]), at)
        });
        GuestScope {
            uses: super::leaves(&["Sample.Nat.{◌+◌}"]),
            locals: vec![(
                nm("+"),
                vars.last().expect("eight of them").expect("a name"),
            )],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    assert!(
        why.starts_with("the variable lent as `+` has a number past the end"),
        "{why}"
    );
    assert_eq!(matter, past("lent-as", "+"));
    // (so too one that is handed to the plug-ins, which enters no scope)
    let (at, why, matter) = refusal(|_| {
        let mut other = crate::names::NameTable::unbranded("a b c d e f g h");
        let vars = (0..8).map(|k| {
            let at = Span::new(2 * k, 2 * k + 1);
            Var::named(&mut other, &nm(&"a b c d e f g h"[2 * k..2 * k + 1]), at)
        });
        let last = vars.last().expect("eight of them").expect("a name");
        GuestScope {
            handed: vec![("no name".to_string(), last)],
            ..Default::default()
        }
    });
    assert_eq!(at, "zero");
    assert!(
        why.starts_with(
            "the variable handed over under the key `no name` has a number past the end"
        ),
        "{why}"
    );
    assert_eq!(matter, past("handed-over-under-the-key", "no name"));
    for bad in ["", " ", "a b", "a.b.c"] {
        let alias: &'static str = bad;
        let (at, why) = as_a_host(src, move |h| {
            let zero = h.entry.imports()[0]
                .1
                .as_ref()
                .expect("Sample.Nat")
                .named("zero")[0]
                .global;
            let scope = GuestScope {
                globals: vec![crate::scope::Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: alias.into(),
                    global: zero,
                    fixity: None,
                    public: true,
                    unfold: true,
                }],
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            let r = (h.entry)
                .term(&mut h.names, &mut g, place(src, "zero"), &scope)
                .expect_err("refused");
            (r.at.text(src).to_string(), r.message.to_string())
        });
        assert_eq!(at, "zero", "{bad:?}: {why}");
        assert!(!why.contains("not in scope"), "{bad:?}: {why}");
    }
}

/// A handle that a plug-in kept from a group of another file is neither placed nor returned, whatever
/// stands at its place in the group in hand: a node of antt's own, under the longer signature, or a node
/// that the plug-in has made since it was called, under the signature that the other file's group has.
/// In the last body the handle's place is the hole's: placed, it would make the hole stand at two places,
/// with one goal for the two.
#[test]
fn a_node_kept_from_another_file_is_refused() {
    let lib = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦keeps⟧\n";
    for (ty, body) in [
        ("ℕ → ℕ → ℕ → ℕ", "⟦kept⟧"),
        ("ℕ → ℕ → ℕ → ℕ", "⟦1 + kept⟧"),
        ("ℕ", "⟦? + kept⟧"),
    ] {
        let src = format!(
            "use Lib\nfrom Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub b : {ty}\nb = {body}\n"
        );
        let c = run_with(|| Toy::new(1), &[("Lib", lib)], &src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "b");
        assert_eq!(e.span.text(&src), body);
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// What a plug-in places or returns is a node that was made since it was called: not one of the same
/// group that it kept from an earlier use.
#[test]
fn a_node_kept_from_an_earlier_use_in_the_same_group_is_refused() {
    for body in ["⟦kept⟧", "⟦1 + kept⟧"] {
        let src = format!(
            "from Sample.Nat use ℕ, ◌+◌\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub b : ℕ\nb = ⟦keeps⟧ + {body}\n"
        );
        let c = run(&src);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let e = the_error(&c, "b");
        assert_eq!(e.span.text(&src), body);
        assert!(
            e.message.finding().ends_with(BLAME),
            "{}",
            e.message.finding()
        );
    }
}

/// A plug-in is lent the group by `&mut`, so it can leave another in its place: one that it kept from a
/// `fill`, with nodes enough that what it then makes there has a number past the lent group's. antt does
/// not go on in that group. It blames the plug-in at the use, in a file and where a host has antt read a
/// term, and the host is left with a group that does not close. Nor does antt read a term into that
/// group, if the plug-in asks for one before it returns, whether or not it then puts the lent group back.
#[test]
fn a_group_left_in_the_place_of_the_lent_one_is_refused() {
    use crate::names::NameTable;
    use crate::plugin::Filling;
    use crate::session::entry::GuestScope;
    const HOST: &str = "⟦x⟧";
    #[derive(Default)]
    struct Swapper {
        kept: crate::tests::cells::RefCell<Vec<Group<'static>>>,
        /// why the host's `term` was refused, and the words of the misuse that its group then held
        host: crate::tests::cells::RefCell<Option<(String, String)>>,
    }
    impl Plugin for Swapper {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that swaps groups".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["Sample.Nat", "Sample.Kept", "Sample.Host"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let filled = |text: &str, imports: &[&str]| {
                Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        text,
                        crate::span::Handle(0),
                    )],
                    uses: Vec::new(),
                    imports: (imports.iter())
                        .map(|module| crate::plugin::BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .collect(),
                    ..BuiltModule::default()
                })
            };
            Ok(PluginModule {
                built: match name {
                    "Sample.Nat" => None,
                    "Sample.Kept" => filled("x", &[]),
                    "Sample.Host" => filled(HOST, &["Sample.Kept"]),
                    _ => return Err(format!("no module `{name}`")),
                },
                syntax: match name {
                    "Sample.Kept" => vec!["⟦◌⟧".into()],
                    _ => Vec::new(),
                },
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            let kept = self.kept.borrow_mut().pop().expect("one for each use");
            let mut kept = kept.of_any_table();
            std::mem::swap(cx.group(), &mut kept);
            if at.text() == "x" {
                return Ok(cx.group().placeholder(at.whole));
            }
            let read = cx.term(at.body);
            if at.text() == "zero" {
                std::mem::swap(cx.group(), &mut kept);
            }
            read
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("nothing is formatted")
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: NameTable<'_, 't>,
        ) -> Result<(), Refusal> {
            if name == "Sample.Kept" {
                // (one for the host's use, and one for each of the text's four in each of its two readings)
                for _ in 0..9 {
                    let mut g = m.builder().group(&[], &[]);
                    for _ in 0..8 {
                        let _ = g.placeholder(Span::at(0));
                    }
                    self.kept.borrow_mut().push(g.of_any_table());
                }
                return Ok(());
            }
            let mut g = m.builder().group(&[], &[]);
            let scope = GuestScope {
                uses: super::leaves(&["Sample.Kept.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let read = m.term(&mut names, &mut g, place(HOST, HOST), &scope);
            let refused = read.err().map_or(String::new(), |r| r.message.to_string());
            let misuse = g.misuse().map_or(String::new(), |m| m.to_string());
            *self.host.borrow_mut() = Some((refused, misuse));
            Ok(())
        }
    }
    const BLAMED: &str = "the plug-in that builds `⟦◌⟧` left another group in the place of the one that antt lent it: a bug in the plug-in (a plug-in that swaps groups), not in this text";
    let src = "from Sample.Nat use ℕ, zero, suc\nfrom Sample.Kept use syntax ⟦◌⟧\nuse Sample.Host\n\nabbrev pub a : ℕ\na = ⟦x⟧\n\nabbrev pub b : ℕ\nb = zero\n\nabbrev pub c : ℕ\nc = ⟦suc zero⟧\n\nabbrev pub d : ℕ\nd = ⟦zero⟧\n\nabbrev pub e : ℕ\ne = {! ⟦suc zero⟧ !}\n";
    let (c, host) = super::with_large_stack(move |stack| {
        let swapper = Arc::new(Swapper::default());
        let plugins = Plugins::new(vec![Arc::clone(&swapper) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let checked = check_with(
            src,
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        (checked, swapper.host.take())
    });
    let left = "a plug-in (a plug-in that swaps groups), called for the use of its syntax at bytes 0..7 of the text, left this group in the place of the one that antt lent it, so this group cannot be closed and the front end must begin a new one: a bug in the plug-in, not in the front end";
    assert_eq!(host, Some((BLAMED.to_string(), left.to_string())));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // (`e`: in a probe too. A probe survives no refusal that comes after a use of imported syntax in its contents: the declaration could not go on in
    // the group that the plug-in left)
    for (decl, at) in [("a", "⟦x⟧"), ("c", "⟦suc zero⟧"), ("e", "⟦suc zero⟧")] {
        let e = the_error(&c, decl);
        assert_eq!(e.span.text(src), at);
        assert_eq!(e.message.finding(), BLAMED);
    }
    let e = the_error(&c, "d");
    assert_eq!(e.span.text(src), "zero");
    assert_eq!(
        e.message.finding(),
        "the plug-in put another group in the place of the one that antt lent it, and then asked antt to read a term: a bug in the plug-in (a plug-in that swaps groups), not in this text"
    );
    // (and as data)
    let Some(crate::matter::Matter::Scope(found)) = e.message.matter() else {
        panic!("no matter: {e:?}")
    };
    let crate::matter::scope::Finding::PlugInSwappedTheGroup { plugin } = &**found else {
        panic!("another finding: {found:?}")
    };
    assert_eq!(plugin.spelled(), "a plug-in that swaps groups");
    let b = c.decls.iter().find(|d| d.name == "b").expect("reported");
    assert_eq!(b.status, Status::Admitted, "{:?}", b.errors);
}

/// A use of syntax may stand in a term that another use asks antt for ([`Scope::term`]). If the inner use
/// misuses the builder, it and the use around it are both refused, with the report of the inner one,
/// whatever the outer one makes of the refusal that it is handed. It passes the refusal on; or it drops the
/// refusal, and returns a node that the inner use made after its misuse, which is a placeholder, where antt
/// would solve a `_`; or it drops the refusal, and returns a term of its own. A refusal that is no misuse
/// is the outer use's to drop.
#[test]
fn a_misuse_within_a_use_is_reported_whatever_the_use_around_it_returns() {
    let src = "\
from Sample.Nat use ℕ, zero, suc
from Sample.Arith use syntax ⟦◌⟧

pub data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

abbrev pub passed : ℕ
passed = ⟦1 + {⟦alien + 1⟧}⟧

abbrev pub placed : Is zero
placed = is ⟦despite {⟦alien + keeps⟧} kept⟧

abbrev pub replaced : ℕ
replaced = ⟦despite {⟦alien + 2⟧} 1⟧

abbrev pub sound : Is zero
sound = is ⟦despite {⟦1 + keeps⟧} kept⟧

abbrev pub dropped : ℕ
dropped = ⟦despite {⟦oops⟧} 1⟧
";
    let c = run(src);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    // where a declaration's first error lies, or else its status
    let came = |decl: &str| {
        let d = c.decls.iter().find(|d| d.name == decl).expect("reported");
        match d.errors.first() {
            Some(e) => e.span.text(src).to_string(),
            None => format!("{:?}", d.status),
        }
    };
    assert_eq!(
        ["passed", "placed", "replaced", "sound", "dropped"].map(came),
        [
            "⟦alien + 1⟧",
            "⟦alien + keeps⟧",
            "⟦alien + 2⟧",
            "Admitted",
            "Admitted"
        ]
    );
    for decl in ["passed", "placed", "replaced"] {
        let said = the_error(&c, decl).message.finding();
        assert!(
            said.starts_with("the plug-in that builds `⟦◌⟧` misused the surface builder (")
                && said.contains("a constructor with no candidates")
                && said.ends_with(BLAME),
            "{decl}: {said}"
        );
    }
    // (the header brings both constructors)
    assert_eq!(value(&c, "dropped"), numeral_as(1, "suc", "zero"));
}

/// The same where a host has antt read the term. [`crate::session::entry::Entry::term`] answers with the
/// report of the use at fault, the misuse is off the host's group, and the host goes on with the group.
#[test]
fn a_misuse_within_a_use_is_reported_to_a_host_whatever_the_use_around_it_returns() {
    use crate::build::{Lhs, MisuseKind};
    use crate::scope::ScopeErrorKind;
    const SRC: &str = "f go { ⟦despite {⟦alien + keeps⟧} kept⟧ } { ⟦despite {⟦300000⟧} 1⟧ } { ⟦despite {⟦panics⟧} alien⟧ } { ⟦despite {⟦1 + keeps⟧} kept⟧ } { ⟦despite {⟦alien⟧} helped⟧ } { ⟦1 + {⟦takes⟧}⟧ } { ℕ }";
    as_a_host(SRC, |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}", "Sample.Nat.{ℕ}"]),
            ..Default::default()
        };
        let [f, go] =
            ["f", "go"].map(|word| h.names.name(&nm(word), place(SRC, word)).expect("a name"));
        let at = place(SRC, "go");
        // `go : _ ; go = _`, laid ready for the toy
        let lay_a_helper_ready = |b: &mut crate::build::Builder<'static>| {
            let mut g = b.group(&[], &[]);
            let body = g.placeholder(at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let ty = g.placeholder(at);
            let helper = g.where_function(go, ty).expect("closes");
            HELPER.with(|k| k.replace(Some((helper, go))));
        };
        let mut refused = Vec::new();
        let mut g = h.builder.group(&[], &[]);
        for outer in [
            "⟦despite {⟦alien + keeps⟧} kept⟧",
            // a number too large for the host's builder to nest: a limit, and not the plug-in's bug
            "⟦despite {⟦300000⟧} 1⟧",
            // the plug-in catches a panic, which it must let through ([`Plugin::build`]), and then
            // misuses the group itself
            "⟦despite {⟦panics⟧} alien⟧",
        ] {
            let read = (h.entry).term(&mut h.names, &mut g, place(SRC, outer), &scope);
            refused.push((read.err(), g.misuse().cloned()));
        }
        let mut read = |what| {
            (h.entry)
                .term(&mut h.names, &mut g, place(SRC, what), &scope)
                .expect("reads")
        };
        let (ty, body) = (read("ℕ"), read("⟦despite {⟦1 + keeps⟧} kept⟧"));
        g.clause(Lhs::Alias, body, Vec::new(), place(SRC, "f"));
        let closed = g.function(f, ty).map(|g| h.entry.submit(&h.names, &g));
        let went_on = closed.map(|out| out.reports[0].status);
        // the outer use adds a clause to the host's group, which the host closes with no clause of its own
        lay_a_helper_ready(&mut h.builder);
        let mut g = h.builder.group(&[], &[]);
        let outer = place(SRC, "⟦despite {⟦alien⟧} helped⟧");
        let read = (h.entry).term(&mut h.names, &mut g, outer, &scope);
        refused.push((read.err(), g.misuse().cloned()));
        let ty = g.placeholder(at);
        let closed = g.function(f, ty).err().map(|m| m.to_string());
        // the inner use leaves another group in place, which does not close
        lay_a_helper_ready(&mut h.builder);
        SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
        let mut g = h.builder.group(&[], &[]);
        let read = (h.entry).term(&mut h.names, &mut g, place(SRC, "⟦1 + {⟦takes⟧}⟧"), &scope);
        let kind = g.misuse().map(|m| &m.kind);
        assert!(
            matches!(kind, Some(MisuseKind::LeftByPlugin { .. })),
            "{kind:?}"
        );
        refused.push((read.err(), None));
        // where each refusal lies, and whether the host's group then holds a misuse
        let came: Vec<_> = (refused.iter())
            .map(|(r, m)| (r.as_ref().map(|r| r.at.text(SRC)), m.is_some()))
            .collect();
        assert_eq!(
            came,
            [
                "⟦alien + keeps⟧",
                "⟦300000⟧",
                "⟦despite {⟦panics⟧} alien⟧",
                "⟦alien⟧",
                "⟦takes⟧"
            ]
            .map(|at| (Some(at), false))
        );
        for ((r, _), (why, limit)) in refused.iter().zip([
            ("a constructor with no candidates", false),
            (
                "deep nesting: the term that the plug-in (the toy of antt's tests, version 1) gives for this use of `⟦◌⟧` nests deeper than",
                true,
            ),
            ("a constructor with no candidates", false),
            ("a constructor with no candidates", false),
            ("left another group in the place", false),
        ]) {
            let r = r.as_ref().expect("asked above");
            let said = r.message.to_string();
            assert!(said.contains(why), "{said}");
            assert_eq!(said.ends_with(BLAME), !limit, "{said}");
            assert_eq!(r.kind == ScopeErrorKind::ResourceLimit, limit);
        }
        assert_eq!(went_on, Ok(Status::Admitted));
        let closed = closed.expect("no clause is left");
        assert!(closed.contains("a function with no clause"), "{closed}");
    });
}

/// antt compares the group in place with the one that it lent when a plug-in asks for a term and when
/// `build` returns. A plug-in that moves the group and puts it back between those is not seen.
/// This holds what comes of that. The use is taken or refused by what antt does see,
/// the host goes on with its group, and a later use meets nothing of it. It also holds a guarantee: a misuse
/// of the host's own stays on the host's group. (Without `clean` where antt takes a misuse off, it fails.)
#[test]
fn a_plugin_that_moves_the_lent_group_and_puts_it_back_is_not_seen() {
    use crate::build::{Lhs, MisuseKind};
    const SRC: &str = "f { ⟦2⟧ } { ⟦away back 1⟧ } { ⟦despite {⟦1⟧} away back 1⟧ } { ⟦away despite {⟦1⟧} back 1⟧ } { ⟦away despite {⟦1⟧} back despite {⟦2⟧} 1⟧ } { ⟦despite {⟦away panics⟧} back 1⟧ } { ⟦despite {⟦away despite {⟦1⟧} panics⟧} back 1⟧ } { ⟦despite {⟦away 1⟧} back 1⟧ } { ⟦despite {⟦despite {⟦away despite {⟦1⟧} 1⟧} back 1⟧} 1⟧ } { ⟦despite {⟦alien⟧} away despite {⟦1⟧} back 1⟧ } { ⟦away despite {⟦1⟧} back alien⟧ } { ⟦away (1 + back 2)⟧ }";
    const THE_HOSTS: &str = "a constructor line with no name";
    // Where the refusal lies, what the host's group then holds, whether it closes with a clause of the
    // host's, and whether a later use in a new group is read and that group closes.
    let came = |outer: &'static str, misused_by_the_host: bool| {
        as_a_host(SRC, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Arith.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let at = place(SRC, "f");
            let f = h.names.name(&nm("f"), at).expect("a name");
            let closes = |mut g: Group<'static>, body: Node| {
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let ty = g.placeholder(at);
                g.function(f, ty).is_ok()
            };
            SPARE.with(|k| k.replace(vec![h.builder.group(&[], &[])]));
            let mut g = h.builder.group(&[], &[]);
            if misused_by_the_host {
                let ty = g.placeholder(at);
                g.constructor_decl(&[], ty);
            }
            let refused = match (h.entry).term(&mut h.names, &mut g, place(SRC, outer), &scope) {
                Ok(_) => "",
                Err(r) if r.at.text(SRC) == outer => "the use",
                Err(r) => r.at.text(SRC),
            };
            let holds = match g.misuse().map(|m| &m.kind) {
                None => "",
                Some(MisuseKind::WrongShape(why)) => *why,
                Some(_) => "something else",
            };
            let body = g.placeholder(at);
            let closed = closes(g, body);
            let mut later = h.builder.group(&[], &[]);
            let read = (h.entry).term(&mut h.names, &mut later, place(SRC, "⟦2⟧"), &scope);
            (refused, holds, closed, read.is_ok_and(|n| closes(later, n)))
        })
    };
    // antt sees nothing
    let unseen = [
        "⟦2⟧",
        "⟦away back 1⟧",
        "⟦despite {⟦1⟧} away back 1⟧",
        "⟦away despite {⟦1⟧} back 1⟧",
        "⟦away despite {⟦1⟧} back despite {⟦2⟧} 1⟧",
        "⟦despite {⟦away panics⟧} back 1⟧",
        "⟦despite {⟦away despite {⟦1⟧} panics⟧} back 1⟧",
    ];
    // (the text; where it is refused if the host's group is clean, and if the host has misused it)
    let seen = [
        // a use within returns with the other group in place
        ("⟦despite {⟦away 1⟧} back 1⟧", "⟦away 1⟧", "⟦away 1⟧"),
        (
            "⟦despite {⟦despite {⟦away despite {⟦1⟧} 1⟧} back 1⟧} 1⟧",
            "⟦away despite {⟦1⟧} 1⟧",
            "⟦away despite {⟦1⟧} 1⟧",
        ),
        // the plug-in misuses the lent group
        (
            "⟦despite {⟦alien⟧} away despite {⟦1⟧} back 1⟧",
            "⟦alien⟧",
            "",
        ),
        ("⟦away despite {⟦1⟧} back alien⟧", "the use", ""),
        ("⟦away (1 + back 2)⟧", "the use", ""),
    ];
    for (outer, clean, misused) in unseen.map(|outer| (outer, "", "")).into_iter().chain(seen) {
        assert_eq!(
            [came(outer, false), came(outer, true)],
            [(clean, "", true, true), (misused, THE_HOSTS, false, true)],
            "{outer}"
        );
    }
}

/// Where antt refused a term that a plug-in asked for, and the plug-in dropped the refusal, the text is accepted, and antt calls no leaf of its `use` lines
/// unused: what stands behind the refusal went unread, and the plug-in may have left unasked what it would have asked for.
/// `e` stands in a term that the parser refuses; behind a refusal of the scope checker's that ends the reading of the term, a λ that binds one
/// name twice; and in a term that antt does not read, since the plug-in has put another group in the place of the one that it was lent.
/// (The reading ahead of the check goes on past most refusals of the scope checker's, and then nothing is called unused anyway.) The
/// control: with no such term in the use, `e` is called unused. So too where antt refused the plug-in another call of its scope: the end of a stretch
/// of antt's text, or a name.
#[test]
fn nothing_is_called_unused_where_a_plugin_dropped_a_refusal() {
    /// The toy, with a group laid ready for `away` in each reading of the text.
    fn toy() -> Toy {
        let stack = antt_terms::StackBudget::at_thread_entry(64 << 20);
        let spare = || crate::build::Builder::alone(stack).group(&[], &[]);
        SPARE.with(|s| s.replace(vec![spare(), spare()]));
        Toy::new(1)
    }
    let unused = |body: &str| -> Vec<String> {
        let src = format!(
            "from Lib use e\nfrom Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub dropped : ℕ\ndropped = {body}\n"
        );
        let lib = "abbrev pub e : Type 1\ne = Type 0\n";
        let c = run_with(toy, &[("Lib", lib)], &src);
        all_admitted(&c);
        assert_eq!(value(&c, "dropped"), numeral(1));
        (c.unused.iter())
            .map(|at| at.text(&src).to_string())
            .collect()
    };
    assert_eq!(unused("⟦1⟧"), ["e"]);
    assert_eq!(unused("⟦away back 1⟧"), ["e"]);
    assert_eq!(unused("⟦despite {e )} 1⟧"), [""; 0]);
    assert_eq!(unused("⟦despite {λ x x. e} 1⟧"), [""; 0]);
    assert_eq!(unused("⟦away despite {e} back 1⟧"), [""; 0]);
    // So for every other call of a scope that can refuse: the end of a stretch of antt's text, and the five that make names. The toy leaves `e` unread
    // each time. Where the call is refused nothing is called unused; where it is accepted, `e` is. (`var` has no accepted row: a binder's
    // spelling may count as a use of a leaf.)
    let warned_after = |calls: &[&'static str]| -> Vec<&'static str> {
        (calls.iter().copied())
            .filter(|call| !unused(&format!("⟦calling {call} {{e}} 1⟧")).is_empty())
            .collect()
    };
    let accepted = [
        "ok-antt",
        "ok-name",
        "ok-atom",
        "ok-generated",
        "ok-given",
        "ok-given_var",
    ];
    assert_eq!(warned_after(&accepted), accepted);
    let refused = [
        "antt-outside",
        "antt-unended",
        "name-outside",
        "name-elsewhere",
        "var",
        "generated",
        "given",
        "given_var",
    ];
    assert_eq!(warned_after(&refused), [""; 0]);
}

/// A limit that a plug-in is told of and drops stops the module at that limit, whichever call of its scope told it. Otherwise the
/// check, which may have more stack left than the reading ahead of it had, reads a path that the reading did not, and antt panics.
///
/// The nest has a path at each level, and is deeper than these stacks allow: the test fails if it is not. At each level the toy asks for the end of
/// the next (`Scope::antt`), has antt read it if it is told, and drops every refusal. Whether `Scope::antt` or `Scope::term` refuses first goes by the
/// bytes that are left, so several stacks are tried, and on one at least it must be `Scope::antt`. The same in a probe's contents.
#[test]
fn a_limit_that_a_plugin_dropped_stops_the_module_at_the_limit() {
    const DEPTH: usize = 700;
    let lib: String = (0..DEPTH)
        .map(|k| format!("abbrev pub e{k} : Type 1\ne{k} = Type 0\n\n"))
        .collect();
    let mut nest = "⟦1⟧".to_string();
    for k in (0..DEPTH).rev() {
        nest = format!("⟦reading {{Lib.e{k} {nest}}} 1⟧");
    }
    for (what, body) in [
        ("a term", nest.clone()),
        ("a probe's contents", format!("{{! {nest} !}}")),
    ] {
        let deep = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub dropped : ℕ\ndropped = {body}\n"
        );
        let mut told_first = Vec::new();
        for bytes in (0..8).map(|n| (3 << 20) + ((n * 3) << 10)) {
            let files = [
                ("Lib".to_string(), lib.clone()),
                ("Deep".to_string(), deep.clone()),
            ];
            let checked = move || {
                let stack = antt_terms::StackBudget::at_thread_entry(bytes);
                let plugins =
                    Plugins::new(vec![Arc::new(Toy::new(1)) as Arc<dyn Plugin>]).expect("one toy");
                let mut resolve = WithPlugins::new(behind(Map::from_iter(files)), plugins)
                    .expect("each root is a library");
                let c = check_modules(&["Deep".to_string()], &mut resolve, CheckOptions::on(stack))
                    .expect("opens");
                let deep = c
                    .modules
                    .iter()
                    .find(|m| m.name == "Deep")
                    .expect("it was asked for");
                let stopped =
                    (deep.stopped.as_ref()).map(|e| (e.message.finding(), e.at_a_limit()));
                (stopped, deep.verdict(), FIRST_LIMIT.get())
            };
            let thread = std::thread::Builder::new()
                .stack_size(bytes)
                .spawn(checked)
                .expect("a thread");
            let (stopped, verdict, first) = thread.join().unwrap_or_else(|panic| {
                let said = panic.downcast_ref::<String>().map_or("(no words)", |s| s);
                panic!("{what}, on a stack of {bytes} bytes: antt panicked: {said}")
            });
            // (PREMISE: were the nest not too deep for the stack, nothing would stop the module)
            let (said, at_a_limit) = stopped.unwrap_or_else(|| {
                panic!("{what}, on a stack of {bytes} bytes: nothing stopped the module")
            });
            assert!(
                said.starts_with("deep nesting: ") && at_a_limit,
                "{what}, on a stack of {bytes} bytes: a limit: {at_a_limit}: {said}"
            );
            // (in the probe's shape the hole is the author's besides)
            if what == "a term" {
                assert_eq!(
                    verdict,
                    crate::session::Verdict::OutOfStack,
                    "on a stack of {bytes} bytes"
                );
            }
            told_first.push(first);
        }
        assert!(
            told_first.contains(&Some("antt")),
            "PREMISE: {what}: on none of these stacks was `Scope::antt` the first call to tell the toy of a limit, so its mark was not tried: {told_first:?}"
        );
    }
}

/// What a plug-in kept from the `fill` of one module is refused in the `fill` of the next: each filled
/// module has an entry of its own. The two modules have one text, and each `fill` mints the same names in
/// the same order and begins with its first builder's first group. So nothing but whose it is tells what
/// was kept from what the second `fill` makes itself.
#[test]
fn what_was_kept_from_an_earlier_modules_fill_is_refused() {
    use crate::build::{Builder, Lhs, Misuse, Module, WhereFunction};
    use crate::names::NameTable;
    use crate::plugin::Filling;
    use crate::session::entry::Built;
    const TEXT: &str = "a b c d e go n";
    struct Kept {
        node: Node,
        closed: Built<'static>,
        block: Module<'static>,
        helper: WhereFunction<'static>,
        builder: Builder<'static>,
    }
    #[derive(Default)]
    struct Keeper {
        kept: crate::tests::cells::RefCell<Option<Kept>>,
        came: crate::tests::cells::RefCell<Vec<(&'static str, String)>>,
    }
    /// The misuse, or what the module says of the group.
    fn verdict<'t>(
        m: &mut Filling<'_, 't>,
        names: &NameTable<'_, 't>,
        g: Result<Built<'t>, Misuse>,
    ) -> String {
        match g.map(|g| m.submit(names, &g)) {
            Err(misuse) => format!("{:?}", misuse.kind),
            Ok(out) if out.refused.is_some() => "refused".into(),
            Ok(out) => format!(
                "{:?}",
                out.reports.iter().map(|d| d.status).collect::<Vec<_>>()
            ),
        }
    }
    impl Plugin for Keeper {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that keeps what it made".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                ["Sample.Nat", "Sample.One", "Sample.Two"],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let filled = |imports: &[&str]| {
                Some(BuiltModule {
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                        TEXT,
                        crate::span::Handle(0),
                    )],
                    uses: Vec::new(),
                    imports: (imports.iter())
                        .map(|module| crate::plugin::BuiltImport {
                            module: module.to_string(),
                            at: crate::span::Handle(1).into(),
                        })
                        .collect(),
                    ..BuiltModule::default()
                })
            };
            Ok(PluginModule {
                built: match name {
                    "Sample.Nat" => None,
                    "Sample.One" => filled(&["Sample.Nat"]),
                    "Sample.Two" => filled(&["Sample.Nat", "Sample.One"]),
                    _ => return Err(format!("no module `{name}`")),
                },
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("it exports no syntax")
        }
        fn fill<'t>(
            &self,
            name: &str,
            mut m: Filling<'_, 't>,
            mut names: NameTable<'_, 't>,
        ) -> Result<(), Refusal> {
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let (nat, zero) = (nat.named("ℕ")[0].global, nat.named("zero")[0].global);
            let at = place(TEXT, "a");
            let [a, b, c, d, e, go] = ["a", "b", "c", "d", "e", "go"]
                .map(|word| names.name(&nm(word), place(TEXT, word)).expect("a name"));
            let n = Var::named(&mut names, &nm("n"), place(TEXT, "n")).expect("a name");
            // a group with the clause `= zero`, and the type `ℕ` to close it with
            let constant = |builder: &mut Builder<'t>, blocks: &[&Module<'t>]| {
                let mut g = builder.group(&[], blocks);
                let body = g.constructor_ref(vec![zero], at);
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let ty = g.global(nat, at);
                (g, ty)
            };
            let mut builder = m.builder();
            let mut first = builder.group(&[], &[]);
            let node = first.constructor_ref(vec![zero], at);
            if name == "Sample.One" {
                let (g, ty) = constant(&mut builder, &[]);
                let closed = g.function(a, ty).expect("closes");
                let mut header = builder.module_group(&[]);
                let param = Bind::Named {
                    name: n,
                    kind: crate::ast::BinderKind::Explicit,
                    ty: header.global(nat, at),
                };
                let block = header.module_header(vec![param], at).expect("closes");
                let (g, ty) = constant(&mut builder, &[]);
                let helper = g.where_function(go, ty).expect("closes");
                *self.kept.borrow_mut() = Some(Kept {
                    node,
                    closed: closed.of_any_table(),
                    block: block.of_any_table(),
                    helper: helper.of_any_table(),
                    builder: builder.of_any_table(),
                });
                return Ok(());
            }
            let kept = self.kept.take().expect("Sample.One was filled first");
            let mut came = Vec::new();
            // (the group in hand has a node of its own at the kept node's place)
            let _ = node;
            first.clause(Lhs::Alias, kept.node, Vec::new(), at);
            let ty = first.global(nat, at);
            came.push(("a node", verdict(&mut m, &names, first.function(b, ty))));
            let closed = kept.closed.of_any_table();
            came.push(("a closed group", verdict(&mut m, &names, Ok(closed))));
            let (g, ty) = constant(&mut builder, &[&kept.block.of_any_table()]);
            came.push(("a block", verdict(&mut m, &names, g.function(c, ty))));
            let mut g = builder.group(&[], &[]);
            let body = g.where_ref(go, at);
            g.clause(Lhs::Alias, body, vec![kept.helper.of_any_table()], at);
            let ty = g.global(nat, at);
            came.push((
                "a where-function",
                verdict(&mut m, &names, g.function(d, ty)),
            ));
            let (g, ty) = constant(&mut kept.builder.of_any_table(), &[]);
            came.push((
                "a group of the kept builder",
                verdict(&mut m, &names, g.function(e, ty)),
            ));
            let (g, ty) = constant(&mut builder, &[]);
            came.push(("its own group", verdict(&mut m, &names, g.function(a, ty))));
            *self.came.borrow_mut() = came;
            Ok(())
        }
    }
    let came = super::with_large_stack(|stack| {
        let keeper = Arc::new(Keeper::default());
        let plugins = Plugins::new(vec![Arc::clone(&keeper) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let _checked = check_with(
            "use Sample.Two\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        keeper.came.take()
    });
    assert_eq!(
        came,
        [
            ("a node", "OtherGroup".to_string()),
            ("a closed group", "refused".to_string()),
            ("a block", "OtherEntry".to_string()),
            ("a where-function", "OtherEntry".to_string()),
            ("a group of the kept builder", "refused".to_string()),
            ("its own group", "[Admitted]".to_string()),
        ]
    );
}

/// A label of a term that a plug-in makes up need not stand in the text.
#[test]
fn a_label_that_stands_nowhere_in_the_text() {
    let c = run(
        "from Sample.Nat use ℕ\nfrom Sample.Labels use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦first + 1⟧\n",
    );
    all_admitted(&c);
    assert_eq!(value(&c, "a"), numeral(2));
}

/// A syntax may stand behind a word: `calc {◌}`. A use is the word as a whole token, spaces on its line, the
/// opener, the raw body and the closer. Behind a word the pair may be brackets of antt's, or signs as ever.
#[test]
fn a_syntax_behind_a_word() {
    let c = run(
        "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax calc {◌}, syntax sum [◌], syntax tot ⟪◌⟫\n\n\
         abbrev pub a : ℕ\na = calc { 1 + 2 }\n\n\
         abbrev pub tight : ℕ\ntight = calc{1 + 1}\n\n\
         abbrev pub wide : ℕ\nwide = calc   {4}\n\n\
         abbrev pub square : ℕ\nsquare = sum [2 + 3]\n\n\
         abbrev pub signs : ℕ\nsigns = tot ⟪1⟫\n\n\
         abbrev pub calculus : ℕ\ncalculus = a\n",
    );
    all_admitted(&c);
    for (name, n) in [
        ("a", 3),
        ("tight", 2),
        ("wide", 4),
        ("square", 5),
        ("signs", 1),
        ("calculus", 3),
    ] {
        assert_eq!(value(&c, name), numeral(n), "{name}");
    }
}

/// What names syntax, and what does not ([`crate::plugin::shape`]).
#[test]
fn what_names_a_syntax_behind_a_word() {
    let shape = |name| crate::plugin::shape(name).map(|s| (s.word, s.open, s.close));
    for (name, is) in [
        ("⟦◌⟧", (None, "⟦", "⟧")),
        ("quote {◌}", (Some("quote"), "{", "}")),
        ("sql (◌)", (Some("sql"), "(", ")")),
        ("raw_text {◌}", (Some("raw_text"), "{", "}")),
        ("asm [◌]", (Some("asm"), "[", "]")),
        ("tot ⟪◌⟫", (Some("tot"), "⟪", "⟫")),
        ("x1 ⟦◌⟧-", (Some("x1"), "⟦", "⟧-")),
        ("x1 -⟦◌⟧", (Some("x1"), "-⟦", "⟧")),
    ] {
        assert_eq!(shape(name), Some(is), "{name}");
    }
    for no in [
        // a bracket pair alone, or ill matched
        "{◌}",
        "(◌)",
        "[◌]",
        "quote (◌}",
        "quote {◌)",
        // the brackets of an instance argument
        "⦃◌⦄",
        "quote ⦃◌⦄",
        // not one space, or a space elsewhere
        "quote  {◌}",
        " quote {◌}",
        "quote {◌} ",
        "quote { ◌ }",
        "quote{◌}",
        "a b {◌}",
        // no word: a sign, a numeral, a reserved word, a hole, a blank
        "+ {◌}",
        "1 {◌}",
        "in {◌}",
        "?x {◌}",
        "_ {◌}",
        // no pair
        "quote",
        "quote {◌◌}",
        "quote ◌",
        "quote ⟦◌⟦",
        "quote a◌b",
        // an opener that is a dash alone, or begins with two
        "-◌+",
        "quote -◌+",
        "quote --⟦◌⟧",
    ] {
        assert_eq!(shape(no), None, "{no:?}");
    }
}

/// `as` renames the whole name: a pair to a word and a pair, and back. Two imports cannot have one word.
#[test]
fn a_rename_gives_or_takes_the_word() {
    let c = run(
        "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧ as eval {◌}, syntax calc {◌} as ⟪◌⟫\n\n\
         abbrev pub a : ℕ\na = eval { 1 + 2 }\n\nabbrev pub b : ℕ\nb = ⟪4⟫\n\nabbrev pub calc : ℕ\ncalc = a\n",
    );
    all_admitted(&c);
    assert_eq!((value(&c, "a"), value(&c, "b")), (numeral(3), numeral(4)));
    let src = "from Sample.Arith use syntax calc {◌}, syntax sum [◌] as calc (◌)\n";
    let e = lex(src).expect_err("one word twice");
    assert_eq!(
        e.message.finding(),
        "`calc` already opens the syntax imported at 1:30; import this one under another word (`syntax sum [◌] as calc' (◌)`)"
    );
}

/// The count for a body that is antt's own text: a delimiter in a comment or a quoted text of antt's does not count.
#[test]
fn a_body_that_is_antt_is_counted_past_antts_comments() {
    let head =
        "from Sample.Nat use ℕ, zero\nfrom Sample.Arith use syntax ⌜◌⌝\n\nabbrev pub a : ℕ\n";
    all_admitted(&run(&format!("{head}a = ⌜ zero -- ⌝\n  {{- ⌝ -}} ⌝\n")));
    let stopped = |text: &str| {
        let c = run(&format!("{head}{text}"));
        let e = c.stopped.as_ref().expect("it does not lex");
        e.message.finding()
    };
    let said = stopped("a = ⌜ zero -- ⌝\n");
    assert!(
        said.contains("is not closed by a `⌝`") && said.contains("except in a comment of antt's"),
        "{said}"
    );
    let src = format!("{head}a = ⌜ zero -- ⌝\n");
    let c = run(&src);
    let wanted: serde_json::Value = serde_json::from_str(
        r#"{"code":"use-of-a-syntax-not-closed","counted":{"form":"outside-comments-and-quoted-texts"},"syntax":{"close":"⌝","export":"⌜◌⌝","module":"Sample.Arith","open":"⌜","word":null}}"#,
    )
    .expect("it is JSON");
    assert_eq!(
        super::matter_term::short(c.stopped.as_ref().expect("it does not lex"), &src),
        wanted
    );
    assert_eq!(
        stopped("a = ⌜ zero {- ⌝\n"),
        "unterminated block comment `{-`"
    );
}

/// An editor with no plug-in for a syntax's module colors the file all the same, its uses ended by the counted pair: where the text is a
/// module of a library, and where it is none.
#[test]
fn an_editor_with_no_plugin_still_colors_the_file() {
    use antt_ide::Analysis;
    let src = "from Rattle.f use syntax quote {◌}\n\n-- a comment\nabbrev pub a : Type 1\na = f (quote { data }) Type 0\n";
    for path in [
        super::scratch_path(),
        std::path::Path::new("/no/such/folder/A.antt"),
    ] {
        let analysis = super::with_large_stack(move |_| {
            crate::ide::analyze_path(path, src, antt_terms::StackBudget::UNLIMITED, None)
        });
        let colored: Vec<&str> = (analysis.tokens().iter())
            .map(|t| &src[t.span.start as usize..t.span.end as usize])
            .collect();
        assert!(
            colored.contains(&"Type") && colored.contains(&"-- a comment"),
            "{colored:?}"
        );
        assert!(!colored.contains(&"data"), "a body is opaque: {colored:?}");
    }
}

/// `parse_file` asks no plug-in anything, and ends a use by the counted pair. `parse_file_with` refuses a use for whose module it was handed
/// no plug-in.
#[test]
fn a_file_is_parsed_by_the_count_or_with_the_plugins() {
    let src = "from Other.M use syntax calc {◌}\n\na = calc { {1} }\n";
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let (toks, _) = crate::parse_file(src, unlimited).expect("by the count");
    let body = (toks.toks.iter()).find(|t| t.kind == TokKind::SyntaxBody);
    assert_eq!(body.map(|t| t.span.text(src)), Some(" {1} "));
    let e = crate::parse_file_with(src, unlimited, &Plugins::default()).expect_err("no plug-in");
    assert_eq!(
        e.message.finding(),
        crate::plugin::not_registered("Other.M").words()
    );
}

/// The formatter writes the name on the `use` line and the opener of a use in their one spelling: one space after the word.
#[test]
fn a_syntax_behind_a_word_has_one_spelling() {
    let toys = || Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy");
    let src = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax calc{ ◌ }, syntax sum   [◌] as add  (◌)\n\nabbrev a : ℕ\na = calc{1  +  2}\n\nabbrev b : ℕ\nb = add    (3)\n";
    let wanted = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax calc {◌}, syntax sum [◌] as add (◌)\n\nabbrev a : ℕ\na = calc {1 + 2}\n\nabbrev b : ℕ\nb = add (3)\n";
    let out = super::with_large_stack(move |stack| crate::fmt::format_with(src, stack, &toys()))
        .unwrap_or_else(|e| panic!("{}", e.render(src)));
    assert_eq!(out, wanted);
    let again =
        super::with_large_stack(move |stack| crate::fmt::format_with(wanted, stack, &toys()));
    assert_eq!(again.ok().as_deref(), Some(wanted));
    all_admitted(&run(wanted));
}

/// Behind `{`, a body that the formatter is given back may not begin with `-` or `!`: it would not read back. The toy's formatter trims,
/// and is told.
#[test]
fn a_formatter_keeps_the_space_before_a_dash_behind_a_brace() {
    for first in ['-', '!'] {
        let src = format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax calc {{◌}}\n\nabbrev a : ℕ\na = calc {{ {first}1 }}\n"
        );
        assert!(lex(&src).is_ok(), "the text is fine");
        let e = super::with_large_stack(move |stack| {
            let toys = Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy");
            crate::fmt::format_with(&src, stack, &toys)
        })
        .expect_err("the toy takes the space away");
        let said = e.message.finding();
        let why = format!(
            "it begins with `{first}`, and `{}{first}` is one token of antt's",
            '{'
        );
        assert!(
            said.contains(&why) && said.contains("a bug in the plug-in"),
            "{said}"
        );
        assert_eq!(
            super::matter_syntax::of_a_syntax_error(&e, ""),
            serde_json::json!({
                "code": "plug-in-formats-a-body-that-is-not-read-back",
                "plugin": "the toy of antt's tests, version 1",
                "syntax": {"close": "}", "export": "calc {◌}", "module": "Sample.Arith", "open": "{", "word": "calc"},
                "why": {"first": first.to_string(), "form": "begins-a-token-with-the-brace"},
            })
        );
        super::matter_syntax::says(
            &e,
            &format!(
                "the plug-in that formats `calc {{◌}}` gave a body that would not be read back as one: it begins with `{first}`, and `{{{first}` is one token of antt's, so no `{{` would stand there (the formatter is to keep a space before the `{first}`): a bug in the plug-in (the toy of antt's tests, version 1), not in this text"
            ),
        );
    }
}

/// Whoever has the host's plug-ins, and none for the module that a syntax comes from, does not guess where a body ends. A host that asks
/// for the count gets it.
#[test]
fn a_reader_with_no_plugin_for_the_module_refuses_and_does_not_guess() {
    let src = "from Other.M use syntax calc {◌}\n\na = calc { } }\n";
    let toys = Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy");
    let guests = crate::token::Guests::new(&toys, antt_terms::StackBudget::UNLIMITED);
    let e = crate::plugin::uses_in_file_with(src, guests).expect_err("no plug-in owns `Other`");
    assert_eq!(e.span.text(src), "Other.M");
    assert_eq!(
        e.message.finding(),
        crate::plugin::not_registered("Other.M").words()
    );
    let said = super::with_large_stack(move |stack| {
        crate::fmt::format_with(src, stack, &Plugins::default())
    })
    .expect_err("nor does the bare formatter");
    assert_eq!(
        said.message.finding(),
        crate::plugin::not_registered("Other.M").words()
    );
    let uses = crate::plugin::uses_in_file(src).expect("by the pair");
    assert_eq!(uses[0].body.text(src), " ");
    // which plug-ins a file wants is read off its header alone, whatever stands below
    let unread = "from Other.M use syntax calc {◌}, f\nfrom Sample.Arith use syntax ⟦◌⟧\n\na = calc { \" ⟦\n";
    let wanted = crate::plugin::syntax_of_the_header(unread).expect("the header lexes");
    let wanted: Vec<_> = (wanted.iter()).map(|s| (&*s.module, &*s.export)).collect();
    assert_eq!(wanted, [("Other.M", "calc {◌}"), ("Sample.Arith", "⟦◌⟧")]);
    let bad = crate::plugin::syntax_of_the_header("from M use syntax x, f\n").expect_err("no pair");
    assert!(bad.message.finding().contains("cannot name syntax"));
}

/// Where an antt term in a host's own text ends: antt's comments and quoted texts are passed over, and each use of syntax ends where its
/// plug-in says.
#[test]
fn a_host_asks_where_an_antt_term_ends() {
    let toys = Plugins::new(vec![Arc::new(Toy::new(1))]).expect("one toy");
    let guests = || crate::token::Guests::new(&toys, antt_terms::StackBudget::UNLIMITED);
    let shape = crate::plugin::shape("calc {◌}").expect("a name of syntax");
    let syntax = [crate::token::SyntaxImport {
        word: shape.word.map(Into::into),
        open: shape.open.into(),
        close: shape.close.into(),
        module: "Sample.Arith".into(),
        module_at: Span::default(),
        path: crate::token::ImportPath::Given,
        export: "calc {◌}".into(),
        item: Span::default(),
    }];
    let src = "requires { f {A = ℕ} (calc { 1 + {2} }) \"}\" -- }\n {- } -} x } ensures { y }";
    let from = src.find('{').unwrap() + 1;
    let end = crate::plugin::term_end(src, from, "}", &syntax, guests()).expect("it ends");
    assert_eq!(&src[end..], "} ensures { y }");
    // (what is told names the innermost bracket that is still open)
    let unclosed = "{ a ( b [ c ] { d";
    let open = crate::plugin::term_end(unclosed, 1, "}", &syntax, guests()).expect_err("no end");
    assert_eq!((open.at.text(unclosed), open.at.start), ("{", 14));
    assert!(
        (open.message.finding()).starts_with("this `{` is never closed"),
        "{}",
        open.message.finding()
    );
    // (so too where the closer that should end the text stands before the bracket's own)
    let clause = "requires { claim (a } ensures { b }";
    let open = crate::plugin::term_end(clause, 10, "}", &syntax, guests()).expect_err("no end");
    assert_eq!((open.at.text(clause), open.at.start), ("(", 17));
    assert_eq!(
        open.message.finding(),
        "this `(` is not closed: a `}` stands where its `)` should"
    );
    let open = crate::plugin::term_end("{ a b", 1, "}", &syntax, guests()).expect_err("no end");
    assert!(
        open.message.finding().contains("never ends"),
        "{}",
        open.message.finding()
    );
    assert!(crate::plugin::term_end(src, src.len() + 1, "}", &syntax, guests()).is_err());
    // (a projection that the parser refuses does not hide the end: a host's tool can still rewrite the text)
    let spaced = crate::plugin::term_end("{ r .f }", 1, "}", &syntax, guests());
    assert_eq!(spaced.ok(), Some(7));
}

/// In a text that brings in `calc {◌}`, the word is reserved from the header's end on: it begins a use and nothing else
/// is called so. Behind a dot it is a name like any other, and a text that does not bring the syntax in is untouched.
#[test]
fn the_word_of_a_syntax_is_reserved_where_the_syntax_is_brought_in() {
    const HEAD: &str = "from Sample.Nat use ℕ, zero\nfrom Sample.Arith use syntax calc {◌}\n\n";
    let said = |head: &str, text: &str| -> String {
        let c = run(&format!("{head}{text}"));
        let stopped = c.stopped.as_ref().map(|e| e.message.finding());
        stopped
            .or_else(|| (c.decls.iter()).find_map(|d| Some(d.errors.first()?.message.finding())))
            .unwrap_or_default()
    };
    // by itself, before something else, at a line's end
    for text in [
        "abbrev a : ℕ\na = calc\n",
        "abbrev a : ℕ\na = calc zero\n",
        "abbrev a : ℕ\na = calc\n  {1}\n",
        "abbrev calc : ℕ\ncalc = zero\n",
        "abbrev a : ℕ → ℕ\na calc = zero\n",
        "record R : Type 0 where\n  calc : ℕ\n",
    ] {
        let said = said(HEAD, text);
        assert!(said.starts_with("`calc` is reserved here: it opens the syntax `calc {◌}` from module `Sample.Arith`, so a `{` must follow it on the same line."), "{text}: {said}");
    }
    // escaped it is a name to the lexer, and nothing may be called so
    for text in [
        "abbrev «calc» : ℕ\n«calc» = zero\n",
        "abbrev a : ℕ → ℕ\na «calc» = zero\n",
        "abbrev a : ℕ → ℕ\na = λ «calc». zero\n",
    ] {
        let said = said(HEAD, text);
        assert!(
            said.contains("so nothing else is called so here, escaped or not"),
            "{text}: {said}"
        );
    }
    // nor does another line bring the spelling
    for line in [
        "from Sample.Nat use zero as calc\n",
        "use Sample.Nat as calc\n",
    ] {
        let said = said(&format!("{line}{HEAD}"), "abbrev a : ℕ\na = zero\n");
        assert!(
            said.contains("a name or a module is brought in under that spelling too"),
            "{line}: {said}"
        );
    }
    // behind a dot, and as a part of a longer name, it is what it was
    assert_eq!(
        said(
            "from Sample.Nat use ℕ, zero\nuse Sample.Calcs as M\nfrom Sample.Calcs use R\nfrom Sample.Arith use syntax calc {◌}\n\n",
            "abbrev a : ℕ\na = M.calc\n\nabbrev b : R → ℕ\nb r = r.calc\n\nabbrev c : ℕ\nc = Sample.Calcs.calc\n"
        ),
        ""
    );
    assert_eq!(
        said(
            HEAD,
            "abbrev calcs : ℕ\ncalcs = calc {1}\n\nabbrev re-calc : ℕ\nre-calc = calcs\n"
        ),
        ""
    );
    // in a hole's brackets it is the word still
    assert!(said(HEAD, "abbrev a : ℕ\na = {! calc !}\n").starts_with("`calc` is reserved here"));
    // a text that does not bring it in
    assert_eq!(
        said(
            "from Sample.Nat use ℕ, zero\n\n",
            "abbrev calc : {A : Type 0} → A → A\ncalc x = x\n\nabbrev a : ℕ\na = calc {A = ℕ} zero\n"
        ),
        ""
    );
    // `{-` and `{!` are each one token, so no `{` stands there
    assert_eq!(
        said(HEAD, "abbrev a : ℕ\na = calc {-1}\n"),
        "`{-` is one token, which opens a comment, so `calc {◌}` finds no `{` here: to begin its body with `-`, write `calc { -`; if a comment is meant, put it after the closing brace"
    );
    assert_eq!(
        said(HEAD, "abbrev a : ℕ\na = calc  {!1}\n"),
        "`{!` is one token, which opens a hole, so `calc {◌}` finds no `{` here: to begin its body with `!`, write `calc { !`"
    );
    // (so too where a whole comment stands between the word and the pair)
    assert!(
        said(HEAD, "abbrev a : ℕ\na = calc {- c -} { 1 }\n")
            .starts_with("`{-` is one token, which opens a comment"),
    );
    // further in, the body is the toy's: what reads like a comment of antt's is none, and the toy refuses the dashes
    let further_in = said(HEAD, "abbrev a : ℕ\na = calc { 1 -- }\n");
    assert!(
        !further_in.is_empty() && !further_in.contains("comment"),
        "{further_in}"
    );
}

/// A binder whose name antt picks is not spelled like the word: it is primed, as one that is spelled like a part of an operator's name is.
#[test]
fn a_printed_binder_is_not_spelled_like_the_word_of_a_syntax() {
    let c = run(
        "from Sample.Nat use ℕ, zero\nfrom Sample.Named use takes\nfrom Sample.Arith use syntax calc {◌}\n\nabbrev a : ℕ\na = let h = takes in ?\n",
    );
    let a = c.decls.iter().find(|d| d.name == "a").expect("a");
    let shown = format!("{:?}", a.goals[0].context);
    assert!(shown.contains("(calc' : ℕ) → "), "{shown}");
    assert!(shown.contains("At calc' → ℕ"), "{shown}");
}

/// `Scope::exports` answers for the modules that the text in hand imports, and not for all that an
/// import there could name: `Prim.Axiom` is importable in every file, and open in none.
#[test]
fn a_plugin_sees_the_modules_that_the_text_imports_and_no_more() {
    struct Sees;
    impl Plugin for Sees {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that says what it sees".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Sample.S"], name))
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            Ok(PluginModule {
                built: None,
                syntax: vec!["⟦◌⟧".into()],
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            let seen: Vec<&str> = ["Sample.S", "Prim", "Prim.Axiom", "Lib", "Other"]
                .into_iter()
                .filter(|m| cx.exports(m).is_some())
                .collect();
            Err(Refusal::new(at.whole, seen.join(" ")))
        }
        fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            Ok(at.text().into())
        }
    }
    let sees = |imports: &str| {
        let src =
            format!("from Sample.S use syntax ⟦◌⟧\n{imports}\nabbrev pub a : Type 1\na = ⟦⟧\n");
        super::with_large_stack(move |stack| {
            let files = ["Lib", "Other"].map(|n| (n.to_string(), String::new()));
            let plugins = Plugins::new(vec![Arc::new(Sees)]).expect("one");
            let inner = behind(Map::from_iter(files));
            let opts = CheckOptions::on(stack);
            let c = check_with(
                &src,
                crate::session::TEXT_MODULE,
                &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
                opts,
            );
            the_error(&c, "a").message.finding()
        })
    };
    assert_eq!(sees(""), "Sample.S Prim");
    assert_eq!(sees("use Lib\n"), "Sample.S Prim Lib");
    assert_eq!(
        sees("use Prim.Axiom\nuse Other as O\n"),
        "Sample.S Prim Prim.Axiom Other"
    );
}

/// What a plug-in says of a module is hashed so that no two sayings read alike.
#[test]
fn the_hash_of_an_export_set_tells_syntax_identity_and_reach_apart() {
    let set = |syntax: &[&str],
               identity: &str,
               reach: Vec<(String, std::sync::Arc<crate::scope::ModuleExports>)>| {
        crate::scope::ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: "Sample.M".into(),
            whole: true,
            file: crate::scope::FileId(0),
            names: Default::default(),
            modules: Default::default(),
            hidden: Default::default(),
            sealed: Default::default(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: syntax.iter().map(|s| s.to_string()).collect(),
            identity: identity.into(),
            reach: crate::scope::Reach::new(reach),
        }
    };
    let (table, globals) = (
        crate::elab::Table::default(),
        antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED),
    );
    // (what the lines of a reader's cached file hold of a table: its hash, and that of each table that it leads into)
    let hash = |e: &crate::scope::ModuleExports| {
        let one = |t: &crate::scope::ModuleExports| {
            crate::artifact::shallow_exports_hash(&table, &globals, t)
        };
        (crate::artifact::led_into(e).into_iter()).fold(one(e), |held, (t, whole)| {
            format!("{held} {} {whole} {}", t.module, one(t))
        })
    };
    let inner =
        |syntax: &[&str], identity: &str| std::sync::Arc::new(set(syntax, identity, Vec::new()));
    let all = [
        set(&[], "", Vec::new()),
        set(&["⟦◌⟧"], "", Vec::new()),
        set(&[], "⟦◌⟧", Vec::new()),
        set(&["⟦◌⟧", "⟪◌⟫"], "", Vec::new()),
        set(&["⟦◌⟧"], "⟪◌⟫", Vec::new()),
        set(&[], "", vec![("⟦◌⟧".into(), inner(&[], ""))]),
        set(&[], "", vec![("N".into(), inner(&["⟦◌⟧"], ""))]),
        set(&[], "", vec![("N".into(), inner(&[], "⟦◌⟧"))]),
        set(
            &[],
            "",
            vec![("N".into(), inner(&[], "")), ("⟦◌⟧".into(), inner(&[], ""))],
        ),
    ];
    let hashes: crate::hash::Set<String> = all.iter().map(hash).collect();
    assert_eq!(hashes.len(), all.len());
}

/// Leaves given as data are held to every rule that written ones are held to: here one
/// qualifier for two modules, and two constructors of one type under one name.
#[test]
fn leaves_are_held_to_the_rules_of_written_ones() {
    let src = "here { zero }";
    let refusal = |trees: [&str; 2]| {
        let uses = trees
            .map(|tree| leaves_at(tree, place(src, "here")))
            .concat();
        as_a_host(src, move |h| {
            let scope = crate::session::entry::GuestScope {
                uses,
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            (h.entry)
                .term(&mut h.names, &mut g, place(src, "zero"), &scope)
                .expect_err("refused")
        })
    };
    let r = refusal(["Sample.Nat as N", "Sample.Arith as N"]);
    assert_eq!(r.at.text(src), "here");
    assert!(
        r.message
            .to_string()
            .starts_with("`N` already names module `Sample.Nat` here"),
        "{}",
        r.message
    );
    let r = refusal(["Sample.Nat.{zero as c}", "Sample.Nat.{suc as c}"]);
    assert!(
        r.message
            .to_string()
            .contains("both are constructors of `ℕ`"),
        "{}",
        r.message
    );
}

/// What the builder cannot see of a node is seen before the declaration is elaborated, and said as
/// the plug-in's fault at the use: in the file that is checked, in a library's module that it
/// imports, and in a module of the plug-in's own. The declarations around it are admitted.
#[test]
fn a_malformed_node_is_the_plugins_fault_wherever_the_use_stands() {
    let words = ["nowhere", "beyond", "unbound", "notcon", "astray"];
    // (where a use can stand: among operands, alone, in a type, under binders, in a `where` block, in
    // a constructor's type, in the telescope of a block, which is copied into each of its groups)
    let shapes = [
        "abbrev bad : ℕ\nbad = ⟦1⟧ + ⟦2 + W⟧ + ⟦3⟧\n",
        "abbrev bad : ℕ\nbad = ⟦2 + W⟧\n",
        "abbrev bad : Id ℕ ⟦2 + W⟧ ⟦1⟧\nbad = refl\n",
        "abbrev bad : ℕ → ℕ\nbad n = (λ m. ⟦{n + m}⟧ + ⟦2 + W⟧) n\n",
        "abbrev bad : ℕ\nbad = h\n  where\n    h : ℕ\n    h = ⟦2 + W⟧\n",
        "data bad : Type 0 where\n  c : Id ℕ ⟦2 + W⟧ ⟦1⟧ → bad\n",
        "mod _ (e : Id ℕ ⟦2 + W⟧ ⟦1⟧) where\n  abbrev bad : ℕ\n  bad = ⟦1⟧\n",
        "abbrev bad : ℕ\nbad = ⟦1 + {⟦1⟧ + ⟦2 + W⟧}⟧\n",
    ];
    let text = |shape: &str, word: &str| {
        format!(
            "from Sample.Nat use ℕ, ◌+◌\nfrom Sample.Arith use syntax ⟦◌⟧\n\n\
             abbrev pub before : ℕ\nbefore = ⟦1⟧\n\n{}\nabbrev pub after : ℕ\nafter = ⟦2⟧\n",
            shape.replace('W', word)
        )
    };
    #[track_caller]
    fn held(src: &str, decls: &[crate::session::DeclReport], word: &str) {
        let status = |n: &str| decls.iter().find(|d| d.name == n).expect("reported").status;
        assert_eq!(status("before"), Status::Admitted, "{src}");
        assert_eq!(status("after"), Status::Admitted, "{src}");
        let bad = decls.iter().find(|d| d.name == "bad").expect("reported");
        assert_eq!(bad.status, Status::Rejected, "{src}");
        let e = bad.errors.first().expect("an error");
        assert_eq!(
            e.span.text(src),
            format!("⟦2 + {word}⟧"),
            "{src}: {}",
            e.message.finding()
        );
        assert!(
            e.message.finding().ends_with(BLAME),
            "{src}: {}",
            e.message.finding()
        );
        assert!(
            !e.message.finding().contains("bug in antt"),
            "{src}: {}",
            e.message.finding()
        );
    }
    for (shape, word) in shapes.iter().flat_map(|s| words.map(|w| (s, w))) {
        let src = text(shape, word);
        let c = run(&src);
        assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
        held(&src, &c.decls, word);
        // the same text as a library's module
        let c = run_with(|| Toy::new(1), &[("Lib", &src)], "use Lib\n");
        assert!(c.stopped.is_none(), "{src}: {:?}", c.stopped);
        let lib = c.modules.iter().find(|m| m.name == "Lib").expect("Lib");
        assert!(lib.stopped.is_none(), "{src}: {:?}", lib.stopped);
        held(&src, &lib.decls, word);
    }
    // and in a module that the plug-in supplies
    let c = run("from Sample.Wild use fine\n");
    let wild = (c.modules.iter().find(|m| m.name == "Sample.Wild")).expect("Sample.Wild");
    let e = (wild.decls.iter().find(|d| d.name == "wild"))
        .and_then(|d| d.errors.first())
        .expect("an error");
    assert_eq!(e.span.text(WILD), "⟦nowhere⟧");
    assert!(
        e.message.finding().ends_with(BLAME),
        "{}",
        e.message.finding()
    );
}

/// What is rejected in a plug-in's module counts in the verdict, used or not.
#[test]
fn what_is_rejected_in_a_plugins_module_counts() {
    use crate::session::Verdict;
    let c =
        run("from Sample.Nat use ℕ\nfrom Sample.Broken use fine\n\nabbrev pub x : ℕ\nx = fine\n");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
    assert!(!c.accepted());
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    let sound =
        run("from Sample.Nat use ℕ\nfrom Sample.Skeleton use five\n\nabbrev pub x : ℕ\nx = five\n");
    assert!(sound.accepted());
    assert_eq!(sound.verdict(), Verdict::Accepted);
    // a library's check likewise
    let accepted = |lib: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            let files = Map::from_iter([("Lib".to_string(), lib.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), toys()).expect("each root is a library");
            let opts = CheckOptions::on(stack);
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.module("Lib").expect("Lib").accepted());
            c.accepted()
        })
    };
    assert!(accepted("from Sample.Skeleton use five\n"));
    assert!(!accepted("from Sample.Broken use fine\n"));
}

// ------------------------------------------------------------------------------- no plug-in

const NOT_REGISTERED: &str = "module `Rattle.hello.copy_in`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `Rattle` here; check or format this file with the program that embeds antt together with that plug-in (antt's docs/surface-syntax.md, on imported syntax)";

/// With no plug-in registered the file still lexes and parses, and the import says what is missing.
#[test]
fn with_no_plugin_the_import_says_so() {
    let src = "from Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma : P ⟦len⟧\nlemma = ⟦*src (⟧\n";
    for c in [
        crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED),
        antt_terms::with_large_stack(move |stack| {
            check_with(
                src,
                "Proofs",
                &mut MemoryModules(Map::default()),
                CheckOptions::on(stack),
            )
        }),
    ] {
        let e = c.stopped.as_ref().expect("stopped");
        assert_eq!(e.span.text(src), "Rattle.hello.copy_in");
        assert_eq!(e.message.finding(), NOT_REGISTERED);
    }
}

/// What a host gets wrong when it registers.
#[test]
fn a_root_is_one_segment_and_has_one_owner() {
    struct Squatter(&'static str);
    impl Plugin for Squatter {
        fn root(&self) -> &str {
            self.0
        }
        fn describe(&self) -> String {
            String::new()
        }
        fn module(&self, _: &str) -> Result<PluginModule, String> {
            unreachable!()
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!()
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!()
        }
    }
    let refused = |root| Plugins::new(vec![Arc::new(Squatter(root))]).expect_err(root);
    assert_eq!(
        refused("A.B"),
        "a plug-in's root is one segment of a module name, with no `.` in it, and `A.B` has more than one"
    );
    assert!(refused("Prim").contains("antt's built-in modules"));
    assert!(refused("").contains("empty"));
    let why = Plugins::new(vec![Arc::new(Toy::new(1)), Arc::new(Toy::new(2))]).expect_err("twice");
    assert_eq!(why, "two plug-ins are registered for the root `Sample`");
}

// ------------------------------------------------------------------------ the cache and the report

/// A directory for a test's cache, removed on drop.
struct CacheDir(std::path::PathBuf);

impl CacheDir {
    fn new(tag: &str) -> CacheDir {
        let dir = std::env::temp_dir().join(format!("antt-plugin-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        CacheDir(dir)
    }
}

impl Drop for CacheDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const LIB: &str = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub four : ℕ\nfour = ⟦2 + 2⟧\n";

/// The library module `Lib` checked over the cache `dir` with `toy`: how it entered the session,
/// `four`'s value, and whether the toy built. (Not how often: with debug assertions a text is scope-checked twice.)
fn lib_over(dir: &CacheDir, toy: fn() -> Toy) -> (ModuleOrigin, String, bool) {
    let dir = dir.0.clone();
    antt_terms::with_large_stack(move |stack| {
        let toy = Arc::new(toy());
        let plugins = Plugins::new(vec![Arc::clone(&toy) as Arc<dyn Plugin>]).expect("one toy");
        let files = Map::from_iter([("Lib".to_string(), LIB.to_string())]);
        let mut resolve = WithPlugins::new(behind(files), plugins).expect("each root is a library");
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        let c: LibraryChecked =
            check_modules(&["Lib".to_string()], &mut resolve, opts).expect("the session opens");
        assert!(c.accepted(), "{:?}", c.modules);
        (
            c.module("Lib").expect("Lib").origin.clone(),
            super::computes_to(&c, "Lib", "four").expect("a value"),
            toy.calls.get().0 > 0,
        )
    })
}

/// A module that uses syntax is cached like any other, and what its plug-in says of the exporting
/// module's identity is part of what the cached verdict rests on: the same text under a plug-in that
/// says otherwise is elaborated again.
#[test]
fn a_changed_identity_is_never_served_a_stale_verdict() {
    let dir = CacheDir::new("identity");
    let loaded = |o: &ModuleOrigin| matches!(o, ModuleOrigin::Artifact { .. });
    let (origin, four, built) = lib_over(&dir, || Toy::new(1));
    assert_eq!(
        (origin, four, built),
        (ModuleOrigin::SourceCached, numeral(4), true)
    );
    let (origin, four, built) = lib_over(&dir, || Toy::new(1));
    assert!(loaded(&origin), "the same again is loaded: {origin:?}");
    assert_eq!((four, built), (numeral(4), false));
    // the same texts, and a plug-in under which `⟦2 + 2⟧` is 8
    let (origin, four, built) = lib_over(&dir, || Toy::new(2));
    assert_eq!(
        (origin, four, built),
        (ModuleOrigin::SourceCached, numeral(8), true)
    );
    let (origin, four, _) = lib_over(&dir, || Toy::new(1));
    assert_eq!((origin, four), (ModuleOrigin::SourceCached, numeral(4)));
}

/// A toy that says nothing of its scale in its modules' identities.
fn quiet(scale: u32) -> Toy {
    Toy {
        honest: false,
        ..Toy::new(scale)
    }
}

/// The identity is the plug-in's word. One that changes what it builds and keeps its identity is
/// served what it built before: the price of asking no plug-in to run for a module that is loaded.
#[test]
fn a_plugin_that_keeps_its_identity_is_believed() {
    let dir = CacheDir::new("believed");
    assert_eq!(lib_over(&dir, || quiet(1)).1, numeral(4));
    assert_eq!(
        lib_over(&dir, || quiet(2)).1,
        numeral(4),
        "stale, by the plug-in's own fault"
    );
}

/// The checked FILE's own declarations are reused by records, whose keys are of the tree that the
/// plug-in built: so there what it builds speaks for itself, whatever it says of its identity.
#[test]
fn a_files_records_are_keyed_by_what_was_built() {
    let dir = CacheDir::new("records");
    let over = |toy: fn() -> Toy| {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![Arc::new(toy())]).expect("one toy");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_with(LIB, "Main", &mut resolve, opts);
            let four = c.decls.iter().find(|d| d.name == "four").expect("four");
            assert_eq!(four.status, Status::Admitted, "{:?}", four.errors);
            (four.reused, c.normal_form("four").expect("a value"))
        })
    };
    assert_eq!(over(|| quiet(1)), (false, numeral(4)));
    assert_eq!(over(|| quiet(1)), (true, numeral(4)));
    assert_eq!(over(|| quiet(2)), (false, numeral(8)));
}

/// `build` resolves names against the export sets of the modules that the exporting module's text
/// imports. The file that uses the syntax imports none of them, so they are part of what the exporting
/// module's export set is to it: when one changes, the file is elaborated again.
#[test]
fn a_changed_export_set_behind_the_syntax_is_never_served_a_stale_verdict() {
    struct Reaching;
    impl Plugin for Reaching {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in whose syntax names what its module imports".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Sample.P"], name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            match name {
                "Sample.P" => Ok(PluginModule {
                    built: None,
                    syntax: vec!["⟦◌⟧".into()],
                    identity: String::new(),
                    keeps_its_imports: false,
                }),
                _ => Err("no such module".into()),
            }
        }
        fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            let found = cx.export("M", &nm("foo"));
            match found.len() {
                1 => Ok(cx.group().constructor_ref(found, at.whole)),
                n => Err(Refusal::new(at.whole, format!("M exports {n} `foo`s"))),
            }
        }
        fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            Ok(at.text().into())
        }
    }
    let dir = CacheDir::new("reach");
    let over = |m: &'static str| {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let f = "from Sample.P use syntax ⟦◌⟧, T\n\nabbrev pub x : T\nx = ⟦⟧\n";
            let files = [("F", f), ("M", m)].map(|(n, s)| (n.to_string(), s.to_string()));
            let plugins = Plugins::new(vec![Arc::new(Reaching)]).expect("one");
            let inner = behind(Map::from_iter(files));
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(
                &["F".to_string()],
                &mut WithPlugins::new(inner, plugins).expect("each root is a library"),
                opts,
            )
            .expect("the session opens");
            let f = c.module("F").expect("F");
            (
                f.accepted(),
                matches!(f.origin, ModuleOrigin::Artifact { .. }),
            )
        })
    };
    let one = "pub data A : Type 0 where\n  foo : A\n";
    let two = "pub data A : Type 0 where\n  foo : A\n\npub data B : Type 0 where\n  foo : B\n";
    assert_eq!(over(one), (true, false));
    assert_eq!(over(one), (true, true), "the same again is loaded");
    assert_eq!(over(two), (false, false), "`foo` is now two constructors");
}

/// A declaration that is refused for a plug-in's fault is entered, unadmitted, as declared in its own
/// module's file, also where that module is an import.
#[test]
fn a_refused_declaration_of_an_imported_module_is_declared_in_that_module() {
    antt_terms::with_large_stack(move |stack| {
        use crate::session::entry::{Entry, ImportLine};
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Wild".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let wild = entry
            .import("Sample.Wild")
            .expect("a line")
            .as_ref()
            .expect("loaded");
        for name in ["fine", "wild"] {
            let row = entry.global(wild.named(name)[0].global).expect("a row");
            assert_eq!(row.site.file, wild.file, "{name}");
        }
    });
}

/// Whoever reports a verdict is handed the plug-ins behind it by the run's own result, whichever door
/// the run came through and whether a module was elaborated or loaded from the cache. A plug-in that
/// is registered and supplied nothing is not listed, and a plug-in does not make a run unclean.
#[test]
fn a_runs_result_lists_the_plugins_behind_it() {
    use crate::plugin::Behind;
    let toy = |modules: &[&str]| {
        vec![Behind {
            root: "Sample".into(),
            plugin: "the toy of antt's tests, version 1".into(),
            modules: modules.iter().map(|m| m.to_string()).collect(),
        }]
    };
    // a file
    let c = run("from Sample.Arith use syntax ⟦◌⟧\n");
    assert_eq!(c.plugins(), toy(&["Sample.Nat", "Sample.Arith"]));
    assert_eq!(
        crate::report::plugins_json(&c.plugins()),
        serde_json::json!([{
            "root": "Sample",
            "plugin": "the toy of antt's tests, version 1",
            "modules": ["Sample.Nat", "Sample.Arith"],
        }])
    );
    assert_eq!(run("abbrev x : Type 1\nx = Type 0\n").plugins(), Vec::new());
    // a library, first elaborated and then loaded from the cache
    let dir = CacheDir::new("behind");
    for loaded in [false, true] {
        let dir = dir.0.clone();
        let (behind, from_cache) = antt_terms::with_large_stack(move |stack| {
            let files = Map::from_iter([("Lib".to_string(), LIB.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), toys()).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            let nat = c.module("Sample.Nat").expect("Sample.Nat");
            (
                c.plugins(),
                matches!(nat.origin, ModuleOrigin::Artifact { .. }),
            )
        });
        assert_eq!(from_cache, loaded);
        assert_eq!(behind, toy(&["Sample.Nat", "Sample.Arith"]));
    }
    // a host's entry, while it is open and when it is finished
    antt_terms::with_large_stack(move |stack| {
        use crate::session::entry::{Entry, ImportLine};
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = [ImportLine {
            module: "Sample.Twice".to_string(),
            at: Span::default(),
        }];
        let opts = CheckOptions::on(stack);
        let entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let all = toy(&["Sample.Nat", "Sample.Twice"]);
        assert_eq!(entry.plugins(), all);
        assert!(entry.is_clean());
        let finished = entry.finish(&crate::names::NameTable::unbranded(""));
        assert_eq!(finished.plugins(), all);
        assert!(finished.is_clean());
    });
}

// ------------------------------------------------------------------- a module filled with groups

/// [`Plugin::place`] as a function of the module's name and the place.
type Placed = fn(&str, &crate::session::Placed) -> Option<(std::path::PathBuf, Span)>;

/// A plug-in whose module `Sample.Built` is no antt text: it submits `two : ℕ`, `two = suc (suc zero)`
/// as a group. The module's text is for places alone, and is nothing that antt could read.
#[derive(Default)]
struct Filler {
    /// how often [`Plugin::fill`] was called
    fills: crate::tests::cells::Cell<u32>,
    /// `Sample.Nat`'s export set, as the last filling that stated the import saw it
    nat: crate::tests::cells::RefCell<Option<std::sync::Arc<crate::scope::ModuleExports>>>,
    /// why the last group submitted was refused, if it was
    refused: crate::tests::cells::RefCell<Option<String>>,
    /// [`PluginModule::identity`] of all its modules
    identity: String,
    /// the fixity with which `Sample.Operators` lends `◌▷◌` to its terms' texts
    fixity: Option<crate::ast::Fixity>,
    /// [`Plugin::place`], if not as the trait has it
    placed: Option<Placed>,
    /// the modules and places that [`Plugin::place`] was asked about, in order
    asked_to_place: crate::tests::cells::RefCell<Vec<(String, crate::session::Placed)>>,
}

const FOREIGN: &str = "fn two() -> nat { 2 }";

/// A foreign text with two terms, which are read under a lent line that neither of them uses.
const LENDS: &str = "fn lends() -> { ℕ } = { zero }";

/// A foreign text with a term that uses the syntax of the module that the text is filled into.
const OWN: &str = "own = { suc ⟦two⟧ } { Sample.Own.own }";

/// A foreign text that holds antt: two `use` trees, and two terms.
const CLAUSES: &str = "use Sample.Nat as N; use Sample.Nat.{ℕ, suc};\nfn three() -> { ℕ } = { suc (suc (suc N.zero)) }\nfn bad() -> { ℕ } = { suc nope }";

/// A foreign text for a block with a parameter: `a` is built, `b`'s body is antt that names `a` and `n`.
const BLOCK: &str = "block (n) { a = n; b = { suc (a + n) } }";

/// A foreign text for a block whose terms use two operators that the block declares.
const OPERATORS: &str = "block (n) { c = { n ▷ n ▷ n }; d = { zero ▷ n + n }; e = { ⌞ n ⌟ }; h = { n + n + n }; s = { (◌+ n) zero } }";

/// A record with an implicit and an explicit parameter, two operators and a plain field, and a value
/// of it for each number.
const LOGIC: &str = "from Sample.Nat use ℕ, suc\n\npub record Ops {A : Type 0} (a : A) : Type 0 where\n  infixr 5 ◌▷◌\n  pub ◌▷◌ : ℕ → ℕ → ℕ\n  pub ⌞◌⌟ : ℕ → ℕ\n  pub top : A\n\nabbrev pub ops : (n : ℕ) → Ops n\nops n = record { ◌▷◌ = λ x y. suc x; ⌞◌⌟ = λ x. suc x; top = n }\n";

/// A foreign text for a block whose terms use the fields of a record value that is open around them.
const OPENS: &str = "block (n) { c = { n ▷ n ▷ n }; d = { zero ▷ n + n }; e = { ⌞ top ⌟ }; f = { its }; g = { ⌞  top ⌟ }; h = { n + its + Nat.zero + Sample.Nat.zero } }";

/// `suc (… (suc zero))`, `n` deep, placed at `at`. [`Plugin::fill`] and [`Plugin::build`] build in one type,
/// so this serves both.
pub(super) fn count(
    g: &mut Group<'_>,
    (zero, suc): (crate::ast::GlobalId, crate::ast::GlobalId),
    n: u32,
    at: Span,
) -> Node {
    let mut counted = g.constructor_ref(vec![zero], at);
    for _ in 0..n {
        let suc = g.constructor_ref(vec![suc], at);
        counted = g.app(suc, Argument::Explicit(counted), at);
    }
    counted
}

/// The leaves of the `use` trees in `CLAUSES`, read where they stand.
fn clauses_leaves() -> Vec<crate::session::entry::GuestUse> {
    let stack = antt_terms::StackBudget::UNLIMITED;
    let read = |tree| crate::plugin::use_tree_at(CLAUSES, place(CLAUSES, tree), stack);
    (["Sample.Nat as N", "Sample.Nat.{ℕ, suc}"].map(|tree| read(tree).expect("reads"))).concat()
}

impl Plugin for Filler {
    fn root(&self) -> &str {
        "Sample"
    }
    fn describe(&self) -> String {
        "a plug-in that fills a module with groups".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        Some(crate::session::Child::among(
            [
                "Sample.Nat",
                "Sample.Arith",
                "Sample.Built",
                "Sample.Both",
                "Sample.Own",
                "Sample.Parses",
                "Sample.R",
                "Sample.R.B",
                "Sample.P",
                "Sample.P.c.X",
                "Sample.Logic",
                "Sample.Opens",
                "Sample.Operators",
                "Sample.Block",
                "Sample.Rec",
                "Sample.Lends",
                "Sample.Clauses",
                "Sample.Unstated",
                "Sample.Lost",
                "Sample.Unshipped",
                "Sample.Deep",
                "Sample.OverDeep",
            ],
            name,
        ))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = match name {
            "Sample.Nat" => None,
            "Sample.Arith" => None,
            "Sample.Built" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            // (it exports syntax too, whose uses cite its second import)
            "Sample.Both" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: ["Sample.Nat", "Sample.Arith"]
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.into(),
                        at: crate::span::Handle(1).into(),
                    })
                    .into(),
                ..BuiltModule::default()
            }),
            // (a term of its own text uses the syntax that it exports)
            "Sample.Own" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    OWN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            // (its text for places happens to read as antt, and says something else than its group)
            "Sample.Parses" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    "abbrev two : Type 0\n",
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            // (a record `B` in a module that has a module `B` below it)
            "Sample.R" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    "record B { c }",
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            "Sample.R.B" => None,
            // (a definition `c`, in a module that declares no data type or record, named like a module
            // below it, which the module imports)
            "Sample.P" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    "c",
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: ["Sample.Nat", "Sample.P.c.X"]
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.into(),
                        at: crate::span::Handle(1).into(),
                    })
                    .into(),
                ..BuiltModule::default()
            }),
            "Sample.P.c.X" => None,
            "Sample.Logic" => None,
            "Sample.Opens" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    OPENS,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: ["Sample.Nat", "Sample.Logic"]
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.into(),
                        at: crate::span::Handle(1).into(),
                    })
                    .into(),
                ..BuiltModule::default()
            }),
            "Sample.Operators" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    OPERATORS,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            "Sample.Block" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    BLOCK,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nat".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            "Sample.Rec" => None,
            "Sample.Lends" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    LENDS,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: ["Sample.Nat", "Sample.Rec"]
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.into(),
                        at: crate::span::Handle(1).into(),
                    })
                    .into(),
                ..BuiltModule::default()
            }),
            "Sample.Clauses" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    CLAUSES,
                    crate::span::Handle(0),
                )],
                reads: clauses_leaves(),
                ..BuiltModule::default()
            }),
            // (states no import, and cites `Sample.Nat`'s all the same)
            "Sample.Unstated" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: Vec::new(),
                ..BuiltModule::default()
            }),
            "Sample.Lost" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Nowhere".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            // (a name of the shape of a native extension's module, which no extension ships)
            "Sample.Unshipped" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Prim.Native.NoSuch".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            // (a text nested deeper than the parser's stack follows, and a module that states it as an import)
            "Sample.Deep" => None,
            "Sample.OverDeep" => Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    FOREIGN,
                    crate::span::Handle(0),
                )],
                uses: Vec::new(),
                imports: vec![crate::plugin::BuiltImport {
                    module: "Sample.Deep".into(),
                    at: crate::span::Handle(1).into(),
                }],
                ..BuiltModule::default()
            }),
            _ => return Err(format!("no module `{name}`")),
        };
        Ok(PluginModule {
            built,
            syntax: match name {
                "Sample.Both" | "Sample.Own" => vec!["⟦◌⟧".into()],
                _ => Vec::new(),
            },
            identity: self.identity.clone(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        if at.text() == "rows" {
            // (as many as the rows of `lib.Plain`, a module that the text in hand imports: it goes through that module's table)
            let [zero, suc] = ["zero", "suc"].map(|name| cx.export("Sample.Nat", &nm(name))[0]);
            let rows = (cx.exports("lib.Plain")).map_or(0, |plain| plain.names.iter().count());
            return Ok(count(cx.group(), (zero, suc), rows as u32, at.whole));
        }
        if at.text() == "two" {
            let [zero, suc] = ["zero", "suc"].map(|name| cx.export("Sample.Nat", &nm(name))[0]);
            return Ok(count(cx.group(), (zero, suc), 2, at.whole));
        }
        // (every other bracket stands for `three`, which a stated import of the exporting module declares)
        let three = cx.export("Sample.Arith", &nm("three"));
        match three[..] {
            [three] => Ok(cx.group().global(three, at.whole)),
            _ => Err(Refusal::new(
                at.whole,
                "`Sample.Arith.three` is out of reach",
            )),
        }
    }
    fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        unreachable!("it exports no syntax")
    }
    fn place(
        &self,
        name: &str,
        _: Option<&std::path::Path>,
        at: &crate::session::Placed,
    ) -> Option<(std::path::PathBuf, Span)> {
        let mut asked = self.asked_to_place.borrow_mut();
        asked.push((name.to_string(), at.clone()));
        self.placed.and_then(|placed| placed(name, at))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: crate::plugin::Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        self.fills.set(self.fills.get() + 1);
        if name == "Sample.Parses" {
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let at = place(m.written(0), "two");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(nat.named("ℕ")[0].global, at);
            let body = g.constructor_ref(vec![nat.named("zero")[0].global], at);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let two = (names.name(&nm("two"), at)).map_err(|e| Refusal::new(e.at, e.why))?;
            m.submit(&names, &g.function(two, ty).expect("closes"));
            return Ok(());
        }
        if name == "Sample.Own" {
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Nat.{suc}", "Sample.Own.{syntax ⟦◌⟧}"]),
                ..Default::default()
            };
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let at = place(OWN, "own");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(nat.named("ℕ")[0].global, at);
            let body = m.term(&mut names, &mut g, place(OWN, "suc ⟦two⟧"), &scope)?;
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let own = names.name(&nm("own"), at)?;
            m.submit(&names, &g.function(own, ty)?);
            // (what the module exports so far is to be had by such a line too)
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Own.{own}"]),
                ..Default::default()
            };
            let mut g = m.builder().group(&[], &[]);
            let _read = m.term(&mut names, &mut g, at, &scope)?;
            // (but not by a path, which inside a block would mean something else than in a file)
            let mut g = m.builder().group(&[], &[]);
            let by_a_path = m.term(&mut names, &mut g, place(OWN, "Sample.Own.own"), &scope);
            assert!(by_a_path.is_err_and(|no| no.message.finding().contains("own module")));
            return Ok(());
        }
        if name == "Sample.R" {
            let text = m.written(0);
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let refused = |e: crate::names::NameRefused| Refusal::from(e);
            let mut g = m.builder().group(&[], &[]);
            let at_c = place(text, "c }");
            let at_c = Span::new(at_c.start as usize, at_c.start as usize + 1);
            let c = Var::named(&mut names, &nm("c"), at_c).map_err(refused)?;
            let ty = g.global(nat.named("ℕ")[0].global, at_c);
            g.field_decl(c, ty, None);
            let sort = g.universe(Level::num(0), place(text, "record"));
            let b = names.name(&nm("B"), place(text, "B")).map_err(refused)?;
            let out = m.submit(&names, &g.record(b, Vec::new(), sort).expect("closes"));
            *self.refused.borrow_mut() = (out.reports.first())
                .and_then(|d| d.errors.first())
                .map(|e| e.message.finding());
            return Ok(());
        }
        if name == "Sample.P" {
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let at = place(m.written(0), "c");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(nat.named("ℕ")[0].global, at);
            let body = g.constructor_ref(vec![nat.named("zero")[0].global], at);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let c = (names.name(&nm("c"), at)).map_err(|e| Refusal::new(e.at, e.why))?;
            let out = m.submit(&names, &g.function(c, ty).expect("closes"));
            *self.refused.borrow_mut() = (out.reports.first())
                .and_then(|d| d.errors.first())
                .map(|e| e.message.finding());
            return Ok(());
        }
        if name == "Sample.Opens" {
            // module _ (n : ℕ) where
            //   private l : Ops n;  l = ops n
            //   open l use {◌▷◌, ⌞◌⌟, top, top as its}
            //   c, d, e, f : ℕ, each with the term that the text holds
            use crate::build::{Bind, Lhs};
            use crate::session::entry::{GuestOpen, GuestScope};
            let mut set = |module: &str| {
                std::sync::Arc::clone(m.import(module).expect("stated").as_ref().expect("loaded"))
            };
            let (nat, logic) = (set("Sample.Nat"), set("Sample.Logic"));
            let (nat_ty, record) = (nat.named("ℕ")[0].global, logic.named("Ops")[0].global);
            let refused = |e: crate::names::NameRefused| Refusal::from(e);
            let at = |what: &str| place(OPENS, what);
            let (head, by) = (at("block"), "the filler");
            let item = super::guest_item;
            let mut b = m.builder();
            let n = Var::named(&mut names, &nm("n"), at("n")).map_err(refused)?;
            let mut h = b.module_group(&[]);
            let ty = h.global(nat_ty, at("(n)"));
            let param = Bind::Named {
                name: n,
                kind: crate::ast::BinderKind::Explicit,
                ty,
            };
            let block = h.module_header(vec![param], at("(n)")).expect("a header");
            let mut g = b.group(&[], &[&block]);
            g.set_private();
            let (ty, of) = (g.global(record, head), g.local(n, head));
            let ty = g.app(ty, Argument::Explicit(of), head);
            let (ops, arg) = (
                g.global(logic.named("ops")[0].global, head),
                g.local(n, head),
            );
            let body = g.app(ops, Argument::Explicit(arg), head);
            g.clause(Lhs::Alias, body, Vec::new(), head);
            let l = names.given(&nm("l"), by, head).map_err(refused)?;
            let out = m.submit(&names, &g.function(l, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let l = out.minted[0].1;
            let scope = GuestScope {
                // (`zero as top`: the opened `top` hides it, as a written `open`'s would)
                uses: super::leaves(&["Sample.Nat.{zero, ◌+◌, zero as top}"]),
                locals: vec![(nm("n"), n)],
                opened: vec![GuestOpen {
                    record,
                    value: l,
                    using: vec![
                        item("◌▷◌", None),
                        item("⌞◌⌟", None),
                        item("top", None),
                        item("top", Some("its")),
                    ],
                    at: head,
                }],
                ..Default::default()
            };
            // (until the `open` itself is submitted and found right, no scope opens `l`)
            let mut g = b.group(&[], &[&block]);
            let early = m
                .term(&mut names, &mut g, at("top"), &scope)
                .expect_err("too early");
            assert!(
                early
                    .message
                    .to_string()
                    .contains("submit the `open` first"),
                "{}",
                early.message
            );
            let mut g = b.group(&[], &[&block]);
            let openee = g.global(l, head);
            let first = names.given(&nm("◌▷◌"), by, head).map_err(refused)?;
            let out = m.submit(
                &names,
                &g.open_record(record, openee, &[first.into()])
                    .expect("closes"),
            );
            assert!(out.refused.is_none() && out.reports.is_empty(), "{out:?}");
            // (opened outermost, a field yields to an import, a lent variable, a name of the prelude, a module, a library and a part of an operator)
            let mut outermost = scope.clone();
            outermost.opened_outermost = std::mem::take(&mut outermost.opened);
            outermost.uses.extend(super::leaves(&["Sample.Nat"]));
            let taken = ["n", "refl", "Prim", "Nat", "Sample", "+"];
            let taken = taken.map(|name| item("top", Some(name)));
            outermost.opened_outermost[0].using.extend(taken);
            // (… and an operator, if one of its parts is a name)
            (outermost.opened_outermost[0].using).push(item("◌▷◌", Some("◌n◌")));
            // (a host can ask that beforehand)
            let asked = [
                "n",
                "refl",
                "Nat",
                "Sample",
                "+",
                "◌n◌",
                "its",
                "free",
                "◌≀◌",
            ]
            .map(nm);
            let free = m.mean_nothing(&mut names, at("its"), &outermost, &asked)?;
            assert_eq!(free, asked.map(|it| it == nm("free") || it == nm("◌≀◌")));
            for (name, term, scope) in [
                ("c", "n ▷ n ▷ n", &scope),
                ("d", "zero ▷ n + n", &scope),
                ("e", "⌞ top ⌟", &scope),
                ("f", "its", &scope),
                ("g", "⌞  top ⌟", &outermost),
                ("h", "n + its + Nat.zero + Sample.Nat.zero", &outermost),
            ] {
                let declared = at(&format!("{name} = {{"));
                let declared = Span::new(declared.start as usize, declared.start as usize + 1);
                let mut g = b.group(&[], &[&block]);
                let ty = g.global(nat_ty, declared);
                let body = m.term(&mut names, &mut g, at(term), scope)?;
                g.clause(Lhs::Alias, body, Vec::new(), declared);
                let name = names.name(&nm(name), declared).map_err(refused)?;
                let out = m.submit(&names, &g.function(name, ty).expect("closes"));
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
            return Ok(());
        }
        if name == "Sample.Operators" {
            // module _ (n : ℕ) where
            //   private ◌▷◌ : ℕ → ℕ → ℕ; ◌▷◌ = λ x y. suc x
            //   private ⌞◌⌟ : ℕ → ℕ;     ⌞◌⌟ = λ x. suc x
            //   ⟦result⟧ : ℕ;            ⟦result⟧ = n
            //   c, d, e, h, s : ℕ, each with the term that the text holds
            use crate::build::{Bind, LamBind, Lhs};
            use crate::session::entry::GuestScope;
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let id = |name: &str| nat.named(name)[0].global;
            let refused = |e: crate::names::NameRefused| Refusal::from(e);
            let at = |what: &str| place(OPERATORS, what);
            let (head, by) = (at("block"), "the filler");
            let mut b = m.builder();
            let n = Var::named(&mut names, &nm("n"), at("n")).map_err(refused)?;
            let mut h = b.module_group(&[]);
            let ty = h.global(id("ℕ"), at("(n)"));
            let param = Bind::Named {
                name: n,
                kind: crate::ast::BinderKind::Explicit,
                ty,
            };
            let block = h.module_header(vec![param], at("(n)")).expect("a header");
            // the two operators stand in no text: their names are given
            let mut lent = Vec::new();
            for (operator, places, fixity) in [("◌▷◌", 2, self.fixity), ("⌞◌⌟", 1, None)]
            {
                let mut g = b.group(&[], &[&block]);
                g.set_private();
                let mut domains = Vec::new();
                let mut binds = Vec::new();
                for _ in 0..places {
                    domains.push(Bind::Domain {
                        kind: crate::ast::BinderKind::Explicit,
                        ty: g.global(id("ℕ"), head),
                        marker: head,
                    });
                    binds.push(Var::generated(&mut names, &nm("x"), by, head).map_err(refused)?);
                }
                let cod = g.global(id("ℕ"), head);
                let ty = g.pi(domains, cod, head);
                let (suc, first) = (
                    g.constructor_ref(vec![id("suc")], head),
                    g.local(binds[0], head),
                );
                let body = g.app(suc, Argument::Explicit(first), head);
                let body = g.lam(binds.into_iter().map(LamBind::Name).collect(), body, head);
                g.clause(Lhs::Alias, body, Vec::new(), head);
                let name = names.given(&nm(operator), by, head).map_err(refused)?;
                let out = m.submit(&names, &g.function(name, ty).expect("closes"));
                assert!(out.refused.is_none(), "{:?}", out.refused);
                assert_eq!(out.reports[0].status, Status::Admitted, "{:?}", out.reports);
                lent.push(crate::scope::Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: operator.into(),
                    global: out.minted[0].1,
                    fixity,
                    public: true,
                    unfold: true,
                });
            }
            let scope = GuestScope {
                uses: super::leaves(&["Sample.Nat.{zero, ◌+◌}"]),
                globals: lent,
                locals: vec![(nm("n"), n)],
                ..Default::default()
            };
            // (a given name is exported like a written one, whatever signs it is spelled with)
            let mut g = b.group(&[], &[&block]);
            let (ty, body) = (g.global(id("ℕ"), head), g.local(n, head));
            g.clause(Lhs::Alias, body, Vec::new(), head);
            let result = names.given(&nm("⟦result⟧"), by, head).map_err(refused)?;
            let out = m.submit(&names, &g.function(result, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // for `h` and `s`: `◌▷◌` is lent as `◌+◌`, which the import line brings in too
            let mut hiding = scope.clone();
            hiding.globals[0].spelling = "◌+◌".into();
            for (name, term, scope) in [
                ("c", "n ▷ n ▷ n", &scope),
                ("d", "zero ▷ n + n", &scope),
                ("e", "⌞ n ⌟", &scope),
                ("h", "n + n + n", &hiding),
                ("s", "(◌+ n) zero", &hiding),
            ] {
                let declared = at(&format!("{name} = {{"));
                let declared = Span::new(declared.start as usize, declared.start as usize + 1);
                let mut g = b.group(&[], &[&block]);
                let ty = g.global(id("ℕ"), declared);
                let body = m.term(&mut names, &mut g, at(term), scope)?;
                g.clause(Lhs::Alias, body, Vec::new(), declared);
                let name = names.name(&nm(name), declared).map_err(refused)?;
                let out = m.submit(&names, &g.function(name, ty).expect("closes"));
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
            return Ok(());
        }
        if name == "Sample.Block" {
            // module _ (n : ℕ) where { private a : ℕ; a = n;  b : ℕ; b = suc (a + n) }
            use crate::session::entry::GuestScope;
            let nat = std::sync::Arc::clone(
                m.import("Sample.Nat")
                    .expect("stated")
                    .as_ref()
                    .expect("loaded"),
            );
            let nat_ty = nat.named("ℕ")[0].global;
            let refused = |e: crate::names::NameRefused| Refusal::from(e);
            let at = |what: &str| place(BLOCK, what);
            let b_at = Span::new(at("b = {").start as usize, at("b = {").start as usize + 1);
            let mut b = m.builder();
            let n = Var::named(&mut names, &nm("n"), at("n")).map_err(refused)?;
            let mut h = b.module_group(&[]);
            let ty = h.global(nat_ty, at("(n)"));
            let param = crate::build::Bind::Named {
                name: n,
                kind: crate::ast::BinderKind::Explicit,
                ty,
            };
            let block = h.module_header(vec![param], at("(n)")).expect("a header");
            let mut g = b.group(&[], &[&block]);
            g.set_private();
            let (ty, body) = (g.global(nat_ty, at("a")), g.local(n, at("n;")));
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at("a"));
            let a = names.name(&nm("a"), at("a")).map_err(refused)?;
            let out = m.submit(&names, &g.function(a, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // what the text of `b` sees: two names of an import, the block's parameter, and `a`
            let scope = GuestScope {
                // (`zero as a`: the lent `a` hides it, as a declaration of the block would)
                uses: super::leaves(&["Sample.Nat.{suc, ◌+◌, zero as a}"]),
                globals: vec![crate::scope::Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: "a".into(),
                    global: out.minted[0].1,
                    fixity: None,
                    public: true,
                    unfold: true,
                }],
                locals: vec![(nm("n"), n)],
                ..Default::default()
            };
            let mut g = b.group(&[], &[&block]);
            let ty = g.global(nat_ty, b_at);
            let body = m.term(&mut names, &mut g, at("suc (a + n)"), &scope)?;
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), b_at);
            let b_name = names.name(&nm("b"), b_at).map_err(refused)?;
            let out = m.submit(&names, &g.function(b_name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            return Ok(());
        }
        if name == "Sample.Lends" {
            // lends : ℕ; lends = zero. Both terms are read under two lent lines, and use nothing of the second
            let scope = crate::session::entry::GuestScope {
                uses: super::leaves(&["Sample.Nat.{ℕ, zero}", "Sample.Rec.{R.f}"]),
                ..Default::default()
            };
            let mut g = m.builder().group(&[], &[]);
            let f = (names.name(&nm("lends"), place(LENDS, "lends")))
                .map_err(|e| Refusal::new(e.at, e.why))?;
            let ty = m.term(&mut names, &mut g, place(LENDS, "ℕ"), &scope)?;
            let body = m.term(&mut names, &mut g, place(LENDS, "zero"), &scope)?;
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), names.span(f));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            return Ok(());
        }
        if name == "Sample.Clauses" {
            // each function's type and body are antt, read where they stand
            let scope = crate::session::entry::GuestScope {
                uses: clauses_leaves(),
                ..Default::default()
            };
            for (f, ty, body) in [
                ("three", "ℕ } = { suc (suc", "suc (suc (suc N.zero))"),
                ("bad", "ℕ } = { suc nope", "suc nope"),
            ] {
                let ty = place(CLAUSES, ty);
                let (ty, body) = (
                    Span::new(ty.start as usize, ty.start as usize + "ℕ".len()),
                    place(CLAUSES, body),
                );
                let mut g = m.builder().group(&[], &[]);
                let f = (names.name(&nm(f), place(CLAUSES, f)))
                    .map_err(|e| Refusal::new(e.at, e.why))?;
                let ty = m.term(&mut names, &mut g, ty, &scope)?;
                match m.term(&mut names, &mut g, body, &scope) {
                    Ok(body) => {
                        g.clause(crate::build::Lhs::Alias, body, Vec::new(), names.span(f));
                        m.submit(&names, &g.function(f, ty).expect("closes"));
                    }
                    // (the text's mistake: the function is declared all the same, and rejected)
                    Err(r) => {
                        let declared = crate::session::entry::Declared {
                            name: f,
                            kind: crate::session::entry::DeclaredKind::Def,
                            private: false,
                            fixity: None,
                        };
                        let err = crate::scope::ScopeError {
                            span: r.at,
                            message: r.message,
                            kind: crate::scope::ScopeErrorKind::Scope,
                        };
                        m.submit_refused(&names, &[declared], err);
                    }
                }
            }
            return Ok(());
        }
        // (where the import is not stated: the ids that an earlier module's filling saw)
        if let Some(nat) = m.import("Sample.Nat") {
            *self.nat.borrow_mut() = Some(std::sync::Arc::clone(nat.as_ref().expect("loaded")));
        }
        let nat = self.nat.borrow().clone().expect("seen");
        let id = |name: &str| nat.named(name)[0].global;
        let (at, numeral) = (place(FOREIGN, "two"), place(FOREIGN, "2"));
        let mut g = m.builder().group(&[], &[]);
        let ty = g.global(id("ℕ"), place(FOREIGN, "nat"));
        let body = count(&mut g, (id("zero"), id("suc")), 2, numeral);
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), numeral);
        let two = (names.name(&nm("two"), at)).map_err(|e| Refusal::new(e.at, e.why))?;
        let built = g.function(two, ty).expect("closes");
        let out = m.submit(&names, &built);
        *self.refused.borrow_mut() = out.refused.map(|e| e.message.finding());
        Ok(())
    }
}

/// A file imports what such a module declares as it imports from any module. The module is reported
/// with its text, it is cached, and where it is loaded from the cache the plug-in fills nothing.
#[test]
fn a_plugin_fills_a_module_with_groups() {
    let dir = CacheDir::new("built");
    let src = "from Sample.Built use two\nfrom Sample.Nat use ℕ, suc\n\nabbrev pub three : ℕ\nthree = suc two\n";
    for loaded in [false, true] {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler::default());
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            let files = Map::from_iter([("Lib".to_string(), src.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            assert_eq!(
                super::computes_to(&c, "Lib", "three").expect("a value"),
                numeral(3)
            );
            let built = c.module("Sample.Built").expect("Sample.Built");
            assert_eq!(&*built.src, FOREIGN);
            assert_eq!(
                matches!(built.origin, ModuleOrigin::Artifact { .. }),
                loaded,
                "{:?}",
                built.origin
            );
            assert_eq!(filler.fills.get(), u32::from(!loaded));
            if !loaded {
                let two = &built.decls[0];
                assert_eq!((two.name.as_str(), two.status), ("two", Status::Admitted));
                assert_eq!(two.span.text(FOREIGN), "two");
            }
        });
    }
}

/// A table that is handed to a plug-in counts whole. `lib.User`'s bracket has the plug-in go through the rows of `lib.Plain`, which `lib.User`
/// imports and of which its text names nothing. `lib.Plain` is no module of the plug-in's: of such a one every question counts as
/// going through it anyway. When `lib.Plain` gains rows that no text names, `lib.User` is read again, and the bracket's value moves.
/// (The second run is the control: with nothing changed `lib.User`'s cached file is taken.)
#[test]
fn a_table_that_a_use_of_syntax_hands_to_the_plugin_counts_whole() {
    let dir = CacheDir::new("handed-over");
    let user = "from Sample.Both use syntax ⟦◌⟧\nuse lib.Plain\nfrom Sample.Nat use ℕ\n\nabbrev pub r : ℕ\nr = ⟦rows⟧\n";
    let (plain, more) = (
        "pub data P : Type 0 where\n  p : P\n",
        "\npub data E : Type 0 where\n  e : E\n",
    );
    let runs = ["", "", more].map(|more| {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let plugins =
                Plugins::new(vec![Arc::new(Filler::default()) as Arc<dyn Plugin>]).expect("one");
            let files = Map::from_iter([
                ("lib.User".to_string(), user.to_string()),
                ("lib.Plain".to_string(), format!("{plain}{more}")),
            ]);
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["lib.User".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            let user = c.module("lib.User").expect("lib.User");
            (
                super::computes_to(&c, "lib.User", "r").expect("a value"),
                matches!(user.origin, ModuleOrigin::Artifact { .. }),
            )
        })
    });
    // (`P` and `p`; then `E` and `e` too)
    let want = [(numeral(2), false), (numeral(2), true), (numeral(4), false)];
    assert_eq!(runs, want);
}

/// A module that a plug-in fills is held to the member that a LENT import line alone names. `Sample.Lends` reads its terms under the line
/// `Sample.Rec using (R.f)`, and neither term uses `f`. A field is no row of `Sample.Rec`'s table, and no group read it. With the field
/// gone the line is refused, so the module's cached file must not be taken. (The second run is the control: with nothing
/// changed the file is taken.)
#[test]
fn a_filled_module_is_held_to_the_member_that_a_lent_line_alone_names() {
    let dir = CacheDir::new("built-lends");
    let src = "from Sample.Lends use lends\nfrom Sample.Nat use ℕ\n\nabbrev pub l : ℕ\nl = lends\n";
    let runs = [false, false, true].map(|field_gone| {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler::default());
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            let rec = match field_gone {
                true => REC.replace("  pub f : ℕ\n", ""),
                false => REC.to_string(),
            };
            let files = [("Lib", src.to_string()), ("Sample.Rec", rec)];
            let files = Map::from_iter(files.map(|(name, text)| (name.to_string(), text)));
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            let lends = c.module("Sample.Lends").expect("Sample.Lends");
            (
                c.accepted(),
                matches!(lends.origin, ModuleOrigin::Artifact { .. }),
            )
        })
    });
    assert_eq!(runs, [(true, false), (true, true), (false, false)]);
}

/// The antt in a foreign text is read where it stands: a `use` tree by [`use_tree_at`], a term
/// by [`Filling::term`]. So what is wrong in it is reported at its own place in that text.
///
/// [`use_tree_at`]: crate::plugin::use_tree_at
/// [`Filling::term`]: crate::plugin::Filling::term
#[test]
fn a_filled_module_reads_the_antt_in_its_text_where_it_stands() {
    // (the syntax that a leaf brings is placed at the module's path and at its new name)
    let marked = "Sample.Arith.{syntax ⟦◌⟧ as ⟪◌⟫, syntax}";
    let (at, stack) = (
        Span::new(0, marked.len()),
        antt_terms::StackBudget::UNLIMITED,
    );
    let scope = crate::session::entry::GuestScope {
        uses: crate::plugin::use_tree_at(marked, at, stack).expect("reads"),
        ..Default::default()
    };
    let [brought] = &scope.syntax()[..] else {
        panic!("one item is marked")
    };
    assert_eq!(
        (brought.module_at.text(marked), brought.item.text(marked)),
        ("Sample.Arith", "⟪◌⟫")
    );
    antt_terms::with_large_stack(move |stack| {
        let plugins =
            Plugins::new(vec![Arc::new(Filler::default()) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let src =
            "from Sample.Clauses use three\nfrom Sample.Nat use ℕ\n\nabbrev pub x : ℕ\nx = three\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        assert_eq!(c.normal_form("x").expect("a value"), numeral(3));
        let m = c
            .modules
            .iter()
            .find(|m| m.name == "Sample.Clauses")
            .expect("reported");
        let bad = m.decls.iter().find(|d| d.name == "bad").expect("bad");
        assert_eq!(bad.status, Status::Rejected);
        assert_eq!(bad.errors[0].span.text(CLAUSES), "nope");
        assert!(
            bad.errors[0].message.finding().contains("not in scope"),
            "{}",
            bad.errors[0].message.finding()
        );
        assert!(!c.accepted());
    });
}

/// A filled module has blocks with parameters, as a front end's own module has. A definition of the
/// block that is lent to a term's text as a global stands there for the definition at the block's own
/// parameters, as a written use inside the block does, and hides an import of the same spelling.
/// Outside, the block's parameters are arguments, and what is private is not exported.
#[test]
fn a_filled_module_has_blocks() {
    antt_terms::with_large_stack(move |stack| {
        let plugins =
            Plugins::new(vec![Arc::new(Filler::default()) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let src = "from Sample.Block use b\nfrom Sample.Nat use ℕ, suc, zero\n\nabbrev pub x : ℕ\nx = b (suc zero)\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        assert!(c.accepted(), "{:?} {:?}", c.stopped, c.modules);
        // suc (1 + 1); the header brings both constructors
        assert_eq!(
            c.normal_form("x").expect("a value"),
            numeral_as(3, "suc", "zero")
        );
        let opts = CheckOptions::on(stack);
        let hidden = check_with(
            "pub from Sample.Block use a\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            opts,
        );
        assert!(
            hidden
                .stopped
                .is_some_and(|e| e.message.finding().contains("`a`"))
        );
    });
}

/// An operator that a block declares under a given name, lent to a term's text as a global, is read
/// there with the fixity that it is lent with, and stands for the operator at the block's own
/// parameters. Lent under the spelling of an imported operator it hides that one, in a section too.
/// Several given names may stand at one place, and one that is not private is exported under its
/// spelling.
#[test]
fn a_filled_module_lends_its_operators_with_their_fixities() {
    use crate::ast::Fixity;
    use crate::cst::Assoc;
    // x ▷ y = suc x, at n = 2:
    //   infixr 5: n ▷ (n ▷ n) = 3, zero ▷ (n + n) = 1;   infixl 7: (n ▷ n) ▷ n = 4, (zero ▷ n) + n = 3
    for (assoc, level, c_is, d_is) in [(Assoc::Right, 5, 3, 1), (Assoc::Left, 7, 4, 3)] {
        antt_terms::with_large_stack(move |stack| {
            let filler = Filler {
                fixity: Some(Fixity { assoc, level }),
                ..Default::default()
            };
            let plugins = Plugins::new(vec![Arc::new(filler) as Arc<dyn Plugin>]).expect("one");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let opts = CheckOptions::on(stack);
            let src = "from Sample.Operators use c, d, e, h, s, ⟦result⟧\nfrom Sample.Nat use ℕ, suc, zero\n\nabbrev pub two : ℕ\ntwo = suc (suc zero)\n\nabbrev pub x : ℕ\nx = c two\n\nabbrev pub y : ℕ\ny = d two\n\nabbrev pub z : ℕ\nz = e two\n\nabbrev pub w : ℕ\nw = ⟦result⟧ two\n\nabbrev pub u : ℕ\nu = h two\n\nabbrev pub v : ℕ\nv = s two\n";
            let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
            assert!(c.accepted(), "{:?} {:?}", c.stopped, c.modules);
            let value = |name: &str| c.normal_form(name).expect("a value");
            // (the header brings both constructors)
            let numeral = |n| numeral_as(n, "suc", "zero");
            assert_eq!(value("x"), numeral(c_is), "{assoc:?} {level}");
            assert_eq!(value("y"), numeral(d_is), "{assoc:?} {level}");
            assert_eq!(value("z"), numeral(3));
            assert_eq!(value("w"), numeral(2));
            // `n + n + n` is read as `c` is, and is not 6; `(◌+ n) zero` is zero ▷ n, and not 2
            assert_eq!(value("u"), numeral(c_is), "{assoc:?} {level}");
            assert_eq!(value("v"), numeral(1));
        });
    }
}

/// A filled module exports syntax like one that is a text. What a use of the syntax may cite is what
/// the module's stated imports declare, whether the module is elaborated or loaded from the cache.
#[test]
fn a_filled_module_exports_syntax() {
    let dir = CacheDir::new("built-syntax");
    for loaded in [false, true] {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler::default());
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            // (no file here imports `Sample.Arith`, which the bracket cites)
            let lib = "from Sample.Both use syntax ⟦◌⟧, two\nfrom Sample.Nat use ℕ, suc\n\nabbrev pub x : ℕ\nx = suc ⟦whatever⟧\n\nabbrev pub y : ℕ\ny = suc two\n\nabbrev pub w : ℕ\nw = ⟦two⟧\n";
            let files = Map::from_iter([("Lib".to_string(), lib.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            assert_eq!(
                super::computes_to(&c, "Lib", "x").expect("a value"),
                numeral(4)
            );
            assert_eq!(
                super::computes_to(&c, "Lib", "y").expect("a value"),
                numeral(3)
            );
            // (made by the function that made `two`'s body when the module was filled)
            assert_eq!(
                super::computes_to(&c, "Lib", "w").expect("a value"),
                numeral(2)
            );
            assert_eq!(filler.fills.get(), u32::from(!loaded));
        });
    }
    // a file over the cached module: its bracket is built in this run
    let dir = dir.0.clone();
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions {
            cache: Some(Cache { dir, threads: 0 }),
            ..CheckOptions::on(stack)
        };
        let src = "from Sample.Both use syntax ⟦◌⟧\nfrom Sample.Nat use ℕ, suc\n\nabbrev pub z : ℕ\nz = suc (suc ⟦again⟧)\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        assert!(c.accepted(), "{:?} {:?}", c.stopped, c.decls);
        // (a file's normal form: its header brings `suc`, and not `zero`)
        assert_eq!(
            c.normal_form("z").expect("a value"),
            numeral_as(5, "suc", "Sample.Nat.zero")
        );
        assert_eq!(filler.fills.get(), 0);
    });
}

/// A filled module lends its own syntax to the terms of its own text: a leaf given with such a
/// term may name the module itself, and finds there its syntax and what it exports so far. (The `?`s in the filler's code for this module are
/// the conversions of a refused name and of a misuse into a [`Refusal`].)
#[test]
fn a_filled_module_uses_its_own_syntax_in_its_own_text() {
    antt_terms::with_large_stack(move |stack| {
        let plugins =
            Plugins::new(vec![Arc::new(Filler::default()) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let src = "from Sample.Own use own\nfrom Sample.Nat use ℕ\n\nabbrev pub x : ℕ\nx = own\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        assert!(c.accepted(), "{:?} {:?}", c.stopped, c.modules);
        assert_eq!(c.normal_form("x").expect("a value"), numeral(3));
    });
}

/// A lent GLOBAL that is spelled like a part of an operator in scope is taken, as a text's own declaration
/// of that spelling is. In parentheses the word is what was lent; bare, it could be either, and is refused.
#[test]
fn a_lent_global_may_be_spelled_like_a_part_of_an_operator() {
    let src = "{ (+) } { zero + zero }";
    as_a_host(src, move |h| {
        let nat = std::sync::Arc::clone(
            h.entry
                .import("Sample.Nat")
                .expect("opened")
                .as_ref()
                .expect("loaded"),
        );
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat.{◌+◌, zero}"]),
            globals: vec![crate::scope::Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: "+".into(),
                global: nat.named("suc")[0].global,
                fixity: None,
                public: true,
                unfold: true,
            }],
            ..Default::default()
        };
        for (term, taken) in [("(+)", true), ("zero + zero", false)] {
            let mut g = h.builder.group(&[], &[]);
            let read = h.entry.term(&mut h.names, &mut g, place(src, term), &scope);
            assert_eq!(read.is_ok(), taken, "{term}");
        }
    });
}

/// What a plug-in meets as one kind of refusal it can hand on as another, the kind kept: antt's own
/// refusal of a term for depth stays a resource limit on its way into a report.
#[test]
fn refusals_convert_and_keep_their_kind() {
    use crate::scope::{ScopeError, ScopeErrorKind};
    let at = Span::new(1, 2);
    let limit = ScopeError {
        span: at,
        message: "too deep".into(),
        kind: ScopeErrorKind::ResourceLimit,
    };
    assert_eq!(ScopeError::from(Refusal::from(limit.clone())), limit);
    let refused = crate::names::NameRefused {
        at,
        why: Box::new(crate::names::WhyNoName::Empty),
    };
    assert_eq!(
        Refusal::from(refused),
        Refusal::new(at, "a name cannot be empty")
    );
    // (a constructor with no candidates: the builder refuses the shape, and the closer says so)
    let mut b = crate::build::Builder::alone(antt_terms::StackBudget::UNLIMITED);
    let mut names = crate::names::NameTable::unbranded("f");
    let mut g = b.group(&[], &[]);
    let (ty, body) = (
        g.universe(Level::num(0), Span::new(0, 1)),
        g.constructor_ref(Vec::new(), Span::new(0, 1)),
    );
    g.clause(crate::build::Lhs::Alias, body, Vec::new(), Span::new(0, 1));
    let f = names.name(&nm("f"), Span::new(0, 1)).expect("a name");
    let misuse = g.function(f, ty).expect_err("misused");
    let as_error = ScopeError::from(Refusal::from(misuse.clone()));
    assert_eq!(
        (as_error.span, as_error.message.finding(), as_error.kind),
        (misuse.at, misuse.to_string(), ScopeErrorKind::Scope)
    );
}

/// A dotted name whose first segments are no module that is brought in is told so, and not that
/// something of the text's own hides a module: in a file, and in a host's term.
#[test]
fn a_module_that_is_not_imported_is_not_said_to_be_hidden() {
    let c = run("from Sample.Nat use ℕ\n\nabbrev pub x : ℕ\nx = Sample.Gone.zero\n");
    let said = &the_error(&c, "x").message.finding();
    assert!(
        said.contains("no module, record or data type `Sample.Gone` is in scope"),
        "{said}"
    );
    let src = "use Sample.Nat; { Sample.Gone.zero }";
    let refusal = as_a_host(src, move |h| {
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["Sample.Nat"]),
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        (h.entry)
            .term(&mut h.names, &mut g, place(src, "Sample.Gone.zero"), &scope)
            .expect_err("refused")
    });
    let said = refusal.message.to_string();
    assert!(
        said.contains("no module, record or data type `Sample.Gone` is in scope"),
        "{said}"
    );
}

/// A data type that a host lends under the name that a leaf gives a module hides that name. The refusal states the module's name as a text writes it.
#[test]
fn a_type_that_a_host_lends_is_said_to_hide_a_modules_name() {
    let src = "{ «package».nosuch.y }";
    let refusal = as_a_host_over(&[("package.K", "")], src, move |h| {
        let of_nat = h.entry.imports()[0].1.as_ref().expect("Sample.Nat");
        let scope = crate::session::entry::GuestScope {
            uses: super::leaves(&["«package».K as «package»"]),
            globals: vec![crate::scope::Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: "package".into(),
                global: of_nat.named("ℕ")[0].global,
                fixity: None,
                public: true,
                unfold: true,
            }],
            ..Default::default()
        };
        let mut g = h.builder.group(&[], &[]);
        let term = place(src, "«package».nosuch.y");
        (h.entry)
            .term(&mut h.names, &mut g, term, &scope)
            .expect_err("refused")
    });
    assert_eq!(
        refusal.message.to_string(),
        "`«package».nosuch.y`: this file's own `«package»` hides the module name `«package»`; rename it, or bring the module in under another name (`use … as …`)"
    );
}

/// Syntax of a module for which the session has no plug-in is refused at its `use` line. So its use finds none only by a fault of antt's own: here, a table that is handed over under the name of
/// a plug-in's module and says that it is another module's. The internal error states that module's name as a text writes it.
#[test]
fn syntax_whose_table_names_a_module_with_no_plug_in_is_an_internal_error() {
    use crate::scope::{Available, FileId, GlobalTable, ModuleExports, ScopeErrorKind, Scoper};
    let src = "from Sample.S use syntax ⟦◌⟧\n\nx : Type 1\nx = ⟦a⟧\n";
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (toks, cst) = crate::parse_file(src, stack).expect("parses");
    let table = ModuleExports {
        taken_at: Default::default(),
        block_in: 0,
        takes: Default::default(),
        module: "package.K".into(),
        whole: false,
        file: FileId(1),
        names: Default::default(),
        modules: Default::default(),
        hidden: Default::default(),
        sealed: Default::default(),
        namespaces: Default::default(),
        beside_a_child: Vec::new(),
        syntax: vec!["⟦◌⟧".into()],
        identity: String::new(),
        reach: Default::default(),
    };
    let mut available = Available::default();
    available.insert("Sample.S".into(), Ok(std::sync::Arc::new(table)));
    let plugins = Plugins::new(vec![Arc::new(Toy::new(1)) as Arc<dyn Plugin>]).expect("one toy");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
        .with_modules(std::sync::Arc::new(available))
        .with_plugins(plugins);
    let mut session = super::scope::FakeSession { file: FileId(0) };
    let e = match s.file(&cst.file, &mut session) {
        Err(e) => e,
        Ok(_) => s.errors[0].clone(),
    };
    assert_eq!(
        (e.kind, e.message.finding().as_str()),
        (
            ScopeErrorKind::Internal,
            "internal error: module `«package».K` exports syntax and the session has no plug-in for it. This is a bug in antt, not in this file. Please report it, with the file"
        )
    );
}

/// The modules that a front end makes of one source file are cached and loaded each by itself. None is reported with a path: where what was
/// written of it lies is the plug-in's to say ([`Plugin::place`]).
#[test]
fn filled_modules_of_one_file_are_cached_each_by_itself() {
    let dir = CacheDir::new("built-one-file");
    for loaded in [false, true] {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler::default());
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            let lib = "from Sample.Built use two\nfrom Sample.Block use b\nfrom Sample.Nat use ℕ\n\nabbrev pub x : ℕ\nx = b two\n";
            let files = Map::from_iter([("Lib".to_string(), lib.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            // suc (2 + 2)
            assert_eq!(
                super::computes_to(&c, "Lib", "x").expect("a value"),
                numeral(5)
            );
            assert_eq!(filler.fills.get(), if loaded { 0 } else { 2 });
            for module in ["Sample.Built", "Sample.Block"] {
                let m = c.module(module).expect("reported");
                assert_eq!(m.path, None, "{module}");
                assert_eq!(
                    matches!(m.origin, ModuleOrigin::Artifact { .. }),
                    loaded,
                    "{module}: {:?}",
                    m.origin
                );
            }
        });
    }
}

/// A record value can be open around a term that antt reads for a front end, as after a written `open`.
/// Each name stands for the field projected from the value, is read with the fixity that the record
/// declares for the field, and hides an import of the same spelling. The value is a definition, at
/// the block's own parameters, whose `open` the front end has submitted before.
#[test]
fn a_record_value_is_open_around_a_term_of_a_filled_module() {
    antt_terms::with_large_stack(move |stack| {
        let plugins =
            Plugins::new(vec![Arc::new(Filler::default()) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let src = "from Sample.Opens use c, d, e, f, g, h\nfrom Sample.Nat use ℕ, suc, zero\n\nabbrev pub two : ℕ\ntwo = suc (suc zero)\n\nabbrev pub x : ℕ\nx = c two\n\nabbrev pub y : ℕ\ny = d two\n\nabbrev pub z : ℕ\nz = e two\n\nabbrev pub w : ℕ\nw = f two\n\nabbrev pub u : ℕ\nu = g two\n\nabbrev pub v : ℕ\nv = h two\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        assert!(c.accepted(), "{:?} {:?}", c.stopped, c.modules);
        let value = |name: &str| c.normal_form(name).expect("a value");
        // (the header brings both constructors)
        let numeral = |n| numeral_as(n, "suc", "zero");
        // infixr 5, from the record: n ▷ (n ▷ n) = 3, and zero ▷ (n + n) = 1
        assert_eq!((value("x"), value("y")), (numeral(3), numeral(1)));
        // ⌞ top ⌟ = suc n: the field, and not the `zero` that is imported as `top`
        assert_eq!(value("z"), numeral(3));
        // (a field under another name)
        assert_eq!(value("w"), numeral(2));
        // opened outermost: `top` is the import, and `its` is the field still
        assert_eq!((value("u"), value("v")), (numeral(1), numeral(4)));
    });
}

/// What a front end's scope lends or opens amiss is refused as the front end's fault, at the term or
/// at the place that the scope gives for the `open`.
#[test]
fn what_a_scope_lends_or_opens_amiss_is_refused() {
    use crate::session::entry::{Entry, GuestItem, GuestOpen, GuestScope, ImportLine};
    const SRC: &str = "here { zero }";
    /// What a case may use: `Sample.Nat`'s and `Sample.Pair`'s export sets.
    type Sets<'s> = (
        &'s crate::scope::ModuleExports,
        &'s crate::scope::ModuleExports,
    );
    type Amiss =
        fn(Sets<'_>, &mut crate::names::NameTable<'static, 'static>) -> GuestScope<'static>;
    fn lend(
        set: &crate::scope::ModuleExports,
        name: &str,
        spelling: &str,
        level: Option<u32>,
    ) -> crate::scope::Import {
        crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: spelling.into(),
            global: set.named(name)[0].global,
            fixity: level.map(|level| crate::ast::Fixity {
                assoc: crate::cst::Assoc::Left,
                level,
            }),
            public: true,
            unfold: true,
        }
    }
    /// `open both use items`, which the test submits, or of another record or value.
    fn open(
        record: crate::ast::GlobalId,
        value: crate::ast::GlobalId,
        using: Vec<GuestItem>,
    ) -> GuestScope<'static> {
        GuestScope {
            opened: vec![GuestOpen {
                record,
                value,
                using,
                at: Span::new(0, 4),
            }],
            ..Default::default()
        }
    }
    use super::guest_item as item;
    fn id(set: &crate::scope::ModuleExports, name: &str) -> crate::ast::GlobalId {
        set.named(name)[0].global
    }
    // (each: what is amiss; words of the refusal; the text at its place; its matter as the report writes it, EVERY FIELD, where the refusal is a finding)
    let cases: [(Amiss, &str, &str, Option<&str>); 22] = [
        // (a global that the session's table has not)
        (
            |(nat, _), _| GuestScope {
                globals: vec![crate::scope::Import {
                    global: crate::ast::GlobalId(1_000_000),
                    ..lend(nat, "zero", "z", None)
                }],
                ..Default::default()
            },
            "the global lent as `z` is no row of the session's table",
            "zero",
            Some(r#"{"code":"lent-global-is-no-row","under":{"spelled":"z"}}"#),
        ),
        // (a name that a text must escape is stated so, in the words and in the datum)
        (
            |(nat, _), _| GuestScope {
                globals: vec![lend(nat, "ℕ", "in", None), lend(nat, "◌+◌", "in", None)],
                ..Default::default()
            },
            "two things are lent as `«in»`",
            "zero",
            Some(r#"{"code":"two-things-lent-under-one-name","under":{"spelled":"«in»"}}"#),
        ),
        // (a row is lent under a name's canonical spelling, which `Import::lent` makes: `count◌0` is none)
        (
            |(nat, _), _| GuestScope {
                globals: vec![lend(nat, "zero", "count◌0", None)],
                ..Default::default()
            },
            "under the string `count◌0`, which is no name's canonical spelling",
            "zero",
            Some(r#"{"code":"lent-under-no-canonical-spelling","given":{"spelled":"count◌0"}}"#),
        ),
        // (a leaf has a path of at least one name)
        (
            |_, _| {
                let mut uses = leaves_at("Sample.Nat.{zero}", Span::new(0, 4));
                uses[0].path.clear();
                GuestScope {
                    uses,
                    ..Default::default()
                }
            },
            "has a path of no names",
            "here",
            None,
        ),
        // (a field is one name)
        (
            |(_, pair), _| {
                open(
                    id(pair, "Pair"),
                    id(pair, "both"),
                    vec![item("first.second", None)],
                )
            },
            "opens `first.second`, and a field is one name",
            "here",
            Some(r#"{"code":"opened-field-is-a-path","given":{"spelled":"first.second"}}"#),
        ),
        // (a variable that is lent is no name part of an operator in scope, as a binder that a text writes is
        // not: said to the text's author, at the variable's own place)
        (
            |_, names| GuestScope {
                uses: super::leaves(&["Sample.Nat.{◌+◌}"]),
                locals: vec![(
                    nm("+"),
                    Var::generated(names, &nm("x"), "the host", Span::new(0, 4)).expect("a name"),
                )],
                ..Default::default()
            },
            "`+` is a variable in scope here, and it is also a name part of the operator `◌+◌`, which is in scope here too",
            "here",
            Some(
                r#"{"code":"lent-variable-is-a-name-part","operator":{"spelled":"◌+◌"},"variable":{"spelled":"+"}}"#,
            ),
        ),
        // (at the term, if the variable has no place)
        (
            |_, names| GuestScope {
                uses: super::leaves(&["Sample.Nat.{◌+◌}"]),
                locals: vec![(
                    nm("+"),
                    Var::generated(names, &nm("x"), "the host", Span::default()).expect("a name"),
                )],
                ..Default::default()
            },
            "`+` is a variable in scope here, and it is also a name part of the operator `◌+◌`",
            "zero",
            Some(
                r#"{"code":"lent-variable-is-a-name-part","operator":{"spelled":"◌+◌"},"variable":{"spelled":"+"}}"#,
            ),
        ),
        // (a field's name and its rename are refused where the host's text writes them, if the item says where)
        (
            |(_, pair), _| {
                let third = GuestItem {
                    name_at: Some(place(SRC, "{")),
                    ..item("third", None)
                };
                open(id(pair, "Pair"), id(pair, "both"), vec![third])
            },
            "record `Pair` has no field `third`",
            "{",
            Some(
                r#"{"code":"record-has-no-field-that-a-host-opens","field":{"spelled":"third"},"record":{"module":"Sample.Pair","spelled":"Pair","whole":"Sample.Pair.Pair"}}"#,
            ),
        ),
        // (a rename that would hide a variable is refused where the host's text writes the rename)
        (
            |(_, pair), names| {
                let hidden = GuestItem {
                    name_at: Some(place(SRC, "{")),
                    rename_at: Some(place(SRC, "}")),
                    ..item("first", Some("v"))
                };
                GuestScope {
                    locals: vec![(
                        nm("v"),
                        Var::generated(names, &nm("x"), "the host", Span::new(0, 4))
                            .expect("a name"),
                    )],
                    ..open(id(pair, "Pair"), id(pair, "both"), vec![hidden])
                }
            },
            "`v` is a variable that the front end's scope lends",
            "}",
            Some(r#"{"code":"opened-name-is-a-lent-variable","name":{"spelled":"v"}}"#),
        ),
        (
            |(nat, _), _| GuestScope {
                globals: vec![lend(nat, "ℕ", "x", None), lend(nat, "◌+◌", "x", None)],
                ..Default::default()
            },
            "two things are lent as `x`",
            "zero",
            Some(r#"{"code":"two-things-lent-under-one-name","under":{"spelled":"x"}}"#),
        ),
        (
            |(nat, _), _| {
                let mut at_a_level = lend(nat, "ℕ", "y", None);
                let level = antt_terms::level::Level::constant(1);
                at_a_level.passes = crate::ast::Passes::new(vec![Some(level)]);
                GuestScope {
                    globals: vec![lend(nat, "ℕ", "y", None), at_a_level],
                    ..Default::default()
                }
            },
            "two things are lent as `y`",
            "zero",
            Some(r#"{"code":"two-things-lent-under-one-name","under":{"spelled":"y"}}"#),
        ),
        (
            |(nat, _), _| GuestScope {
                globals: vec![lend(nat, "zero", "c", None), lend(nat, "suc", "c", None)],
                ..Default::default()
            },
            "two constructors of `ℕ` are lent as `c`",
            "zero",
            Some(
                r#"{"code":"two-constructors-of-one-type-lent","data_type":{"module":"Sample.Nat","spelled":"ℕ","whole":"Sample.Nat.ℕ"},"under":{"spelled":"c"}}"#,
            ),
        ),
        (
            |(nat, _), _| GuestScope {
                globals: vec![
                    lend(nat, "◌+◌", "◌⊕◌", Some(5)),
                    lend(nat, "◌+◌", "◌⊕◌", Some(6)),
                ],
                ..Default::default()
            },
            "`◌⊕◌` is lent with two fixities",
            "zero",
            Some(
                r#"{"code":"lent-with-two-fixities","first":{"assoc":{"form":"left"},"level":5},"name":{"spelled":"◌⊕◌"},"then":{"assoc":{"form":"left"},"level":6}}"#,
            ),
        ),
        // (none beside one)
        (
            |(nat, _), _| GuestScope {
                globals: vec![
                    lend(nat, "◌+◌", "◌⊕◌", None),
                    lend(nat, "◌+◌", "◌⊕◌", Some(6)),
                ],
                ..Default::default()
            },
            "`◌⊕◌` is lent with two fixities",
            "zero",
            Some(
                r#"{"code":"lent-with-two-fixities","first":null,"name":{"spelled":"◌⊕◌"},"then":{"assoc":{"form":"left"},"level":6}}"#,
            ),
        ),
        // (one beside none)
        (
            |(nat, _), _| GuestScope {
                globals: vec![
                    lend(nat, "◌+◌", "◌⊕◌", Some(6)),
                    lend(nat, "◌+◌", "◌⊕◌", None),
                ],
                ..Default::default()
            },
            "`◌⊕◌` is lent with two fixities",
            "zero",
            Some(
                r#"{"code":"lent-with-two-fixities","first":{"assoc":{"form":"left"},"level":6},"name":{"spelled":"◌⊕◌"},"then":null}"#,
            ),
        ),
        // (a variable that is lent would hide the opened name)
        (
            |(_, pair), names| GuestScope {
                locals: vec![(
                    nm("first"),
                    Var::generated(names, &nm("x"), "the host", Span::new(0, 4)).expect("a name"),
                )],
                ..open(
                    id(pair, "Pair"),
                    id(pair, "both"),
                    vec![item("first", None)],
                )
            },
            "`first` is a variable that the front end's scope lends",
            "here",
            Some(r#"{"code":"opened-name-is-a-lent-variable","name":{"spelled":"first"}}"#),
        ),
        // (an `open` whose place is no range of the text is refused at the term)
        (
            |(_, pair), _| {
                let third = vec![item("third", None)];
                let mut scope = open(id(pair, "Pair"), id(pair, "both"), third);
                scope.opened[0].at = Span::new(90, 99);
                scope
            },
            "record `Pair` has no field `third`",
            "zero",
            Some(
                r#"{"code":"record-has-no-field-that-a-host-opens","field":{"spelled":"third"},"record":{"module":"Sample.Pair","spelled":"Pair","whole":"Sample.Pair.Pair"}}"#,
            ),
        ),
        // (another record: no such `open` was submitted. Another value: its `open` was found wrong)
        (
            |(nat, pair), _| open(id(nat, "ℕ"), id(pair, "both"), Vec::new()),
            "submit the `open` first",
            "here",
            Some(r#"{"code":"scope-opens-what-no-open-has-shown"}"#),
        ),
        (
            |(nat, pair), _| open(id(pair, "Pair"), id(nat, "◌+◌"), Vec::new()),
            "submit the `open` first",
            "here",
            Some(r#"{"code":"scope-opens-what-no-open-has-shown"}"#),
        ),
        (
            |(_, pair), _| {
                open(
                    id(pair, "Pair"),
                    id(pair, "both"),
                    vec![item("third", None)],
                )
            },
            "record `Pair` has no field `third`",
            "here",
            Some(
                r#"{"code":"record-has-no-field-that-a-host-opens","field":{"spelled":"third"},"record":{"module":"Sample.Pair","spelled":"Pair","whole":"Sample.Pair.Pair"}}"#,
            ),
        ),
        (
            |(_, pair), _| {
                let twice = vec![item("first", None), item("second", Some("first"))];
                open(id(pair, "Pair"), id(pair, "both"), twice)
            },
            "the front end's scope both opens and lends `first`, or opens it twice",
            "here",
            Some(r#"{"code":"opened-and-lent","name":{"spelled":"first"}}"#),
        ),
        (
            |(nat, pair), _| GuestScope {
                globals: vec![lend(nat, "zero", "first", None)],
                ..open(
                    id(pair, "Pair"),
                    id(pair, "both"),
                    vec![item("first", None)],
                )
            },
            "the front end's scope both opens and lends `first`, or opens it twice",
            "here",
            Some(r#"{"code":"opened-and-lent","name":{"spelled":"first"}}"#),
        ),
    ];
    for (scope, said, at, matter) in cases {
        let r = antt_terms::with_large_stack(move |stack| {
            let mut resolve =
                WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
            let lines = ["Sample.Nat", "Sample.Pair"].map(|module| ImportLine {
                module: module.to_string(),
                at: Span::default(),
            });
            let opts = CheckOptions::on(stack);
            let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
            let mut names = crate::names::NameTable::unbranded(SRC);
            let set =
                |k: usize| std::sync::Arc::clone(entry.imports()[k].1.as_ref().expect("loaded"));
            let (nat, pair) = (set(0), set(1));
            let mut b = entry.builder();
            // open both use {first}
            let here = place(SRC, "here");
            let mut g = b.group(&[], &[]);
            let openee = g.global(id(&pair, "both"), here);
            let first = names.given(&nm("first"), "the host", here).expect("a name");
            let opened = g
                .open_record(id(&pair, "Pair"), openee, &[first.into()])
                .expect("closes");
            let out = entry.submit(&names, &opened);
            assert!(out.refused.is_none() && out.reports.is_empty(), "{out:?}");
            // open ◌+◌ use {first}: submitted too, and found wrong, so it opens nothing
            let mut g = b.group(&[], &[]);
            let openee = g.global(id(&nat, "◌+◌"), here);
            let first = names.given(&nm("first"), "the host", here).expect("a name");
            let wrong = g
                .open_record(id(&pair, "Pair"), openee, &[first.into()])
                .expect("closes");
            let out = entry.submit(&names, &wrong);
            assert_eq!(out.reports[0].status, Status::Rejected, "{out:?}");
            let scope = scope((&nat, &pair), &mut names);
            let mut g = b.group(&[], &[]);
            (entry.term(&mut names, &mut g, place(SRC, "zero"), &scope)).expect_err("refused")
        });
        assert!(
            r.message.to_string().contains(said),
            "{said}: {}",
            r.message
        );
        // (what is no name is refused in the words for names; and the operator may have come by an import
        // that the text's author wrote)
        let whose = said.starts_with("a name")
            || said.contains("a name part")
            || said.contains("a usable name")
            || r.message.to_string().contains("a bug in the front end");
        assert!(whose, "{}", r.message);
        assert_eq!(r.at.text(SRC), at, "{said}");
        let mut found = serde_json::json!({});
        crate::report::matter_json(&mut found, &r.message, &|at| at.text(SRC).into());
        let wanted = matter.map(|matter| serde_json::from_str(matter).expect(matter));
        assert_eq!(found.get("matter"), wanted.as_ref(), "{said}");
    }
}

/// An item of a module that an entry began earlier keeps that module's name in a finding, though the entry's modules are one file to the table of globals.
#[test]
fn a_finding_names_the_module_that_an_entry_began_earlier() {
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    const OWN: &str = "data T : Type 0 where\n  c1 : T\n  c2 : T\n";
    antt_terms::with_large_stack(move |stack| {
        let mut resolve =
            WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
        let lines = ["Sample.Nat"].map(|module| ImportLine {
            module: module.to_string(),
            at: Span::default(),
        });
        let opts = CheckOptions::on(stack);
        let mut entry = Entry::open("Host.First", &lines, &mut resolve, opts).expect("opens");
        let mut names = crate::names::NameTable::unbranded(OWN);
        let mut b = entry.builder();
        let at = place(OWN, "T");
        let mut g = b.group(&[], &[]);
        let t = names.name(&nm("T"), at).expect("a name");
        let c1 = names.name(&nm("c1"), place(OWN, "c1")).expect("a name");
        let c2 = names.name(&nm("c2"), place(OWN, "c2")).expect("a name");
        for c in [c1, c2] {
            let ty = g.sibling(t, at);
            g.constructor_decl(&[c], ty);
        }
        let type0 = g.universe(crate::build::Level::num(0), place(OWN, "Type 0"));
        let data = g.data(t, Vec::new(), type0).expect("no misuse");
        let out = entry.submit(&names, &data);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        // (two constructors of T under one name: the refusal names T)
        let lent = |c| crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "k".into(),
            global: (out.minted.iter().find(|(m, _)| *m == c))
                .expect("declared")
                .1,
            fixity: None,
            public: true,
            unfold: true,
        };
        let scope = GuestScope {
            globals: vec![lent(c1), lent(c2)],
            ..Default::default()
        };
        // (in the module that declares it, and then in one that is begun after it)
        for later in [false, true] {
            if later {
                entry.next_module("Host.Second").expect("a new module");
            }
            let mut g = b.group(&[], &[]);
            let r = (entry.term(&mut names, &mut g, at, &scope)).expect_err("refused");
            let mut found = serde_json::json!({});
            crate::report::matter_json(&mut found, &r.message, &|at| at.text(OWN).into());
            assert_eq!(
                found["matter"]["data_type"],
                serde_json::json!({"module": "Host.First", "spelled": "T", "whole": "Host.First.T"}),
                "{later}"
            );
        }
    });
}

/// Under a new identity the cached module is not believed: the plug-in fills it again. A group that
/// comes out as before is then taken from its saved record, which is keyed by what was built.
#[test]
fn a_filled_module_is_filled_again_under_a_new_identity() {
    let dir = CacheDir::new("built-identity");
    for (identity, fills, reused) in [("1", 1, false), ("1", 0, false), ("2", 1, true)] {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler {
                identity: identity.into(),
                ..Default::default()
            });
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            let files = Map::from_iter([("Lib".to_string(), "use Sample.Built\n".to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            assert_eq!(filler.fills.get(), fills, "identity {identity}");
            let built = c.module("Sample.Built").expect("Sample.Built");
            assert_eq!(
                built.decls.iter().any(|d| d.reused),
                reused,
                "identity {identity}: {:?}",
                built.decls
            );
        });
    }
}

/// A group cites only what the module's stated imports declare. The fault is the plug-in's: the group is
/// refused whole, and the module is not accepted.
#[test]
fn a_filled_module_is_held_to_its_stated_imports() {
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        // (`Sample.Built` first, so that `Sample.Nat` is in the session and its ids are known)
        let src = "use Sample.Built\nuse Sample.Unstated\n";
        let c = check_with(src, crate::session::TEXT_MODULE, &mut resolve, opts);
        let why = filler.refused.borrow().clone().expect("refused");
        assert!(
            why.contains("it cites `ℕ`, which is declared in no module that this module's plug-in stated as an import"),
            "{why}"
        );
        assert!(!c.accepted());
        let m = (c.modules.iter())
            .find(|m| m.name == "Sample.Unstated")
            .expect("reported");
        assert!(
            m.decls.iter().all(|d| d.status == Status::Rejected),
            "{:?}",
            m.decls
        );
    });
}

/// A filled module's text is never read as a file, not for the editor's sake either, and whether the
/// module is elaborated or loaded from the cache.
#[test]
fn a_filled_modules_text_is_not_read_for_the_editor() {
    let dir = CacheDir::new("built-editor");
    for loaded in [false, true] {
        let dir = dir.0.clone();
        antt_terms::with_large_stack(move |stack| {
            let filler = Arc::new(Filler::default());
            let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let opts = CheckOptions {
                record_info: true,
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_with(
                "from Sample.Parses use two\n",
                crate::session::TEXT_MODULE,
                &mut resolve,
                opts,
            );
            assert!(c.accepted(), "{:?} {:?}", c.stopped, c.modules);
            assert_eq!(filler.fills.get(), u32::from(!loaded));
            // (an imported module's signatures are marked with its name)
            assert!(!c.signatures.any(|_, s| s.contains("Sample.Parses")));
        });
    }
}

/// Nothing that a filled module declares is spelled like a child of it, whatever the session holds: a record,
/// a definition. A child's name is a name of its parent, as for a text.
#[test]
fn a_filled_module_declares_nothing_that_is_spelled_like_a_child_of_it() {
    for (filled, name) in [("Sample.R", "B"), ("Sample.P", "c")] {
        let (said, _) = check_with_filler(format!("use {filled}\n"), None);
        let why = said.2.clone().expect("rejected");
        assert!(
            !said.0
                && why.starts_with(&format!(
                    "`{name}` is already a name of this module (the library has a child module of that name)"
                )),
            "{filled}: {said:?}"
        );
    }
}

/// What a check says: whether all is accepted, each module's verdict, and what [`Filler`] was refused.
type Said = (bool, Vec<(String, bool)>, Option<String>);

/// Checks the text `lib` with the plug-in [`Filler`], over `cache` if one is given. Returns what the
/// check says, and which modules it loaded from the cache.
fn check_with_filler(lib: String, cache: Option<std::path::PathBuf>) -> (Said, Vec<String>) {
    let (said, taken, _) = check_with_filler_as(lib, cache, true);
    (said, taken)
}

/// [`check_with_filler`], for a caller that will read the session afterward or will not
/// ([`CheckOptions::session_wanted`]). Returns what the check says, which modules it took from the cache, and which of
/// those it left unopened.
fn check_with_filler_as(
    lib: String,
    cache: Option<std::path::PathBuf>,
    session_wanted: bool,
) -> (Said, Vec<String>, Vec<String>) {
    use crate::session::CheckedFile;
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let files = Map::from_iter([("Lib".to_string(), lib)]);
        let mut resolve = WithPlugins::new(behind(files), plugins).expect("each root is a library");
        let opts = CheckOptions {
            cache: cache.map(|dir| Cache { dir, threads: 0 }),
            session_wanted,
            ..CheckOptions::on(stack)
        };
        let c = check_modules(&["Lib".to_string()], &mut resolve, opts).expect("opens");
        let verdicts: Vec<(String, bool)> = (c.modules.iter())
            .map(|m| (m.name.clone(), m.accepted()))
            .collect();
        let loaded: Vec<String> = (c.modules.iter())
            .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
            .map(|m| m.name.clone())
            .collect();
        let unopened: Vec<String> = (c.modules.iter())
            .filter(|m| matches!(&m.checked_file, CheckedFile::Held(how) if how.unopened()))
            .map(|m| m.name.clone())
            .collect();
        let refused = filler.refused.borrow().clone();
        ((c.accepted(), verdicts, refused), loaded, unopened)
    })
}

/// The cached file of a filled module that is left unopened is read whole at the module's turn, like any other. It shows in what
/// becomes of a byte that is damaged behind the head: the file is held to its checksum, so the damage is found, the module is
/// filled again, and its file is written anew. A sound file that was left unopened is loaded when an importer wants it.
#[test]
fn a_filled_modules_cached_file_is_read_whole_at_its_turn() {
    for (filled, lib) in [
        ("Sample.Built", "use Sample.Built\n"),
        ("Sample.Block", "use Sample.Block\n"),
    ] {
        let dir = CacheDir::new(&format!("built-head-alone-{filled}"));
        let run_on = |lib: String| check_with_filler_as(lib, Some(dir.0.clone()), false);
        let run = || run_on(lib.to_string());
        let left = |unopened: &[String]| unopened.iter().any(|m| m == filled);
        assert!(run().0.0, "{filled}: a cold check");
        let (said, _, unopened) = run();
        assert!(
            said.0 && left(&unopened),
            "PREMISE: {filled} is left unopened: {unopened:?}"
        );
        let cache = Cache {
            dir: dir.0.clone(),
            threads: 0,
        };
        let path = cache.path_of(filled);
        let sound = std::fs::read(&path).expect("its cached file");
        let mut damaged = sound.clone();
        *damaged.last_mut().expect("a byte") ^= 1;
        std::fs::write(&path, &damaged).expect("written");
        let (said, taken, _) = run();
        assert!(said.0, "{filled}: {said:?}");
        assert!(!taken.iter().any(|m| m == filled), "{filled}: {taken:?}");
        let now = std::fs::read(&path).expect("its cached file");
        assert!(now == sound, "{filled}: written anew");
        let (said, taken, unopened) = run_on(format!("{lib}-- edited\n"));
        assert!(said.0, "{filled}: {said:?}");
        assert!(taken.iter().any(|m| m == filled), "{filled}: {taken:?}");
        assert!(!left(&unopened), "{filled}: {unopened:?}");
    }
}

/// `f` and `q`, two declarations of one module, change places. `F` compares them to solve the implicit of `pick`. (Guards against keeping no checked file for a module that imports a plug-in's syntax, as `F` does.)
///
/// The order of the two is a read of `F`'s, and the only one that tells the two runs apart. So `F`'s checked
/// file does not hold. `F` is elaborated again, to the same body, so an importer that unfolds that body is loaded over it.
///
/// What differs between the runs is listed so: g<i> is F's i-th group; - only in the first run, + only in the
/// later one, ~ the same read with another hash.
#[test]
fn an_importer_is_loaded_over_a_body_that_the_admission_order_does_not_move() {
    const HEAD: &str = "from Sample.Nat use ℕ, suc\n";
    const F_OF_Q: &str = "\nabbrev pub f : ℕ → ℕ\nf n = n\n";
    const Q_OF_Q: &str = "\nabbrev pub q : ℕ → ℕ\nq n = suc n\n";
    const PICKS: &str = "v s = pick r s";
    const FILES: [(&str, &str); 2] = [
        (
            "F",
            "from Sample.Nat use ℕ, zero, suc\nfrom Sample.Arith use syntax ⟦◌⟧\nfrom Q use f, q\n\nabbrev pub r : Id ℕ (q (suc zero)) (q (suc zero))\nr = refl\n\nabbrev pub pick : {n : ℕ} → Id ℕ (f n) (f n) → Id ℕ (suc zero) (suc zero) → ℕ\npick p s = zero\n\nabbrev pub v : Id ℕ (q zero) (suc zero) → ℕ\nv s = pick r s\n",
        ),
        (
            "N",
            "from Sample.Nat use ℕ, zero\nfrom F use v\n\nabbrev pub w : Id ℕ (v refl) zero\nw = refl\n",
        ),
    ];
    type Groups = Vec<(String, Vec<(String, String, String)>)>;
    /// `F.v`'s body hash, F's groups if it was elaborated (key; reads as kind, name, hash), and whether F
    /// and N were loaded
    fn run(dir: &std::path::Path, q: [&str; 2], v: &'static str) -> ([u8; 32], Groups, bool, bool) {
        let dir = dir.to_path_buf();
        let roots: Vec<String> = ["Q", "F", "N"].iter().map(|s| s.to_string()).collect();
        let q = format!("{HEAD}{}{}", q[0], q[1]);
        antt_terms::with_large_stack(move |stack| {
            let toy = Arc::new(Toy::new(1));
            let plugins = Plugins::new(vec![toy as Arc<dyn Plugin>]).expect("one toy");
            let files = (FILES.iter().copied()).chain([("Q", q.as_str())]);
            let files = Map::from_iter(files.map(|(n, s)| (n.to_string(), s.replace(PICKS, v))));
            let mut resolve =
                WithPlugins::new(behind(files), plugins).expect("each root is a library");
            // (no record is used: where F is elaborated, it is elaborated from nothing)
            _ = std::fs::remove_dir_all(dir.join("records"));
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&roots, &mut resolve, opts).expect("opens");
            assert!(c.accepted(), "{:?}", c.modules);
            let v = (c.globals.lookup("F.v"))
                .and_then(|d| c.globals.body_hash(d))
                .expect("F.v");
            let groups = (c.module("F").expect("F").group_records.iter())
                .map(|g| {
                    let reads = (g.reads.iter())
                        .map(|r| {
                            (
                                r.kind.word().to_string(),
                                r.name.to_string(),
                                format!("{:?}", r.hash),
                            )
                        })
                        .collect();
                    (format!("{:?}", g.key.expect("it has a pack")), reads)
                })
                .collect();
            let loaded = |m: &str| {
                matches!(
                    c.module(m).expect("a module").origin,
                    ModuleOrigin::Artifact { .. }
                )
            };
            (v.0, groups, loaded("F"), loaded("N"))
        })
    }
    let dir = CacheDir::new("built-order");
    // `q` admitted after `f`; then `f` after `q`
    let (a, b) = ([F_OF_Q, Q_OF_Q], [Q_OF_Q, F_OF_Q]);
    let (body_a, groups_a, f, n) = run(&dir.0, a, PICKS);
    assert!(!f && !n);
    let (body_b, groups_b, f, n) = run(&dir.0, b, PICKS);
    assert!(!f, "F's file held over another order of f and q");
    assert_eq!(body_a, body_b, "the order moved v's body");
    let mut moved = Vec::new();
    if groups_a.len() != groups_b.len() || groups_a.is_empty() {
        moved.push(format!(
            "{} groups, then {}",
            groups_a.len(),
            groups_b.len()
        ));
    }
    for (i, (ga, gb)) in groups_a.iter().zip(&groups_b).enumerate() {
        if ga.0 != gb.0 {
            moved.push(format!("g{i} key"));
        }
        for r in &ga.1 {
            match gb.1.iter().find(|s| s.0 == r.0 && s.1 == r.1) {
                None => moved.push(format!("g{i}-{} {}", r.0, r.1)),
                Some(s) if s.2 != r.2 => moved.push(format!("g{i}~{} {}", r.0, r.1)),
                Some(_) => {}
            }
        }
        for r in &gb.1 {
            if !ga.1.iter().any(|s| s.0 == r.0 && s.1 == r.1) {
                moved.push(format!("g{i}+{} {}", r.0, r.1));
            }
        }
    }
    assert!(
        !moved.is_empty() && moved.iter().all(|m| m.contains("standing ")),
        "PREMISE: only the order of f and q is to differ: {}",
        moved.join("; ")
    );
    assert!(n, "N was not loaded over the same body of v");
    let (body, _, f, n) = run(&dir.0, b, PICKS);
    assert!(f && n && body == body_b, "the same order again is loaded");
    // the control: over another body it is not
    let (body, _, f, n) = run(&dir.0, b, "v s = zero");
    assert!(
        !f && !n && body != body_b,
        "N loaded over another body of v"
    );
}

/// A stated import that cannot be had stops the module before anything is filled.
#[test]
fn a_stated_import_that_fails_stops_the_module() {
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let opts = CheckOptions::on(stack);
        let c = check_with(
            "use Sample.Lost\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            opts,
        );
        let lost = c
            .modules
            .iter()
            .find(|m| m.name == "Sample.Lost")
            .expect("reported");
        let stopped = lost.stopped.as_ref().expect("stopped");
        assert!(
            (stopped.message.finding())
                .contains("module `Sample.Nowhere`: no module `Sample.Nowhere`"),
            "{}",
            stopped.message.finding()
        );
        // (at the handle that was stated with the import)
        let at_the_line = crate::session::Placed::Host(crate::span::Handle(1));
        assert_eq!(lost.placed(stopped.span), at_the_line);
        assert_eq!(filler.fills.get(), 0);
        assert!(c.stopped.is_some());
    });
}

/// So does one that names a module of the shape of a native extension's which no extension that the session was offered ships. That
/// is no bug of antt's: the name is wrong, or the extension was not offered. (It was told "was neither loaded nor refused. This is a bug
/// in antt", in an error of the kind `Internal`, and the module, what imports it and their folder read `rejected:elaborator-bug`. Found
/// in earlier work.)
#[test]
fn a_stated_import_of_a_native_module_that_nobody_ships_is_no_bug_of_antts() {
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let c = check_with(
            "use Sample.Unshipped\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let module = (c.modules.iter().find(|m| m.name == "Sample.Unshipped")).expect("reported");
        let stopped = module.stopped.as_ref().expect("stopped");
        let said = stopped.message.finding();
        assert!(
            said.contains("module `Prim.Native.NoSuch`: not found: a `Prim.Native.…` module belongs to a native extension")
                && !said.contains("bug in antt"),
            "{said}"
        );
        assert_ne!(stopped.kind, crate::elab::error::ElabErrorKind::Internal);
        let at_the_line = crate::session::Placed::Host(crate::span::Handle(1));
        assert_eq!(module.placed(stopped.span), at_the_line);
        assert_eq!(filler.fills.get(), 0);
        // (and so the file that imports it)
        assert_eq!(c.verdict(), crate::session::Verdict::RejectedUser);
    });
}

/// A stated import that a limit stopped stops the module too, and the module's stop says which limit: nothing was found
/// wrong in either, so the file that uses them is not rejected.
#[test]
fn a_stated_import_that_a_limit_stopped_stops_the_module_at_that_limit() {
    antt_terms::with_large_stack(move |stack| {
        let filler = Arc::new(Filler::default());
        let plugins = Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
        let deep = format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub n : ℕ\nn = {}zero{}\n",
            "suc (".repeat(3_000_000),
            ")".repeat(3_000_000)
        );
        let files = Map::from_iter([("Sample.Deep".to_string(), deep)]);
        let mut resolve = WithPlugins::new(behind(files), plugins).expect("each root is a library");
        let c = check_with(
            "use Sample.OverDeep\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let over = (c.modules.iter())
            .find(|m| m.name == "Sample.OverDeep")
            .expect("reported");
        let stopped = over.stopped.as_ref().expect("stopped");
        assert!(
            (stopped.message.finding())
                .contains("module `Sample.Deep`: could not be checked, because a limit was met ("),
            "{}",
            stopped.message.finding()
        );
        assert_eq!(stopped.limit, Some(crate::elab::error::Limit::Stack));
        assert_eq!(filler.fills.get(), 0);
        assert_eq!(c.verdict(), crate::session::Verdict::OutOfStack);
    });
}

// ------------------------------------------------------------------------------- the editor

/// The editor's front end has no plug-in. It reports the one diagnostic at the import, colors
/// what the lexer read with the bodies opaque, and does not format. What follows an import that is
/// refused is not checked, as after any refused import.
#[test]
fn the_editor_reports_the_import_and_leaves_bodies_opaque() {
    use antt_ide::{Analysis, FrontEnd};
    let src = "from Rattle.hello.copy_in use syntax ⟦◌⟧, function\n\nabbrev pub lemma : Type 1\nlemma = f ⟦*src (⟧ Type 0\n";
    let analysis = super::with_large_stack(move |_| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        crate::ide::analyze_path(super::scratch_path(), src, unlimited, None)
    });
    let text = |s: antt_ide::Span| &src[s.start as usize..s.end as usize];
    let diagnostics = analysis.diagnostics();
    let said: Vec<_> = diagnostics
        .iter()
        .map(|d| (text(d.span), d.message.as_str()))
        .collect();
    assert_eq!(said, [("Rattle.hello.copy_in", NOT_REGISTERED)]);
    let colored: Vec<&str> = analysis.tokens().iter().map(|t| text(t.span)).collect();
    assert!(
        colored.contains(&"use") && colored.contains(&"Type"),
        "{colored:?}"
    );
    assert!(
        !colored.iter().any(|t| t.contains("src")),
        "a body is opaque: {colored:?}"
    );
    let surface = crate::ide::Surface::on_stack(antt_terms::StackBudget::UNLIMITED);
    assert_eq!(surface.format("Proofs.antt", src), Ok(None));
    let no_use = src.replace("⟦*src (⟧ ", "");
    let refused = surface.format("Proofs.antt", &no_use);
    assert_eq!(refused, Err(format!("1:6: Parse: {NOT_REGISTERED}")));
}

/// A host hands the editor's front end its own resolver, plug-ins and all ([`crate::ide::Surface::with_resolver`]). The text is
/// then analyzed as the module that the host says, under a path that need be no file's, and a name declared in a plug-in's
/// module is placed where the plug-in says, whether the module was filled in the session or loaded from the cache. Where the plug-in
/// says nowhere, an item of a module that it fills is given by its module and its whole name.
#[test]
fn the_editor_under_a_hosts_resolver_places_a_plug_ins_names_where_it_says() {
    use antt_ide::{DefSite, FrontEnd};
    const SRC: &str = "from Sample.Built use two\nfrom Sample.Nat use ℕ, suc\n\nabbrev pub three : ℕ\nthree = suc two\n";
    const STATED: &str = "/no/such/folder/sample.foreign";
    // (the built module's one stretch is a cut of its file, 100 bytes in; the other module's text is put together from a file for each place)
    let elsewhere: Placed = |name, at| {
        use crate::session::Placed::{Host, Nowhere, Text, Written};
        match (name, at) {
            ("Sample.Built", Written { stretch, bytes }) => {
                assert_eq!(*stretch, crate::span::Handle(0));
                let (from, to) = (bytes.start as usize + 100, bytes.end as usize + 100);
                Some((STATED.into(), Span::new(from, to)))
            }
            ("Sample.Built", Nowhere) => Some((STATED.into(), Span::default())),
            (_, Text(bytes)) => Some((
                format!("/no/such/folder/{}.foreign", bytes.start).into(),
                Span::new(0, 1),
            )),
            (_, Nowhere) => Some(("/no/such/folder/0.foreign".into(), Span::new(0, 1))),
            (_, Host(_) | Written { .. }) => None,
        }
    };
    let nowhere: Placed = |_, _| None;
    let off = |what: &str| (SRC.rfind(what).expect("written")) as u32;
    let other = |path: &str, span: Span| DefSite::OtherFile {
        path: path.to_string(),
        span: span.into(),
    };
    let two = place(FOREIGN, "two");
    let (nat, suc) = (place(NAT, "ℕ"), place(NAT, "suc"));
    let moved = Span::new(two.start as usize + 100, two.end as usize + 100);
    let file_of = |at: Span| format!("/no/such/folder/{}.foreign", at.start);
    for (placed, of_two, of_suc, of_nat, files) in [
        // as the trait has it: what a plug-in built lies nowhere; a module of text states no file
        (
            None,
            vec![DefSite::Built {
                module: "Sample.Built".to_string(),
                name: Some("Sample.Built.two".to_string()),
            }],
            vec![],
            vec![],
            vec![],
        ),
        (
            Some(elsewhere),
            vec![other(STATED, moved)],
            vec![other(&file_of(suc), Span::new(0, 1))],
            vec![other(&file_of(nat), Span::new(0, 1))],
            // (the module's name on the `use` line leads to the empty place at its text's beginning)
            vec![
                file_of(Span::at(0)),
                file_of(nat),
                file_of(suc),
                STATED.to_string(),
            ],
        ),
        (
            Some(nowhere),
            vec![DefSite::Built {
                module: "Sample.Built".to_string(),
                name: Some("Sample.Built.two".to_string()),
            }],
            vec![],
            vec![],
            vec![],
        ),
    ] {
        let dir = CacheDir::new("editor-under-a-host");
        for loaded in [false, true] {
            let (dir, of_two, of_suc, of_nat) = (
                dir.0.clone(),
                of_two.clone(),
                of_suc.clone(),
                of_nat.clone(),
            );
            let mut files = files.clone();
            antt_terms::with_large_stack(move |stack| {
                let filler = Arc::new(Filler {
                    placed,
                    ..Default::default()
                });
                let plugins =
                    Plugins::new(vec![Arc::clone(&filler) as Arc<dyn Plugin>]).expect("one");
                let surface = crate::ide::Surface::on_stack(stack)
                    .with_cache(Some(Cache { dir, threads: 0 }))
                    .with_resolver(Box::new(move |path, _| {
                        assert_eq!(path, std::path::Path::new("made/up/Three.antt"));
                        let none = behind(Map::default());
                        let resolve = WithPlugins::new(none, plugins.clone())
                            .expect("each root is a library");
                        Ok((crate::session::TEXT_MODULE.to_string(), Box::new(resolve)))
                    }));
                let mut a = surface.analyze("made/up/Three.antt", SRC);
                assert_eq!(a.diagnostics(), [], "{placed:?}");
                assert_eq!(a.refused(), None);
                assert_eq!(filler.fills.get(), u32::from(!loaded));
                assert_eq!(a.definition(off("two")), of_two);
                assert_eq!(a.definition(off("suc")), of_suc);
                // in a hover's type too (a name that a group declares has no signature as written: it is shown as it was admitted)
                let hover = a.hover(off("two")).expect("a type");
                assert_eq!(hover.declared, "(Sample.Built) two : ℕ");
                assert_eq!(hover.instantiated.as_deref(), Some("ℕ"));
                let sites: Vec<DefSite> =
                    (hover.instantiated_names.into_iter().map(|n| n.site)).collect();
                assert_eq!(sites, of_nat);
                files.sort();
                assert_eq!(a.other_files(), files);
                // each place was asked about once
                let asked = filler.asked_to_place.take();
                let once = |k: usize| !asked[..k].contains(&asked[k]);
                assert!((0..asked.len()).all(once), "{asked:?}");
                let written = crate::session::Placed::Written {
                    stretch: crate::span::Handle(0),
                    bytes: two.start..two.end,
                };
                for at in [written, crate::session::Placed::Nowhere] {
                    let built = ("Sample.Built".to_string(), at);
                    assert!(asked.contains(&built), "{asked:?}");
                }
                // a plug-in's module is none of the files that the analysis watches
                assert_eq!(a.changed_files(), []);
            });
        }
    }
}

/// Under a host's resolver the editor's formatter has the resolver's plug-ins format their own syntax. Where the host calls
/// the text no module there is no plug-in, and a text that imports syntax is not formatted, as without a host.
#[test]
fn the_editor_under_a_hosts_resolver_formats_with_its_plug_ins() {
    use antt_ide::FrontEnd;
    antt_terms::with_large_stack(move |stack| {
        let src = "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦1  +  2⟧\n";
        let surface = crate::ide::Surface::on_stack(stack).with_resolver(Box::new(|_, _| {
            let none = behind(Map::default());
            let resolve = WithPlugins::new(none, toys()).expect("each root is a library");
            Ok((crate::session::TEXT_MODULE.to_string(), Box::new(resolve)))
        }));
        assert_eq!(
            surface.format("made/up/A.antt", src),
            Ok(Some(src.replace("1  +  2", "1 + 2")))
        );
        let surface = crate::ide::Surface::on_stack(stack)
            .with_resolver(Box::new(|_, _| Err("no module".to_string())));
        assert_eq!(surface.format("made/up/A.antt", src), Ok(None));
    });
}

// ------------------------------------------------------------------------------- the stack

/// What grows with a plug-in's input and not with antt's own nesting: the pieces of a token stream
/// and the trees beside a file's, one of each per term inside a raw body, and the export sets that
/// a chain of a plug-in's modules hold of one another.
#[test]
fn what_a_plug_in_makes_long_is_freed_and_copied_on_a_small_stack() {
    const LONG: usize = 10_000;
    let on_a_small_stack = std::thread::Builder::new().stack_size(128 << 10);
    let done = on_a_small_stack.spawn(|| {
        let (toks, tree) = (lex("x").expect("lexes"), crate::cst::Cst::default());
        for _ in 0..LONG {
            toks.grow(lex("x").expect("lexes"));
            tree.adopt(crate::cst::Cst::default());
        }
        assert_eq!(toks.clone().end(), toks.end());
        assert_eq!(format!("{toks:?}"), format!("{:?}", toks.clone()));
        assert_eq!(format!("{tree:?}"), format!("{:?}", tree.clone()));
        let mut set = None;
        for _ in 0..LONG {
            set = Some(std::sync::Arc::new(crate::scope::ModuleExports {
                taken_at: Default::default(),
                block_in: 0,
                takes: Default::default(),
                module: String::new(),
                whole: true,
                file: crate::scope::FileId(0),
                names: Default::default(),
                modules: Default::default(),
                hidden: Default::default(),
                sealed: Default::default(),
                namespaces: Default::default(),
                beside_a_child: Vec::new(),
                syntax: Vec::new(),
                identity: String::new(),
                reach: crate::scope::Reach::new(
                    set.into_iter().map(|s| (String::new(), s)).collect(),
                ),
            }));
        }
        assert!(format!("{set:?}").len() < 1000);
    });
    done.expect("spawns").join().expect("neither overflows");
}

/// What is added to a stream says nothing of the stream's own tokens: a body starts where the first
/// token of the term inside it does, and that token's escape is not the body's.
#[test]
fn a_streams_own_tokens_ask_nothing_of_what_was_added() {
    let src = "from Sample.Arith use syntax ⌜◌⌝\nx = ⌜«in»⌝\n";
    let toks = lex(src).expect("lexes");
    let body = (0..toks.len() as u32)
        .map(crate::token::TokIx)
        .find(|t| toks.kind(*t) == TokKind::SyntaxBody)
        .expect("a body");
    let (first, lines) = (
        crate::token::TokIx(toks.end()),
        crate::span::LineMap::new(src),
    );
    toks.grow(
        crate::token::lex_stretch(
            src,
            toks.span(body),
            &toks.syntax,
            &lines,
            crate::token::Guests::NONE,
        )
        .expect("lexes"),
    );
    assert_eq!(toks.span(first).start, toks.span(body).start);
    assert_eq!(
        (toks.text(src, first), toks.is_escaped(first)),
        ("in", true)
    );
    assert_eq!(
        (toks.text(src, body), toks.is_escaped(body)),
        ("«in»", false)
    );
    assert_eq!(
        toks.end(),
        first.0 + 2,
        "the name and the end of the stretch"
    );
}

/// Many uses in one file, each with two terms inside: every term adds a piece to the file's tokens and
/// a tree beside its tree, and what is added is found by number without a walk. So four times the
/// uses cost about four times the work. (With a walk they cost sixty times.)
#[test]
fn the_cost_of_a_file_grows_with_its_uses_and_no_faster() {
    let cost = |many: usize| {
        let mut src = "from Sample.Nat use zero, ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n".to_string();
        for k in 0..many {
            src += &format!("\nabbrev x{k} : ℕ\nx{k} = ⟦1 + {{zero}} + {{zero}}⟧\n");
        }
        let watch = super::OnCpu::start();
        let c = run(&src);
        all_admitted(&c);
        // (the text is read with nothing elaborated, and then checked)
        assert_eq!(c.calls.0 as usize, 2 * many);
        assert_eq!(fmt(&src), src);
        watch.elapsed()
    };
    let (few, many) = (cost(2_000), cost(8_000));
    assert!(
        many < 10 * few,
        "[needs a calm machine] 2,000 uses: {few:?}; 8,000 uses: {many:?}"
    );
}

/// antt and a plug-in call each other once per level of a nest, through a `dyn Plugin` that
/// tools/recursion-audit cannot follow. antt asks for stack at each level, so a nest deeper than the
/// stack is refused at a place by the checker and by the formatter, and ends neither.
#[test]
fn a_nest_deeper_than_the_stack_is_refused() {
    const STACK: usize = 4 << 20;
    let nest = |deep: usize| {
        format!(
            "from Sample.Nat use ℕ\nfrom Sample.Arith use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = {}1{}\n",
            "⟦{".repeat(deep),
            "}⟧".repeat(deep)
        )
    };
    let on_a_small_stack = |src: String| {
        let thread = std::thread::Builder::new().stack_size(STACK);
        let ran = thread.spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let mut resolve =
                WithPlugins::new(behind(Map::default()), toys()).expect("each root is a library");
            let checked = check_with(
                &src,
                crate::session::TEXT_MODULE,
                &mut resolve,
                CheckOptions::on(stack),
            );
            assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
            let a = checked.decls.last().expect("a");
            let said = a
                .errors
                .iter()
                .map(|e| e.message.finding())
                .collect::<Vec<_>>();
            let formatted = crate::fmt::format_with(&src, stack, &toys())
                .map_err(|e| (e.kind, e.message.finding()));
            (a.status, said, formatted)
        });
        ran.expect("spawns").join().expect("no stray panic")
    };
    let (status, said, formatted) = on_a_small_stack(nest(10));
    assert_eq!((status, said), (Status::Admitted, Vec::new()));
    assert_eq!(formatted, Ok(nest(10)));
    let (status, said, formatted) = on_a_small_stack(nest(4_000));
    assert_eq!(status, Status::Rejected, "{said:?}");
    assert!(said[0].contains("nest"), "{said:?}");
    let (kind, message) = formatted.expect_err("too deep");
    assert_eq!(
        kind,
        crate::error::SyntaxErrorKind::ResourceLimit,
        "{message}"
    );
    assert!(message.contains("nest"), "{message}");
}

/// A stretch that is lexed with no map of the text has the tokens that it has with one: their kinds, spans and columns,
/// and their lines counted from the stretch's first. So it is wherever the stretch begins: at the text's start, in the
/// middle of a line, after a character of several bytes, and on several lines. What the lexer refuses, it refuses alike.
#[test]
fn a_stretch_lexed_with_no_map_of_the_text_has_the_same_tokens() {
    let texts = [
        "f (a b)\n-- λ→ a comment\n  λ→ X as Y using (a as b,\n      c)  rest\n\nlast (x\n y)",
        "a\nb {- never\n closed",
        "a\n\n  b \t c\n\"",
    ];
    let none = crate::token::Guests::NONE;
    let (mut compared, mut refused) = (0, 0);
    for src in texts {
        let lines = crate::span::LineMap::new(src);
        for at in every_range(src) {
            let with = crate::token::lex_stretch(src, at, &[], &lines, none);
            let without = crate::token::lex_stretch_for_spans(src, at, &[], none);
            let (with, without) = match (with, without) {
                (Ok(with), Ok(without)) => (with, without),
                (with, without) => {
                    let said = |r: Result<_, crate::error::SyntaxError>| r.err().map(Refusal::from);
                    assert_eq!(said(with), said(without), "{at:?}");
                    refused += 1;
                    continue;
                }
            };
            let first = lines.line_of(at.start).0;
            let seen = |t: &crate::token::Tokens, from: u32| -> Vec<_> {
                (t.toks.iter())
                    .map(|t| (t.kind, t.span, t.line - from, t.col, t.leading, t.trailing))
                    .collect()
            };
            assert_eq!(seen(&with, first), seen(&without, 0), "{at:?}");
            compared += with.toks.len();
        }
    }
    assert!(compared > 10_000 && refused > 100, "{compared} {refused}");
}

/// Every range of `src` on character boundaries.
fn every_range(src: &str) -> impl Iterator<Item = Span> + '_ {
    let bounds = || (0..=src.len()).filter(|&i| src.is_char_boundary(i));
    bounds().flat_map(move |s| {
        bounds()
            .filter(move |&e| e >= s)
            .map(move |e| Span::new(s, e))
    })
}

/// A host's own text may hold the tree of a `use` line behind a word of its own, `ghost use Near.{a, b};`. antt says where the tree ends, and reads it by its own
/// lexer and parser into leaves as data.
#[test]
fn a_use_tree_in_a_hosts_text_is_read_leaf_by_leaf() {
    use crate::session::entry::GuestBrings as B;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let (item, module) = (B::Item { rename: None }, B::Module { rename: None });
    let as_n = |n: &str| Some(nm(n));
    // (the host's text from the tree on; what is left of it behind the tree; the leaves: path, rooted, what each brings, and the texts of its places)
    type Leaf<'a> = (&'a str, bool, B, &'a [&'a str]);
    let rows: &[(&str, &str, &[Leaf<'_>])] = &[
        (
            "a.b.c; fn g()",
            "; fn g()",
            &[("a.b.c", false, module.clone(), &["a", "a.b", "a.b.c"])],
        ),
        ("Near;", ";", &[("Near", false, module.clone(), &["Near"])]),
        (
            "a.b  as  c ;",
            " ;",
            &[("a.b", false, B::Module { rename: as_n("c") }, &["a", "a.b"])],
        ),
        (
            "Near.{normal, near as n, Sub.{x}, Deep.y};",
            ";",
            &[
                ("Near.normal", false, item.clone(), &["Near", "normal"]),
                (
                    "Near.near",
                    false,
                    B::Item { rename: as_n("n") },
                    &["Near", "near"],
                ),
                ("Near.Sub.x", false, item.clone(), &["Near", "Sub", "x"]),
                (
                    "Near.Deep.y",
                    false,
                    item.clone(),
                    &["Near", "Deep", "Deep.y"],
                ),
            ],
        ),
        (
            "package.lib.M.{x};",
            ";",
            &[("lib.M.x", true, item.clone(), &["lib", "lib.M", "x"])],
        ),
        (
            "package.lib.M ;",
            " ;",
            &[("lib.M", true, module.clone(), &["lib", "lib.M"])],
        ),
        ("Near.*;", ";", &[("Near", false, B::Glob, &["Near"])]),
        (
            "a.{b.*, c};",
            ";",
            &[
                ("a.b", false, B::Glob, &["a", "b"]),
                ("a.c", false, item.clone(), &["a", "c"]),
            ],
        ),
        (
            "a_b.{c_d, ◌+◌};",
            ";",
            &[
                ("a_b.c_d", false, item.clone(), &["a_b", "c_d"]),
                ("a_b.◌+◌", false, item.clone(), &["a_b", "◌+◌"]),
            ],
        ),
        (
            "M.{syntax ⟦◌⟧, syntax quote {◌} as ask {◌}, syntax};",
            ";",
            &[
                (
                    "M",
                    false,
                    B::Syntax {
                        name: "⟦◌⟧".into(),
                        rename: None,
                    },
                    &["M", "⟦◌⟧"],
                ),
                (
                    "M",
                    false,
                    B::Syntax {
                        name: "quote {◌}".into(),
                        rename: Some("ask {◌}".into()),
                    },
                    &["M", "quote {◌}"],
                ),
                ("M.syntax", false, item.clone(), &["M", "syntax"]),
            ],
        ),
        // antt's comments and line ends are passed over; what cannot go on with the tree ends it
        (
            "Near.{ -- one; two\n  a, {- } -}\n  b,\n}\n;",
            "\n;",
            &[
                ("Near.a", false, item.clone(), &["Near", "a"]),
                ("Near.b", false, item.clone(), &["Near", "b"]),
            ],
        ),
        // behind a dot a reserved word is the name that it spells, in a group's path and in a leaf's
        (
            "lib.A.package.{x};",
            ";",
            &[(
                "lib.A.package.x",
                false,
                item.clone(),
                &["lib", "lib.A", "lib.A.package", "x"],
            )],
        ),
        (
            "a.in.{b.data, c.Type, d.λ, e.=};",
            ";",
            &[
                (
                    "a.in.b.data",
                    false,
                    item.clone(),
                    &["a", "a.in", "b", "b.data"],
                ),
                (
                    "a.in.c.Type",
                    false,
                    item.clone(),
                    &["a", "a.in", "c", "c.Type"],
                ),
                ("a.in.d.λ", false, item.clone(), &["a", "a.in", "d", "d.λ"]),
                ("a.in.e.=", false, item.clone(), &["a", "a.in", "e", "e.="]),
            ],
        ),
        // (so too where it stands first, as in a file: `from use.M use x`)
        (
            "use.M.{x};",
            ";",
            &[("use.M.x", false, item.clone(), &["use", "use.M", "x"])],
        ),
        // the next line of a file's header is no part of the tree
        (
            "a.b use c;",
            " use c;",
            &[("a.b", false, module.clone(), &["a", "a.b"])],
        ),
        (
            "a.{b} pub use c;",
            " pub use c;",
            &[("a.b", false, item.clone(), &["a", "b"])],
        ),
        // (no layout: a line of the tree may begin in the first column)
        (
            "lib.M.{\na,\nb\n};",
            ";",
            &[
                ("lib.M.a", false, item.clone(), &["lib", "lib.M", "a"]),
                ("lib.M.b", false, item.clone(), &["lib", "lib.M", "b"]),
            ],
        ),
        (
            "a.b\n  as c\n;",
            "\n;",
            &[("a.b", false, B::Module { rename: as_n("c") }, &["a", "a.b"])],
        ),
        (
            "a.b c;",
            " c;",
            &[("a.b", false, module.clone(), &["a", "a.b"])],
        ),
        (
            "a.{b} .{c};",
            " .{c};",
            &[("a.b", false, item.clone(), &["a", "b"])],
        ),
        ("a.b", "", &[("a.b", false, module.clone(), &["a", "a.b"])]),
    ];
    for (text, left, leaves) in rows {
        let src = format!("fn f() {{}}\nghost use {text}");
        let from = src.len() - text.len();
        let end = crate::plugin::use_tree_end(&src, from).expect(text);
        assert_eq!(&src[end..], *left, "{text}");
        let leaves_read =
            crate::plugin::use_tree_at(&src, Span::new(from, end), stack).expect(text);
        type Read<'a> = (Vec<crate::names::Name>, bool, B, Vec<&'a str>);
        let read: Vec<Read<'_>> = (leaves_read.iter())
            .map(|l| {
                let places = l.places.iter().map(|p| p.text(&src)).collect();
                (l.path.clone(), l.rooted, l.brings.clone(), places)
            })
            .collect();
        // (a row writes a path's names with dots between them)
        let want: Vec<Read<'_>> = (leaves.iter())
            .map(|(path, rooted, brings, places)| {
                let path = path.split('.').map(nm).collect();
                (path, *rooted, brings.clone(), places.to_vec())
            })
            .collect();
        assert_eq!(read, want, "{text}");
        // its tokens, for a host that colors them: the first begins where the first place does, and the last is the `Eof`
        let toks = crate::plugin::tokens_in_use_tree(&src, Span::new(from, end)).expect(text);
        assert_eq!(
            toks.toks.first().map(|t| t.span.start),
            Some(leaves_read[0].places[0].start),
            "{text}"
        );
        assert_eq!(
            toks.toks.last().map(|t| t.kind),
            Some(TokKind::Eof),
            "{text}"
        );
    }
    // a file's header reads that one too
    let file = crate::parse_file("from use.M use x\n", stack);
    assert!(
        file.is_ok(),
        "{:?}",
        file.err().map(|e| e.message.to_string())
    );
    // where the name behind `as` stands
    let src = "ghost use a.{b as c};";
    let read = crate::plugin::use_tree_at(src, Span::new(10, 20), stack).expect("reads");
    assert_eq!(read[0].rename_at.map(|at| at.text(src)), Some("c"));
    // (a glob with an `as`: as data, at the name)
    let glob = "a.* as b";
    let refused =
        crate::plugin::use_tree_at(glob, Span::new(0, glob.len()), stack).expect_err(glob);
    assert_eq!(
        (
            refused.message.matter().map(|found| found.code()),
            refused.at.text(glob)
        ),
        (Some("glob-with-an-alias"), "b")
    );
    // what is no tree, each with how its refusal begins
    for (text, says) in [
        ("", "expected a path: names joined by dots, `a.b.c`"),
        ("a.{b", "expected"),
        ("a.b c", "expected the end of the `use` line"),
        ("a.b\nuse c", "expected the end of the `use` line"),
        (
            "a.* as b",
            "a glob brings each name under its own spelling, so it takes no `as`",
        ),
        (
            "a.{package.b}",
            "in a file's header `package.` stands only where the path of a `use` line begins",
        ),
        ("a as b◌0", "the name `b◌0` has the part `0`"),
        ("pub a.b", "expected a path"),
        (
            "a. {b}",
            "a group follows its path with no space round the dot",
        ),
        // what a file's parser reads and no lookup could find: no name is so spelled
        ("a.deriving.b", "`deriving` is no name's canonical spelling"),
        ("a._", "`_` is no name's canonical spelling"),
    ] {
        let refused =
            crate::plugin::use_tree_at(text, Span::new(0, text.len()), stack).expect_err(text);
        let words = refused.message.to_string();
        assert!(words.starts_with(says), "{text:?}: {words}");
    }
    // a second `as` cannot go on with the tree
    assert_eq!(
        crate::plugin::use_tree_end("a.{b as c as d};", 0).ok(),
        Some(9)
    );
    // nothing there can begin a tree
    assert_eq!(
        crate::plugin::use_tree_end("ghost use ;", 10).ok(),
        Some(10)
    );
    // nor is a module given levels there
    assert_eq!(crate::plugin::use_tree_end("(a {0}).{b};", 0).ok(), Some(0));
    assert!(crate::plugin::use_tree_at("(a {0}).{b}", Span::new(0, 11), stack).is_err());
    // a place that is none
    assert!(crate::plugin::use_tree_end("é", 1).is_err());
    assert!(crate::plugin::use_tree_at("é", Span::new(1, 2), stack).is_err());
}

/// Groups nest, and only the formatter goes down with them. It refuses a tree that nests too deep for the calling thread's stack, and nothing overflows it.
#[test]
fn a_use_tree_that_nests_deep_is_read() {
    const STACK: usize = 8 << 20;
    let deep = 500_000;
    let src = format!("{}x{}", "a.{".repeat(deep), "}".repeat(deep));
    let thread = std::thread::Builder::new().stack_size(STACK);
    let said = thread
        .spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            assert_eq!(crate::plugin::use_tree_end(&src, 0).ok(), Some(src.len()));
            let at = Span::new(0, src.len());
            assert!(crate::plugin::tokens_in_use_tree(&src, at).is_ok());
            let place = Place {
                column: 0,
                indent: 0,
            };
            let read = crate::plugin::use_tree_at(&src, at, stack).expect("read");
            assert_eq!(read[0].path.len(), deep + 1);
            let laid_out = crate::fmt::format_use_tree(&src, at, place, crate::fmt::WIDTH, stack)
                .expect_err("too deep");
            laid_out.message.to_string()
        })
        .expect("spawns")
        .join()
        .expect("no overflow");
    assert!(
        said.contains("nested too deep") || said.contains("stack"),
        "{said}"
    );
}

/// `use_tree_at` takes whatever range it is asked for, and never panics.
#[test]
fn use_tree_at_takes_any_range() {
    let texts = [
        "ghost use Near.{a, b as c,\n  Sub.{x}, syntax ⟦◌⟧}; -- λ\nnext",
        "package.lib.a_b.*\n{- c -} a as b . {",
    ];
    let (mut read, mut refused) = (0, 0);
    for src in texts {
        for at in every_range(src) {
            let got = crate::plugin::use_tree_at(src, at, antt_terms::StackBudget::UNLIMITED);
            *(if got.is_ok() { &mut read } else { &mut refused }) += 1;
            if src.is_char_boundary(at.start as usize) {
                let _ = crate::plugin::use_tree_end(src, at.start as usize);
            }
        }
    }
    assert!(read > 50 && refused > 500, "{read} {refused}");
}

/// A refusal of `use_tree_at` that names a place counts the lines and columns of the host's whole text.
#[test]
fn use_tree_at_names_the_lines_of_the_text() {
    let src = "first\nsecond\nghost use X.{a b}";
    let (at, stack) = (place(src, "X.{a b}"), antt_terms::StackBudget::UNLIMITED);
    let said = crate::plugin::use_tree_at(src, at, stack).expect_err("refused");
    let said = said.message.to_string();
    assert!(said.contains("to close the `{` at 3:13"), "{said}");
}

/// A built module that states no leaf for its terms hashes only the pieces that a module hashed before leaves could be stated. A leaf changes the hash; its
/// places and the module's work do not.
#[test]
fn a_built_module_that_states_no_leaf_keeps_its_source_hash() {
    use crate::plugin::{Stated, Supplied};
    use crate::session::entry::{GuestBrings, GuestUse};
    let hash = |reads: Vec<GuestUse>| {
        let supplied = Supplied {
            by: Some("p".into()),
            syntax: Vec::new(),
            identity: "i".into(),
            tactics: Vec::new(),
            keeps_its_imports: false,
            built: Some(std::sync::Arc::new(Stated {
                imports: vec![("A.B".into(), Span::default())],
                uses: Vec::new(),
                reads,
                ahead: Vec::new(),
                stretches: Vec::new(),
                work: 7,
            })),
        };
        supplied.source_hash("src")
    };
    // (the pieces as they were hashed before)
    let mut h = antt_text::hash::Sha256::new();
    for piece in [
        "antt-plugin-module-1",
        "src",
        "p",
        "i",
        "\0built, importing",
        "A.B",
    ] {
        h.bytes(piece.as_bytes());
    }
    let before = format!("sha256:{}", h.finish().to_hex());
    assert_eq!(hash(Vec::new()), before);
    let leaf = |rooted: bool| {
        GuestUse::new(
            vec![nm("a"), nm("b")],
            rooted,
            GuestBrings::Item { rename: None },
        )
    };
    let all = [before, hash(vec![leaf(false)]), hash(vec![leaf(true)])];
    for (k, one) in all.iter().enumerate() {
        assert!(!all[..k].contains(one), "{k}");
    }
    let placed = GuestUse {
        places: vec![Span::new(1, 2), Span::new(3, 4)],
        ..leaf(false)
    };
    assert_eq!(hash(vec![placed]), all[1]);
}

/// Side by side, the module that its plug-in calls heavy is begun next, however large the number. (The very first goes by the order of the roots.)
#[test]
fn the_module_with_the_most_work_is_begun_next() {
    const ALL: [&str; 4] = ["Sample.First", "Sample.A", "Sample.B", "Sample.OverB"];
    struct Weighs([usize; 4]);
    impl Plugin for Weighs {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that weighs its modules".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(ALL, name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            let at = ALL.iter().position(|it| *it == name).ok_or("no module")?;
            let below = (at == 3).then(|| crate::plugin::BuiltImport::new(ALL[2], Handle(0)));
            let built = BuiltModule {
                imports: Vec::from_iter(below),
                work: self.0[at],
                ..BuiltModule::default()
            };
            Ok(PluginModule::new(Some(built), Vec::new(), ""))
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("no use")
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("nothing is formatted")
        }
        fn fill<'t>(
            &self,
            _: &str,
            _: crate::plugin::Filling<'_, 't>,
            _: crate::names::NameTable<'_, 't>,
        ) -> Result<(), Refusal> {
            Ok(())
        }
    }
    use crate::session::{Drawn, Event, Progress};
    use crate::span::Handle;
    let most = usize::MAX;
    for (work, next) in [
        ([0, 0, 0, 0], "Sample.B"),
        ([0, 9000, 0, 0], "Sample.A"),
        ([0, 9000, 0, 9000], "Sample.B"),
        ([0, most, 0, 0], "Sample.A"),
        ([most, most, most, most], "Sample.B"),
    ] {
        let begun = Arc::new(std::sync::Mutex::new(Vec::new()));
        let heard = begun.clone();
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![Arc::new(Weighs(work)) as Arc<dyn Plugin>]);
            let mut resolve = WithPlugins::new(behind(Map::default()), plugins.expect("one"))
                .expect("each root is a library");
            let opts = CheckOptions {
                places: Some(Arc::new(Drawn(2, 1))),
                progress: Some(Progress::to(move |event| {
                    if let Event::Begun { module } = event {
                        heard.lock().expect("whole").push(module.to_string());
                    }
                })),
                ..CheckOptions::on(stack)
            };
            let c = check_modules(&ALL.map(String::from), &mut resolve, opts);
            assert!(c.expect("the session opens").accepted());
        });
        assert_eq!(begun.lock().expect("whole")[1], next, "{work:?}");
    }
}

/// A plug-in that says that it fills a module and does not implement `Plugin::fill`: the provided body stops the module at its start, and the refusal names the module and the plug-in as data.
#[test]
fn a_plugin_that_does_not_implement_fill_stops_its_module() {
    struct NoFill;
    impl Plugin for NoFill {
        fn root(&self) -> &str {
            "Sample"
        }
        fn describe(&self) -> String {
            "a plug-in that fills nothing".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(["Sample.Host"], name))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            Ok(PluginModule {
                built: match name {
                    "Sample.Host" => Some(BuiltModule {
                        stretches: vec![crate::plugin::Stretch::at_the_margin(
                            "x",
                            crate::span::Handle(0),
                        )],
                        uses: Vec::new(),
                        imports: Vec::new(),
                        ..BuiltModule::default()
                    }),
                    _ => return Err(format!("no module {name}")),
                },
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
            unreachable!("no use")
        }
        fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
            unreachable!("nothing is formatted")
        }
    }
    antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Arc::new(NoFill) as Arc<dyn Plugin>]).expect("one");
        let mut resolve =
            WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
        let c = check_with(
            "use Sample.Host\n",
            crate::session::TEXT_MODULE,
            &mut resolve,
            CheckOptions::on(stack),
        );
        let m = (c.modules.iter().find(|m| m.name == "Sample.Host")).expect("reported");
        let e = m.stopped.as_ref().expect("stopped");
        assert_eq!(
            e.message.finding(),
            "the plug-in says that it fills module `Sample.Host` with groups, and does not implement `Plugin::fill`: a bug in the plug-in (a plug-in that fills nothing)"
        );
        assert_eq!((e.span, e.kind.clone()), (Span::default(), EK::Scope));
        let mut o = serde_json::json!({});
        crate::report::matter_json(&mut o, &e.message, &|at| {
            panic!("the report is handed {at:?} to look up")
        });
        assert_eq!(
            o["matter"],
            serde_json::json!({
                "code": "plug-in-does-not-fill",
                "module": {"spelled": "Sample.Host", "whole": "Sample.Host"},
                "plugin": {"spelled": "a plug-in that fills nothing"},
            })
        );
    });
}

/// A host that asks [`crate::session::entry::Entry::term`] for a term at bytes that are no range of its text is told so at no place, with the bytes as data, and whose bug it is.
#[test]
fn a_host_that_asks_for_a_term_at_no_place_is_told_the_bytes() {
    use crate::matter::{Matter, scope::Finding};
    use crate::session::entry::GuestScope;
    let refused = as_a_host("zero", |h| {
        let mut g = h.builder.group(&[], &[]);
        let (asked, scope) = (Span::new(7, 9), GuestScope::default());
        (h.entry.term(&mut h.names, &mut g, asked, &scope)).expect_err("no place")
    });
    assert_eq!(refused.at, Span::default());
    assert_eq!(
        refused.message.to_string(),
        "bytes 7..9 are not a range of the text that starts and ends between characters, and antt was asked to read a term there (a bug in the front end)"
    );
    let Some(Matter::Scope(found)) = refused.message.matter() else {
        panic!("no matter: {refused:?}")
    };
    assert!(
        matches!(
            **found,
            Finding::NoPlaceToReadATerm {
                start: 7,
                end: 9,
                of_a_module_that_is_built: true
            }
        ),
        "{found:?}"
    );
}

/// Nor may a host lend two definitions marked `pattern` under one spelling, or one beside a constructor.
#[test]
fn definitions_marked_pattern_are_not_lent_under_one_spelling() {
    const LOW: &str = "pub data U : Type 0 where\n  u : U\n\npattern abbrev pub a : U\na = u\n\npattern abbrev pub b : U\nb = u\n";
    for pair in [["a", "b"], ["u", "a"], ["a", "u"]] {
        let refused = as_a_host_over(&[("Low", LOW)], "end", move |h| {
            let low = h.entry.imports()[3].1.as_ref().expect("Low");
            let lent =
                |name| crate::scope::Import::lent(&nm("end"), low.named(name)[0].global, None);
            let scope = crate::session::entry::GuestScope {
                globals: pair.map(lent).into(),
                ..Default::default()
            };
            let mut g = h.builder.group(&[], &[]);
            (h.entry
                .term(&mut h.names, &mut g, place("end", "end"), &scope))
            .is_err()
        });
        assert!(refused, "{pair:?}");
    }
}

/// Below a header that brings `⟦◌⟧`, a bare word that begins with `⟦` is read as syntax.
#[test]
fn a_goal_escapes_the_names_that_begin_with_an_opener() {
    use super::supposed_lines::{lines_and_text, normal_with_lines};
    const M: &str = "from Sample.Nat use ℕ, zero\n\npub data Is (a : ℕ) : Type 0 where\n\npub ⟦1⟧ : ℕ\n⟦1⟧ = zero\n\n\
        infixl 9 ◌⟦₁◌⟧₁\npub ◌⟦₁◌⟧₁ : ℕ → ℕ → ℕ\n◌⟦₁◌⟧₁ a b = a\n\nabbrev pub T : Type 0\n\
        T = (⟦y : record { ⟦f : ℕ }) → Is (◌⟦₁◌⟧₁ ⟦1⟧ ⟦y.⟦f)\n";
    for line in [
        "from M use T",
        "from M use T, ⟦1⟧, ◌⟦₁◌⟧₁",
        "from M use ⟦1⟧, T, ◌⟦₁◌⟧₁",
    ] {
        let run = |lines: &str, body: &str| {
            let text =
                format!("{lines}from Sample.Arith use syntax ⟦◌⟧\n{line}\n\ng : T\ng = {body}\n");
            run_with(|| Toy::new(1), &[("M", M)], &text).checked
        };
        let shown = normal_with_lines(&run("", "?").decls[0].goals[0]).expect("computed");
        let (lines, text) = lines_and_text(&shown);
        assert_eq!(
            text,
            "(«⟦y» : record {«⟦f» : ℕ}) → Is (◌⟦₁◌⟧₁ «⟦1⟧» «⟦y».«⟦f»)"
        );
        let pasted = run(&lines, &format!("let it : {text} = ? in it"));
        assert!(pasted.stopped.is_none(), "{shown}");
        assert_eq!(pasted.decls[0].errors, [], "{shown}");
    }
}

#[test]
fn a_cached_goal_is_printed_again_when_a_line_brings_syntax() {
    const M: &str = "from Sample.Nat use ℕ\n\npub data Is (a : ℕ) : Type 0 where\n\nabbrev pub T : Type 0\nT = (⟦y : ℕ) → Is ⟦y\n";
    let dir = CacheDir::new("openers");
    for (line, y) in [("", "⟦y"), ("from Sample.Arith use syntax ⟦◌⟧\n", "«⟦y»")] {
        let dir = dir.0.clone();
        let c = super::with_large_stack(move |stack| {
            let files = Map::from_iter([("M".to_string(), M.to_string())]);
            let mut resolve =
                WithPlugins::new(behind(files), toys()).expect("each root is a library");
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let text = format!("{line}from M use T, Is\nfrom Sample.Nat use ℕ\n\ng : T\ng = ?\n");
            check_with(&text, "Main", &mut resolve, opts)
        });
        let shown = super::supposed_lines::normal_with_lines(&c.decls[0].goals[0]);
        assert_eq!(shown, Some(format!("({y} : ℕ) → Is {y}")));
    }
}
