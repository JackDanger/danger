// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A kernel term written as source text, as far as its forms allow.
//!
//! The plain printer does not write source: it qualifies every name, writes implicit arguments
//! like explicit ones and spells tuples as records. This one writes
//! names as they were declared, implicit arguments in braces by name, no level arguments, and
//! tuples, records, projections and path applications as a file writes them.
//!
//! It may guess. It does not know which names are in scope where the text will stand, nor
//! whether an argument it leaves out will be inferred again: [`super`] elaborates the text where it
//! is to stand and prints it only if the same items come back.

use super::Declined;
use crate::elab::{ByALine, Global, KernelRef, ModulePrefix};
use crate::hash::Map;
use antt_terms::syntax::{Terms, Tm as K, TmId};
use antt_text::names::{Made, bare};

/// How one item's name is written, everywhere in an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum NameAs {
    /// as it was declared
    Declared,
    /// behind a qualifier of the header, `Nat.suc`, or, a constructor, behind its data type ([`Names::qualifier`])
    Qualified,
    /// by its whole path ([`Names::whole`])
    Whole,
    /// not at all: none of these means the item in this file
    Unwritable,
}

/// An item of the checked file's session, for as long as that is alive.
pub(super) type ItemKey = usize;

pub(super) fn key(g: &Global) -> ItemKey {
    std::ptr::from_ref(g) as usize
}

/// A text longer than this many bytes (its own parentheses apart) is declined: it is not something
/// to paste.
pub(crate) const LONGEST: usize = 4096;

/// What the writer knows of the checked file.
pub(super) struct Names<'a> {
    pub terms: &'a Terms,
    /// the elaborator's row for each kernel item that has one
    pub rows: Map<KernelRef, &'a Global>,
    /// for a row of another file, what to write before the item's declared name: a qualifier of the header, or for a constructor its data type as
    /// the header writes it
    pub qualifier: &'a dyn Fn(&Global) -> Option<String>,
    /// for a row of another file, its whole path as written; `None` if its module does not export it
    pub whole: &'a dyn Fn(&Global) -> Option<String>,
    /// a universe or a literal, which mention no variable, as the plain printer writes them
    pub leaf: &'a dyn Fn(TmId, &[std::sync::Arc<str>]) -> String,
    /// how many parameters the constructor's data type has
    pub parameters: &'a dyn Fn(antt_terms::syntax::ConRef) -> usize,
    /// of a twin: the `abbrev` whose body it holds, and what that one's own body says (`crate::elab::twin`)
    pub twin: &'a dyn Fn(antt_terms::syntax::DefId) -> Option<Twin>,
    /// whether a definition's bare name is read otherwise before a dot
    pub no_value: antt_text::copy::ItemsNamed<'a>,
    /// how each item's name is to be written; one that is not here: as declared
    pub name_as: std::cell::RefCell<Map<ItemKey, NameAs>>,
    /// the items whose declared name a later row has too: the bare name may mean that one
    pub doubtful: crate::hash::Set<ItemKey>,
    /// the stack of the thread that writes
    pub stack: antt_terms::StackBudget,
}

/// [`Names::twin`]'s answer.
pub(super) type Twin = (antt_terms::syntax::DefId, crate::elab::twin::Wrapper);

/// The text of one term, and the variables of its context that it names.
pub(super) struct Written<'a> {
    pub text: String,
    pub variables: Vec<String>,
    /// the items that it names, each as it is written
    pub items: Vec<(String, &'a Global)>,
}

/// What `use` lines have brought for an item at its arguments.
#[derive(Clone, Copy)]
enum Brought<'n> {
    Fits(&'n ByALine),
    /// names that pass other arguments
    Others,
    Nothing,
}

struct Writer<'a, 'n> {
    names: &'n Names<'a>,
    /// write the implicit arguments inside the text, `f {A = ℕ} x`, instead of leaving them to be
    /// inferred again
    implicits: bool,
    /// the `module _` blocks that the declaration holding the blank stands in
    blocks: &'n ModulePrefix,
    level_names: &'n [std::sync::Arc<str>],
    by_lines: &'n [ByALine],
    /// how many of `scope` are the blank's context; the rest are binders this text itself writes
    context: usize,
    /// the names that the context's entries were bound with, `*` for a proof: for a reason's words, and to
    /// count the proofs that lead the context
    bound_as: &'n [String],
    /// the names in scope, outermost first; empty for an entry of the context that the text cannot
    /// name
    scope: Vec<String>,
    /// for each of `scope`, whether the text has named it
    named: Vec<bool>,
    used: Vec<String>,
    items: Vec<(String, &'a Global)>,
}

/// `t`, the solution of `blank`, as source text; `atom`: it will stand as an argument.
pub(super) fn write<'a>(
    names: &Names<'a>,
    implicits: bool,
    blank: &crate::elab::Filled,
    t: TmId,
    atom: bool,
) -> Result<Written<'a>, Declined> {
    // (a solution is a graph, and its tree may have any size)
    crate::elab::termmap::size_at_most(names.terms, t, 16 * LONGEST).ok_or(Declined::Long)?;
    let context = &blank.written;
    let mut w = Writer {
        names,
        implicits,
        blocks: &blank.blocks,
        level_names: &blank.level_names,
        by_lines: &blank.by_lines,
        context: context.len(),
        bound_as: &blank.bound_as,
        scope: (context.iter())
            .map(|w| w.as_ref().map_or(String::new(), |(name, _)| name.clone()))
            .collect(),
        named: vec![false; context.len()],
        used: Vec::new(),
        items: Vec::new(),
    };
    let text = w.term(t, atom)?;
    Ok(Written {
        text,
        variables: w.used,
        items: w.items,
    })
}

/// The reason for a variable that has no name at the blank. `bound_as`: the name that it was bound with.
pub(super) fn cannot_be_named(bound_as: Option<&String>) -> Declined {
    let called = match bound_as.map(String::as_str) {
        None | Some("" | "_" | "*") => String::new(),
        Some(x) => format!(" (antt calls it `{}`)", crate::names::shown(x)),
    };
    Declined::Name(format!(
        "a variable that the text here cannot name{called}: a pattern binds it with `_` or omits it (`{{x = x}}` among a clause's or a constructor's patterns binds the implicit `x`, and `⦃x⦄` an instance argument), a nearer binder has its name, a tuple's or a record's pattern takes it apart (then write its parts, `a` or `(a, b)`), or a match has put another variable in its place; where it can be named, name it and ask again"
    ))
}

/// `n`, primed until no binder in scope has the name.
fn fresh(n: &str, scope: &[String]) -> String {
    let mut n = if n == "_" || n.is_empty() {
        "x".to_string()
    } else {
        n.to_string()
    };
    while scope.contains(&n) {
        n = format!("{n}'");
    }
    n
}

impl<'a, 'n> Writer<'a, 'n> {
    /// Declines where the stack that is left is too short to go deeper. A solution nests as deep as it
    /// likes, and [`LONGEST`] is looked at only on the way back up.
    fn probe(&self) -> Result<(), Declined> {
        match self.names.stack.exhausted() {
            true => Err(Declined::Limit(format!(
                "in writing it as text: it is nested deeper than the {} MiB of stack that this runs with can hold",
                self.names.stack.bytes() >> 20
            ))),
            false => Ok(()),
        }
    }

    /// `atom`: the text stands where an application would need parentheses.
    fn term(&mut self, t: TmId, atom: bool) -> Result<String, Declined> {
        self.probe()?;
        let ts = self.names.terms;
        let (mut head, mut args) = (t, Vec::new());
        while let K::App(f, a) = ts.get(head) {
            args.push(a);
            head = f;
        }
        args.reverse();
        let by_a_line = self.by_a_line(head, &args);
        // (a proof is never written)
        args.retain(|a| !matches!(ts.get(*a), K::Prf));
        let text = match ts.get(head) {
            K::Def(d, _) => {
                // (A twin has no name. It is written by its `abbrev`, with the blocks' own variable at each position that it lacks: what a mention
                // inside the blocks is elaborated from. Anywhere else that is a guess like any other here.)
                let (d, args) = match (self.names.twin)(d) {
                    Some((h, wrapper)) => (h, self.at_all_its_parameters(&wrapper, &args)?),
                    None => (d, args),
                };
                // (A mention of a sealed definition is the constant itself, wherever it stands; its row is keyed
                // `Sealed`, spec §4.14.)
                let row = (self.names.rows.get(&KernelRef::Def(d)))
                    .or_else(|| self.names.rows.get(&KernelRef::Field(d)))
                    .or_else(|| self.names.rows.get(&KernelRef::Sealed(d)))
                    .copied();
                self.applied(row, (0, by_a_line), &args)?
            }
            // (an explicit `out_s` around such a mention, which is what the kernel reads a mention as: the same name)
            K::OutS(c) if matches!(ts.get(c), K::Def(d, _) if self.names.rows.contains_key(&KernelRef::Sealed(d))) =>
            {
                let K::Def(d, _) = ts.get(c) else {
                    unreachable!("matched above")
                };
                let row = self.names.rows.get(&KernelRef::Sealed(d)).copied();
                self.applied(row, (0, self.by_a_line(c, &args)), &args)?
            }
            K::DataTy(s, _) => {
                let row = self.names.rows.get(&KernelRef::Sort(s)).copied();
                self.applied(row, (0, by_a_line), &args)?
            }
            K::RecordTy(r, _) => {
                let row = self.names.rows.get(&KernelRef::Record(r)).copied();
                self.applied(row, (0, by_a_line), &args)?
            }
            // (the kernel applies a path constructor to its data type's parameters, which a file
            // never writes; its row's telescope begins at its fields)
            K::PathCon(c, _) => {
                let row = self.names.rows.get(&KernelRef::Con(c)).copied();
                let parameters = (self.names.parameters)(c);
                if args.len() < parameters {
                    return Err(Declined::Form(
                        "a path constructor with fewer arguments than its data type has parameters",
                    ));
                }
                self.applied(row, (parameters, Brought::Nothing), &args)?
            }
            K::Con(c, run) => {
                let mut all = ts.arg_vec(run);
                all.append(&mut args);
                let row = self.names.rows.get(&KernelRef::Con(c)).copied();
                self.applied(row, (0, Brought::Nothing), &all)?
            }
            K::Var(ix) => {
                let at = (self.scope.len().checked_sub(1 + ix.0 as usize)).ok_or(
                    Declined::Name("a variable that is not in scope at the blank".into()),
                )?;
                let n = self.scope[at].clone();
                if n.is_empty() {
                    return Err(cannot_be_named(self.bound_as.get(at)));
                }
                self.named[at] = true;
                if at < self.context && !self.used.contains(&n) {
                    self.used.push(n.clone());
                }
                self.spine(crate::names::written(&n).into_owned(), &args)?
            }
            K::Proj(r, f) => {
                let written = self.term(r, true)?;
                let bare = match ts.get(r) {
                    K::Var(_) | K::Proj(..) => true,
                    K::Def(..) | K::OutS(_) => {
                        !written.contains(['.', ' ']) && !(self.names.no_value)(&written)
                    }
                    _ => false,
                };
                let text = crate::names::chain(&written, bare, &[ts.name_str(f)]);
                self.spine(text, &args)?
            }
            K::ExtApp(run) => {
                let (head, mut all) = ts.ext_app_parts(run);
                all.append(&mut args);
                let e = self.term(head, true)?;
                self.spine(e, &all)?
            }
            _ if !args.is_empty() => {
                return Err(Declined::Form("an application whose head is not a name"));
            }
            K::Lam(n, b) | K::ILam(n, b) | K::CLam(n, b) | K::ExtLam(n, b) => {
                let hint = ts.name_str(n);
                let (n, b, named) = self.under(&hint, b);
                // (a binder keeps the name it has in the solution; one that has none gets one only
                // if the text names it)
                let n = if named || !(hint.is_empty() || *hint == *"_") {
                    crate::names::written(&n).into_owned()
                } else {
                    "_".into()
                };
                (format!("λ {n}. {}", b?), true)
            }
            K::Let(n, a, d, b) => {
                // (a type that cannot be written is left to be inferred)
                let before = (self.used.len(), self.items.len());
                let a = self.term(a, false).map(|a| format!(" : {a}"));
                let a = a.unwrap_or_else(|_| {
                    self.used.truncate(before.0);
                    self.items.truncate(before.1);
                    String::new()
                });
                let d = self.term(d, false)?;
                // (the binder must be neither a declared name nor a part of an operator's)
                let mut n = fresh(&ts.name_str(n), &self.scope);
                let part_of =
                    |g: &Global, n: &str| antt_text::atoms::atoms(bare(&g.name)).any(|p| p == n);
                while (self.names.rows).any(|_, g| bare(&g.name) == n || part_of(g, &n)) {
                    n = fresh(&format!("{n}'"), &self.scope);
                }
                let (n, b, _) = self.under(&n, b);
                let n = crate::names::written(&n);
                (format!("let {n}{a} = {d} in {}", b?), true)
            }
            K::Pi(n, a, b) => {
                let hint = ts.name_str(n);
                let (n, cod, named) = self.under(&hint, b);
                if named || !(hint.is_empty() || *hint == *"_") {
                    let dom = self.term(a, false)?;
                    (
                        format!("({} : {dom}) → {}", crate::names::written(&n), cod?),
                        true,
                    )
                } else {
                    (format!("{} → {}", self.domain(a)?, cod?), true)
                }
            }
            K::RecTy(fs) if fs.len() >= 2 && self.positional(fs) => {
                let (mut s, depth) = (String::new(), self.scope.len());
                for i in 0..fs.len() {
                    let (_, a) = ts.field(fs, i);
                    let last = i + 1 == fs.len();
                    let a = match self.term(a, last) {
                        Ok(a) => a,
                        Err(why) => {
                            self.scope.truncate(depth);
                            self.named.truncate(depth);
                            return Err(why);
                        }
                    };
                    if last {
                        s.push_str(&a);
                    } else {
                        let x = fresh("x", &self.scope);
                        s.push_str(&format!("({x} : {a}) × "));
                        self.scope.push(x);
                        self.named.push(false);
                    }
                }
                self.scope.truncate(depth);
                self.named.truncate(depth);
                (s, true)
            }
            K::Rec(fs) if fs.len() >= 2 && self.positional(fs) => {
                let parts: Result<Vec<String>, Declined> = (0..fs.len())
                    .map(|i| self.term(ts.field(fs, i).1, false))
                    .collect();
                (format!("({})", parts?.join(" , ")), false)
            }
            // (a record type with no name. A label that would hide a variable gives up its binder)
            K::RecTy(fs) => {
                let (mut parts, depth) = (Vec::new(), self.scope.len());
                let mut why = None;
                for i in 0..fs.len() {
                    let (f, a) = ts.field(fs, i);
                    let f = ts.name_str(f).to_string();
                    if *f == *"_" {
                        why = Some(Declined::Form(
                            "a record type with a label that cannot be written here",
                        ));
                        break;
                    }
                    let (label, binder) = (crate::names::label(&f), self.binder_like(&f));
                    match self.term(a, false) {
                        Ok(a) if binder == f => parts.push(format!("{label} : {a}")),
                        Ok(a) => {
                            let binder = crate::names::written(&binder);
                            parts.push(format!("{label} as {binder} : {a}"));
                        }
                        Err(no) => {
                            why = Some(no);
                            break;
                        }
                    }
                    self.scope.push(binder);
                    self.named.push(false);
                }
                self.scope.truncate(depth);
                self.named.truncate(depth);
                if let Some(why) = why {
                    return Err(why);
                }
                match parts.is_empty() {
                    true => ("record {}".to_string(), false),
                    false => (format!("record {{ {} }}", parts.join(" ; ")), false),
                }
            }
            K::Rec(fs) if fs.is_empty() => ("record {}".to_string(), false),
            K::Rec(fs) => {
                let mut parts = Vec::new();
                for i in 0..fs.len() {
                    let (f, v) = ts.field(fs, i);
                    let f = ts.name_str(f);
                    parts.push(format!(
                        "{} = {}",
                        crate::names::label(&f),
                        self.term(v, false)?
                    ));
                }
                (format!("record {{ {} }}", parts.join(" ; ")), true)
            }
            K::Type(_) | K::Lit(_) => {
                let s = (self.names.leaf)(head, self.level_names);
                let compound = s.contains(' ');
                (s, compound)
            }
            K::IType => ("𝕀".to_string(), false),
            K::I0 => ("0".to_string(), false),
            K::I1 => ("1".to_string(), false),
            K::Elim(..) => return Err(Declined::Form("a compiled pattern match")),
            K::The(..) => return Err(Declined::Form("a type ascription")),
            K::Meta(_) => return Err(Declined::Form("a metavariable")),
            K::Coe(..) | K::HCom(_) | K::FCoe(..) | K::TCoe(_) | K::Box(_) | K::Cap(_) => {
                return Err(Declined::Form("a coercion or composition"));
            }
            K::V(..) | K::VIn(..) | K::VProj(..) => {
                return Err(Declined::Form("a V type or a term of one"));
            }
            K::Ext(..) | K::ExtBody(..) | K::SubTy(..) | K::InS(_) | K::OutS(..) | K::Sys(_) => {
                return Err(Declined::Form("an extension type, a subtype or a system"));
            }
            _ => {
                return Err(Declined::Form("a cofibration or a proof"));
            }
        };
        let (text, compound) = text;
        if text.len() > LONGEST {
            return Err(Declined::Long);
        }
        Ok(if atom && compound {
            format!("({text})")
        } else {
            text
        })
    }

    /// `hint`, if nothing in scope is called so, and else with primes until nothing in scope or declared has the name.
    fn binder_like(&self, hint: &str) -> String {
        let mut n = fresh(hint, &self.scope);
        while n != hint && n.ends_with('\'') && (self.names.rows).any(|_, g| bare(&g.name) == n) {
            n = fresh(&format!("{n}'"), &self.scope);
        }
        n
    }

    /// `body` under one more binder ([`Self::binder_like`]): the binder's name, the text, and whether the text names the binder.
    fn under(&mut self, hint: &str, body: TmId) -> (String, Result<String, Declined>, bool) {
        let n = self.binder_like(hint);
        self.scope.push(n.clone());
        self.named.push(false);
        let text = self.term(body, false);
        self.scope.pop();
        let named = self.named.pop().unwrap_or(true);
        (n, text, named)
    }

    /// The left side of an arrow: in parentheses if it is itself an arrow, a λ, a `let` or a Σ type.
    fn domain(&mut self, a: TmId) -> Result<String, Declined> {
        let ts = self.names.terms;
        let loose = matches!(
            ts.get(a),
            K::Pi(..)
                | K::Lam(..)
                | K::ILam(..)
                | K::CLam(..)
                | K::ExtLam(..)
                | K::Let(..)
                | K::RecTy(_)
        );
        self.term(a, loose)
    }

    /// Whether the fields are labeled `0`, `1`, …: a tuple's or a Σ type's.
    fn positional(&self, fs: antt_terms::syntax::Fields) -> bool {
        let ts = self.names.terms;
        (0..fs.len()).all(|i| *ts.name_str(ts.field(fs, i).0) == *i.to_string())
    }

    /// `head` applied to `args`, all explicit; whether the text is compound.
    fn spine(&mut self, mut head: String, args: &[TmId]) -> Result<(String, bool), Declined> {
        for a in args {
            head.push(' ');
            head.push_str(&self.term(*a, true)?);
        }
        Ok((head, !args.is_empty()))
    }

    fn by_a_line(&self, head: TmId, args: &[TmId]) -> Brought<'n> {
        use crate::elab::termmap::{alike_where_read, outside_a_task};
        let ts = self.names.terms;
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let fits = |it: &&ByALine| {
            let (first, terms) = (antt_text::show::first_name(&it.name), &it.terms);
            let below =
                (it.over).and_then(|over| self.scope.len().checked_sub(proofs + over as usize));
            let alike = |below: usize| {
                outside_a_task(self.names.stack, |s| {
                    (terms.iter().zip(args)).all(|(passed, given)| {
                        alike_where_read(
                            ts,
                            s,
                            crate::elab::termmap::shifted(ts, *passed, 0, below as u32),
                            *given,
                        )
                    })
                })
            };
            terms.len() <= args.len()
                && !self.scope.iter().any(|bound| bound == first)
                && below.is_some_and(|below| alike(below).unwrap_or(false))
        };
        let mut its = (self.by_lines.iter().filter(|it| it.item == head)).peekable();
        match its.peek() {
            Some(_) => its.find(fits).map_or(Brought::Others, Brought::Fits),
            None => Brought::Nothing,
        }
    }

    /// A declared name applied to `args`, of which the first `skip` are never written.
    fn applied(
        &mut self,
        row: Option<&'a Global>,
        (skip, brought): (usize, Brought<'_>),
        args: &[TmId],
    ) -> Result<(String, bool), Declined> {
        let named = |g: &&Global| Made::Generated.above(&g.name).is_none();
        let g = row.filter(named).ok_or(Declined::Name(
            "a definition that antt generated, which has no name".into(),
        ))?;
        let name_as = self.names.name_as.borrow().get(&key(g)).copied();
        // (the whole path passes nothing)
        let is_whole = name_as == Some(NameAs::Whole) || matches!(brought, Brought::Others);
        let by_a_line = match brought {
            Brought::Fits(it) if !is_whole => Some(it),
            _ => None,
        };
        // (inside a `module _` block its names are written without the block's parameters: they are
        // left out here only if the arguments are those parameters themselves)
        let silent = if let Some(it) = by_a_line {
            it.terms.len()
        } else if skip == 0 && !matches!(g.kernel, KernelRef::Con(_)) {
            self.silent_parameters(g, args)?
        } else {
            0
        };
        let name = match name_as.unwrap_or(NameAs::Declared) {
            NameAs::Declared | NameAs::Whole => self.inside_its_blocks(g).into(),
            NameAs::Qualified => match (self.names.qualifier)(g) {
                Some(q) => format!("{q}.{}", g.name),
                None => g.name.clone(),
            },
            NameAs::Unwritable => {
                let why = match (self.names.whole)(g) {
                    None => "its module does not export it, or the name means something else here"
                        .to_string(),
                    Some(path) => format!(
                        "`{path}` is refused here. Bring it in by a `use` line if a module passes it on, and ask again"
                    ),
                };
                return Err(Declined::Name(format!(
                    "`{}`, which this file cannot name: {why}",
                    g.name
                )));
            }
        };
        let whole = (self.names.whole)(g).filter(|_| is_whole);
        let whole = by_a_line.map(|it| it.name.clone()).or(whole);
        let mut s = whole.unwrap_or_else(|| crate::names::written(&name).into_owned());
        if !self.items.iter().any(|(_, i)| std::ptr::eq(*i, g)) {
            self.items.push((s.clone(), g));
        }
        let mut any = false;
        for (i, a) in args.iter().enumerate().skip(skip + silent) {
            match g.telescope.get(i - skip) {
                Some(Some(b)) => {
                    if self.implicits {
                        let a = self.term(*a, false)?;
                        s.push(' ');
                        s.push_str(&b.given(a));
                        any = true;
                    }
                }
                _ => {
                    s.push(' ');
                    s.push_str(&self.term(*a, true)?);
                    any = true;
                }
            }
        }
        Ok((s, any))
    }

    /// `args`, the arguments of a twin, as the arguments of the `abbrev` whose body is `wrapper`.
    fn at_all_its_parameters(
        &self,
        wrapper: &crate::elab::twin::Wrapper,
        args: &[TmId],
    ) -> Result<Vec<TmId>, Declined> {
        let short =
            Declined::Form("a definition that antt generated, at fewer arguments than it takes");
        let ts = self.names.terms;
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let (mut told, mut whole) = (args.iter(), Vec::new());
        for p in 0..wrapper.lambdas {
            whole.push(match wrapper.kept.contains(&p) {
                true => *told.next().ok_or(short.clone())?,
                false => {
                    let ix = (self.scope.len()).checked_sub(1 + proofs + p as usize);
                    ts.add(K::Var(antt_terms::syntax::Ix(
                        ix.ok_or(short.clone())? as u32
                    )))
                }
            });
        }
        whole.extend(told);
        Ok(whole)
    }

    /// The declared name, less the named blocks that it shares with the blank's declaration.
    fn inside_its_blocks(&self, g: &'a Global) -> &'a str {
        let both = g.module.blocks.iter().zip(&*self.blocks.blocks);
        let shared = both.take_while(|(a, b)| a.0 == b.0);
        let named = shared.filter(|it| it.0.0.module.is_named()).count();
        g.name.splitn(named + 1, '.').last().unwrap_or(&g.name)
    }

    /// How many leading arguments of `g` are the parameters of the `module _` blocks that it shares
    /// with the blank's declaration.
    fn silent_parameters(&self, g: &Global, args: &[TmId]) -> Result<usize, Declined> {
        let shared = (g.module.blocks.iter().zip(&*self.blocks.blocks))
            .take_while(|(a, b)| a.0 == b.0)
            .count();
        let params: usize = g.module.blocks[..shared].iter().map(|b| b.2 as usize).sum();
        // (the block's parameters are the context's outermost entries, in order, after an `unfolding` line's proof)
        let ts = self.names.terms;
        let depth = self.scope.len();
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let own = (args.iter().take(params).enumerate()).all(
            |(i, a)| matches!(ts.get(*a), K::Var(ix) if ix.0 as usize + 1 + proofs + i == depth),
        );
        if own && args.len() >= params {
            Ok(params)
        } else {
            Err(Declined::Form(
                "a name of the enclosing `mod _` block applied to other parameters than the block's own",
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::session::{CheckOptions, Status, check_file_with};
    use antt_terms::StackBudget;

    /// A term that nests deeper than the stack that is left can follow is declined for that. With
    /// stack enough the same term is declined for its length.
    #[test]
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "read after the end, never inside a group's elaboration"
    )]
    fn a_term_too_deep_for_the_stack_that_is_left_is_declined() {
        let n = 20_000;
        let text = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev big : ℕ\nbig = {}zero{}\n",
            "suc (".repeat(n),
            ")".repeat(n)
        );
        antt_terms::with_large_stack(move |all| {
            let limits = antt_terms::store::Limits::on(all);
            let c = check_file_with(&text, CheckOptions::under(limits));
            assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
            let big = crate::tests::own("big");
            let big = c.globals.lookup(&big).and_then(|d| c.globals.def(d));
            let body = big.and_then(|d| d.body.term()).expect("big has a body");
            let written = |stack: StackBudget| {
                let names = Names {
                    terms: c.globals.terms(),
                    rows: super::super::rows_of(&c).by_item,
                    qualifier: &|_| None,
                    whole: &|_| None,
                    leaf: &|_, _| String::new(),
                    parameters: &|_| 0,
                    twin: &|_| None,
                    no_value: Box::new(|_| true),
                    name_as: Default::default(),
                    doubtful: Default::default(),
                    stack,
                };
                let blank = crate::elab::Filled {
                    blank: crate::elab::Blank::Underscore,
                    of: String::new(),
                    head: None,
                    named: None,
                    blocks: Default::default(),
                    binder: Default::default(),
                    site: Default::default(),
                    written: Vec::new(),
                    bound_as: Vec::new(),
                    solution: None,
                    at_a_limit: false,
                    level_names: Vec::new(),
                    by_lines: Vec::new(),
                    shown: None,
                };
                write(&names, false, &blank, body, false).map(|w| w.text)
            };
            assert_eq!(written(all), Err(Declined::Long));
            // (the least budget there is: 1 MiB to run in)
            let short = written(StackBudget::at_thread_entry(2 * StackBudget::MARGIN));
            assert!(matches!(short, Err(Declined::Limit(_))), "{short:?}");
        });
    }
}
