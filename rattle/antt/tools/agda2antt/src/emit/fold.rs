// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Folding inline pattern-matching λs behind private definitions.
//!
//! Agda lifts every 'λ { p̄ → e }' to a top-level definition over its free variables and
//! refers to it by name; reflection hands it back as an anonymous 'pat-lam' with those
//! variables already substituted, which printed at each use is the λ over an 'elim' it
//! denotes. Where such a λ eliminates an indexed family and stands inside a type — the
//! endpoints of a 'funExt', the argument of a motive — antt elaborates, reads back and
//! kernel-checks the whole lowered eliminator at every copy. This module restores Agda's
//! sharing where the emitter knows the λ's type: the λ becomes a private top-level definition
//! printed before the declaration it serves, as Agda has it (not a where-bound one, which antt
//! elaborates as dearly as the inline λ), parameterized by the variables and levels it
//! mentions, and each occurrence, including textually identical λs Agda lifted separately, is
//! that definition applied; the types of later arguments of the same head are instantiated with
//! the definition's name, so they stay folded too. A λ keeps its definition only if it is used
//! twice (a use inside another definition's type counts); one used once, one whose type is not
//! known (not the argument of a head whose Agda type the emitter has), one in a data or record
//! declaration or under a face is printed inline.

use super::Emitter;
use super::cx::{Cx, LocalKind};
use crate::antt::{self, EArg, Ex, LamB, Lvl};
use crate::syntax::{Arg, Clause, Pattern, QName, Term, db};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// One declaration's folded λs, in printing order (each mentions only top-level names and
/// earlier entries).
#[derive(Default, Debug)]
pub struct Block {
    /// (key, name, printed text) per helper
    pub helpers: Vec<(String, String, String)>,
    /// canonical text ↦ helper name
    keys: HashMap<String, String>,
    names: Vec<String>,
    /// on a later rendering of the declaration: the keys worth a helper (None: every candidate)
    allow: Option<HashSet<String>>,
    /// names taken over from the first rendering whose text has not been rendered yet: an
    /// occurrence of unknown type may use one before the occurrence that states its type comes
    pending: HashSet<String>,
    /// clause keys shared by helpers of different types
    ambiguous: HashSet<String>,
}

/// Helper names renumbered from ₀ per base, in block order — candidates that did not earn their
/// place would otherwise leave gaps — in the helpers' own texts and in 'others' (the
/// declaration's). A helper keeps a name it already has; any other new name is skipped when
/// 'taken' says yes to it (decl::emit passes Emitter::name_taken, the names this rendering gave
/// to folded λs aside) or when the texts already use it for something else. The
/// texts are rewritten token by token; a variable's binder in them cannot be spelled like a
/// helper (names.rs sanitize_binder).
pub fn renumber(
    helpers: &mut [(String, String, String)],
    others: &mut [&mut String],
    taken: impl Fn(&str) -> bool,
) {
    let delim = |c: char| c.is_whitespace() || "(){}[],".contains(c);
    // every token of the texts that is not a helper's current name: a helper's new name must
    // not be one of them
    let names: HashSet<&str> = helpers.iter().map(|(_, name, _)| name.as_str()).collect();
    let present: HashSet<&str> = helpers
        .iter()
        .map(|(_, _, text)| text.as_str())
        .chain(others.iter().map(|o| o.as_str()))
        .flat_map(|t| t.split(delim))
        .filter(|w| !names.contains(w))
        .collect();
    let mut next: HashMap<String, usize> = HashMap::new();
    let mut map: HashMap<String, String> = HashMap::new();
    for (_, name, _) in helpers.iter() {
        let Some((base, _)) = name.rsplit_once("-λ") else {
            continue;
        };
        let k = next.entry(base.to_string()).or_default();
        let mut new = format!("{base}-λ{}", crate::names::subscript(*k));
        // a name another declaration of the module already took (two operators whose bases
        // coincide), or one the texts already use for something else, is skipped
        while (taken(&new) || present.contains(new.as_str())) && new != *name {
            *k += 1;
            new = format!("{base}-λ{}", crate::names::subscript(*k));
        }
        *k += 1;
        if new != *name {
            map.insert(name.clone(), new);
        }
    }
    if map.is_empty() {
        return;
    }
    let sub = |t: &str| -> String {
        let mut out = String::with_capacity(t.len());
        let mut word = String::new();
        for c in t.chars() {
            if delim(c) {
                out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
                word.clear();
                out.push(c);
            } else {
                word.push(c);
            }
        }
        out.push_str(map.get(&word).map_or(word.as_str(), |n| n.as_str()));
        out
    };
    for h in helpers.iter_mut() {
        if let Some(n) = map.get(&h.1) {
            h.1 = n.clone();
        }
        h.2 = sub(&h.2);
    }
    for o in others.iter_mut() {
        **o = sub(o);
    }
}

/// The name of a Term::Meta that stands for a folded λ applied to its parameters is
/// MARK + "<number of leading level arguments>:" + the helper's name (the emitter's own term,
/// never Agda's: Agda's metavariable names are "_N").
pub const MARK: &str = "folded:";

/// (levels, name) of a marked Meta's name, None for any other.
pub fn marked(meta: &str) -> Option<(usize, &str)> {
    let (n, name) = meta.strip_prefix(MARK)?.split_once(':')?;
    Some((n.parse().ok()?, name))
}

impl Block {
    /// Every name this rendering gave to a folded λ, kept as a helper or not.
    pub fn names(&self) -> &[String] {
        &self.names
    }

    /// The keys of the helpers that earn their place: used at least twice across the
    /// declaration's text and the other helpers' texts (signatures included — a use inside a
    /// type is what antt would otherwise copy; that text counts even when its own helper is
    /// then not kept, since antt builds that type for the inline λ just the same). A helper
    /// used once is an inline λ with a signature to check on top.
    pub fn worth_keeping(&self, decl: &str) -> HashSet<String> {
        let count = |name: &str| -> usize {
            let in_text = |t: &str| {
                t.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                    .filter(|w| *w == name)
                    .count()
            };
            in_text(decl)
                + self
                    .helpers
                    .iter()
                    .map(|(_, _, t)| in_text(t))
                    .sum::<usize>()
        };
        self.helpers
            .iter()
            // its own text names it twice (signature and left-hand side)
            .filter(|(_, name, _)| count(name) >= 4)
            .map(|(k, _, _)| k.clone())
            .collect()
    }
    /// May a helper with this key be created in this rendering? (Any in the first; afterward
    /// only one found worth keeping.)
    pub fn may_create(&self, key: &str) -> bool {
        self.allow.as_ref().is_none_or(|a| a.contains(key))
    }
    pub fn keys(&self) -> HashSet<String> {
        self.helpers.iter().map(|(k, _, _)| k.clone()).collect()
    }
    /// Every helper's text rendered, and none naming a later one (a module is read in order).
    pub fn complete(&self) -> bool {
        self.pending.is_empty()
            && self.helpers.iter().enumerate().all(|(i, (_, _, t))| {
                self.helpers[i + 1..]
                    .iter()
                    .all(|(_, later, _)| !mentions(t, later))
            })
    }
}

/// The declaration being rendered, as far as folding needs to know it.
#[derive(Clone, Debug)]
pub struct Frame {
    /// the declaration: a λ that mentions it stays inline (its definition would print before it)
    pub avoid: Vec<QName>,
    /// base of the helpers' names: the declaration's own
    pub base: String,
    /// the names no binder of the declaration may capture (the module's set, emit_module): the
    /// helpers' text is rendered against these, not against
    /// whatever the occurrence's context has added, so that one λ renders alike everywhere
    pub taboo: HashSet<String>,
}

#[derive(Default, Debug)]
pub struct State {
    blocks: Vec<Block>,
    frames: Vec<(usize, Frame)>,
    /// positive while rendering the branches of a system: a λ there is checked under the
    /// face, its helper would not be
    pub under_face: usize,
    /// positive while rendering a helper's canonical key: no λ folds inside it, so that the
    /// clause part of a key does not depend on which other helpers exist (the type part still
    /// names a helper an earlier argument was folded to — rightly: that is the type)
    no_fold: usize,
}

impl State {
    /// A block for a declaration about to be rendered. 'again': the block of a previous
    /// rendering of the same declaration and the keys of its helpers to keep this time — with
    /// 'seed', their names are taken over from the start (so a use may precede the defining
    /// occurrence); either way nothing outside 'allow' is created.
    pub fn open_block(&mut self, again: Option<(&Block, &HashSet<String>, bool)>) {
        let mut b = Block::default();
        if let Some((prev, allow, seed)) = again {
            b.allow = Some(allow.clone());
            if seed {
                for (key, name, _) in &prev.helpers {
                    if allow.contains(key) {
                        b.names.push(name.clone());
                        b.pending.insert(name.clone());
                    }
                }
                for (k, n) in &prev.keys {
                    if b.pending.contains(n) {
                        b.keys.insert(k.clone(), n.clone());
                    }
                }
            }
            b.ambiguous = prev.ambiguous.clone();
        }
        self.blocks.push(b);
    }
    /// The innermost block, closed: its helpers ordered so that each follows the ones it names
    /// (the order they were rendered in, except where a name taken over was used early).
    pub fn close_block(&mut self) -> Block {
        let mut b = self.blocks.pop().unwrap_or_default();
        let mut placed: Vec<(String, String, String)> = Vec::new();
        let mut rest = std::mem::take(&mut b.helpers);
        while !rest.is_empty() {
            let ready = rest.iter().position(|(_, _, t)| {
                rest.iter()
                    .all(|(_, other, t2)| std::ptr::eq(t, t2) || !mentions(t, other))
            });
            match ready {
                Some(i) => placed.push(rest.remove(i)),
                // a cycle of mentions: keep the rest as rendered; 'complete' reports it
                None => break,
            }
        }
        placed.append(&mut rest);
        b.helpers = placed;
        b
    }
    /// A frame onto the innermost open block (no-op when none is open).
    pub fn push_frame(&mut self, f: Frame) {
        if let Some(b) = self.blocks.len().checked_sub(1) {
            self.frames.push((b, f));
        }
    }
    pub fn pop_frame(&mut self) {
        self.frames.pop();
    }
    pub fn has_frame(&self) -> bool {
        !self.frames.is_empty()
    }
    /// The helper names the innermost open block holds already (taken over from an earlier
    /// rendering of the declaration).
    pub fn names(&self) -> &[String] {
        self.blocks.last().map_or(&[], |b| b.names.as_slice())
    }
}

/// Free de Bruijn indices of t (relative to t's own context), shifted down by 'under'.
fn free(t: &Term, under: usize, out: &mut BTreeSet<usize>) {
    fn args(a: &[Arg<Rc<Term>>], under: usize, out: &mut BTreeSet<usize>) {
        a.iter().for_each(|x| free(&x.value, under, out))
    }
    match t {
        Term::Var(x, a) => {
            if *x >= under {
                out.insert(*x - under);
            }
            args(a, under, out)
        }
        Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a, under, out),
        Term::Lam(_, _, b) => free(b, under + 1, out),
        Term::PatLam(cs, a) => {
            args(a, under, out);
            for c in cs {
                for (i, b) in c.tel.iter().enumerate() {
                    free(&b.ty, under + i, out);
                }
                let n = c.tel.len();
                c.pats
                    .iter()
                    .for_each(|p| free_pat(&p.value, under + n, out));
                if let Some(b) = &c.body {
                    free(b, under + n, out);
                }
            }
        }
        Term::Pi(a, _, b) => {
            free(&a.value, under, out);
            free(b, under + 1, out);
        }
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
            free(l, under, out)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

fn free_pat(p: &Pattern, under: usize, out: &mut BTreeSet<usize>) {
    match p {
        Pattern::Con(_, ps) => ps.iter().for_each(|a| free_pat(&a.value, under, out)),
        Pattern::Dot(t) => free(t, under, out),
        _ => {}
    }
}

fn mentions_def(t: &Term, qs: &[QName]) -> bool {
    fn args(a: &[Arg<Rc<Term>>], qs: &[QName]) -> bool {
        a.iter().any(|x| mentions_def(&x.value, qs))
    }
    fn pat(p: &Pattern, qs: &[QName]) -> bool {
        match p {
            Pattern::Con(c, ps) => qs.contains(c) || ps.iter().any(|a| pat(&a.value, qs)),
            Pattern::Dot(t) => mentions_def(t, qs),
            Pattern::Proj(q) => qs.contains(q),
            _ => false,
        }
    }
    match t {
        Term::Var(_, a) | Term::Meta(_, a) => args(a, qs),
        Term::Con(c, a) | Term::Def(c, a) => qs.contains(c) || args(a, qs),
        Term::Lam(_, _, b) => mentions_def(b, qs),
        Term::PatLam(cs, a) => {
            args(a, qs)
                || cs.iter().any(|c| {
                    c.tel.iter().any(|b| mentions_def(&b.ty, qs))
                        || c.pats.iter().any(|p| pat(&p.value, qs))
                        || c.body.as_ref().is_some_and(|b| mentions_def(b, qs))
                })
        }
        Term::Pi(a, _, b) => mentions_def(&a.value, qs) || mentions_def(b, qs),
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
            mentions_def(l, qs)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
    }
}

/// σ for db::subst over a context of 'len' locals: position p ↦ its index among 'kept' (the
/// reduced context, listed outermost first), anything else ↦ Unknown.
fn sigma(len: usize, kept: &[usize]) -> Vec<Rc<Term>> {
    let k = kept.len();
    (0..len)
        .map(|i| {
            let p = len - 1 - i;
            Rc::new(match kept.iter().position(|q| *q == p) {
                Some(q) => Term::Var(k - 1 - q, vec![]),
                None => Term::Unknown,
            })
        })
        .collect()
}

fn has_unknown(t: &Term) -> bool {
    fn args(a: &[Arg<Rc<Term>>]) -> bool {
        a.iter().any(|x| has_unknown(&x.value))
    }
    match t {
        Term::Unknown => true,
        Term::Var(_, a) | Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => args(a),
        Term::Lam(_, _, b) => has_unknown(b),
        Term::PatLam(cs, a) => {
            args(a)
                || cs.iter().any(|c| {
                    c.tel.iter().any(|b| has_unknown(&b.ty))
                        || c.body.as_ref().is_some_and(|b| has_unknown(b))
                })
        }
        Term::Pi(a, _, b) => has_unknown(&a.value) || has_unknown(b),
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => has_unknown(l),
        Term::Sort(_) | Term::Lit(_) => false,
    }
}

/// Does the text name the helper (as a whole token)?
fn mentions(text: &str, name: &str) -> bool {
    text.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
        .any(|w| w == name)
}

/// Binder names all "x": two λs (or types) that differ only in Agda's name suggestions get
/// one canonical text.
fn anon(t: &Term) -> Term {
    fn args(a: &[Arg<Rc<Term>>]) -> Vec<Arg<Rc<Term>>> {
        a.iter()
            .map(|x| Arg {
                info: x.info,
                value: Rc::new(anon(&x.value)),
            })
            .collect()
    }
    fn pat(p: &Pattern) -> Pattern {
        match p {
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: pat(&a.value),
                    })
                    .collect(),
            ),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(anon(t))),
            other => other.clone(),
        }
    }
    match t {
        Term::Var(x, a) => Term::Var(*x, args(a)),
        Term::Con(c, a) => Term::Con(c.clone(), args(a)),
        Term::Def(c, a) => Term::Def(c.clone(), args(a)),
        Term::Meta(c, a) => Term::Meta(c.clone(), args(a)),
        Term::Lam(v, _, b) => Term::Lam(*v, "x".into(), Rc::new(anon(b))),
        Term::PatLam(cs, a) => Term::PatLam(
            cs.iter()
                .map(|c| Clause {
                    tel: c
                        .tel
                        .iter()
                        .map(|b| crate::syntax::Binder {
                            name: "x".into(),
                            ty: Rc::new(anon(&b.ty)),
                        })
                        .collect(),
                    pats: c
                        .pats
                        .iter()
                        .map(|a| Arg {
                            info: a.info,
                            value: pat(&a.value),
                        })
                        .collect(),
                    body: c.body.as_ref().map(|b| Rc::new(anon(b))),
                })
                .collect(),
            args(a),
        ),
        Term::Pi(a, _, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(anon(&a.value)),
            },
            "x".into(),
            Rc::new(anon(b)),
        ),
        Term::Sort(crate::syntax::Sort::Set(l)) => {
            Term::Sort(crate::syntax::Sort::Set(Rc::new(anon(l))))
        }
        Term::Sort(crate::syntax::Sort::Prop(l)) => {
            Term::Sort(crate::syntax::Sort::Prop(Rc::new(anon(l))))
        }
        other => other.clone(),
    }
}

/// The emitter state a rendering writes to besides its output, so that an abandoned or repeated
/// rendering leaves no trace — including the λs it folded into the open block.
pub struct Snapshot {
    holes: usize,
    refs: std::collections::BTreeSet<QName>,
    support: std::collections::BTreeSet<&'static str>,
    support2: std::collections::BTreeSet<&'static str>,
    elim_on: HashSet<QName>,
    pattern_vars: std::collections::BTreeSet<String>,
    invented: std::collections::BTreeMap<String, bool>,
    paths: std::collections::BTreeSet<&'static str>,
    block: Option<BlockMark>,
}

/// The innermost open block's state at a snapshot.
struct BlockMark {
    index: usize,
    helpers: usize,
    names: usize,
    keys: HashMap<String, String>,
    pending: HashSet<String>,
    ambiguous: HashSet<String>,
}

impl Emitter<'_> {
    pub fn snapshot(&self) -> Snapshot {
        let st = self.fold.borrow();
        Snapshot {
            holes: self.holes.borrow().len(),
            refs: self.refs.borrow().clone(),
            support: self.support.borrow().clone(),
            support2: self.support2.borrow().clone(),
            elim_on: self.elim_on.borrow().clone(),
            pattern_vars: self.pattern_vars.borrow().clone(),
            invented: self.invented.borrow().clone(),
            paths: self.paths.borrow().clone(),
            block: st.blocks.last().map(|b| BlockMark {
                index: st.blocks.len() - 1,
                helpers: b.helpers.len(),
                names: b.names.len(),
                keys: b.keys.clone(),
                pending: b.pending.clone(),
                ambiguous: b.ambiguous.clone(),
            }),
        }
    }

    pub fn restore(&self, s: &Snapshot) {
        self.holes.borrow_mut().truncate(s.holes);
        *self.refs.borrow_mut() = s.refs.clone();
        *self.support.borrow_mut() = s.support.clone();
        *self.support2.borrow_mut() = s.support2.clone();
        *self.elim_on.borrow_mut() = s.elim_on.clone();
        *self.pattern_vars.borrow_mut() = s.pattern_vars.clone();
        *self.invented.borrow_mut() = s.invented.clone();
        *self.paths.borrow_mut() = s.paths.clone();
        let mut st = self.fold.borrow_mut();
        if let Some(mark) = &s.block
            && st.blocks.len() == mark.index + 1
        {
            let b = &mut st.blocks[mark.index];
            b.helpers.truncate(mark.helpers);
            b.names.truncate(mark.names);
            b.keys = mark.keys.clone();
            b.pending = mark.pending.clone();
            b.ambiguous = mark.ambiguous.clone();
        }
    }

    /// A pattern λ met while rendering a function declaration; 'expected' is its Agda type
    /// here, None where it is applied to arguments or no type is stated. Returns the private
    /// definition that stands for it — an existing one of the declaration, or, the type known,
    /// a new one — applied to the levels and variables the λ mentions, twice: as surface
    /// syntax, and as an Agda term (a marked Meta) for the types of later arguments to carry.
    /// None: print the λ inline.
    pub fn fold_pat_lam(
        &self,
        expected: Option<&Rc<Term>>,
        clauses: &[Clause],
        cx: &mut Cx,
        m: &str,
    ) -> Option<(Ex, Rc<Term>)> {
        let (bi, frame) = {
            let st = self.fold.borrow();
            if st.under_face > 0 || st.no_fold > 0 {
                return None;
            }
            let (bi, f) = st.frames.last()?;
            (*bi, f.clone())
        };
        // only the kind pat_lam prints as an 'elim': one clause of irrefutable patterns is a
        // λ with tuple binders, cheap wherever it stands; 'λ ()' is 'λ x. elim x [ ]' at
        // whatever type, nothing to share and no clause to tell two of them apart by
        let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
        if live.is_empty()
            || (live.len() == 1 && live[0].pats.iter().all(|p| self.irrefutable_pat(&p.value)))
            // a copattern λ is a record literal, not an eliminator
            || live
                .iter()
                .any(|c| matches!(c.pats.first().map(|p| &p.value), Some(Pattern::Proj(_))))
        {
            return None;
        }
        let whole = Term::PatLam(clauses.to_vec(), vec![]);
        if mentions_def(&whole, &frame.avoid)
            || expected.is_some_and(|e| mentions_def(e, &frame.avoid))
        {
            return None;
        }
        let len = cx.locals.len();
        // nothing to find and nothing to create: spare the key rendering
        if expected.is_none() && self.fold.borrow().blocks[bi].keys.is_empty() {
            return None;
        }
        // the definition's parameters: every local the λ (and its type) mention, closed under
        // what their own types mention; None when one of them has nothing a parameter could be
        // declared at (a λ-bound variable of unknown type, a face proof, a record self)
        let params_of = |roots: BTreeSet<usize>| -> Option<Vec<usize>> {
            let mut params: BTreeSet<usize> = BTreeSet::new();
            let mut work: Vec<usize> = roots
                .iter()
                .filter_map(|i| len.checked_sub(1 + i))
                .collect();
            while let Some(p) = work.pop() {
                if !params.insert(p) {
                    continue;
                }
                match &cx.locals[p].kind {
                    LocalKind::Dim | LocalKind::Level => {}
                    LocalKind::Term(Some(ty)) => {
                        let mut tv = BTreeSet::new();
                        free(ty, 0, &mut tv);
                        work.extend(tv.iter().filter_map(|i| p.checked_sub(1 + i)));
                    }
                    _ => return None,
                }
            }
            // levels lead (the prenex group), then the rest in context order, which respects
            // their types' dependencies
            let (mut lv, rest): (Vec<usize>, Vec<usize>) = params
                .into_iter()
                .partition(|p| matches!(cx.locals[*p].kind, LocalKind::Level));
            lv.extend(rest);
            Some(lv)
        };
        let mut fv = BTreeSet::new();
        free(&whole, 0, &mut fv);
        let own_params = params_of(fv.clone())?;
        if let Some(e) = expected {
            free(e, 0, &mut fv);
        }
        // an index past the context is the dump's error to report (the inline path does), not
        // a parameter
        if fv.iter().any(|i| *i >= len) {
            return None;
        }
        let params = params_of(fv)?;
        // a definition whose TYPE needs locals the λ itself does not mention gets a different
        // clause key, so that an occurrence of unknown type, which could not supply them,
        // never matches it
        let extra = params.len() - own_params.len();
        let nlev = params
            .iter()
            .filter(|p| matches!(cx.locals[**p].kind, LocalKind::Level))
            .count();
        // the reduced context: the parameters alone
        let reduced = |canonical: bool| -> Option<(Cx, Vec<String>)> {
            let mut rcx = Cx::new(frame.taboo.clone());
            for n in &self.fold.borrow().blocks[bi].names {
                rcx.taboo.insert(n.clone());
            }
            let mut pnames = Vec::new();
            for (q, &p) in params.iter().enumerate() {
                let l = &cx.locals[p];
                let kind = match &l.kind {
                    LocalKind::Term(Some(ty)) => {
                        let t = db::subst(ty, 0, &sigma(p, &params[..q]));
                        if has_unknown(&t) && !has_unknown(ty) {
                            return None;
                        }
                        let t = if canonical { anon(&t) } else { t };
                        LocalKind::Term(Some(Rc::new(t)))
                    }
                    other => other.clone(),
                };
                let level = matches!(kind, LocalKind::Level);
                let name = match (canonical, level) {
                    (true, true) => super::cx::level_name("ℓ", &pnames),
                    (true, false) => rcx.fresh(&format!("𝑝{q}")),
                    (false, true) => super::cx::level_name(&l.name, &pnames),
                    (false, false) => rcx.fresh(&l.name),
                };
                rcx.push(name.clone(), kind);
                pnames.push(name);
            }
            Some((rcx, pnames))
        };
        let sg = sigma(len, &params);
        let Term::PatLam(clauses_r, _) = db::subst(&whole, 0, &sg) else {
            return None;
        };
        let expected_r = expected.map(|e| Rc::new(db::subst(e, 0, &sg)));
        // In the reduced context: the level group "{ℓ …}", the parameter telescope
        // "(p : T) → …", the λ's type, and one clause binding the parameters and the λ's own
        // binders. 'canonical' renders the key: invented names, Agda's name suggestions erased,
        // no λ folded inside.
        let render = |name: &str,
                      canonical: bool,
                      ety: Option<&Rc<Term>>|
         -> Option<(String, String, Option<String>, String)> {
            let (mut rcx, pnames) = reduced(canonical)?;
            let snap = self.snapshot();
            let saved = self.expected.borrow_mut().take();
            if canonical {
                self.fold.borrow_mut().no_fold += 1;
            }
            let (lv, tele, ety, clause) = {
                let mut tele = String::new();
                let all = rcx.locals.split_off(nlev);
                for (k, l) in all.iter().enumerate() {
                    let ty = match &l.kind {
                        LocalKind::Dim => "𝕀".to_string(),
                        LocalKind::Term(Some(t)) => antt::show(&self.term(t, &mut rcx, m)),
                        _ => unreachable!("parameters past the levels are dimensions or typed"),
                    };
                    tele.push_str(&format!("({} : {ty}) → ", pnames[nlev + k]));
                    rcx.locals.push(l.clone());
                }
                let lv = if nlev == 0 {
                    String::new()
                } else {
                    format!(" {}", crate::antt::braced(&pnames[..nlev].join(" ")))
                };
                let ety = ety.map(|e| {
                    let e = if canonical {
                        Rc::new(anon(e))
                    } else {
                        e.clone()
                    };
                    antt::show(&self.term(&e, &mut rcx, m))
                });
                let cs: Vec<Clause> = if canonical {
                    match anon(&Term::PatLam(clauses_r.clone(), vec![])) {
                        Term::PatLam(cs, _) => cs,
                        _ => unreachable!(),
                    }
                } else {
                    clauses_r.clone()
                };
                let (body, _) = self.pat_lam_open(&cs, &mut rcx, m);
                let (binders, body) = match body {
                    Ex::Lam(bs, b) => (bs.into_iter().map(|LamB::Plain(n)| n).collect(), *b),
                    other => (Vec::new(), other),
                };
                let lhs: Vec<&str> = std::iter::once(name)
                    .chain(pnames[nlev..].iter().map(|s| s.as_str()))
                    .chain(binders.iter().map(|s| s.as_str()))
                    .collect();
                (
                    lv,
                    tele,
                    ety,
                    format!("{} = {}", lhs.join(" "), antt::show(&body)),
                )
            };
            if canonical {
                self.fold.borrow_mut().no_fold -= 1;
            }
            *self.expected.borrow_mut() = saved;
            let placeholder = |t: &str| {
                t.split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                    .any(|w| w == "_")
            };
            // a hole, or a placeholder in what becomes a declared signature (nothing antt
            // would solve there): the λ stays inline
            if self.holes.borrow().len() > snap.holes
                || placeholder(&tele)
                || ety.as_deref().is_some_and(placeholder)
            {
                self.restore(&snap);
                return None;
            }
            Some((lv, tele, ety, clause))
        };
        // the key: the parameter telescope and the clause — what the λ IS; a definition is
        // reused for an occurrence of unknown type on that alone, for one of known type only
        // when the types agree too (textually equal λs Agda lifted separately need not share a
        // type)
        let snap0 = self.snapshot();
        let (klv, ktele, kety, kbody) = render("‹helper›", true, expected_r.as_ref())?;
        // the key is never printed: whatever rendering it referred to is not a reference
        self.restore(&snap0);
        // the clause telescope's types are part of what the λ is, though 'elim' does not
        // print them ('λ { (inl a) → a ; (inr b) → b }' at A ⊎ A and at B ⊎ B)
        let ktel: Vec<Vec<Term>> = match anon(&Term::PatLam(clauses_r.clone(), vec![])) {
            Term::PatLam(cs, _) => cs
                .iter()
                .map(|c| c.tel.iter().map(|b| (*b.ty).clone()).collect())
                .collect(),
            _ => unreachable!(),
        };
        let body_key = format!("{extra}\u{1}{klv}\u{1}{ktele}\u{1}{kbody}\u{1}{ktel:?}");
        let full_key = kety.as_ref().map(|e| format!("{body_key}\u{1}{e}"));
        let (existing, to_render) = {
            let st = self.fold.borrow();
            let b = &st.blocks[bi];
            match &full_key {
                Some(k) => match b.keys.get(k) {
                    // a name taken over from the previous rendering, met at an occurrence
                    // that states its type: its text is rendered now
                    Some(n) => (Some(n.clone()), b.pending.contains(n)),
                    None => (None, false),
                },
                // an occurrence of unknown type takes the definition with the same clauses —
                // unless two of different types share them, when the clauses do not say which
                None if b.ambiguous.contains(&body_key) => (None, false),
                None => (b.keys.get(&body_key).cloned(), false),
            }
        };
        let text = |name: &str| -> Option<String> {
            let (lv, tele, ety, clause) = render(name, false, expected_r.as_ref())?;
            Some(format!(
                "abbrev {name}{lv} : {tele}{}\n{clause}\n\n",
                ety.unwrap_or_default()
            ))
        };
        let name = match existing {
            Some(name) if to_render => {
                let Some(text) = text(&name) else {
                    self.restore(&snap0);
                    return None;
                };
                let mut st = self.fold.borrow_mut();
                let b = &mut st.blocks[bi];
                b.pending.remove(&name);
                b.helpers.push((full_key?, name.clone(), text));
                name
            }
            Some(n) => n,
            None => {
                let Some(full_key) = full_key else {
                    self.restore(&snap0);
                    return None;
                };
                if !self.fold.borrow().blocks[bi].may_create(&full_key) {
                    self.restore(&snap0);
                    return None;
                }
                let name = {
                    let st = self.fold.borrow();
                    let b = &st.blocks[bi];
                    // 'base-λₖ' from the block's size on (a name the block holds already, taken
                    // over from an earlier rendering, is no candidate)
                    let candidates = (b.names.len()..)
                        .map(|k| format!("{}-λ{}", frame.base, crate::names::subscript(k)))
                        .filter(|c| !b.names.contains(c));
                    self.invent(candidates, &cx.taboo, true)
                };
                let Some(text) = text(&name) else {
                    self.restore(&snap0);
                    return None;
                };
                let mut st = self.fold.borrow_mut();
                let b = &mut st.blocks[bi];
                b.keys.insert(full_key.clone(), name.clone());
                if b.keys.get(&body_key).is_some_and(|n| *n != name) {
                    b.ambiguous.insert(body_key.clone());
                }
                b.keys.entry(body_key).or_insert_with(|| name.clone());
                b.names.push(name.clone());
                b.helpers.push((full_key, name.clone(), text));
                name
            }
        };
        // at the occurrence: the definition applied to its levels and parameters under their
        // names here, and the same as an Agda term
        let marker = Rc::new(Term::Meta(
            format!("{MARK}{nlev}:{name}"),
            params
                .iter()
                .map(|p| super::cubical::vis(Rc::new(Term::Var(len - 1 - p, vec![]))))
                .collect(),
        ));
        let mut args: Vec<EArg> = Vec::new();
        if nlev > 0 {
            args.push(EArg::Lvls(
                params[..nlev]
                    .iter()
                    .map(|p| Lvl::Var(cx.locals[*p].name.clone()))
                    .collect(),
            ));
        }
        args.extend(
            params[nlev..]
                .iter()
                .map(|p| EArg::Ex(Ex::name(cx.locals[*p].name.clone()))),
        );
        self.fired("folded-λ");
        Some((Ex::app(Ex::name(name), args), marker))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{ArgInfo, Binder, Visibility};

    fn v(i: usize) -> Rc<Term> {
        Rc::new(Term::Var(i, vec![]))
    }
    fn arg(t: Rc<Term>) -> Arg<Rc<Term>> {
        Arg {
            info: ArgInfo {
                visibility: Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: t,
        }
    }

    #[test]
    fn free_variables_are_counted_past_each_binder() {
        // λ y. x₂ (λ z. y x₄) — free 1 and 2: x₂ stands under one binder, x₄ under two
        let t = Term::Lam(
            Visibility::Visible,
            "y".into(),
            Rc::new(Term::Var(
                2,
                vec![arg(Rc::new(Term::Lam(
                    Visibility::Visible,
                    "z".into(),
                    Rc::new(Term::Var(1, vec![arg(v(4))])),
                )))],
            )),
        );
        let mut out = BTreeSet::new();
        free(&t, 0, &mut out);
        assert_eq!(out.into_iter().collect::<Vec<_>>(), vec![1, 2]);
        // a pattern λ's clause body sees its telescope; telescope entry i sees i entries
        let cl = Clause {
            tel: vec![
                Binder {
                    name: "a".into(),
                    ty: v(0),
                },
                Binder {
                    name: "b".into(),
                    ty: v(0),
                },
            ],
            pats: vec![],
            body: Some(Rc::new(Term::Var(1, vec![arg(v(2)), arg(v(5))]))),
        };
        let mut out = BTreeSet::new();
        free(&Term::PatLam(vec![cl], vec![]), 0, &mut out);
        // tel[0]'s type v(0) is free 0; tel[1]'s v(0) is tel[0]; body's 1,2,5 are a, free 0, free 3
        assert_eq!(out.into_iter().collect::<Vec<_>>(), vec![0, 3]);
    }

    #[test]
    fn reindexing_keeps_the_chosen_positions_in_their_new_order() {
        // a context of 5 locals (positions 0..5, index = 4 - position); keep positions 1, 4, 2
        // in that order: position 1 ↦ index 2, 4 ↦ 1, 2 ↦ 0; the rest ↦ Unknown
        let sg = sigma(5, &[1, 4, 2]);
        let t = Term::Var(3, vec![arg(v(0)), arg(v(2)), arg(v(4))]); // positions 1, 4, 2, 0
        let r = db::subst(&t, 0, &sg);
        assert_eq!(
            r,
            Term::Var(2, vec![arg(v(1)), arg(v(0)), arg(Rc::new(Term::Unknown))])
        );
        assert!(has_unknown(&r) && !has_unknown(&t));
    }

    #[test]
    fn name_suggestions_do_not_tell_terms_apart() {
        let a = Term::Pi(arg(v(0)), "i".into(), Rc::new(Term::Var(0, vec![])));
        let b = Term::Pi(arg(v(0)), "x'".into(), Rc::new(Term::Var(0, vec![])));
        assert_ne!(a, b);
        assert_eq!(anon(&a), anon(&b));
    }

    #[test]
    fn surviving_helpers_are_renumbered_per_base_wherever_they_are_named() {
        let mut hs = vec![
            ("k".into(), "f-λ₂".into(), "f-λ₂ : A\nf-λ₂ x = x".into()),
            (
                "k'".into(),
                "g-λ₅".into(),
                "g-λ₅ : P (f-λ₂ a)\ng-λ₅ = b".into(),
            ),
            (
                "k″".into(),
                "f-λ₁₀".into(),
                "f-λ₁₀ : A\nf-λ₁₀ y = (f-λ₂ y)".into(),
            ),
        ];
        let mut rhs = "h {f = f-λ₂} (g-λ₅) f-λ₁₀".to_string();
        renumber(&mut hs, &mut [&mut rhs], |n| n == "g-λ₀");
        assert_eq!(rhs, "h {f = f-λ₀} (g-λ₁) f-λ₁");
        assert_eq!(hs[0].1, "f-λ₀");
        assert_eq!(hs[1].2, "g-λ₁ : P (f-λ₀ a)\ng-λ₁ = b");
        assert_eq!(hs[2].2, "f-λ₁ : A\nf-λ₁ y = (f-λ₀ y)");
    }

    #[test]
    fn later_renderings_create_only_what_was_found_worth_keeping_and_print_in_mention_order() {
        let h = |k: &str, n: &str, t: &str| (k.to_string(), n.to_string(), t.to_string());
        let mut st = State::default();
        // first rendering: anything may be created
        st.open_block(None);
        assert!(st.blocks[0].may_create("k1"));
        st.blocks[0]
            .helpers
            .push(h("k2", "f-λ1", "f-λ1 : P f-λ0\nf-λ1 = a"));
        st.blocks[0]
            .helpers
            .push(h("k1", "f-λ0", "f-λ0 : A\nf-λ0 = b"));
        st.blocks[0].keys.insert("k1".into(), "f-λ0".into());
        st.blocks[0].keys.insert("k2".into(), "f-λ1".into());
        let first = st.close_block();
        // closed in mention order: λ0 before the λ1 that names it
        assert_eq!(first.helpers[0].1, "f-λ0");
        assert!(first.complete());
        let allow = HashSet::from(["k1".to_string()]);
        // seeded: the kept name is pending until its defining occurrence renders it
        st.open_block(Some((&first, &allow, true)));
        assert!(st.blocks[0].pending.contains("f-λ0") && !st.blocks[0].pending.contains("f-λ1"));
        assert!(!st.close_block().complete());
        // unseeded (the last resort): nothing pending, creation restricted to the kept keys
        st.open_block(Some((&first, &allow, false)));
        assert!(st.blocks[0].may_create("k1") && !st.blocks[0].may_create("k2"));
        assert!(st.close_block().complete());
    }

    #[test]
    fn a_helper_is_worth_keeping_when_used_twice_beyond_its_own_text() {
        let mut b = Block::default();
        b.helpers.push((
            "k0".into(),
            "f-λ₀".into(),
            "f-λ₀ : (x : A) → B x\nf-λ₀ = (elim [ c ↦ d ])".into(),
        ));
        b.helpers.push((
            "k1".into(),
            "f-λ₁".into(),
            "f-λ₁ : (x : A) → P (f-λ₀ x) (g x)\nf-λ₁ = (elim [ c ↦ refl ])".into(),
        ));
        // f-λ₀: once in the right-hand side, once in f-λ₁'s signature — kept; f-λ₁: once — not
        let keep = b.worth_keeping("funExt {f = f-λ₀} {g = g} f-λ₁");
        assert_eq!(keep, HashSet::from(["k0".to_string()]));
        // any second use in the declaration's text counts
        let keep =
            b.worth_keeping("funExt {f = f-λ₀} {g = g} f-λ₁\n  where\n  h : Q f-λ₁\n  h = (f-λ₁)");
        assert_eq!(keep, b.keys());
    }
}
