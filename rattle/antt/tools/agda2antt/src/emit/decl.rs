// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: functions (clauses, copattern groups), data types with path constructors,
//! records.

use super::cx::{Cx, LocalKind, level_name};
use super::sig::{self, INTERVAL, ISONE, LEVEL, Sig, Slot, imp_name, is_def};
use super::term::{CORE_PATH, CORE_PATHP, PATH_EQ, PATHP, result_body};
use super::{Decl, Emitter};
use crate::antt::{self, Cof, Dim, Ex, LamB};
use crate::names::HOLE;
use crate::syntax::{Clause, Defn, Pattern, QName, Term, db};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

impl Emitter<'_> {
    /// Push the signature's binders into 'cx' (choosing names) and return the printed
    /// telescope pieces: (level names, binder texts "{x : A}" / "(x : A)" / "[φ]"), leaving
    /// the binders in scope so the caller can translate the result type.
    fn open_sig(
        &self,
        sig: &Sig,
        upto: usize,
        cx: &mut Cx,
        m: &str,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        let mut levels = Vec::new();
        let mut pieces = Vec::new();
        let mut names = Vec::new();
        // Every level parameter is written in front of the binders ('f {j} : (i : ℕ) → …'),
        // whichever place Agda gave it, and antt lets no term variable be spelled like a level
        // parameter in scope. So a term binder keeps off ALL of the signature's level names,
        // also off one that Agda binds after it, which Agda lets shadow the term variable
        // ('(j : ℕ) {j : Level}').
        let all_levels: Vec<String> = {
            let mut so_far = Vec::new();
            for b in sig.binders.iter().take(upto) {
                if b.slot == Slot::Level {
                    let n = level_name(&b.name, &so_far);
                    so_far.push(n);
                }
            }
            so_far
        };
        // (in the taboo from here on, so that a binder INSIDE an earlier binder's type keeps off
        // them as well, '(A : (j : ℕ) → Fin j → Set) {j : Level}'; they stay there: the levels
        // are in scope for the rest of the declaration)
        for level in &all_levels {
            cx.taboo.insert(level.clone());
        }
        for (k, b) in sig.binders.iter().take(upto).enumerate() {
            match b.slot {
                Slot::Level => {
                    let n = level_name(&b.name, &levels);
                    levels.push(n.clone());
                    cx.push(n.clone(), LocalKind::Level);
                    names.push(n);
                    // (a level has no binder to print the hole in)
                    if let Some(mark) = b.mark {
                        pieces.push(format!("(_ : {})", antt::show(&self.marked(mark))));
                    }
                }
                Slot::Dropped => {
                    let phi = match &*b.ty {
                        Term::Def(_, a) if a.len() == 1 => self.cof(&a[0].value, cx),
                        _ => None,
                    };
                    match phi {
                        Some(c) => pieces.push(format!("[ {} ]", antt::cof(&c))),
                        None => pieces.push(format!(
                            "({} : {})",
                            "o",
                            antt::show(&self.hole("IsOne of a non-cofibration"))
                        )),
                    }
                    cx.push("o".into(), LocalKind::Proof);
                    names.push("o".into());
                }
                Slot::Implicit => {
                    let n = imp_name(&b.name);
                    // a label spelled like a name already bound around this signature (a data type's
                    // parameter before its constructor's hidden argument): the label cannot be
                    // primed and that name is not this signature's to rename, so later uses of
                    // it here would mean the hidden argument. Its type is printed as the hole, so
                    // that antt does not admit the signature. (A never-written local, an IsOne
                    // proof or a record's 'self', is no such name.)
                    let is_level = all_levels.contains(&n);
                    let bound_around = cx.reserved.contains(&n)
                        || is_level
                        || cx.locals.iter().any(|l| {
                            l.name == n
                                && matches!(
                                    l.kind,
                                    LocalKind::Term(_) | LocalKind::Dim | LocalKind::Level
                                )
                        });
                    let ty = if is_level {
                        self.hole(format!(
                            "the hidden argument '{n}' of a signature here has the spelling of one of the signature's level parameters (which may be a name the converter gave a level that the source left unnamed); antt lets no term variable be spelled like a level parameter in scope, and a hidden argument's name is its label and cannot be changed. Rename the hidden argument, or name the level, in the Agda source."
                        ))
                    } else if bound_around {
                        self.hole(format!(
                            "the hidden argument '{n}' of a signature here has the spelling of a name already bound around it; a hidden argument's name is its label and cannot be changed, so later uses of '{n}' in that signature would mean the hidden argument. Rename the hidden argument in the Agda source."
                        ))
                    } else if let Some(mark) = b.mark {
                        self.marked(mark)
                    } else {
                        self.term(&b.ty, cx, m)
                    };
                    pieces.push(antt::braced(&format!("{n} : {}", antt::show(&ty))));
                    let kind = if is_def(&b.ty, INTERVAL) {
                        LocalKind::Dim
                    } else {
                        LocalKind::Term(Some(b.ty.clone()))
                    };
                    cx.push(n.clone(), kind);
                    names.push(n);
                }
                Slot::Explicit => {
                    let ty = match b.mark {
                        Some(mark) => self.marked(mark),
                        None => self.term(&b.ty, cx, m),
                    };
                    let kind = if is_def(&b.ty, INTERVAL) {
                        LocalKind::Dim
                    } else {
                        LocalKind::Term(Some(b.ty.clone()))
                    };
                    // a LATER hidden argument's name is a label (call sites write '{x' = …}') and
                    // cannot be primed, so this binder keeps off it: 'f : ℕ → (x : ℕ) {x' : ℕ} →
                    // x ≡ x' → ℕ': the unnamed binder prints x, and this x would print x'. (Only
                    // while this one binder is named: binders inside the types are not touched.)
                    // (the labels that join the taboo for this bind, to be taken out again after it)
                    let mut later: Vec<String> = Vec::new();
                    for b in sig.binders.iter().take(upto).skip(k + 1) {
                        if b.slot == Slot::Implicit {
                            let label = imp_name(&b.name);
                            if cx.taboo.insert(label.clone()) {
                                later.push(label);
                            }
                        }
                    }
                    let n = cx.bind(
                        if is_def(&b.ty, INTERVAL) && b.name == "_" {
                            "i"
                        } else {
                            &b.name
                        },
                        kind,
                    );
                    for l in later {
                        cx.taboo.remove(&l);
                    }
                    let shown = if b.mark.is_none() && is_def(&b.ty, INTERVAL) {
                        "𝕀".to_string()
                    } else {
                        antt::show(&ty)
                    };
                    pieces.push(format!("({n} : {shown})"));
                    names.push(n);
                }
            }
        }
        (levels, pieces, names)
    }

    /// The hole that stands for the type of a binder or a field that has a mark
    /// (crate::syntax::ArgInfo::mark), so that antt does not admit the declaration.
    pub(super) fn marked(&self, mark: &str) -> Ex {
        self.hole(format!("a binder or field that is {mark}"))
    }

    /// "name {ℓ…} : binders → result"
    fn signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        let (levels, pieces, _) = self.open_sig(sig, sig.binders.len(), cx, m);
        let result = self.term(&sig.result, cx, m);
        let result = match result {
            // a cubical subtype as a codomain must be parenthesized
            Ex::Sub(..) => format!("({})", antt::show(&result)),
            other => antt::show(&other),
        };
        cx.pop(sig.binders.len());
        let lv = if levels.is_empty() {
            String::new()
        } else {
            format!(" {}", antt::braced(&levels.join(" ")))
        };
        let mut ty = String::new();
        for p in pieces {
            ty.push_str(&p);
            ty.push_str(" → ");
        }
        ty.push_str(&result);
        format!("{local}{lv} : {ty}")
    }

    /// [`Self::signature_text`] of a definition that stands for one of Agda's: other modules may name it ('pub'),
    /// and it unfolds everywhere, as every definition does in Agda ('abbrev': in antt a definition is
    /// abstract unless it says otherwise).
    fn public_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        format!("abbrev pub {}", self.signature_text(local, sig, cx, m))
    }

    /// [`Self::signature_text`] of a helper that the emitter makes up: it is for its own module, and unfolds like
    /// the definition that it is a part of.
    fn helper_signature_text(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        format!("abbrev {}", self.signature_text(local, sig, cx, m))
    }
}

impl Emitter<'_> {
    pub fn open_sig_pub(
        &self,
        sig: &Sig,
        upto: usize,
        cx: &mut Cx,
        m: &str,
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        self.open_sig(sig, upto, cx, m)
    }
    pub fn signature_text_pub(&self, local: &str, sig: &Sig, cx: &mut Cx, m: &str) -> String {
        self.public_signature_text(local, sig, cx, m)
    }
}

/// Called directly after open_sig with the names it returned, for the left-hand side of a clause
/// the emitter writes itself ('{label = variable}'): a hidden argument's variable, which open_sig
/// spelled like its label, is primed, in 'names' and in the context's locals, where no binder
/// may take that spelling (Cx::taboo). Returns the labels.
pub(super) fn variables_beside_labels(sig: &Sig, names: &mut [String], cx: &mut Cx) -> Vec<String> {
    let base = cx.locals.len() - names.len();
    debug_assert!(
        names
            .iter()
            .zip(&cx.locals[base..])
            .all(|(n, l)| *n == l.name)
    );
    let labels = names.to_vec();
    for (j, name) in names.iter_mut().enumerate() {
        if sig.binders[j].slot != Slot::Implicit || !cx.taboo.contains(name.as_str()) {
            continue;
        }
        // (the local is still in scope under the old spelling, so this primes at least once)
        let variable = cx.fresh(name);
        cx.locals[base + j].name = variable.clone();
        *name = variable;
    }
    labels
}

pub fn emit(em: &Emitter<'_>, q: &QName, m: &str, cyclic: bool, taboo: &HashSet<String>) -> Decl {
    *em.current_def.borrow_mut() = Some(q.clone());
    let e = &em.lib.entries[q];
    let local = em
        .names
        .get(q)
        .map(|n| n.local.clone())
        .unwrap_or_else(|| q.text.to_string());
    let mk_cx = || Cx::new(taboo.clone());
    let text = match &e.defn {
        Defn::Function(clauses) => {
            let sig = em.sig(q).unwrap();
            if let Some(why) = em.clause_refused.get(q) {
                let mut cx = mk_cx();
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                em.hole(format!(
                    "a clause that does not match the binders of the function's type: {why}"
                ));
                format!("{head}\n{local} = ?")
            } else if cyclic {
                let mut cx = mk_cx();
                let head = em.public_signature_text(&local, &sig, &mut cx, m);
                let why =
                    em.cycle_reason.borrow().get(q).cloned().unwrap_or_else(|| {
                        "these functions call each other, and the converter writes no mutual block of functions".into()
                    });
                em.hole(format!("part of a mutually recursive group: {why}"));
                format!("{head}\n{local} = ?")
            } else {
                // (fold.rs) pattern λs of known type in the signature and body fold into private
                // definitions printed ahead of this one. Renderings: (0) discovers the
                // candidates; (1) takes all their names over from the start, so that uses
                // preceding the defining occurrence count, and measures which are worth
                // keeping; (2) keeps those, names taken over; (3) — only if (2) used a name it
                // never got to define, or names in a cycle — creates the kept ones afresh at
                // their defining occurrences, so every use follows a definition.
                let snap = em.snapshot();
                let avoid = vec![q.clone()];
                // an operator's name parts joined: '◌∙◌' gives '∙-λ₀', 'if◌then◌else◌'
                // 'if-then-else-λ₀' (and '◌-◌' 'f-λ₀', since "--" would begin a comment)
                let base = match local.trim_matches(HOLE).replace(HOLE, "-") {
                    b if b.is_empty() || b == "-" => "f".to_string(),
                    b => b,
                };
                let mut stage = 0;
                let mut again: Option<(super::fold::Block, HashSet<String>, bool)> = None;
                loop {
                    {
                        let mut st = em.fold.borrow_mut();
                        st.open_block(again.as_ref().map(|(b, k, s)| (b, k, *s)));
                        st.push_frame(super::fold::Frame {
                            avoid: avoid.clone(),
                            base: base.clone(),
                            taboo: taboo.clone(),
                        });
                        // this rendering's inventions start from the helper names taken over
                        let mut invented = em.invented.borrow_mut();
                        invented.clear();
                        invented.extend(st.names().iter().map(|n| (n.clone(), true)));
                    }
                    let mut cx = mk_cx();
                    let head = em.public_signature_text(&local, &sig, &mut cx, m);
                    let (pre, body) = function_body(em, q, &local, &sig, clauses, taboo, m);
                    let block = {
                        let mut st = em.fold.borrow_mut();
                        st.pop_frame();
                        st.close_block()
                    };
                    let mut text = format!("{pre}{head}\n{body}");
                    let redo = match stage {
                        0 => (!block.helpers.is_empty()).then(|| (block.keys(), true)),
                        1 => {
                            let keep = block.worth_keeping(&text);
                            (keep != block.keys() || !block.complete()).then_some((keep, true))
                        }
                        2 => (!block.complete()).then(|| {
                            (
                                again.as_ref().map(|a| a.1.clone()).unwrap_or_default(),
                                false,
                            )
                        }),
                        _ => None,
                    };
                    if let Some((keep, seed)) = redo {
                        em.restore(&snap);
                        again = Some((block, keep, seed));
                        stage += 1;
                        continue;
                    }
                    // (a new name may be one that this rendering gave a folded λ: the helpers
                    // that are kept are all renamed in one step, and a λ that is not kept
                    // has no definition)
                    let old: HashSet<String> = block.names().iter().cloned().collect();
                    let mut helpers = block.helpers;
                    super::fold::renumber(&mut helpers, &mut [&mut text], |n| {
                        !old.contains(n) && em.name_taken(n, taboo)
                    });
                    // the definitions made for this declaration are locals of this module too:
                    // the split's and the pointwise helper, and the folded λs under their
                    // final names
                    let mut locals = em.current_locals.borrow_mut();
                    for (name, top_level) in em.invented.borrow().iter() {
                        if *top_level && !old.contains(name) {
                            locals.insert(name.clone());
                        }
                    }
                    let mut out = String::new();
                    for (_, name, h) in helpers {
                        locals.insert(name);
                        out.push_str(&h);
                    }
                    out.push_str(&text);
                    break out;
                }
            }
        }
        Defn::Axiom => {
            let sig = em.sig(q).unwrap();
            let mut cx = mk_cx();
            let head = em.public_signature_text(&local, &sig, &mut cx, m);
            em.hole("an Agda postulate or builtin axiom (antt has no postulates)");
            format!("{head}\n{local} = ?")
        }
        Defn::Data { cons, .. } => data_decl(em, q, &local, em.uniform_pars(q), cons, taboo, m),
        Defn::Record { fields, .. } => record_decl(em, q, &local, fields, taboo, m),
        Defn::DataCons { .. } | Defn::Prim | Defn::Error => String::new(),
    };
    let holes = em.holes.borrow().clone();
    *em.current_def.borrow_mut() = None;
    if !holes.is_empty() {
        em.fired("hole");
    }
    Decl {
        name: q.clone(),
        text,
        paths: std::mem::take(&mut *em.paths.borrow_mut()),
        overridden: false,
        holes,
        skipped: None,
        pattern_vars: std::mem::take(&mut *em.pattern_vars.borrow_mut()),
    }
}

/// A telescope variable's kind from its Agda type.
fn kind_of(ty: &Rc<Term>) -> LocalKind {
    if is_def(ty, INTERVAL) {
        LocalKind::Dim
    } else if is_def(ty, LEVEL) {
        LocalKind::Level
    } else if matches!(&**ty, Term::Def(f, _) if f.is(ISONE)) {
        LocalKind::Proof
    } else {
        LocalKind::Term(Some(ty.clone()))
    }
}

struct ClauseCx {
    cx: Cx,
}

/// Name a clause's telescope: pattern variables at level slots take the signature's level
/// names, the rest get fresh names in telescope order. Returns the context (whole telescope
/// pushed) — de Bruijn index x is tel[len-1-x].
/// Variables AND dot patterns, in DFS order: Some(x) for a variable, None for a dot (the leaves a
/// shared copattern prefix is named by, so that clauses agree position for position).
fn visit_leaves(p: &Pattern, f: &mut impl FnMut(Option<usize>)) {
    match p {
        Pattern::Var(x) => f(Some(*x)),
        Pattern::Dot(_) => f(None),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_leaves(&a.value, f)),
        _ => {}
    }
}

/// An absurd clause brought to 'arity' patterns, the number every clause of the function is to
/// print: a trailing variable (or dot) pattern past it goes; an absurd or constructor pattern
/// there stays, and antt then refuses the function with its arity message (function_clauses
/// raises the arity so that this does not happen, but for a function with a plan (unlift.rs) or
/// without a split); a clause that is shorter is padded with variables.
fn absurd_clause_at_arity(cl: &Clause, arity: usize) -> Clause {
    let mut cl = cl.clone();
    while cl.pats.len() > arity
        && matches!(
            cl.pats.last().map(|a| &a.value),
            Some(Pattern::Var(_) | Pattern::Dot(_))
        )
    {
        cl.pats.pop();
    }
    while cl.pats.len() < arity {
        // the pad binder goes outermost, where no entry's type and no pattern reaches it
        let threshold = cl.tel.len();
        cl.tel.insert(
            0,
            crate::syntax::Binder {
                name: "x".into(),
                ty: Rc::new(Term::Unknown),
            },
        );
        cl.pats.push(crate::syntax::Arg {
            info: crate::syntax::ArgInfo {
                visibility: crate::syntax::Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: Pattern::Var(threshold),
        });
    }
    cl
}

/// A clause WITH a body brought up to 'arity' patterns, the number every clause of the function
/// is to print ('infos' says of each argument whether it is visible or hidden, read off a clause
/// that binds it): Agda lets the clauses of one
/// function bind different numbers of arguments where the type ends in a function type, and
/// antt wants them alike. A longer clause's trailing variables move right (function_clauses);
/// where they cannot (a constructor pattern stands there), the SHORTER clause gets a fresh
/// variable for each argument it does not bind and its right-hand side is applied to them:
/// 'f p̄ = e' and 'f p̄ x y = e x y' mean the same. The new variables are the innermost.
fn live_clause_at_arity(cl: &Clause, arity: usize, infos: &[crate::syntax::ArgInfo]) -> Clause {
    let mut cl = cl.clone();
    while cl.pats.len() < arity {
        let Some(info) = infos.get(cl.pats.len()).copied() else {
            break;
        };
        cl.tel.push(crate::syntax::Binder {
            name: "x".into(),
            ty: Rc::new(Term::Unknown),
        });
        for p in cl.pats.iter_mut() {
            p.value = shift_pat(&p.value, 0);
        }
        cl.pats.push(crate::syntax::Arg {
            info,
            value: Pattern::Var(0),
        });
        cl.body = cl.body.as_ref().map(|b| {
            Rc::new(db::apply(
                &db::shift(b, 1, 0),
                &[crate::syntax::Arg {
                    info,
                    value: Rc::new(Term::Var(0, Vec::new())),
                }],
            ))
        });
    }
    cl
}

/// p with every variable index ≥ threshold moved out by one (a binder was inserted there).
fn shift_pat(p: &Pattern, threshold: usize) -> Pattern {
    let bump = |x: usize| if x >= threshold { x + 1 } else { x };
    match p {
        Pattern::Var(x) => Pattern::Var(bump(*x)),
        Pattern::Absurd(x) => Pattern::Absurd(bump(*x)),
        Pattern::Dot(t) => Pattern::Dot(Rc::new(db::shift(t, 1, threshold))),
        Pattern::Con(c, ps) => Pattern::Con(
            c.clone(),
            ps.iter()
                .map(|a| crate::syntax::Arg {
                    info: a.info,
                    value: shift_pat(&a.value, threshold),
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

fn has_absurd(p: &Pattern) -> bool {
    let mut found = false;
    visit_absurd(p, &mut |_| found = true);
    found
}

fn visit_absurd(p: &Pattern, f: &mut impl FnMut(usize)) {
    match p {
        Pattern::Absurd(x) => f(*x),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_absurd(&a.value, f)),
        _ => {}
    }
}

/// The left-hand side of an absurd clause: as 'lhs', with the absurd pattern as a variable.
fn lhs_absurd(
    em: &Emitter<'_>,
    local: &str,
    sig: &Sig,
    cl: &Clause,
    from: usize,
    cx: &Cx,
    m: &str,
) -> Option<String> {
    fn deabsurd(p: &Pattern) -> Pattern {
        match p {
            Pattern::Absurd(x) => Pattern::Var(*x),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| crate::syntax::Arg {
                        info: a.info,
                        value: deabsurd(&a.value),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let cl2 = Clause {
        tel: cl.tel.clone(),
        pats: cl
            .pats
            .iter()
            .map(|a| crate::syntax::Arg {
                info: a.info,
                value: deabsurd(&a.value),
            })
            .collect(),
        body: None,
    };
    lhs(em, local, sig, &cl2, from, cl2.pats.len(), cx, m)
}

fn visit_vars(p: &Pattern, f: &mut impl FnMut(usize)) {
    match p {
        Pattern::Var(x) => f(*x),
        Pattern::Con(_, ps) => ps.iter().for_each(|a| visit_vars(&a.value, f)),
        _ => {}
    }
}

/// For a local whose name is a projection text such as '(r).fst.snd', the record binder it
/// projects from, 'r'; None for any other name. (clause_cx_ps names a record pattern's
/// variables this way; the binder itself is not a local.)
pub(super) fn record_binder_of(name: &str) -> Option<&str> {
    let (r, _) = name.strip_prefix('(')?.split_once(").")?;
    (!r.contains([' ', '('])).then_some(r)
}

/// Agda's unit pattern `tt` (the η-record ⊤'s constructor): binds and splits nothing.
fn is_tt(p: &Pattern) -> bool {
    matches!(p, Pattern::Con(c, ps) if c.is(super::term::TT) && ps.is_empty())
}

/// The variables that a constructor pattern of a declared (non-Σ) record binds, each with the
/// fields that lead to it, if every argument all the way down is a variable, Agda's unit pattern
/// 'tt', such a record pattern again, or a dot pattern; None otherwise. antt's records all have
/// η, so the callers print the whole pattern as one variable ('_' where it binds none).
///
/// A dot pattern inside binds nothing and is left out: another match in the clause determines
/// that field (fixtures/slips RecordDot). A pattern of dots and 'tt' only gives an empty list:
/// Agda 2.8.0 stores some dotted indices '.(f a b)' as such a one (fixtures/slips RecordIndexed).
pub(super) fn record_pattern_vars(
    em: &Emitter<'_>,
    p: &Pattern,
) -> Option<Vec<(Vec<QName>, usize)>> {
    let Pattern::Con(c, ps) = p else {
        return None;
    };
    let (owner, _) = em.ctors.get(c)?;
    let rec = em.records.get(owner)?;
    if em.is_sigma(owner) || ps.len() != rec.fields.len() {
        return None;
    }
    let mut out = Vec::new();
    for (a, f) in ps.iter().zip(&rec.fields) {
        match &a.value {
            Pattern::Var(x) => out.push((vec![f.clone()], *x)),
            Pattern::Dot(_) => {}
            q if is_tt(q) => {}
            q => {
                for (mut path, x) in record_pattern_vars(em, q)? {
                    path.insert(0, f.clone());
                    out.push((path, x));
                }
            }
        }
    }
    Some(out)
}

/// Call 'f' on the variables (record_pattern_vars) of every outermost pattern in 'p' that is
/// such a record pattern.
pub(super) fn visit_record_pats(
    em: &Emitter<'_>,
    p: &Pattern,
    f: &mut impl FnMut(&[(Vec<QName>, usize)]),
) {
    if let Pattern::Con(_, ps) = p {
        match record_pattern_vars(em, p) {
            Some(vars) => f(&vars),
            None => ps.iter().for_each(|a| visit_record_pats(em, &a.value, f)),
        }
    }
}

/// Two patterns of the same shape (constructors agree; variables anywhere match variables).
fn same_shape(p: &Pattern, q: &Pattern) -> bool {
    match (p, q) {
        (Pattern::Var(_) | Pattern::Dot(_), Pattern::Var(_) | Pattern::Dot(_)) => true,
        (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
            c == d
                && ps.len() == qs.len()
                && ps
                    .iter()
                    .zip(qs)
                    .all(|(a, b)| same_shape(&a.value, &b.value))
        }
        (Pattern::Proj(f), Pattern::Proj(g)) => f == g,
        (Pattern::Lit(a), Pattern::Lit(b)) => a == b,
        (Pattern::Absurd(_), Pattern::Absurd(_)) => true,
        _ => false,
    }
}

fn clause_cx(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
) -> ClauseCx {
    clause_cx_p(em, sig, cl, taboo, shared, None)
}

fn clause_cx_p(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
    prefix: Option<(usize, &[String])>,
) -> ClauseCx {
    clause_cx_ps(em, sig, cl, taboo, shared, prefix, None)
}

/// As clause_cx_p; 'skip' names a pattern position whose variables the prefix naming skips.
fn clause_cx_ps(
    em: &Emitter<'_>,
    sig: &Sig,
    cl: &Clause,
    taboo: &HashSet<String>,
    shared: &[(usize, String)],
    prefix: Option<(usize, &[String])>,
    skip: Option<usize>,
) -> ClauseCx {
    let n = cl.tel.len();
    let mut names: Vec<Option<(String, LocalKind)>> = vec![None; n];
    // level names in signature order
    let mut level_names: Vec<String> = Vec::new();
    for b in &sig.binders {
        if b.slot == Slot::Level {
            let nm = level_name(&b.name, &level_names);
            level_names.push(nm);
        }
    }
    let mut lvl_i = 0;
    for (k, p) in cl.pats.iter().enumerate() {
        let Some(b) = sig.binders.get(k) else { break };
        if b.slot == Slot::Level {
            if let Pattern::Var(x) = &p.value
                && *x < n
            {
                names[n - 1 - *x] = Some((level_names[lvl_i].clone(), LocalKind::Level));
            }
            lvl_i += 1;
        } else if b.slot == Slot::Dropped
            && let Pattern::Var(x) = &p.value
            && *x < n
        {
            names[n - 1 - *x] = Some(("o".into(), LocalKind::Proof));
        }
    }
    for (pos, nm) in shared {
        if let Some(Pattern::Var(x)) = cl.pats.get(*pos).map(|p| &p.value)
            && *x < n
            && names[n - 1 - *x].is_none()
        {
            names[n - 1 - *x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - *x].ty)));
        }
    }
    // variables under the copattern prefix, named in DFS order from the first clause (one
    // name per variable-or-dot LEAF, so a clause with a forced '.p' where the first clause
    // has a variable still lines the later names up; the dot itself takes no name)
    if let Some((p0, pnames)) = prefix {
        let mut it = pnames.iter();
        for (j, p) in cl.pats.iter().take(p0).enumerate() {
            if skip == Some(j) {
                continue;
            }
            visit_leaves(&p.value, &mut |leaf| {
                let nm = it.next();
                if let (Some(nm), Some(x)) = (nm, leaf)
                    && x < n
                    && names[n - 1 - x].is_none()
                {
                    names[n - 1 - x] = Some((nm.clone(), kind_of(&cl.tel[n - 1 - x].ty)));
                }
            });
        }
    }
    let mut cx = Cx::new(taboo.clone());
    // A clause's level parameters are its signature's, wherever Agda put them, and antt lets no
    // term variable share a level parameter's spelling, so every variable of the clause keeps
    // off all of them (as open_sig does with 'all_levels').
    for level in &level_names {
        cx.taboo.insert(level.clone());
    }
    // forced names (a shared copattern/elim prefix) are reserved up front so that no other
    // variable of this clause is freshened INTO one of them (capture)
    if let Some((_, pnames)) = prefix {
        for p in pnames {
            cx.taboo.insert(p.clone());
        }
    }
    for (_, s) in shared {
        cx.taboo.insert(s.clone());
    }
    // a (non-Σ) record constructor pattern binds one variable r; its variables, also those of
    // record patterns nested in it, are spelled '(r).f', '(r).f.g' in the body
    let mut rec_r: Vec<(usize, String)> = Vec::new();
    for p in &cl.pats {
        visit_record_pats(em, &p.value, &mut |vars| {
            let r = {
                let mut r = "r".to_string();
                while taboo.contains(&r)
                    || cx.taboo.contains(&r)
                    || cl.tel.iter().any(|b| b.name == r)
                    || rec_r.iter().any(|(_, s)| s == &r)
                {
                    r.push('\'');
                }
                r
            };
            for (path, x) in vars {
                if *x < n {
                    let fields: Vec<String> = path
                        .iter()
                        .map(|f| format!(".{}", em.field_local(f)))
                        .collect();
                    names[n - 1 - *x] = Some((
                        format!("({r}){}", fields.concat()),
                        kind_of(&cl.tel[n - 1 - *x].ty),
                    ));
                    rec_r.push((*x, r.clone()));
                }
            }
        });
    }
    // the record variables' own names are reserved too (a later binder spelled 'r' would
    // capture the textual '(r).f' references)
    for (_, r) in &rec_r {
        cx.taboo.insert(r.clone());
        // (and an imported name spelled 'r' is printed qualified: refer_in reads 'reserved')
        cx.reserved.insert(r.clone());
    }
    for (i, b) in cl.tel.iter().enumerate() {
        match names[i].take() {
            Some((nm, kind)) => cx.push(nm, kind),
            None => {
                let kind = kind_of(&b.ty);
                let sugg = if matches!(kind, LocalKind::Dim) && b.name == "_" {
                    "i"
                } else {
                    &b.name
                };
                cx.bind(sugg, kind);
            }
        }
    }
    let _ = em;
    ClauseCx { cx }
}

/// Print a pattern; 'slot' says how the position is passed (None = a constructor field or an
/// argument past the signature, treated as explicit unless 'hidden_name' is given).
fn pattern(em: &Emitter<'_>, p: &Pattern, cx: &Cx, m: &str) -> Option<String> {
    Some(match p {
        Pattern::Var(x) => match cx.lookup(*x) {
            Some(l) => {
                em.pattern_vars.borrow_mut().insert(l.name.clone());
                l.name.clone()
            }
            None => "_".into(),
        },
        Pattern::Dot(_) => "_".into(),
        Pattern::Absurd(_) => return None,
        Pattern::Lit(crate::syntax::Literal::Nat(k)) if *k <= 64 => {
            let mut s = "zero".to_string();
            for _ in 0..*k {
                s = format!("(suc {s})");
            }
            s
        }
        Pattern::Lit(_) => return None,
        Pattern::Proj(_) => return None,
        Pattern::Con(c, ps) if c.idx == u64::MAX => {
            // hub / spoke of a rewritten truncation (trunc.rs): name and variable arguments
            let mut parts = vec![c.text.to_string()];
            for a in ps {
                parts.push(pattern(em, &a.value, cx, m)?);
            }
            format!("({})", parts.join(" "))
        }
        Pattern::Con(c, ps) => {
            if c.is(super::cubical::I0) {
                return Some("0".into()); // interval endpoints are not patterns in antt; caller refuses
            }
            // Agda's unit is a record matched by η, and so is Prim's `Unit` it is translated to
            // (the record with no fields; `tt` is a definition naming its
            // element, term.rs writes the TERM tt): the pattern binds nothing and splits nothing
            if is_tt(p) {
                return Some("_".into());
            }
            let (_, npars) = em.ctors.get(c).cloned()?;
            if em.records.contains_key(&em.ctors[c].0) {
                // a record constructor pattern: tuple pattern for Σ; for a nominal record one
                // variable r whose fields the body reads as '(r).f' (named so by clause_cx), or
                // '_' when it binds no variable at all ('lift tt')
                let rec = &em.records[&em.ctors[c].0];
                if !em.is_sigma(&em.ctors[c].0) {
                    // (record_pattern_vars: a pattern that binds nothing prints as '_'; every
                    // variable must carry the name clause_cx gave it for THIS pattern, which it
                    // does not where lhs_absurd has since turned an absurd pattern inside it
                    // into a variable)
                    let vars = record_pattern_vars(em, p)?;
                    let Some((_, x)) = vars.first() else {
                        return Some("_".into());
                    };
                    let record_variable = |x: usize| -> Option<String> {
                        record_binder_of(&cx.lookup(x)?.name).map(str::to_string)
                    };
                    let r = record_variable(*x)?;
                    if vars
                        .iter()
                        .any(|(_, y)| record_variable(*y).as_deref() != Some(&*r))
                    {
                        return None;
                    }
                    em.fired("record-pattern");
                    return Some(r);
                }
                if ps.len() != rec.fields.len() {
                    return None;
                }
                let parts: Option<Vec<String>> =
                    ps.iter().map(|a| pattern(em, &a.value, cx, m)).collect();
                return Some(format!("({})", parts?.join(" , ")));
            }
            let name = em.refer(c, m);
            let sig = em.sig(c)?;
            let mut parts = vec![name];
            for (k, a) in ps.iter().enumerate() {
                let b = sig.binders.get(npars + k);
                match b.map(|b| &b.slot) {
                    // a hidden field: antt determines a dotted one; with Agda's forcing analysis
                    // off, a match on a hidden field that an index determines stays at the field
                    // as a constructor pattern (the same arm stands in 'lhs' and, for the cases
                    // of an inline pattern-matching λ, in term.rs)
                    Some(Slot::Implicit) => match &a.value {
                        Pattern::Var(_) | Pattern::Con(..) => parts.push(antt::braced(&format!(
                            "{} = {}",
                            imp_name(&b.unwrap().name),
                            pattern(em, &a.value, cx, m)?
                        ))),
                        Pattern::Dot(_) => {}
                        _ => return None,
                    },
                    Some(Slot::Dropped) | Some(Slot::Level) => {}
                    _ => parts.push(pattern(em, &a.value, cx, m)?),
                }
            }
            if parts.len() == 1 {
                parts.pop().unwrap()
            } else {
                format!("({})", parts.join(" "))
            }
        }
    })
}

/// The left-hand side "f {x = v} p q" of a clause, or None if a pattern has no antt form.
/// 'from' > 0 leaves the first patterns unprinted (a copattern definition's field rendered as
/// its own where-bound function: the prefix and the projection are the enclosing definition's).
fn lhs(
    em: &Emitter<'_>,
    local: &str,
    sig: &Sig,
    cl: &Clause,
    from: usize,
    upto: usize,
    cx: &Cx,
    m: &str,
) -> Option<String> {
    let mut parts = vec![local.to_string()];
    for (k, p) in cl.pats.iter().take(upto).enumerate().skip(from) {
        match sig.binders.get(k) {
            Some(b) => match b.slot {
                Slot::Level | Slot::Dropped => {}
                Slot::Implicit => match &p.value {
                    Pattern::Var(_) | Pattern::Con(..) => {
                        parts.push(antt::braced(&format!(
                            "{} = {}",
                            imp_name(&b.name),
                            pattern(em, &p.value, cx, m)?
                        )));
                    }
                    Pattern::Dot(_) => {}
                    _ => return None,
                },
                Slot::Explicit => parts.push(pattern(em, &p.value, cx, m)?),
            },
            // beyond the Π-spine the type is a definition that unfolds to Πs; antt has no
            // implicit binders there, so every position is explicit
            None => parts.push(pattern(em, &p.value, cx, m)?),
        }
    }
    Some(parts.join(" "))
}

fn has_interval_pattern(cl: &Clause) -> bool {
    fn go(p: &Pattern) -> bool {
        match p {
            Pattern::Con(c, ps) => {
                c.is(super::cubical::I0)
                    || c.is(super::cubical::I1)
                    || ps.iter().any(|a| go(&a.value))
            }
            _ => false,
        }
    }
    cl.pats.iter().any(|p| go(&p.value))
}

/// The clauses of a function as antt text: (declarations to put BEFORE the function's own
/// signature — a helper the translation needs —, the clause lines after it).
fn function_body(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> (String, String) {
    if let Some(split) = sigma_split(em, q, local, sig, clauses, taboo, m) {
        return split;
    }
    if let Some(pw) = pointwise_split(em, q, local, sig, clauses, taboo, m) {
        return pw;
    }
    (
        String::new(),
        function_clauses(em, q, local, sig, clauses, taboo, None, m),
    )
}

/// The trigger of the one-'elim' rewrite for a RECURSIVE function over a type with an infinitary
/// field (function_clauses): some clause matches a constructor of such a type and calls the
/// function, and no clause matches a constructor of an INDEXED such type (the rewrite's
/// one-binder motive does not bind indices, so antt would refuse it).
fn one_elim_over_infinitary(em: &Emitter<'_>, q: &QName, clauses: &[Clause]) -> bool {
    let indexed = |k: &QName| {
        em.ctors.get(k).is_some_and(|(owner, _)| {
            em.entry(owner)
                .is_some_and(|e| super::pi_arity(&e.ty) > em.uniform_pars(owner))
        })
    };
    !clauses.iter().any(|c| {
        c.pats.iter().any(
            |p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k) && indexed(k)),
        )
    }) && clauses.iter().any(|c| {
        c.pats
            .iter()
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_infinitary_type(k)))
            && c.body.as_ref().is_some_and(|b| super::term_mentions(b, q))
    })
}

/// Are these clauses printed some other way than as clauses: through a split helper, or as the one
/// 'elim' of a truncation type? (Not the one-'elim' rewrite over an infinitary type:
/// function_clauses asks one_elim_over_infinitary for that.)
pub(super) fn not_printed_as_clauses(em: &Emitter<'_>, clauses: &[Clause]) -> bool {
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
        match p {
            Pattern::Var(_) => false,
            Pattern::Con(c, ps) if is_sigma_con(c) => {
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
            }
            _ => true,
        }
    }
    // it splits inside a Σ pattern: a split helper
    let splits_inside = clauses.iter().any(|c| {
        c.pats.iter().any(|p| {
            matches!(&p.value, Pattern::Con(k, ps) if is_sigma_con(k) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
        })
    });
    // it matches on a truncation constructor: one 'elim'
    let squashed = clauses.iter().any(|c| {
        c.pats
            .iter()
            .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
    });
    splits_inside || squashed
}

/// A function into a path of functions whose clauses bind the path's dimension and then
/// split an argument of those functions — 'suspFunComp f g i north = …', Agda's pointwise
/// funExt by pattern matching: antt takes no dimension as a clause pattern (the boundary of a
/// case is checked per clause, under 'λ i.' on its right), and with the split argument bound
/// after the dimension the clauses cannot be written that way; stated pointwise they can:
/// a private helper 'f-pointwise : Γ → (y : D) → PathP (λ i. E y) (u y) (v y)' takes the
/// functions' arguments before the dimension, its clauses are f's with the dimension moved
/// last (so it lands on the right of each case, where its boundary computes), and
/// 'f x̄ = λ i y. f-pointwise x̄ y i' — whose own boundary holds by the helper's type ('p i0'
/// is u y by typing). Returns the helper's text and f's one clause. Only when: every
/// clause binds the same leading variables (the telescope's outermost entries, in order) for
/// exactly f's Π-spine, then one dimension, then the same number k ≥ 1 of further patterns;
/// f's type there is '_≡_'/PathP over a k-fold Π whose domains do not mention the dimension;
/// the universe level of the pointwise codomain can be read off syntactically (level_of);
/// the helper's k new binders come out explicit, its name is free and its printed signature
/// has no placeholder; and f has no plan (unlift.rs).
fn pointwise_split(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> Option<(String, String)> {
    use super::cubical::vis;
    use crate::syntax::{Arg, ArgInfo, Visibility};
    // (unlift::Plan) the clauses of a function with a plan are not rearranged
    if em.plans.borrow().contains_key(q) {
        return None;
    }
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let c0 = *live.first()?;
    let p = sig.binders.len();
    let k = c0.pats.len().checked_sub(p + 1)?;
    if k == 0 || clauses.iter().any(|c| c.pats.len() != p + 1 + k) {
        return None;
    }
    // the leading variables: the telescope's first p entries in order, in every clause; then a
    // dimension; then, somewhere, a constructor
    for c in clauses {
        let n = c.tel.len();
        let prefix_ok = c.pats[..p]
            .iter()
            .enumerate()
            .all(|(j, a)| matches!(a.value, Pattern::Var(v) if n > v && n - 1 - v == j));
        let dim_ok = matches!(c.pats[p].value, Pattern::Var(v) if n > v && is_def(&c.tel[n - 1 - v].ty, INTERVAL));
        if !prefix_ok || !dim_ok {
            return None;
        }
    }
    if !live.iter().any(|c| {
        c.pats[p + 1..]
            .iter()
            .any(|a| matches!(a.value, Pattern::Con(..) | Pattern::Lit(_)))
    }) {
        return None;
    }
    // f's type: p Πs, then the path type (sig is sig::compute of this type — function_body's
    // recursion hands helpers their own sig but f's q, and then the spine runs out of Πs before
    // p and nothing is split, silently)
    let fty = em.entry(q)?.ty.clone();
    let mut doms: Vec<Rc<Term>> = Vec::new(); // binder types passed, outermost first
    let mut cur = fty.clone();
    for _ in 0..p {
        let Term::Pi(a, _, b) = &*cur else {
            return None;
        };
        doms.push(a.value.clone());
        cur = b.clone();
    }
    let find = |t: &str| em.lib.order.iter().find(|x| x.is(t)).cloned();
    // (path head, level, the functions' type as a line 'λ i. (ȳ : D̄) → E', u, v)
    let Term::Def(ph, pargs) = &*cur else {
        return None;
    };
    let (lam_line, u, v) = if (ph.is(PATH_EQ) || ph.is(CORE_PATH)) && pargs.len() == 4 {
        // A under Γ: as a line, under Γ,i
        (
            Rc::new(db::shift(&pargs[1].value, 1, 0)),
            pargs[2].value.clone(),
            pargs[3].value.clone(),
        )
    } else if (ph.is(PATHP) || ph.is(CORE_PATHP)) && pargs.len() == 4 {
        let Term::Lam(_, _, body) = &*pargs[1].value else {
            return None;
        };
        (body.clone(), pargs[2].value.clone(), pargs[3].value.clone())
    } else {
        return None;
    };
    // peel k Πs of the line (under Γ, i): domains must not mention i
    let mut ydoms: Vec<(ArgInfo, String, Rc<Term>)> = Vec::new(); // under Γ, ȳ<j (i removed)
    let mut e = lam_line.clone(); // under Γ, i, ȳ<j
    for j in 0..k {
        let Term::Pi(a, x, b) = &*e else {
            return None;
        };
        // i sits at index j here
        if a.value.mentions(j) {
            return None;
        }
        let d = Rc::new(db::subst(&a.value, j, &[Rc::new(Term::Unknown)]));
        let name = if x == "_" || x.is_empty() {
            format!("y{}", crate::names::subscript(j + 1))
        } else {
            x.clone()
        };
        ydoms.push((a.info, name, d));
        e = b.clone();
    }
    // E under Γ, i, ȳ  ↦  E' under Γ, ȳ, i (the dimension innermost)
    let e2 = dim_innermost(&e, k);
    // the level of E' (under Γ, ȳ, i — must not mention i)
    let mut env: Vec<Rc<Term>> = doms.clone();
    env.extend(ydoms.iter().map(|(_, _, d)| d.clone()));
    env.push(Rc::new(Term::Def(find(INTERVAL)?, vec![])));
    let lv = level_of(em, &e2, &env)?;
    if lv.mentions(0) {
        return None;
    }
    let lv = db::subst(&lv, 0, &[Rc::new(Term::Unknown)]);
    // u ȳ, v ȳ under Γ, ȳ
    let yvars: Vec<Arg<Rc<Term>>> = (0..k)
        .map(|j| Arg {
            info: ydoms[j].0,
            value: Rc::new(Term::Var(k - 1 - j, vec![])),
        })
        .collect();
    let at_y = |t: &Rc<Term>| Rc::new(db::apply(&db::shift(t, k as isize, 0), &yvars));
    let pathp = find(PATHP).or_else(|| find(CORE_PATHP))?;
    let hidden = ArgInfo {
        visibility: Visibility::Hidden,
        relevant: true,
        omega: true,
    };
    let core = Rc::new(Term::Def(
        pathp,
        vec![
            Arg {
                info: hidden,
                value: Rc::new(lv),
            },
            vis(Rc::new(Term::Lam(
                Visibility::Visible,
                "i".into(),
                Rc::new(e2),
            ))),
            vis(at_y(&u)),
            vis(at_y(&v)),
        ],
    ));
    // the helper's type: Γ's Πs, ȳ's Πs, the pointwise path
    let mut hty = core;
    for (info, name, d) in ydoms.iter().rev() {
        hty = Rc::new(Term::Pi(
            Arg {
                info: *info,
                value: d.clone(),
            },
            name.clone(),
            hty,
        ));
    }
    {
        let mut cur = &fty;
        let mut spine: Vec<(Arg<Rc<Term>>, String)> = Vec::new();
        for _ in 0..p {
            let Term::Pi(a, x, b) = &**cur else {
                return None;
            };
            spine.push((a.clone(), x.clone()));
            cur = b;
        }
        for (a, x) in spine.into_iter().rev() {
            hty = Rc::new(Term::Pi(a, x, hty));
        }
    }
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    if hsig.binders.len() != p + k {
        return None;
    }
    // the wrapper binds ȳ in a λ: only explicit ones have a spelling there
    if hsig.binders[p..].iter().any(|b| b.slot != Slot::Explicit) {
        return None;
    }
    // (taken before the helper is named, so that giving the helper up below takes its name
    // back too)
    let snap = em.snapshot();
    // the helper's name, primed until it is free (Emitter::invent)
    let helper = em.invent(Emitter::primed(&format!("{local}-pointwise")), taboo, true);
    let nlev = hsig.binders[..p]
        .iter()
        .filter(|b| b.slot == Slot::Level)
        .count();
    // the helper's clauses: f's with the dimension pattern last, and f's own calls past the
    // dimension redirected to the helper (a marked Meta, rendered as the name applied: fold.rs)
    let mark = format!("{}{nlev}:{helper}", super::fold::MARK);
    let keep: Vec<Keep> = hsig.binders[..p]
        .iter()
        .map(|b| match b.slot {
            Slot::Level => Keep::Level,
            Slot::Explicit => Keep::Arg,
            _ => Keep::No,
        })
        .collect();
    #[derive(PartialEq, Clone, Copy)]
    enum Keep {
        Level,
        Arg,
        No,
    }
    fn redirect(t: &Term, q: &QName, p: usize, k: usize, mark: &str, keep: &[Keep]) -> Term {
        let go = |x: &Rc<Term>| Rc::new(redirect(x, q, p, k, mark, keep));
        let go_args = |a: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
            a.iter()
                .map(|x| Arg {
                    info: x.info,
                    value: go(&x.value),
                })
                .collect()
        };
        match t {
            Term::Def(f, args) if f == q && args.len() >= p + 1 + k => {
                let args = go_args(args);
                // levels first (Agda interleaves them with the binders they generalize; a
                // marked Meta wants them leading), then the explicit prefix arguments — the
                // helper's implicit (and IsOne) ones are left unwritten, since a marked Meta's
                // arguments print positionally and antt infers those
                let mut re: Vec<Arg<Rc<Term>>> = args[..p]
                    .iter()
                    .zip(keep)
                    .filter(|(_, k)| **k == Keep::Level)
                    .chain(args[..p].iter().zip(keep).filter(|(_, k)| **k == Keep::Arg))
                    .map(|(a, _)| a.clone())
                    .collect();
                re.extend(args[p + 1..p + 1 + k].iter().cloned());
                re.push(args[p].clone());
                re.extend(args[p + 1 + k..].iter().cloned());
                Term::Meta(mark.to_string(), re)
            }
            Term::Var(i, a) => Term::Var(*i, go_args(a)),
            Term::Con(c, a) => Term::Con(c.clone(), go_args(a)),
            Term::Def(f, a) => Term::Def(f.clone(), go_args(a)),
            Term::Meta(s, a) => Term::Meta(s.clone(), go_args(a)),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), go(b)),
            Term::Pi(a, x, b) => Term::Pi(
                Arg {
                    info: a.info,
                    value: go(&a.value),
                },
                x.clone(),
                go(b),
            ),
            Term::PatLam(cs, a) => Term::PatLam(
                cs.iter()
                    .map(|c| Clause {
                        tel: c
                            .tel
                            .iter()
                            .map(|b| crate::syntax::Binder {
                                name: b.name.clone(),
                                ty: go(&b.ty),
                            })
                            .collect(),
                        pats: c.pats.clone(),
                        body: c.body.as_ref().map(go),
                    })
                    .collect(),
                go_args(a),
            ),
            Term::Sort(crate::syntax::Sort::Set(l)) => Term::Sort(crate::syntax::Sort::Set(go(l))),
            Term::Sort(crate::syntax::Sort::Prop(l)) => {
                Term::Sort(crate::syntax::Sort::Prop(go(l)))
            }
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::Unknown => Term::Unknown,
        }
    }
    let hclauses: Vec<Clause> = clauses
        .iter()
        .map(|c| {
            let mut pats = c.pats.clone();
            let dim = pats.remove(p);
            // (an absurd clause's trailing dimension is cut where the live clauses' moves
            // right: function_clauses pads and cuts absurd clauses to the printed arity)
            pats.push(dim);
            Clause {
                tel: c.tel.clone(),
                pats,
                body: c
                    .body
                    .as_ref()
                    .map(|b| Rc::new(redirect(b, q, p, k, &mark, &keep))),
            }
        })
        .collect();
    let mut taboo2 = taboo.clone();
    taboo2.insert(helper.clone());
    let mut hcx = Cx::new(taboo2.clone());
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    if hhead
        .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
        .any(|w| w == "_")
    {
        // a placeholder in a stated signature is nothing antt would solve (and what rendering
        // it recorded is taken back)
        em.restore(&snap);
        return None;
    }
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    // the wrapper: f x̄ = λ i ȳ. helper x̄ ȳ i
    let mut wcx = Cx::new(taboo2);
    let (levels, _, mut names) = em.open_sig(sig, p, &mut wcx, m);
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let mut lhs = vec![local.to_string()];
    for (j, bj) in sig.binders.iter().enumerate() {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
            }
            Slot::Explicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(names[j].clone())
            }
        }
    }
    let i = wcx.bind("i", LocalKind::Dim);
    let ys: Vec<String> = ydoms
        .iter()
        .map(|(_, n, _)| wcx.bind(n, LocalKind::Term(None)))
        .collect();
    let mut call = vec![helper.clone()];
    if !levels.is_empty() {
        call.push(antt::braced(&levels.join(", ")));
    }
    for (j, bj) in hsig.binders.iter().enumerate().take(p) {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => call.push(antt::braced(&format!(
                "{} = {}",
                imp_name(&bj.name),
                names[j]
            ))),
            Slot::Explicit => call.push(names[j].clone()),
        }
    }
    call.extend(ys.iter().cloned());
    call.push(i.clone());
    let binders: Vec<String> = std::iter::once(i).chain(ys).collect();
    em.fired("pointwise");
    Some((
        format!("{hpre}{hhead}\n{hbody}\n\n"),
        format!(
            "{} = λ {}. {}",
            lhs.join(" "),
            binders.join(" "),
            call.join(" ")
        ),
    ))
}

/// A term under (Γ, i, y₁…y_k) re-indexed to (Γ, y₁…y_k, i): the dimension, at index k, moves
/// innermost (index 0) and each y moves out by one.
fn dim_innermost(e: &Term, k: usize) -> Term {
    let sigma: Vec<Rc<Term>> = (0..k)
        .map(|j| Rc::new(Term::Var(j + 1, vec![])))
        .chain(std::iter::once(Rc::new(Term::Var(0, vec![]))))
        .collect();
    db::subst(&db::shift(e, (k + 1) as isize, k + 1), 0, &sigma)
}

/// The universe level of a type, read off its syntax: a sort's successor, a Π's maximum, a
/// defined or variable head's declared target sort at its arguments. 'env': the types of the
/// variables in scope, outermost first. None where that does not reach a sort.
fn level_of(em: &Emitter<'_>, t: &Term, env: &[Rc<Term>]) -> Option<Term> {
    let find = |n: &str| em.lib.order.iter().find(|x| x.is(n)).cloned();
    let vis = super::cubical::vis;
    // a sort's own level as a term ('Set ℓ' → ℓ, 'Set₂' → lsuc (lsuc lzero))
    let sort_level = |s: &crate::syntax::Sort| -> Option<Term> {
        match s {
            crate::syntax::Sort::Set(l) => Some((**l).clone()),
            crate::syntax::Sort::Lit(n) => {
                let mut l = Term::Def(find(super::term::LZERO)?, vec![]);
                for _ in 0..*n {
                    l = Term::Def(find(super::term::LSUC)?, vec![vis(Rc::new(l))]);
                }
                Some(l)
            }
            _ => None,
        }
    };
    // the sort a Π-type ends in, at the given arguments
    let target = |ty: &Rc<Term>, args: &[crate::syntax::Arg<Rc<Term>>]| -> Option<Term> {
        let mut cur = ty.clone();
        let mut taken: Vec<Rc<Term>> = Vec::new();
        for a in args {
            let Term::Pi(_, _, b) = &*cur else {
                return None;
            };
            taken.push(a.value.clone());
            cur = b.clone();
        }
        let Term::Sort(s) = &*cur else {
            return None;
        };
        let l = sort_level(s)?;
        let sigma: Vec<Rc<Term>> = taken.into_iter().rev().collect();
        Some(db::subst(&l, 0, &sigma))
    };
    match t {
        Term::Sort(s) => Some(Term::Def(
            find(super::term::LSUC)?,
            vec![vis(Rc::new(sort_level(s)?))],
        )),
        Term::Pi(a, _, b) => {
            let la = level_of(em, &a.value, env)?;
            let mut env2 = env.to_vec();
            env2.push(a.value.clone());
            let lb = level_of(em, b, &env2)?;
            if lb.mentions(0) {
                return None;
            }
            let lb = db::subst(&lb, 0, &[Rc::new(Term::Unknown)]);
            Some(Term::Def(
                find(super::term::LMAX)?,
                vec![vis(Rc::new(la)), vis(Rc::new(lb))],
            ))
        }
        Term::Def(d, args) => target(&em.entry(d)?.ty, args),
        Term::Var(v, args) => {
            let ty = env.get(env.len().checked_sub(1 + v)?)?;
            // the variable's type, as seen from here
            target(&Rc::new(db::shift(ty, (v + 1) as isize, 0)), args)
        }
        _ => None,
    }
}

/// A function one of whose arguments, of a Σ type, Agda matches by constructor patterns INSIDE
/// the pair ('c2t (base , base) = point', 'c2t (loop i , base) = line1 i' over S¹ × S¹): antt
/// binds a tuple pattern's components as variables and splits only whole arguments, so the
/// clauses move onto a helper that takes the two components as separate arguments —
///   abbrev f-split : Γ → (a : A) → (b : B a) → Δ[(a , b)] → R[(a , b)]   (no 'pub'; the clauses, with
///   that pattern replaced by its two components; a clause with a variable there gets two)
///   f : Γ → (x : Σ A B) → Δ → R
///   f γ x δ = f-split γ (x).0 (x).1 δ
/// — the same function: Σ has η, so f's every clause holds of the helper at (x.0 , x.1).
/// Nested pairs split again through the recursion into function_body. None when no argument
/// needs it, or when the argument's type does not unfold to a Σ the emitter can read (then the
/// ordinary path reports its usual hole).
fn sigma_split(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> Option<(String, String)> {
    use super::cubical::vis;
    use crate::syntax::{Arg, Binder};
    let is_sigma_con = |c: &QName| em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o));
    // a component antt cannot bind in a tuple pattern: anything but a variable, a dot, or a
    // nested pair of such (tuple patterns nest)
    fn compound(p: &Pattern, is_sigma_con: &dyn Fn(&QName) -> bool) -> bool {
        match p {
            Pattern::Var(_) | Pattern::Dot(_) => false,
            Pattern::Con(c, ps) if is_sigma_con(c) => {
                ps.iter().any(|a| compound(&a.value, is_sigma_con))
            }
            _ => true,
        }
    }
    // the first argument position matched by a Σ pattern with a compound component
    let k = clauses.iter().find_map(|c| {
        c.pats.iter().position(|p| {
            matches!(&p.value, Pattern::Con(c, ps) if is_sigma_con(c) && ps.iter().any(|a| compound(&a.value, &is_sigma_con)))
        })
    })?;
    let b = sig.binders.get(k)?;
    if b.slot != Slot::Explicit {
        return None;
    }
    // every clause must have a Σ pattern, a variable or a dot there (an absurd or literal
    // pattern at a Σ type does not occur)
    if !clauses
        .iter()
        .all(|c| match c.pats.get(k).map(|p| &p.value) {
            Some(Pattern::Con(c, ps)) => is_sigma_con(c) && ps.len() == 2,
            Some(Pattern::Var(_) | Pattern::Dot(_)) => true,
            _ => false,
        })
    {
        return None;
    }
    let (fst_ty, snd_fam) = sigma_components(em, &b.ty)?;
    // 'x' at de Bruijn index d becomes the pair (d+1 , d) of two new variables: a term under
    // it has the variables past d moved up one and x itself replaced
    let sigma_con = em.sigma_con()?;
    // (a constructor term carries its type's parameters first, unknown, as Agda's do)
    let npars = em.ctors.get(&sigma_con).map_or(0, |(_, n)| *n);
    let split_var = |t: &Term, d: usize| -> Term {
        let v = |i| vis(Rc::new(Term::Var(i, Vec::new())));
        let mut cargs: Vec<_> = (0..npars)
            .map(|_| crate::syntax::Arg {
                info: crate::syntax::ArgInfo {
                    visibility: crate::syntax::Visibility::Hidden,
                    relevant: true,
                    omega: true,
                },
                value: Rc::new(Term::Unknown),
            })
            .collect();
        cargs.extend([v(1), v(0)]);
        let pair = Rc::new(Term::Con(sigma_con.clone(), cargs));
        db::subst(&db::shift(t, 2, d + 1), d, &[pair])
    };
    // the helper's signature: f's own Π type with the k-th binder replaced by two — recomputed
    // through sig::compute so that which hidden binders may stay implicit (determinedness can
    // change: '{B : A → Type} (p : Σ A B)' determines B, '(a : A) (b : B a)' does not) and the
    // no-shared-implicit-name rule are decided exactly as for any signature. (The wrapper is
    // checked at f's own independently translated type, so a helper whose type came out wrong
    // could never make f say something else — it would fail conversion there.)
    let fam_at = |fam: &Rc<Term>| -> Term {
        match &**fam {
            Term::Lam(_, _, body) => (**body).clone(),
            other => db::apply(
                &db::shift(other, 1, 0),
                &[vis(Rc::new(Term::Var(0, Vec::new())))],
            ),
        }
    };
    let snd_ty = fam_at(&snd_fam);
    // names for the two components, fresh against every binder of the signature
    let taken: HashSet<String> = sig
        .binders
        .iter()
        .flat_map(|b| [b.name.clone(), imp_name(&b.name)])
        .collect();
    let fresh_in = |base: &str, taken: &HashSet<String>| {
        let mut s = base.to_string();
        while taken.contains(&s) {
            s.push('\'');
        }
        s
    };
    let base = if b.name == "_" || b.name.is_empty() {
        "x".to_string()
    } else {
        b.name.clone()
    };
    let an = fresh_in(&format!("{base}₁"), &taken);
    let mut taken2 = taken.clone();
    taken2.insert(an.clone());
    let bn = fresh_in(&format!("{base}₂"), &taken2);
    let n = sig.binders.len();
    let hty: Rc<Term> = {
        // rebuild the Π-spine: walk k binders of f's type, replace the next, split the rest
        let fty = em.entry(q)?.ty.clone();
        fn rebuild(
            t: &Rc<Term>,
            k: usize,
            a_ty: &Rc<Term>,
            b_ty: &Term,
            an: &str,
            bn: &str,
            split_var: &dyn Fn(&Term, usize) -> Term,
        ) -> Option<Rc<Term>> {
            let Term::Pi(a, x, body) = &**t else {
                return None;
            };
            if k == 0 {
                let inner = Term::Pi(
                    vis(Rc::new(b_ty.clone())),
                    bn.to_string(),
                    Rc::new(split_var(body, 0)),
                );
                return Some(Rc::new(Term::Pi(
                    vis(a_ty.clone()),
                    an.to_string(),
                    Rc::new(inner),
                )));
            }
            let body2 = rebuild(body, k - 1, a_ty, b_ty, an, bn, split_var)?;
            Some(Rc::new(Term::Pi(a.clone(), x.clone(), body2)))
        }
        rebuild(&fty, k, &fst_ty, &snd_ty, &an, &bn, &split_var)?
    };
    let hsig = super::sig::compute(&hty, &em.lib.entries, em.force_explicit);
    if hsig.binders.len() != n + 1 {
        return None;
    }
    // the helper's clauses
    let mut hclauses: Vec<Clause> = Vec::new();
    for cl in clauses {
        let mut c = cl.clone();
        match c.pats[k].value.clone() {
            Pattern::Con(_, ps) => {
                c.pats.splice(k..k + 1, ps);
            }
            Pattern::Dot(e) => {
                // .e at a pair is .(fst e) .(snd e)
                let info = c.pats[k].info;
                let proj = |i: usize| -> Option<Arg<Pattern>> {
                    let f = em
                        .fields
                        .iter()
                        .find(|(_, fi)| em.is_sigma(&fi.record) && fi.index == i)
                        .map(|(f, _)| f.clone())?;
                    let mut pargs: Vec<_> = (0..npars)
                        .map(|_| Arg {
                            info: crate::syntax::ArgInfo {
                                visibility: crate::syntax::Visibility::Hidden,
                                relevant: true,
                                omega: true,
                            },
                            value: Rc::new(Term::Unknown),
                        })
                        .collect();
                    pargs.push(vis(e.clone()));
                    Some(Arg {
                        info,
                        value: Pattern::Dot(Rc::new(Term::Def(f, pargs))),
                    })
                };
                c.pats.splice(k..k + 1, [proj(0)?, proj(1)?]);
            }
            Pattern::Var(x) => {
                let tn = c.tel.len();
                let pos = tn.checked_sub(1 + x)?; // telescope position of x
                // two binders in place of one; later entries' types and the body see the pair
                let bx = c.tel[pos].clone();
                let mut tel: Vec<Binder> = c.tel[..pos].to_vec();
                // the components' types, as for the signature (unknown when the telescope's
                // type does not unfold to a Σ the emitter can read)
                let (t1, t2) = match sigma_components(em, &bx.ty) {
                    Some((a_ty, fam)) => (a_ty, Rc::new(fam_at(&fam))),
                    None => (Rc::new(Term::Unknown), Rc::new(Term::Unknown)),
                };
                tel.push(Binder {
                    name: format!("{}₁", bx.name),
                    ty: t1,
                });
                tel.push(Binder {
                    name: format!("{}₂", bx.name),
                    ty: t2,
                });
                for (s, bs) in c.tel.iter().enumerate().skip(pos + 1) {
                    tel.push(Binder {
                        name: bs.name.clone(),
                        ty: Rc::new(split_var(&bs.ty, s - 1 - pos)),
                    });
                }
                c.tel = tel;
                // patterns: x ↦ (x+1, x); variables bound earlier than x (larger index) shift
                fn renumber(p: &Pattern, x: usize) -> Pattern {
                    match p {
                        Pattern::Var(y) if *y > x => Pattern::Var(y + 1),
                        Pattern::Absurd(y) if *y > x => Pattern::Absurd(y + 1),
                        Pattern::Con(c, ps) => Pattern::Con(
                            c.clone(),
                            ps.iter()
                                .map(|a| Arg {
                                    info: a.info,
                                    value: renumber(&a.value, x),
                                })
                                .collect(),
                        ),
                        other => other.clone(),
                    }
                }
                let mut pats: Vec<Arg<Pattern>> = Vec::new();
                for (j, p) in c.pats.iter().enumerate() {
                    if j == k {
                        pats.push(Arg {
                            info: p.info,
                            value: Pattern::Var(x + 1),
                        });
                        pats.push(Arg {
                            info: p.info,
                            value: Pattern::Var(x),
                        });
                    } else {
                        pats.push(Arg {
                            info: p.info,
                            value: renumber(&p.value, x),
                        });
                    }
                }
                // dot patterns' terms live in the clause context too (nested ones included)
                fn map_dots(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
                    match p {
                        Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
                        Pattern::Con(c, ps) => Pattern::Con(
                            c.clone(),
                            ps.iter()
                                .map(|a| Arg {
                                    info: a.info,
                                    value: map_dots(&a.value, f),
                                })
                                .collect(),
                        ),
                        other => other.clone(),
                    }
                }
                for p in pats.iter_mut() {
                    p.value = map_dots(&p.value, &|t| split_var(t, x));
                }
                c.pats = pats;
                c.body = c.body.as_ref().map(|body| Rc::new(split_var(body, x)));
            }
            _ => return None,
        }
        hclauses.push(c);
    }
    let helper = em.invent(Emitter::primed(&format!("{local}-split")), taboo, true);
    // the helper is a local of this module too: no binder may capture it
    let mut taboo2 = taboo.clone();
    taboo2.insert(helper.clone());
    let mut hcx = Cx::new(taboo2.clone());
    let hhead = em.helper_signature_text(&helper, &hsig, &mut hcx, m);
    let (hpre, hbody) = function_body(em, q, &helper, &hsig, &hclauses, &taboo2, m);
    // the wrapper clause: every binder a variable, the Σ one passed as its two projections
    let mut wcx = Cx::new(taboo2);
    let (levels, _, mut names) = em.open_sig(sig, n, &mut wcx, m);
    let labels = variables_beside_labels(sig, &mut names, &mut wcx);
    let mut lhs = vec![local.to_string()];
    for (j, bj) in sig.binders.iter().enumerate() {
        match bj.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(antt::braced(&format!("{} = {}", labels[j], names[j])))
            }
            Slot::Explicit => {
                em.pattern_vars.borrow_mut().insert(names[j].clone());
                lhs.push(names[j].clone())
            }
        }
    }
    // the call follows the HELPER's slots (an implicit of f may have become explicit there);
    // helper binder h corresponds to f's binder j: h < k ↦ j = h, h ∈ {k, k+1} ↦ x's two
    // projections, h > k+1 ↦ j = h − 1
    let mut rhs = vec![helper.clone()];
    if !levels.is_empty() {
        rhs.push(antt::braced(&levels.join(", ")));
    }
    for (h, bh) in hsig.binders.iter().enumerate() {
        let value = if h == k {
            format!("({}).0", names[k])
        } else if h == k + 1 {
            format!("({}).1", names[k])
        } else {
            names[if h < k { h } else { h - 1 }].clone()
        };
        match bh.slot {
            Slot::Level | Slot::Dropped => {}
            Slot::Implicit => rhs.push(antt::braced(&format!("{} = {value}", imp_name(&bh.name)))),
            Slot::Explicit => rhs.push(value),
        }
    }
    em.fired("split");
    Some((
        format!(
            "{hpre}{hhead}
{hbody}

"
        ),
        format!("{} = {}", lhs.join(" "), rhs.join(" ")),
    ))
}

/// A type read as 'Σ A B': the builtin Σ applied, possibly behind definitions that unfold to it
/// by one all-variable clause ('A × B = Σ A (λ _ → B)'). (first component's type, the family)
fn sigma_components(em: &Emitter<'_>, ty: &Rc<Term>) -> Option<(Rc<Term>, Rc<Term>)> {
    let mut t = ty.clone();
    for _ in 0..4 {
        match &*t {
            Term::Def(f, args) if em.is_sigma(f) => {
                // Σ {ℓ} {ℓ'} A B — the last two arguments
                if args.len() >= 2 {
                    return Some((
                        args[args.len() - 2].value.clone(),
                        args[args.len() - 1].value.clone(),
                    ));
                }
                return None;
            }
            Term::Def(f, args) => t = Rc::new(em.unfold_once(f, args)?),
            _ => return None,
        }
    }
    None
}

/// What an absurd pattern eliminates. Agda accepts `()` wherever its emptiness check, which
/// η-expands record types, finds a type with no constructor: at `⊥* = Lift ⊥`, at
/// `Bool→Type* false`, at `Σ ⊥ B`. antt's `elim e [ ]` asks that `e` ITSELF have a data
/// type with no constructors — it unfolds definitions on the way to the type but does not look
/// inside a record — so the faithful spelling of `()` at a record around an empty type is the
/// projection to the empty field, `elim x.lower [ ]`. This reads that projection path off
/// the absurd binder's Agda type: through a record's fields in order (the first field whose type,
/// with the record value unknown, resolves to an empty data type), through definitions
/// by one δ-step of an all-variable clause or by first-order matching of constructor arguments
/// (`Bool→Type* false` is `Lift ⊥` by Bool→Type*'s second clause). An empty path — also the
/// answer when nothing resolves — is plain `elim x [ ]`, right whenever antt itself reaches a
/// data type; what antt then makes of the coverage is antt's business, not decided here.
pub(super) fn absurd_scrutinee(em: &Emitter<'_>, var: &str, ty: &Term) -> String {
    projected(
        var,
        absurd_path(em, ty).iter().map(|(_, f)| em.field_local(f)),
    )
}

/// An absurd clause's prefix pattern 'pa' against a live clause's 'pl' at the same position:
/// where 'pa' has '()', name what 'pl' binds there — a variable (projected to its empty
/// component by absurd_path), or a record pattern whose sub-pattern at the empty component is
/// taken instead (recursively). The result is the text 'elim … [ ]' eliminates; None when the
/// live pattern there is neither.
fn absurd_against_live(
    em: &Emitter<'_>,
    pa: &Pattern,
    pl: &Pattern,
    ca: &Clause,
    n: usize,
    cx_live: &Cx,
    found: &mut Option<String>,
) {
    if found.is_some() {
        return;
    }
    match (pa, pl) {
        (Pattern::Absurd(x), _) if *x < n => {
            let ty = &ca.tel[n - 1 - *x].ty;
            let mut path = absurd_path(em, ty);
            let mut live = pl;
            // descend through record patterns of the live clause along the path
            loop {
                match live {
                    Pattern::Var(v) => {
                        if let Some(l) = cx_live.lookup(*v) {
                            *found = Some(projected(
                                &l.name,
                                path.iter().map(|(_, f)| em.field_local(f)),
                            ));
                        }
                        return;
                    }
                    Pattern::Con(_, ps) if !path.is_empty() => {
                        let (r, f) = &path[0];
                        let Some(rec) = em.records.get(r) else { return };
                        let Some(idx) = rec.fields.iter().position(|g| g == f) else {
                            return;
                        };
                        // the constructor pattern's arguments are the fields in order (record
                        // constructor patterns carry no parameters); a pattern with another
                        // arity is not this record's constructor
                        if ps.len() != rec.fields.len() {
                            return;
                        }
                        let Some(sub) = ps.get(idx) else { return };
                        live = &sub.value;
                        path.remove(0);
                    }
                    _ => return,
                }
            }
        }
        (Pattern::Con(c, pas), Pattern::Con(d, pls)) if c == d => {
            for (a, l) in pas.iter().zip(pls) {
                absurd_against_live(em, &a.value, &l.value, ca, n, cx_live, found);
            }
        }
        _ => {}
    }
}

/// '(x).f.g' for a variable and a projection path; the bare variable for an empty path.
fn projected(var: &str, path: impl Iterator<Item = String>) -> String {
    let fields: Vec<String> = path.collect();
    if fields.is_empty() {
        return var.to_string();
    }
    format!("({var}).{}", fields.join("."))
}

/// The projection path (record, field)… from a type to an empty data type inside it (see
/// absurd_scrutinee); empty when the type itself resolves to an empty data type or to nothing.
pub(super) fn absurd_path(em: &Emitter<'_>, ty: &Term) -> Vec<(QName, QName)> {
    fn path(em: &Emitter<'_>, ty: &Term, fuel: usize) -> Option<Vec<(QName, QName)>> {
        if fuel == 0 {
            return None;
        }
        let Term::Def(d, args) = ty else {
            return None;
        };
        match &em.entry(d)?.defn {
            Defn::Data { cons, .. } => cons.is_empty().then(Vec::new),
            Defn::Record { .. } => {
                let rec = em.records.get(d)?;
                if args.len() != rec.npars {
                    return None;
                }
                for f in &rec.fields {
                    // the projection's type: {p̄ : P̄} → (r : R p̄) → F — instantiate the
                    // parameters, and the record value r by an unknown: a later field's type
                    // over an earlier one ('Fin zero' is Σ ℕ (λ m → m <ᵗ zero), whose second
                    // field's type is ⊥ whatever the first is) still resolves when its
                    // emptiness does not depend on r, and fails to resolve (no path) when it does
                    let mut t: Rc<Term> = em.entry(f)?.ty.clone();
                    for a in args {
                        let Term::Pi(_, _, b) = &*t else { return None };
                        t = Rc::new(db::inst(b, &a.value));
                    }
                    let Term::Pi(_, _, b) = &*t else { return None };
                    let fty = db::inst(b, &Rc::new(Term::Unknown));
                    if let Some(mut p) = path(em, &fty, fuel - 1) {
                        p.insert(0, (d.clone(), f.clone()));
                        return Some(p);
                    }
                }
                None
            }
            Defn::Function(_) => {
                let t = em
                    .unfold_once(d, args)
                    .or_else(|| em.unfold_match(d, args))?;
                path(em, &t, fuel - 1)
            }
            _ => None,
        }
    }
    path(em, ty, 16).unwrap_or_default()
}

/// 'pre' = Some((p, names)): the clauses are one FIELD's of a copattern definition, rendered as
/// a where-bound function (copattern_body): positions < p are the enclosing definition's prefix,
/// whose variables take 'names' and are not printed, position p is the projection, and 'sig'
/// is the enclosing signature's binders up to p, a placeholder, then the field type's binders.
fn function_clauses(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    pre: Option<(usize, &[String])>,
    m: &str,
) -> String {
    // Agda stores 'λ e → f w e' as 'f w', a call short of its last arguments (a section). Where
    // antt may make a function's match by index equations it takes no such call of the function,
    // so a call of 'q' that passes the matched one gets them back.
    let written_out: Vec<Clause>;
    let clauses: &[Clause] = {
        // ('f', how many arguments reach its matched one, and whether each argument its clauses
        // bind is visible or hidden, up to the declared type's binders and any projection pattern)
        let callee = |f: &QName, cs: &[Clause], binders: usize| {
            if !super::unlift::may_match_by_equations(em, f) {
                return None;
            }
            let k = super::unlift::root_split(em, cs)?;
            let c = cs
                .iter()
                .filter(|c| c.body.is_some())
                .min_by_key(|c| c.pats.len())?;
            let infos: Vec<crate::syntax::ArgInfo> = c
                .pats
                .iter()
                .take(binders)
                .take_while(|a| !matches!(a.value, Pattern::Proj(_)))
                .map(|a| a.info)
                .collect();
            Some((f.clone(), k + 1, infos))
        };
        let callees: Vec<_> = callee(q, clauses, sig.binders.len()).into_iter().collect();
        let out: Vec<Clause> = clauses
            .iter()
            .map(|c| {
                let mut c = c.clone();
                c.body = c.body.map(|b| {
                    Rc::new(callees.iter().fold((*b).clone(), |t, (f, from, infos)| {
                        db::eta_expand_calls(&t, f, *from, infos)
                    }))
                });
                c
            })
            .collect();
        if out.as_slice() == clauses {
            clauses
        } else {
            em.fired("written-out");
            written_out = out;
            &written_out
        }
    };
    // (cover.rs) Agda's first-match clauses as the leaves of its case tree, so that every
    // split column has a constructor in every clause and a copattern definition one prefix
    // shape per case: only for a top-level clause list (no enclosing copattern prefix) of a
    // function without a plan (unlift.rs)
    let exact;
    let clauses: &[Clause] = if pre.is_none()
        && !em.plans.borrow().contains_key(q)
        && let Some(cs) = em.exact_clauses(clauses)
    {
        // (exact_clauses answers Some only with a list that differs from Agda's own)
        em.fired("case-tree");
        exact = cs;
        &exact
    } else {
        clauses
    };
    let from = pre.map_or(0, |(p, _)| p + 1);
    // a function that matches on a hub/spoke-rewritten truncation is one 'elim' (trunc.rs)
    if pre.is_none()
        && clauses.iter().any(|c| {
            c.pats
                .iter()
                .any(|p| matches!(&p.value, Pattern::Con(k, _) if em.in_squashed_type(k)))
        })
    {
        return match trunc_elim(em, q, local, sig, clauses, taboo, m) {
            Some(text) => text,
            None => {
                em.hole("clauses over a truncation type in a shape the hub/spoke 'elim' rewrite does not handle (one split position, variable patterns elsewhere, evidence readable off the squash clause)");
                format!("{local} = ?")
            }
        };
    }
    // and so is a RECURSIVE function that matches on an UNINDEXED type with an infinitary field
    // ('rec₊ hB g (hub f) = … rec₊ hB g (f x) …' over ∥ A ∥ₙ, hub : (S₊ n → ∥ A ∥ₙ) → ∥ A ∥ₙ):
    // the 'elim' expression names the field's hypothesis, 'hub (f → fᴰ) ↦ … fᴰ x …', and the
    // clauses become its cases (when the shape allows; otherwise the ordinary clauses). antt's
    // clause form resolves such a call itself (matches §11.8), so the form is not needed; it is
    // kept because dropping it would change the cubical port's committed modules. At an
    // indexed family the ordinary clauses are printed (one_elim_over_infinitary)
    if pre.is_none()
        && one_elim_over_infinitary(em, q, clauses)
        && let Some(text) = trunc_elim(em, q, local, sig, clauses, taboo, m)
    {
        return text;
    }
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let first_proj = |c: &Clause| {
        c.pats
            .iter()
            .skip(from)
            .position(|p| matches!(p.value, Pattern::Proj(_)))
    };
    if live.is_empty() && !clauses.iter().any(|c| first_proj(c).is_some()) {
        // only absurd clauses: bind the absurd position as a variable and eliminate it with
        // no cases (antt discharges the empty coverage itself). (Absurd clauses behind a
        // projection — 'fst isContr⊥→A ()' — go the copattern way below: one record whose
        // fields are each such an elimination.)
        // One line per clause: 'f (inl ()) ; f (inr ())' are two cases of antt's exact tree.
        // antt wants every clause to take the same arguments, and no clause with a body sets the
        // number here: it is the longest clause's, and the shorter ones are padded with
        // variables ('T-not true () ; T-not false _ ()' over a result type that is a function
        // type: the first clause is padded to the second's three patterns). Nothing is cut:
        // a clause comes out no shorter than Agda has it.
        let arity = clauses.iter().map(|c| c.pats.len()).max().unwrap_or(0);
        let mut lines: Vec<String> = Vec::new();
        for cl in clauses {
            let cl = &absurd_clause_at_arity(cl, arity);
            let cx = clause_cx_p(em, sig, cl, taboo, &[], pre).cx;
            // name the absurd pattern's variable
            let mut target: Option<String> = None;
            let n = cl.tel.len();
            for p in &cl.pats {
                visit_absurd(&p.value, &mut |x| {
                    if x < n && target.is_none() {
                        target = Some(absurd_scrutinee(
                            em,
                            &cx.locals[n - 1 - x].name,
                            &cl.tel[n - 1 - x].ty,
                        ));
                    }
                });
            }
            match (target, lhs_absurd(em, local, sig, cl, from, &cx, m)) {
                (Some(e), Some(l)) => lines.push(format!("{l} = elim {e} [ ]")),
                _ => {
                    em.hole("a definition with only absurd clauses, of a shape not handled (an absurd pattern no variable of the clause reaches)");
                    return format!("{local} = ?");
                }
            }
        }
        if lines.is_empty() {
            em.hole("a definition with no clauses");
            return format!("{local} = ?");
        }
        return lines.join("\n");
    }
    if live.iter().any(|c| has_interval_pattern(c)) {
        // a system-valued function (faces by i0/i1 patterns): inlined at its uses; as a
        // stand-alone antt definition it would need a partial codomain by a single clause
        em.hole("a partial element defined by face clauses (inlined where used)");
        return format!("{local} = ?");
    }
    if clauses.iter().any(|c| first_proj(c).is_some()) {
        if pre.is_some() {
            // (copattern_body routes a field with projections after its own to the record
            // tree, never here)
            em.hole("a copattern field whose clauses project again after a split");
            return format!("{local} = ?");
        }
        // (cover.rs) one record per prefix case: clauses whose left-hand sides before the
        // projection have the same shape form a group — a copattern group, or ordinary clauses
        // for a case the source gives whole ('f zero hA = e ; Iso.fun (f (suc n) hA) = …')
        let limit = clauses
            .iter()
            .map(|c| first_proj(c).map_or(c.pats.len(), |p| p + from))
            .min()
            .unwrap_or(0);
        // (an absurd pattern in a prefix binds like a variable: the clause carrying it joins
        // the case it matches, where copattern_fields sets it aside or turns it into the
        // field's empty elimination, rather than making a case of its own)
        // ('()' where the live clauses of its case have a record pattern — 'snd (injectSuc
        // {zero} ())' against 'fst (injectSuc {n} (x , p))' specialized to zero — is that case's
        // too: an absurd position is compatible with any shape; live clauses are grouped first
        // so that an absurd clause finds its case rather than founding one)
        fn compatible(p: &Pattern, q: &Pattern) -> bool {
            match (p, q) {
                (Pattern::Absurd(_), _) | (_, Pattern::Absurd(_)) => true,
                (Pattern::Con(c, ps), Pattern::Con(d, qs)) => {
                    c == d
                        && ps.len() == qs.len()
                        && ps
                            .iter()
                            .zip(qs)
                            .all(|(a, b)| compatible(&a.value, &b.value))
                }
                _ => same_shape(p, q),
            }
        }
        let mut groups: Vec<Vec<Clause>> = Vec::new();
        let ordered = clauses
            .iter()
            .filter(|c| c.body.is_some())
            .chain(clauses.iter().filter(|c| c.body.is_none()));
        for c in ordered {
            let same = groups.iter().position(|g| {
                g[0].pats[..limit]
                    .iter()
                    .zip(&c.pats[..limit])
                    .all(|(p, q)| compatible(&p.value, &q.value))
            });
            match same {
                Some(i) => groups[i].push(c.clone()),
                None => groups.push(vec![c.clone()]),
            }
        }
        if groups.len() > 1 {
            // every case must bind the same arguments on the left: the projection at the
            // same position in every copattern clause, an ordinary clause exactly that long
            if clauses
                .iter()
                .any(|c| first_proj(c).map_or(c.pats.len(), |p| p + from) != limit)
            {
                em.hole("copattern clauses whose projections sit at different argument positions (or an ordinary clause among them that binds a different number of arguments)");
                return format!("{local} = ?");
            }
            let holes_before = em.holes.borrow().len();
            let lines: Vec<String> = groups
                .iter()
                .map(|g| {
                    if g.iter().any(|c| first_proj(c).is_some()) {
                        copattern_body(em, q, local, sig, g, taboo, m)
                    } else {
                        function_clauses(em, q, local, sig, g, taboo, None, m)
                    }
                })
                .collect();
            // a case that came out as a hole makes the whole definition one (its reason is
            // recorded): clause lines of unlike shapes would only draw antt's arity complaint
            if em.holes.borrow().len() > holes_before {
                return format!("{local} = ?");
            }
            return lines.join("\n");
        }
        return copattern_body(em, q, local, sig, clauses, taboo, m);
    }
    // a function defined by case splits whose result is a path type cannot take the path's
    // dimensions as clause patterns: trailing interval variables past the Π-spine move right
    let splits = live.iter().any(|c| {
        c.pats
            .iter()
            .any(|p| matches!(p.value, Pattern::Con(..) | Pattern::Lit(_)))
    });
    // antt wants every clause to take the same arguments: clauses longer than the shortest
    // bind their extra (variable) patterns on the right
    let common = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    // (unlift.rs) In a function with a plan a trailing pattern past the Π-spine that every clause
    // has stays a pattern (antt takes it through the result type's unfolding); not in a function
    // that has a dimension there in some clause, which antt cannot take as a pattern: that one
    // prints as it would without a plan
    let plan = em.plans.borrow().get(q).cloned();
    let is_dimension = |c: &Clause, p: &Pattern| match p {
        Pattern::Var(x) => c
            .tel
            .len()
            .checked_sub(1 + x)
            .and_then(|at| c.tel.get(at))
            .is_some_and(|b| is_def(&b.ty, INTERVAL)),
        _ => false,
    };
    // how far each clause's trailing patterns can move right (variables and dot patterns only,
    // and only past the spine or the shortest clause), and the arity every clause that long can
    // reach: a clause that could go lower stops there, so that the clauses print alike (one
    // shorter than that is brought up to it below, live_clause_at_arity; in a function with a
    // plan it is printed as it is, and antt's arity message is the residue)
    let keeps_past_spine = plan.is_some()
        && !live.iter().any(|c| {
            c.pats
                .iter()
                .skip(sig.binders.len())
                .any(|p| is_dimension(c, &p.value))
        });
    let lowest = |c: &Clause| -> usize {
        let mut upto = c.pats.len();
        if splits {
            while upto > sig.binders.len().min(common)
                && (upto > common || (upto > sig.binders.len() && !keeps_past_spine))
                && matches!(c.pats[upto - 1].value, Pattern::Var(_) | Pattern::Dot(_))
            {
                upto -= 1;
            }
        }
        upto
    };
    let reachable = live.iter().map(|c| lowest(c)).max().unwrap_or(0);
    // an ABSURD clause can be cut to the others' arity only down to its last pattern that is
    // no variable ('choose b n ()' beside 'choose a = λ n _ → n': the absurd pattern is the
    // third): where that is past 'reachable', the clauses with a body come up to it instead
    let absurd_need = |c: &Clause| -> usize {
        c.pats
            .iter()
            .rposition(|p| !matches!(p.value, Pattern::Var(_) | Pattern::Dot(_)))
            .map_or(0, |at| at + 1)
    };
    let reachable = if plan.is_none() && splits {
        let raised = clauses
            .iter()
            .filter(|c| c.body.is_none())
            .map(absurd_need)
            .fold(reachable, usize::max);
        if raised > reachable {
            em.fired("short-clause");
        }
        raised
    } else {
        reachable
    };
    // a clause shorter than that is brought up to it (live_clause_at_arity), the argument kinds
    // read off a clause that binds them; not in a function with a plan (unlift::Plan)
    let padded: Vec<Clause>;
    let live: Vec<&Clause> = if plan.is_none()
        && live.iter().any(|c| c.pats.len() < reachable)
        && let Some(longest) = clauses.iter().find(|c| c.pats.len() >= reachable)
    {
        let infos: Vec<crate::syntax::ArgInfo> = longest.pats.iter().map(|a| a.info).collect();
        em.fired("short-clause");
        padded = live
            .iter()
            .map(|c| live_clause_at_arity(c, reachable, &infos))
            .collect();
        padded.iter().collect()
    } else {
        live
    };
    let mut lines = Vec::new();
    for cl in &live {
        let cplan = plan
            .as_ref()
            .and_then(|p| p.for_clause(em, cl).map(|(_, cp)| cp));
        // (why other names are kept off a hypothesis's name is said at unlift::Hyp::name. The planner
        // primed that name against the module's definitions and the telescope; here the whole taboo
        // is known: own and imported constructors, support names)
        let mut taboo_c = taboo.clone();
        let mut hyps: Vec<super::unlift::Hyp> = Vec::new();
        for mut h in cplan.iter().flat_map(|cp| cp.hyps.iter().cloned()) {
            while taboo_c.contains(&h.name) {
                h.name.push('\'');
            }
            taboo_c.insert(h.name.clone());
            hyps.push(h);
        }
        let taboo = &taboo_c;
        let ccx = clause_cx_p(em, sig, cl, taboo, &[], pre);
        let mut cx = ccx.cx;
        for h in &hyps {
            cx.reserved.insert(h.name.clone());
        }
        let mut upto = cl.pats.len();
        let mut dims: Vec<String> = Vec::new();
        if splits {
            // trailing variable and dot patterns past 'reachable' become λ binders on the right
            while upto > reachable {
                match &cl.pats[upto - 1].value {
                    Pattern::Var(x) => dims.push(
                        cx.lookup(*x)
                            .map(|l| l.name.clone())
                            .unwrap_or_else(|| "x".into()),
                    ),
                    Pattern::Dot(_) => dims.push(cx.fresh("x")),
                    // a constructor pattern past the spine stays (antt unfolds a type that
                    // is a Π without a split); nothing before it can move either
                    _ => break,
                }
                upto -= 1;
            }
            dims.reverse();
        }
        let Some(l) = lhs(em, local, sig, cl, from, upto, &cx, m) else {
            em.hole("a clause whose patterns have no antt spelling");
            lines.push(format!("{local} = ?"));
            return lines.last().unwrap().clone();
        };
        // the right-hand side stands at the signature's result under this clause's patterns
        // (past the Π-spine the result, a path type, is taken at the dimension patterns): a
        // constructor or a constructor line there — 'rev (λ k. merid (inl a) k) i' — takes
        // its data type's parameters from it, which the constructor term does not store
        let rhs_ty: Option<Rc<Term>> = (|| {
            let n = sig.binders.len();
            if cl.pats.len() < n {
                return None;
            }
            let pts: Vec<Term> = cl.pats[..n]
                .iter()
                .map(|p| pattern_as_term(em, &p.value))
                .collect::<Option<_>>()?;
            let sigma: Vec<Rc<Term>> = pts.iter().rev().cloned().map(Rc::new).collect();
            let mut rty = Some(Rc::new(db::subst(&sig.result, 0, &sigma)));
            for p in &cl.pats[n..] {
                let arg = Rc::new(pattern_as_term(em, &p.value)?);
                // a result named through a definition ('Square …', 'Cube …') is a path type
                // a few δ-steps in
                for _ in 0..4 {
                    match rty.as_deref() {
                        Some(Term::Def(f, fargs)) if result_body(&rty, &arg).is_none() => {
                            rty = em.unfold_once(f, fargs).map(Rc::new);
                        }
                        _ => break,
                    }
                }
                rty = result_body(&rty, &arg);
            }
            rty
        })();
        let rhs = em.with_expected(rhs_ty, &mut cx, |em, cx| {
            em.term(cl.body.as_ref().unwrap(), cx, m)
        });
        let has_dims = !dims.is_empty();
        let rhs = Ex::lam(dims.into_iter().map(LamB::Plain).collect(), rhs);
        // (share.rs) a call that stands several times in the right-hand side is bound once
        let (lets, rhs) = if has_dims {
            (Vec::new(), rhs)
        } else {
            // (a constructor's application cannot be bound without a type, so a head whose local
            // name, the part after its module's dot, is a constructor's is refused: Agda's, the
            // built-in module's, a rewritten truncation's (trunc.rs); so is a name the dumps do
            // not know, ‹ ›)
            let ctor_locals: HashSet<&str> = em
                .ctors
                .keys()
                .filter_map(|k| em.names.get(k))
                .map(|n| n.local.as_str())
                .chain(super::PRIM_CONSTRUCTORS)
                .chain(super::trunc::GENERATED_CONSTRUCTORS)
                .chain(["refl"])
                .collect();
            super::share::share(
                &rhs,
                &mut |in_the_text| {
                    // (off every word of the right-hand side's text: a copy under 'λ (r , p).'
                    // named r would read the pattern's r)
                    let name = cx.fresh_but("r", in_the_text);
                    cx.reserved.insert(name.clone());
                    name
                },
                &|head| {
                    !head.starts_with('‹')
                        && !ctor_locals.contains(head.rsplit('.').next().unwrap_or(head))
                },
            )
        };
        let mut text = String::new();
        for (name, value) in &lets {
            text.push_str(&format!("let {name} = {} in ", antt::show(value)));
        }
        text.push_str(&antt::show(&rhs));
        lines.push(format!("{l} = {text}"));
    }
    // Agda's absurd clauses are cases antt wants spelled out: 'f … e … = elim e [ ]', padded
    // with variables to the arity the other clauses PRINT — their trailing variable patterns
    // past the spine having moved right (the loop above) — and cut to it when longer there
    // (the fewest patterns again: a short clause may have been brought up, above)
    let common = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
    let arity = reachable.min(common);
    for cl in clauses.iter().filter(|c| c.body.is_none()) {
        let cl = absurd_clause_at_arity(cl, arity);
        let cx = clause_cx_p(em, sig, &cl, taboo, &[], pre).cx;
        let n = cl.tel.len();
        let mut target: Option<String> = None;
        for p in &cl.pats {
            visit_absurd(&p.value, &mut |x| {
                if x < n && target.is_none() {
                    target = Some(absurd_scrutinee(
                        em,
                        &cx.locals[n - 1 - x].name,
                        &cl.tel[n - 1 - x].ty,
                    ));
                }
            });
        }
        if let (Some(e), Some(l)) = (target, lhs_absurd(em, local, sig, &cl, from, &cx, m)) {
            lines.push(format!("{l} = elim {e} [ ]"));
        } else {
            // (an absurd clause the left-hand-side printer cannot spell — say so rather than
            // leave the case out silently for antt to report as missing; absurd clauses behind
            // a projection are grouped into their copattern case above and do not come here)
            em.hole("an absurd clause whose left-hand side has no antt spelling");
            return format!("{local} = ?");
        }
    }
    lines.join("\n")
}

/// Clauses with projection patterns: one left-hand side (the common all-variable prefix), and
/// — when the result type at that left-hand side unfolds to a record whose field types can be
/// read — each field as its own where-bound definition 'self-f' rendered through the ordinary
/// function path (splits, absurd clauses, dimension binders and all), the record literal
/// naming them; otherwise a record/tuple tree on the right.
fn copattern_body(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses_all: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> String {
    // the definition's own copattern redexes inside its clauses ('g x̄ .f ȳ' where a clause
    // defines exactly that) are reduced first, as Agda has them (Emitter::reduce_own_redexes)
    let own: Vec<Clause> = match em.entry(q).map(|e| &e.defn) {
        Some(Defn::Function(cs)) => cs.clone(),
        _ => clauses_all.to_vec(),
    };
    let reduced: Vec<Clause> = clauses_all
        .iter()
        .map(|c| {
            let p0 = c
                .pats
                .iter()
                .position(|p| matches!(p.value, Pattern::Proj(_)))
                .unwrap_or(c.pats.len());
            Clause {
                tel: c.tel.clone(),
                pats: c.pats.clone(),
                body: c
                    .body
                    .as_ref()
                    .map(|b| Rc::new(em.reduce_own_redexes(q, &own, c, p0, b, 0))),
            }
        })
        .collect();
    let clauses_all: &[Clause] = &reduced;
    let live: Vec<&Clause> = clauses_all.iter().filter(|c| c.body.is_some()).collect();
    // the left-hand side's shape is read off the live clauses; a case ALL of whose clauses
    // are absurd ('fst isContr⊥→A ()', or a prefix case Agda's coverage left to absurd
    // clauses) reads it off those — their prefixes are ordinary patterns — and each field
    // then comes out as an empty elimination through the field path below
    let absurd_only: Vec<&Clause> = clauses_all.iter().collect();
    let clauses = if live.is_empty() { &absurd_only } else { &live };
    // the projection's position, from the first clause that has one (a definition whose
    // clauses mix projection and ordinary left-hand sides is caught by the shape check below)
    let Some(p0) = clauses.iter().find_map(|c| {
        c.pats
            .iter()
            .position(|p| matches!(p.value, Pattern::Proj(_)))
    }) else {
        em.hole("copattern clauses without a projection pattern");
        return format!("{local} = ?");
    };
    let ok_prefix = clauses.iter().all(|c| {
        c.pats.len() > p0
            && matches!(c.pats[p0].value, Pattern::Proj(_))
            && c.pats[..p0]
                .iter()
                .zip(&clauses[0].pats[..p0])
                .all(|(p, q)| same_shape(&p.value, &q.value))
            && !c.pats[..p0]
                .iter()
                .any(|p| matches!(p.value, Pattern::Proj(_)))
    });
    if !ok_prefix {
        if clauses
            .iter()
            .any(|c| !c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
        {
            em.hole("an ordinary clause and copattern clauses for the same left-hand side (Agda takes the first match; not translated)");
        } else {
            em.hole(
                "copattern clauses whose left-hand sides before the projection differ in shape",
            );
        }
        return format!("{local} = ?");
    }
    // names for the prefix's variables, in DFS order, from the first clause
    let base = clause_cx(em, sig, clauses[0], taboo, &[]);
    let mut pnames: Vec<String> = Vec::new();
    for p in clauses[0].pats[..p0].iter() {
        // (a dot leaf gets a placeholder no left-hand side binds: a later clause with a
        // variable there would print an unbound name — loud, never a wrong term)
        visit_leaves(&p.value, &mut |leaf| {
            pnames.push(
                leaf.and_then(|x| base.cx.lookup(x).map(|l| l.name.clone()))
                    .unwrap_or_else(|| "·forced".into()),
            )
        });
    }
    // trailing interval variables of the prefix (past the Π-spine) are bound on the right
    let mut upto = p0;
    let mut dims: Vec<String> = Vec::new();
    while upto > sig.binders.len()
        && let Pattern::Var(x) = &clauses[0].pats[upto - 1].value
        && matches!(base.cx.lookup(*x).map(|l| &l.kind), Some(LocalKind::Dim))
    {
        dims.push(base.cx.lookup(*x).unwrap().name.clone());
        upto -= 1;
    }
    dims.reverse();
    let Some(head) = lhs(em, local, sig, clauses[0], 0, upto, &base.cx, m) else {
        em.hole("a copattern prefix with no antt spelling");
        return format!("{local} = ?");
    };
    // the printed explicit prefix patterns: 'g' applied to exactly these is the record being
    // defined (Emitter::self_record); a level argument (explicit in Agda, a prenex level
    // parameter here) is not compared
    let mut self_args: Vec<Option<String>> = Vec::new();
    for (k, p) in clauses[0].pats[..p0].iter().enumerate() {
        if p.info.visibility != crate::syntax::Visibility::Visible {
            continue;
        }
        if matches!(sig.binders.get(k).map(|b| &b.slot), Some(Slot::Level)) {
            self_args.push(None);
            continue;
        }
        // (a pattern with no spelling — none is expected here, 'lhs' above printed the same
        // prefix — compares unequal to every argument: the empty text)
        self_args.push(Some(pattern(em, &p.value, &base.cx, m).unwrap_or_default()));
    }
    // Fields as where-bound definitions. A nominal record's (or Σ's) Agda clauses may split
    // after the projection ('Iso.inv e (inl x) = …'), be absurd ('Iso.inv e ()'), bind the
    // field's own arguments, and project the definition itself (a later field mentioning an
    // earlier one through 'R.f (g x̄)', which Agda reduces): each field becomes 'self-f : T'
    // with T the record's field type at this instance and the earlier fields spelled 'self-g',
    // followed by that field's clauses with the prefix and the projection left unprinted —
    // the ordinary function path, so whatever it can spell, a field can.
    // (Emitter::self_record, which spells 'R.f (g x̄)' as 'self-f', is set only on that path:
    // without the where block the name would dangle, so the literal tree prints it as written.)
    let selfrec = super::SelfRecord {
        g: q.clone(),
        args: self_args,
        prefix: String::new(),
    };
    if dims.is_empty()
        && let Some(text) = copattern_fields(
            em,
            q,
            sig,
            clauses_all,
            p0,
            &pnames,
            &base.cx,
            taboo,
            selfrec,
            m,
        )
    {
        return format!("{head} = {text}");
    }
    if live.is_empty() {
        em.hole("a left-hand-side case all of whose copattern clauses are absurd, at a result type whose record the emitter cannot read");
        return format!("{local} = ?");
    }
    let body = copattern_tree(em, sig, &live, p0, &[], (p0, &pnames), taboo, m);
    let body = Ex::lam(dims.into_iter().map(LamB::Plain).collect(), body);
    format!("{head} = {}", antt::show(&body))
}

/// The record literal and where block of copattern_body's field path: 'record { f = self-f; … }'
/// (a tuple for Σ) then, indented, 'self-f : T' and self-f's clauses per field. None when the
/// result type at the left-hand side does not unfold to a record the emitter can read, or a
/// field type cannot be instantiated (then the caller falls back to the literal tree).
fn copattern_fields(
    em: &Emitter<'_>,
    q: &QName,
    sig: &Sig,
    clauses_all: &[Clause],
    p0: usize,
    pnames: &[String],
    cx0: &Cx,
    taboo: &HashSet<String>,
    selfrec: super::SelfRecord,
    m: &str,
) -> Option<String> {
    let c0 = clauses_all
        .iter()
        .find(|c| c.body.is_some())
        .or_else(|| clauses_all.first())?;
    // a field that calls the definition itself (structurally, on a prefix case — 'fst (f (suc
    // n) e) = … f n e …', as opposed to projecting the record being defined, 'R.g (f (suc n)
    // e)') can do so from the clause's right-hand side, where antt resolves the call, not from
    // a where-bound definition, where the name is not yet in scope: the literal tree, then
    if clauses_all
        .iter()
        .any(|c| em.calls_self_elsewhere(q, c, p0))
    {
        return None;
    }
    let (r, rargs) = record_at_lhs(em, sig, c0, p0)?;
    let rec = em.records.get(&r)?.clone();
    // The where block's names are '<word>-f', one for every field f. The word is 'self',
    // primed until none of those names is taken (Emitter::invent_family): a definition 'f' of a
    // module called 'self' is spelled 'self-f' too, and so is a helper the emitter has made
    // for this very definition where the definition is itself called 'self' ('self-λ₀' for a
    // λ in its signature). The names are noted as invented, so that a helper made later, while
    // the fields are rendered, keeps off them in turn.
    let members: Vec<String> = rec.fields.iter().map(|f| em.field_local(f)).collect();
    let prefix = em.invent_family(Emitter::primed("self"), &members, taboo);
    *em.self_record.borrow_mut() = Some(super::SelfRecord {
        prefix: prefix.clone(),
        ..selfrec
    });
    let out = copattern_fields_body(
        em,
        q,
        sig,
        clauses_all,
        c0,
        p0,
        pnames,
        cx0,
        taboo,
        &r,
        &rargs,
        &rec,
        &prefix,
        m,
    );
    *em.self_record.borrow_mut() = None;
    // (Some("?") is a hole, with no where block written)
    if out.as_deref().is_some_and(|text| text != "?") {
        em.fired("copattern-where");
    }
    out
}

fn copattern_fields_body(
    em: &Emitter<'_>,
    q: &QName,
    sig: &Sig,
    clauses_all: &[Clause],
    // the clause the prefix names, cx0 and the record arguments come from (copattern_fields)
    c0: &Clause,
    p0: usize,
    pnames: &[String],
    cx0: &Cx,
    taboo: &HashSet<String>,
    r: &QName,
    rargs: &[crate::syntax::Arg<Rc<Term>>],
    rec: &super::RecordInfo,
    prefix: &str,
    m: &str,
) -> Option<String> {
    // (the where block binds a name '<prefix>f' for every field f; 'prefix' is 'self-' or a
    // primed `self'-`: copattern_fields)
    let mut cx_self = cx0.clone();
    cx_self.push(
        "self".into(),
        LocalKind::RecordSelfAs(r.clone(), prefix.to_string()),
    );
    // every name the where block binds is taboo inside the fields' clauses
    let mut taboo2 = taboo.clone();
    for f in &rec.fields {
        taboo2.insert(format!("{prefix}{}", em.field_local(f)));
    }
    for n in pnames {
        taboo2.insert(n.clone());
    }
    for l in &cx0.locals {
        if matches!(l.kind, LocalKind::Level) {
            taboo2.insert(l.name.clone());
        }
    }
    let mut wh: Vec<String> = Vec::new();
    let mut lit: Vec<(String, Ex)> = Vec::new();
    for f in &rec.fields {
        let fl = em.field_local(f);
        let name = format!("{prefix}{fl}");
        let group: Vec<Clause> = clauses_all
            .iter()
            .filter(|c| {
                c.pats.len() > p0
                    && matches!(&c.pats[p0].value, Pattern::Proj(g) if g == f)
                    // (an absurd clause whose '()' sits in the PREFIX eliminates a case the
                    // live clauses' variable prefix already covers: not this field's business)
                    && !c.pats[..p0].iter().any(|p| has_absurd(&p.value))
            })
            .cloned()
            .collect();
        if group.is_empty() {
            // No clause gives this field. When Agda's coverage left this prefix case to an
            // absurd clause of the field ('snd (injectSuc {zero} ())', its '()' where the live
            // clauses bind the pair (x , p) of type Fin zero = Σ ℕ (λ m → m <ᵗ zero)), the
            // field is an empty elimination of what the live left-hand side binds there: the
            // variable itself, or — the '()' standing where a live clause has a record pattern —
            // the sub-pattern at the empty component (here p : x <ᵗ zero, which is ⊥).
            let live0 = clauses_all.iter().find(|c| c.body.is_some());
            let scrutinee = clauses_all.iter().find_map(|c| {
                if !(c.body.is_none()
                    && c.pats.len() > p0
                    && matches!(&c.pats[p0].value, Pattern::Proj(g) if g == f))
                {
                    return None;
                }
                let c0 = live0?;
                let n = c.tel.len();
                let mut found: Option<String> = None;
                for (pa, pl) in c.pats[..p0].iter().zip(&c0.pats[..p0]) {
                    absurd_against_live(em, &pa.value, &pl.value, c, n, cx0, &mut found);
                }
                found
            });
            if let Some(e) = scrutinee {
                let fe = em.entry(f)?;
                let mut ty: Rc<Term> = fe.ty.clone();
                for a in rargs {
                    let Term::Pi(_, _, b) = &*ty else { return None };
                    ty = Rc::new(db::inst(b, &a.value));
                }
                let Term::Pi(_, _, fty) = &*ty else {
                    return None;
                };
                let mut cxt = cx_self.clone();
                let t_text = antt::show(&em.term(fty, &mut cxt, m));
                wh.push(format!("  {name} : {t_text}"));
                wh.push(format!("  {name} = elim {e} [ ]"));
                lit.push((fl, Ex::name(name)));
                continue;
            }
            em.hole(format!("copatterns missing the field {}", f.text));
            return Some("?".into());
        }
        // the field's type under self: {params} (r : R params) → T, parameters instantiated
        let fe = em.entry(f)?;
        let mut ty: Rc<Term> = fe.ty.clone();
        for a in rargs {
            let Term::Pi(_, _, b) = &*ty else { return None };
            ty = Rc::new(db::inst(b, &a.value));
        }
        let Term::Pi(_, _, fty) = &*ty else {
            return None;
        };
        let fty: Rc<Term> = fty.clone();
        let mut cxt = cx_self.clone();
        let t_text = antt::show(&em.term(&fty, &mut cxt, m));
        wh.push(format!("  {name} : {t_text}"));
        let nested = group.iter().any(|c| {
            c.pats[p0 + 1..]
                .iter()
                .any(|p| matches!(p.value, Pattern::Proj(_)))
        });
        // one clause binding only variables (or pairs of them) after the projection is a λ,
        // not a one-clause function: the same term, and antt's clause compiler is not asked to
        // confirm a tuple pattern it would merely take apart (RPn.Base's isContrBoolPointedEquiv
        // reached the elaboration step limit in clause form and is admitted as a λ)
        let plain = group.len() == 1
            && group[0].body.is_some()
            && group[0].pats[p0 + 1..]
                .iter()
                .all(|p| irrefutable(em, &p.value));
        let body_text = if nested || plain {
            // projections again after this one ('.fst .snd'): the literal tree for this field
            let live: Vec<&Clause> = group.iter().filter(|c| c.body.is_some()).collect();
            if live.is_empty() {
                em.hole("an absurd clause behind nested projection patterns");
                format!("  {name} = ?")
            } else {
                let e = copattern_tree(em, sig, &live, p0 + 1, &[], (p0, pnames), &taboo2, m);
                format!("  {name} = {}", antt::show(&e))
            }
        } else {
            // the field as a function: the enclosing binders up to the projection (unprinted,
            // their variables named as on the left-hand side), a placeholder for the
            // projection, then the field type's own binders
            // (all explicit: the declared type above is printed with every Π explicit, and uses of
            // self-f are printed with hidden arguments given)
            let fsig0 = sig::compute(&fty, &em.lib.entries, true);
            let mut binders: Vec<sig::SigBinder> = sig.binders.iter().take(p0).cloned().collect();
            while binders.len() <= p0 {
                binders.push(sig::SigBinder {
                    slot: Slot::Explicit,
                    name: "_".into(),
                    ty: Rc::new(Term::Unknown),
                    mark: None,
                });
            }
            binders.extend(fsig0.binders.iter().cloned());
            let fsig = Sig {
                binders,
                result: fsig0.result.clone(),
            };
            // (a field given by one absurd clause beside a dimension of its path type takes
            // the empty elimination at the path type: absurd_field_at_path)
            let at_path = match group.as_slice() {
                [c] if c.body.is_none() => {
                    absurd_field_at_path(em, q, &name, &fsig, c0, c, p0, pnames, &fty, &taboo2, m)
                }
                _ => None,
            };
            let text = at_path.unwrap_or_else(|| {
                function_clauses(em, q, &name, &fsig, &group, &taboo2, Some((p0, pnames)), m)
            });
            text.lines()
                .map(|l| format!("  {l}"))
                .collect::<Vec<_>>()
                .join("\n")
        };
        wh.push(body_text);
        lit.push((fl, Ex::name(name)));
    }
    let lit = if em.is_sigma(r) {
        Ex::Tuple(lit.into_iter().map(|(_, e)| e).collect())
    } else {
        Ex::Record(lit)
    };
    Some(format!("{}\n  where\n{}", antt::show(&lit), wh.join("\n")))
}

/// A copattern field given only by an absurd clause whose '()' stands beside one of the
/// result path's dimensions — 'snd isContr⊥→A f i ()' at 'PathP (λ i → ⊥ → A) (fst …) f'. As
/// a clause, 'self-1 f i x = elim x [ ]' binds the dimension on the left, so its body owes the
/// path's endpoints on the faces of i, which an empty elimination at 'A' does not have (at
/// i = 1 it is not 'f x'; Agda never asks, an absurd clause having no body to check). The
/// empty elimination is taken instead at the PATH type under the later binders and applied to
/// the dimension — 'self-1 f i x = let p : ◌≡◌ {A = A} (self-0 x) (f x) = elim x [ ] in p i' —
/// so that the application's endpoint rule meets the boundary; antt checks an elimination with
/// no cases against any type (there is no method whose type the motive would shape), so only
/// the emptiness of x's type is asked, as before. Some(the clause line) for exactly that shape:
/// every pattern after the projection a variable or '()', exactly one of them a dimension,
/// this clause's and c0's prefix patterns plain variables position for position (the field
/// type 'fty' lives in c0's frame and is carried over through them), and the field's type at
/// the dimension a path type the emitter can open; None otherwise, for the plain clause.
fn absurd_field_at_path(
    em: &Emitter<'_>,
    q: &QName,
    name: &str,
    fsig: &Sig,
    c0: &Clause,
    c: &Clause,
    p0: usize,
    pnames: &[String],
    fty: &Rc<Term>,
    taboo: &HashSet<String>,
    m: &str,
) -> Option<String> {
    use super::cubical::vis;
    use crate::syntax::Arg;
    let n = c.tel.len();
    let rest = c.pats.get(p0 + 1..)?;
    // variables and '()' only; exactly one dimension; at least one '()'
    let mut dim: Option<usize> = None; // position in 'rest'
    let mut absurd: Option<usize> = None; // telescope index (de Bruijn) of the first '()'
    for (k, p) in rest.iter().enumerate() {
        match &p.value {
            Pattern::Var(x) if *x < n => {
                if matches!(kind_of(&c.tel[n - 1 - x].ty), LocalKind::Dim) {
                    if dim.is_some() {
                        return None;
                    }
                    dim = Some(k);
                }
            }
            Pattern::Absurd(x) if *x < n => {
                absurd.get_or_insert(*x);
            }
            _ => return None,
        }
    }
    let (dim, absurd) = (dim?, absurd?);
    // a later binder whose own type mentions the dimension ('(x : X i)') could not stand in
    // the opened path type, which binds the dimension anew inside: the plain clause then
    let Pattern::Var(xd) = &rest[dim].value else {
        return None;
    };
    for p in &rest[dim + 1..] {
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
            return None;
        };
        // in the telescope, entry n-1-x sees the dimension (entry n-1-xd, earlier) at x - xd - 1
        if *x < *xd && c.tel[n - 1 - x].ty.mentions(xd - x - 1) {
            return None;
        }
    }
    // fty's frame is [c0's telescope, self]: carry it into c's telescope — self becomes q
    // applied to the prefix (which the printer spells through the where block's self-f,
    // Emitter::self_record), c0's prefix variables become c's at the same positions, and
    // nothing else of c0's may occur
    let n0 = c0.tel.len();
    let mut sigma: Vec<Rc<Term>> = (0..=n0).map(|_| Rc::new(Term::Unknown)).collect();
    let mut mapped = vec![false; n0 + 1];
    let mut self_args: Vec<Arg<Rc<Term>>> = Vec::new();
    for k in 0..p0 {
        let (Pattern::Var(x0), Pattern::Var(x)) = (&c0.pats.get(k)?.value, &c.pats[k].value) else {
            return None;
        };
        if *x0 >= n0 || *x >= n {
            return None;
        }
        sigma[x0 + 1] = Rc::new(Term::Var(*x, vec![]));
        mapped[x0 + 1] = true;
        self_args.push(Arg {
            info: c.pats[k].info,
            value: Rc::new(Term::Var(*x, vec![])),
        });
    }
    sigma[0] = Rc::new(Term::Def(q.clone(), self_args));
    mapped[0] = true;
    if (0..=n0).any(|j| !mapped[j] && fty.mentions(j)) {
        return None;
    }
    // (db::subst's σ[i] replaces index i)
    let mut ty: Option<Rc<Term>> = Some(Rc::new(db::subst(fty, 0, &sigma)));
    // through the field's own binders up to the dimension
    let var = |x: usize| Rc::new(Term::Var(x, vec![]));
    for p in &rest[..dim] {
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
            return None;
        };
        let arg = var(*x);
        for _ in 0..4 {
            match ty.as_deref() {
                Some(Term::Def(f, fargs)) if result_body(&ty, &arg).is_none() => {
                    ty = em.unfold_once(f, fargs).map(Rc::new);
                }
                _ => break,
            }
        }
        ty = result_body(&ty, &arg);
    }
    // the path type at the dimension: head, level, family as a line under one binder, ends
    let mut pty = ty?;
    for _ in 0..6 {
        match &*pty {
            Term::Def(f, args)
                if (f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH))
                    && args.len() == 4 =>
            {
                break;
            }
            Term::Def(f, args) => pty = Rc::new(em.unfold_once(f, args)?),
            _ => return None,
        }
    }
    let Term::Def(ph, pargs) = &*pty else {
        return None;
    };
    if pargs.len() != 4 {
        return None;
    }
    let dependent = ph.is(PATHP) || ph.is(CORE_PATHP);
    // the family under Γ, i (a constant family is shifted under the binder)
    let mut fam: Rc<Term> = if dependent {
        Rc::new(db::apply(&db::shift(&pargs[1].value, 1, 0), &[vis(var(0))]))
    } else {
        Rc::new(db::shift(&pargs[1].value, 1, 0))
    };
    let (mut lhs_end, mut rhs_end) = (pargs[2].value.clone(), pargs[3].value.clone());
    // through the binders after the dimension: the family's Πs instantiated (under Γ, i the
    // later variables sit one index out), the endpoints applied
    for p in &rest[dim + 1..] {
        let (Pattern::Var(x) | Pattern::Absurd(x)) = &p.value else {
            return None;
        };
        let mut opened: Option<Rc<Term>> = None;
        for _ in 0..4 {
            match &*fam {
                Term::Pi(_, _, b) => {
                    opened = Some(Rc::new(db::inst(b, &var(x + 1))));
                    break;
                }
                Term::Def(f, args) => fam = Rc::new(em.unfold_once(f, args)?),
                _ => return None,
            }
        }
        fam = opened?;
        lhs_end = Rc::new(db::apply(&lhs_end, &[vis(var(*x))]));
        rhs_end = Rc::new(db::apply(&rhs_end, &[vis(var(*x))]));
    }
    // the path type's level is its family's: once binders are peeled it is read off the
    // peeled family afresh ('(x : ⊥*) → A x' at ℓ ⊔ ℓ', 'A x' at ℓ'; no cumulativity).
    // ('fam' stands under Γ, i here in either case; a level never mentions i)
    let level = if rest.len() > dim + 1 {
        let mut env: Vec<Rc<Term>> = c.tel.iter().map(|b| b.ty.clone()).collect();
        env.push(Rc::new(Term::Unknown));
        let l = level_of(em, &fam, &env)?;
        if l.mentions(0) {
            return None;
        }
        Arg {
            info: pargs[0].info,
            value: Rc::new(db::shift(&l, -1, 1)),
        }
    } else {
        pargs[0].clone()
    };
    // rebuilt with the same head: a line for PathP / _[_≡_], the bare type for _≡_ / Path
    // (whose family cannot have come to mention i)
    let fam_arg = if dependent {
        Rc::new(Term::Lam(
            crate::syntax::Visibility::Visible,
            "i".into(),
            fam,
        ))
    } else {
        if fam.mentions(0) {
            return None;
        }
        Rc::new(db::shift(&fam, -1, 1))
    };
    let path_ty = Term::Def(
        ph.clone(),
        vec![
            level,
            Arg {
                info: pargs[1].info,
                value: fam_arg,
            },
            vis(lhs_end),
            vis(rhs_end),
        ],
    );
    let mut cx = clause_cx_p(em, fsig, c, taboo, &[], Some((p0, pnames))).cx;
    let lhs_text = lhs_absurd(em, name, fsig, c, p0 + 1, &cx, m)?;
    let scrutinee = absurd_scrutinee(
        em,
        &cx.locals[n - 1 - absurd].name,
        &c.tel[n - 1 - absurd].ty,
    );
    let dim_name = cx.lookup(*xd)?.name.clone();
    let ty_text = antt::show(&em.term(&path_ty, &mut cx, m));
    let p = cx.fresh("p");
    Some(format!(
        "{lhs_text} = let {p} : {ty_text} = elim {scrutinee} [ ] in {p} {dim_name}"
    ))
}

/// The record type a copattern definition builds at its left-hand side: the signature's result
/// under clause c0's patterns (positions < p0, which must cover the Π-spine), δ-unfolded through
/// single-clause definitions whose patterns are variables or η-record patterns ('A ≃ B = Σ …',
/// '(A , a) →∙ (B , b) = Σ …') until a record appears. (record name, its parameter arguments).
fn record_at_lhs(
    em: &Emitter<'_>,
    sig: &Sig,
    c0: &Clause,
    p0: usize,
) -> Option<(QName, Vec<crate::syntax::Arg<Rc<Term>>>)> {
    let n = sig.binders.len();
    if p0 < n {
        return None; // η-short prefix: result still a Π
    }
    let pat_terms: Vec<Term> = c0.pats[..n]
        .iter()
        .map(|p| pattern_as_term(em, &p.value))
        .collect::<Option<_>>()?;
    let sigma: Vec<Rc<Term>> = pat_terms.iter().rev().cloned().map(Rc::new).collect();
    let mut rty = db::subst(&sig.result, 0, &sigma);
    // patterns past the spine (p0 > n) apply the result: only variables, as arguments
    let mut extra: Vec<crate::syntax::Arg<Rc<Term>>> = Vec::new();
    for p in &c0.pats[n..p0] {
        extra.push(crate::syntax::Arg {
            info: p.info,
            value: Rc::new(pattern_as_term(em, &p.value)?),
        });
    }
    for _ in 0..6 {
        if !extra.is_empty() {
            rty = db::apply(&rty, &extra);
            extra.clear();
        }
        let Term::Def(r, rargs) = &rty else {
            return None;
        };
        if em.records.contains_key(r) {
            let rec = em.records.get(r)?;
            if rargs.len() != rec.npars {
                return None;
            }
            return Some((r.clone(), rargs.clone()));
        }
        rty = em.unfold_once(r, rargs)?;
    }
    None
}

/// A pattern that binds without splitting: a variable, Agda's unit pattern `tt` (Prim's `Unit` has
/// η: it is written `_`), or a Σ-tuple of such.
fn irrefutable(em: &Emitter<'_>, p: &Pattern) -> bool {
    match p {
        Pattern::Var(_) => true,
        _ if is_tt(p) => true,
        Pattern::Con(c, ps) if em.ctors.get(c).is_some_and(|(o, _)| em.is_sigma(o)) => {
            ps.iter().all(|a| irrefutable(em, &a.value))
        }
        _ => false,
    }
}

fn copattern_tree(
    em: &Emitter<'_>,
    sig: &Sig,
    clauses: &[&Clause],
    d: usize,
    shared: &[(usize, String)],
    prefix: (usize, &[String]),
    taboo: &HashSet<String>,
    m: &str,
) -> Ex {
    // leaf: a single clause with no patterns left
    if clauses.len() == 1 && clauses[0].pats.len() == d {
        let mut cx = clause_cx_p(em, sig, clauses[0], taboo, shared, Some(prefix)).cx;
        return em.term(clauses[0].body.as_ref().unwrap(), &mut cx, m);
    }
    if clauses.iter().any(|c| c.pats.len() <= d) {
        return em.hole("overlapping copattern clauses");
    }
    // projection node
    if clauses
        .iter()
        .all(|c| matches!(c.pats[d].value, Pattern::Proj(_)))
    {
        let Pattern::Proj(f0) = &clauses[0].pats[d].value else {
            unreachable!()
        };
        let Some(fi) = em.fields.get(f0) else {
            return em.hole("projection of an unknown record");
        };
        let rec = em.records[&fi.record].clone();
        let mut parts: Vec<(String, Ex)> = Vec::new();
        for f in &rec.fields {
            let group: Vec<&Clause> = clauses
                .iter()
                .copied()
                .filter(|c| matches!(&c.pats[d].value, Pattern::Proj(g) if g == f))
                .collect();
            if group.is_empty() {
                return em.hole(format!("copatterns missing the field {}", f.text));
            }
            parts.push((
                em.field_local(f),
                copattern_tree(em, sig, &group, d + 1, shared, prefix, taboo, m),
            ));
        }
        if em.is_sigma(&fi.record) {
            return Ex::Tuple(parts.into_iter().map(|(_, e)| e).collect());
        }
        return Ex::Record(parts);
    }
    // λ node: every clause has a variable (or an irrefutable Σ-tuple of variables) here —
    // hidden or instance ones too: antt has no implicit Π type former and every type this node
    // is checked against is printed by term.rs with its Πs explicit, so one plain λ per
    // pattern ('equivImplicitΠCod k .snd .equiv-proof f .fst .fst {x} = …')
    let c0 = clauses[0];
    if irrefutable(em, &c0.pats[d].value)
        && clauses
            .iter()
            .all(|c| same_shape(&c.pats[d].value, &c0.pats[d].value))
    {
        // names from the first clause's telescope, DFS; the binder is the pattern's text
        let probe = clause_cx_p(em, sig, c0, taboo, shared, Some(prefix)).cx;
        let mut new_names: Vec<String> = prefix.1.to_vec();
        visit_vars(&c0.pats[d].value, &mut |x| {
            new_names.push(
                probe
                    .lookup(x)
                    .map(|l| l.name.clone())
                    .unwrap_or_else(|| "x".into()),
            );
        });
        let Some(binder) = pattern(em, &c0.pats[d].value, &probe, m) else {
            return em.hole("a copattern λ pattern with no antt spelling");
        };
        let body = copattern_tree(
            em,
            sig,
            clauses,
            d + 1,
            shared,
            (d + 1, &new_names),
            taboo,
            m,
        );
        return Ex::lam(vec![LamB::Plain(binder)], body);
    }
    em.hole("copattern clauses that split on a constructor (or have a dot or literal pattern) after the projection")
}

/// The reason of a hole for a constructor that the dumps do not hold. (No dump of Agda's lacks one.)
fn no_entry(constructor: &QName) -> String {
    format!(
        "constructor {} has no entry in the dump: make the dumps again",
        constructor.text
    )
}

/// data D {ℓ…} (params) : indices → Type ℓ where / constructors
fn data_decl(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    pars: usize,
    cons: &[QName],
    taboo: &HashSet<String>,
    m: &str,
) -> String {
    let sig = em.sig(q).unwrap();
    // Agda's count of the parameters: the first 'pars' are printed as parameters, the rest as indices
    // (Emitter::uniform_pars)
    let agda_pars = match em.entry(q).map(|e| &e.defn) {
        Some(Defn::Data { pars, .. }) => *pars,
        _ => pars,
    };
    let mut cx = Cx::new(taboo.clone());
    let (levels, pieces, par_names) = em.open_sig(&sig, pars, &mut cx, m);
    // indices and the universe
    let mut ix = String::new();
    let rest = Sig {
        binders: sig.binders[pars..].to_vec(),
        result: sig.result.clone(),
    };
    let (ilevels, ipieces, _) = em.open_sig(&rest, rest.binders.len(), &mut cx, m);
    // (left out, 'data OnlyZero : Level → Set' would be a type with no index)
    for l in &ilevels {
        let h = em.hole("an index of this data type is a universe level: antt has only level parameters, which are the same for every constructor. Change the Agda declaration, or write an override by hand (tools/agda2antt/README.md, \"The port tree\")");
        ix.push_str(&format!("({l} : {}) → ", antt::show(&h)));
    }
    for p in &ipieces {
        ix.push_str(p);
        ix.push_str(" → ");
    }
    ix.push_str(&antt::show(&em.term(&rest.result, &mut cx, m)));
    cx.pop(rest.binders.len());
    let lv = if levels.is_empty() {
        String::new()
    } else {
        format!(" {}", antt::braced(&levels.join(" ")))
    };
    let ps = if pieces.is_empty() {
        String::new()
    } else {
        format!(" {}", pieces.join(" "))
    };
    let mut out = format!("pub data {local}{lv}{ps} : {ix} where");
    *em.current_data.borrow_mut() = Some(q.clone());
    // a truncation-shaped constructor (set or groupoid) is generated as hub/spoke (trunc.rs) and
    // becomes a definition after the declaration
    let squash = em.squash_of(q);
    for c in cons {
        if squash.as_ref().is_some_and(|(s, _)| s == c) {
            continue;
        }
        // (a constructor that the dumps do not hold has no name there: its last part, as for a field)
        let cname = (em.names.get(c).map(|n| n.local.clone())).unwrap_or_else(|| {
            let last = c.text.rsplit('.').next().unwrap_or(&c.text);
            em.names.spellings.name(crate::names::sanitize(last))
        });
        let Some(ce) = em.entry(c) else {
            // (left out, the type would be another type, silently)
            let h = em.hole(no_entry(c));
            out.push_str(&format!("\n  {cname} : {}", antt::show(&h)));
            continue;
        };
        // the constructor's type quantifies the parameters first: bind them to the data's names
        let mut ty = ce.ty.clone();
        let mut ccx = Cx::new(taboo.clone());
        let mut ok = true;
        for (k, pn) in par_names.iter().enumerate().take(pars) {
            match &*ty {
                Term::Pi(_, _, b) => {
                    let kind = cx.locals[k].kind.clone();
                    ccx.push(pn.clone(), kind);
                    ty = b.clone();
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            let h = em.hole(format!(
                "constructor {} does not quantify the parameters",
                c.text
            ));
            out.push_str(&format!("\n  {cname} : {}", antt::show(&h)));
            continue;
        }
        let mut csig = super::sig::compute(&ty, &em.lib.entries, em.force_explicit);
        // (Agda's parameters that are printed as indices come first. Under --erasure Agda itself
        // marks every parameter erased in a constructor's type: the mark that counts is the
        // declaration's own.)
        for (b, declared) in csig
            .binders
            .iter_mut()
            .zip(sig.binders.get(pars..agda_pars).unwrap_or(&[]))
        {
            b.mark = declared.mark;
        }
        let (flevels, fpieces, _) = em.open_sig(&csig, csig.binders.len(), &mut ccx, m);
        let target = path_target(em, &csig.result, &mut ccx, m);
        let mut line = format!("\n  {cname} : ");
        // (left out, 'e2 : (ℓ : Level) → E2' would be one value where Agda has one for each level)
        for l in &flevels {
            let h = em.hole("an argument of this constructor is a universe level: antt has only level parameters, which a declaration binds in front. Change the Agda declaration, or write an override by hand (tools/agda2antt/README.md, \"The port tree\")");
            line.push_str(&format!("({l} : {}) → ", antt::show(&h)));
        }
        if matches!(ce.defn, Defn::DataCons { erased: true, .. }) {
            line.push_str(&format!("(_ : {}) → ", antt::show(&em.hole("a constructor that is erased ('@0') in Agda: antt has no such mark, and without it the constructor can be used where Agda forbids it. Take the mark out of the Agda source if it is no part of what is stated"))));
        }
        for p in fpieces {
            line.push_str(&p);
            line.push_str(" → ");
        }
        line.push_str(&target);
        out.push_str(&line);
    }
    let mut squash_def = String::new();
    if let Some((sq, lv)) = &squash {
        // 'D p̄' as the constructors see it (no level arguments inside the declaration:
        // current_data is still set)
        let target = antt::show(&em.term(&em.applied_to_params(q, &sig, pars), &mut cx, m));
        out.push_str(&em.hub_spoke_ctor_lines(&target, &par_names, &cx.taboo, *lv));
        *em.current_data.borrow_mut() = None;
        // the original constructor, as a definition over hub_spoke→IsSet / hub_spoke→IsGroupoid
        let sq_local = em
            .names
            .get(sq)
            .map(|n| n.local.clone())
            .unwrap_or_else(|| sq.text.to_string());
        let sq_sig = em.sig(sq).unwrap();
        let mut scx = Cx::new(taboo.clone());
        squash_def = format!(
            "\n\n{}{sq_local}\n{}",
            super::MARKER,
            em.squash_definition(q, &sq_local, &sq_sig, pars, *lv, &mut scx, m)
        );
    }
    *em.current_data.borrow_mut() = None;
    cx.pop(pars);
    out + &squash_def
}

/// A constructor's target: 'X p̄ ē', or for an iterated PathP/≡ the explicit extension form
/// '(i j : 𝕀) → X p̄ ē [ faces ]'.
fn path_target(em: &Emitter<'_>, result: &Rc<Term>, cx: &mut Cx, m: &str) -> String {
    let mut dims: Vec<String> = Vec::new();
    // endpoint terms with the dim index they sit at, translated later under all dims
    let mut ends: Vec<(usize, bool, Term)> = Vec::new();
    let mut cur: Term = (**result).clone();
    loop {
        let (family, a, b, named): (Term, Term, Term, String) = match &cur {
            Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() == 4 => {
                let fam = Term::Lam(
                    crate::syntax::Visibility::Visible,
                    "i".into(),
                    Rc::new(db::shift(&args[1].value, 1, 0)),
                );
                (
                    fam,
                    (*args[2].value).clone(),
                    (*args[3].value).clone(),
                    "i".into(),
                )
            }
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() == 4 => {
                let named = match &*args[1].value {
                    Term::Lam(_, x, _) if x != "_" => x.clone(),
                    _ => "i".into(),
                };
                (
                    (*args[1].value).clone(),
                    (*args[2].value).clone(),
                    (*args[3].value).clone(),
                    named,
                )
            }
            _ => break,
        };
        let d = dims.len();
        let name = cx.bind(&named, LocalKind::Dim);
        dims.push(name);
        // endpoints live outside this dim: shift them under it
        ends.push((d, false, db::shift(&a, 1, 0)));
        ends.push((d, true, db::shift(&b, 1, 0)));
        cur = match family {
            Term::Lam(_, _, body) => (*body).clone(),
            other => db::apply(
                &db::shift(&other, 1, 0),
                &[super::cubical::vis(Rc::new(Term::Var(0, vec![])))],
            ),
        };
        // later dims will shift earlier endpoints further: done below by re-shifting
        let k = ends.len();
        for e in ends.iter_mut().take(k - 2) {
            e.2 = db::shift(&e.2, 1, 0);
        }
    }
    if dims.is_empty() {
        let t = em.term(result, cx, m);
        return antt::show(&t);
    }
    let base = em.term(&cur, cx, m);
    let n = dims.len();
    let mut faces: Vec<(Cof, Ex)> = Vec::new();
    for (d, hi, t) in ends {
        // apply the endpoint to every later dimension (as Agda terms, β-reducing; refl x j ↦ x)
        let later: Vec<Rc<Term>> = ((d + 1)..n)
            .map(|j| Rc::new(Term::Var(n - 1 - j, vec![])))
            .collect();
        let mut applied = t;
        for v in later {
            applied = apply_endpoint(&applied, v);
        }
        // a face is a term of the kernel's closed boundary grammar (docs/kernel/hits.md
        // "Faces"): recursive fields, earlier constructors, compositions at the sort — never an
        // applied DEFINITION. Agda's libraries write faces through path combinators, which are
        // definitions whose clauses bind only variables: δ-unfold the head (boundedly) so that
        // a face like 'cong η p j' reaches the grammar as 'η (p j)'. (A face that unfolds to an
        // interval expression under a line — 'sym q j' is 'q (~ j)', rendered through the
        // filler 'rev', itself a definition — or to Agda's hcomp with definitions left in its
        // tubes ('p ∙ q') is still outside the grammar; those keep their hand overrides.)
        for _ in 0..8 {
            let Term::Def(g, gargs) = &applied else { break };
            // (only a clause binding variables: unfold_once would also open an η-record
            // pattern through projections, a step Agda did not take in this stored boundary)
            let by_variables = matches!(
                em.entry(g).map(|e| &e.defn),
                Some(Defn::Function(cls)) if matches!(cls.as_slice(), [cl] if cl.pats.iter().all(|p| matches!(p.value, Pattern::Var(_))))
            );
            if !by_variables {
                break;
            }
            match em.unfold_once(g, gargs) {
                Some(t) => applied = t,
                None => break,
            }
        }
        let e = em.term(&applied, cx, m);
        faces.push((
            Cof::Eq(
                Dim::Var(dims[d].clone()),
                if hi { Dim::One } else { Dim::Zero },
            ),
            e,
        ));
    }
    cx.pop(n);
    let ext = Ex::Ext(dims, Box::new(base), faces);
    antt::show(&ext)
}

/// t applied to a dimension variable, with 'refl {..} j ↦ x' and β.
fn apply_endpoint(t: &Term, v: Rc<Term>) -> Term {
    if let Term::Def(f, args) = t
        && f.is("Cubical.Foundations.Prelude.refl")
        && args.len() == 3
    {
        return (*args[2].value).clone();
    }
    db::apply(t, &[super::cubical::vis(v)])
}

fn record_decl(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    fields: &[crate::syntax::Arg<QName>],
    taboo: &HashSet<String>,
    m: &str,
) -> String {
    let sig = em.sig(q).unwrap();
    let npars = sig.binders.len();
    // Inside the declaration antt reads a bare name as the field of that name, and a reference
    // to an earlier field is printed so (term.rs apply_def, at the local 'self'). So the field
    // names are names in scope in the output that are no Agda binders: Cx::reserved. Binders
    // keep off them (an unnamed binder prints 'x': 'c : (λ _ → x) ≡ …' after a field x would
    // print 'λ x. x'), an imported name or constructor spelled like a field is qualified
    // (refer_in), and an explicit parameter that would print like a field is primed (antt
    // refuses the shared name). Every field's name is reserved, a later one's too: that costs
    // a needless prime or qualification only. NOT covered: an own constructor declared in a
    // named submodule, which is spelled by its last segment and never qualified.
    let field_names: Vec<String> = fields.iter().map(|f| em.field_local(&f.value)).collect();
    let mut cx = Cx::new(taboo.clone());
    cx.reserved.extend(field_names.iter().cloned());
    let (levels, mut pieces, par_names) = em.open_sig(&sig, npars, &mut cx, m);
    // ('record @0 R': the dump shows it on the constructor alone, for which antt's record has no line)
    if let Some(Defn::Record { con, .. }) = em.entry(q).map(|e| &e.defn) {
        let why = match em.entry(con).map(|e| &e.defn) {
            Some(Defn::DataCons { erased: true, .. }) => Some(
                "a record that is erased ('record @0') in Agda: antt has no such mark, and without it a value can be made and taken apart where Agda forbids it. Take the mark out of the Agda source if it is no part of what is stated".to_string(),
            ),
            None => Some(no_entry(con)),
            _ => None,
        };
        if let Some(why) = why {
            pieces.push(format!("(_ : {})", antt::show(&em.hole(why))));
        }
    }
    let univ = antt::show(&em.term(&sig.result, &mut cx, m));
    let lv = if levels.is_empty() {
        String::new()
    } else {
        format!(" {}", antt::braced(&levels.join(" ")))
    };
    let ps = if pieces.is_empty() {
        String::new()
    } else {
        format!(" {}", pieces.join(" "))
    };
    let mut out = format!("pub record {local}{lv}{ps} : {univ} where");
    // (no special case for a record with no fields: a user's is a type of its own, as in Agda.
    // Only Agda's own ⊤ is written as Prim's 'Unit', and it never gets here: term.rs UNIT)
    for f in fields {
        let fname = em.field_local(&f.value);
        let Some(fe) = em.entry(&f.value) else {
            // (left out, the record would be another record, silently)
            let h = em.hole(format!("field {} has no entry in the dump", f.value.text));
            out.push_str(&format!("\n  pub {fname} : {}", antt::show(&h)));
            continue;
        };
        // field type: {params} (r : R params) → T
        let mut ty = fe.ty.clone();
        let mut fcx = Cx::new(taboo.clone());
        fcx.reserved.extend(field_names.iter().cloned());
        let mut ok = true;
        for (k, pn) in par_names.iter().enumerate() {
            match &*ty {
                Term::Pi(_, _, b) => {
                    fcx.push(pn.clone(), cx.locals[k].kind.clone());
                    ty = b.clone();
                }
                _ => ok = false,
            }
        }
        match (&*ty, f.info.mark()) {
            (Term::Pi(..), Some(mark)) if ok => {
                out.push_str(&format!(
                    "\n  pub {fname} : {}",
                    antt::show(&em.marked(mark))
                ));
            }
            (Term::Pi(_, _, b), None) if ok => {
                fcx.push("self".into(), LocalKind::RecordSelf(q.clone()));
                let t = line_as_a_type(em.term(b, &mut fcx, m));
                out.push_str(&format!("\n  pub {fname} : {}", antt::show(&t)));
            }
            _ => {
                let h = em.hole(format!(
                    "field {} has an unexpected type shape",
                    f.value.text
                ));
                out.push_str(&format!("\n  pub {fname} : {}", antt::show(&h)));
            }
        }
    }
    cx.pop(npars);
    out
}

/// A record's field is a type. Agda's '(i : I) → A' is one; antt's '(i : 𝕀) → A' is not, and the
/// type of lines is the extension type with no faces, '(i : 𝕀) → A [ ]', whose elements are
/// written and applied as a line's are. Only a Π all of whose binders are dimensions is rewritten:
/// any other type with a line in it comes out as Agda has it, and antt refuses the record.
fn line_as_a_type(t: Ex) -> Ex {
    match t {
        Ex::Pi(bs, a)
            if (bs.iter()).all(|b| matches!(b.ty, Ex::I) && !b.implicit && !b.names.is_empty()) =>
        {
            Ex::Ext(bs.into_iter().flat_map(|b| b.names).collect(), a, vec![])
        }
        t => t,
    }
}

/// A function that matches on a hub/spoke-rewritten truncation type (trunc.rs), or a recursive
/// function over a library type with an infinitary constructor field (∥ A ∥ n's hub), as ONE
/// clause whose right-hand side is an 'elim' — antt's clause form cannot recurse through an
/// infinitary field, the eliminator's named hypothesis can. Requires: every clause splits the
/// same one position k by a constructor with variable arguments, every other pattern is
/// irrefutable and of the same shape across clauses, and (squash case) the squash clause's
/// body yields the "family of sets" evidence (Emitter::set_evidence); in an ordinary constructor
/// case a recursive call through a recursive field becomes that field's hypothesis
/// (Emitter::rec_hyps). Produces
///   g p̄ x q̄ = elim x as (λ t. R) [ c ȳ ↦ e | … | hub (f → fᴰ) ↦ set_hub … | spoke s (f → fᴰ) i ↦ set_spoke … i ]
fn trunc_elim(
    em: &Emitter<'_>,
    q: &QName,
    local: &str,
    sig: &Sig,
    clauses: &[Clause],
    taboo: &HashSet<String>,
    m: &str,
) -> Option<String> {
    let live: Vec<&Clause> = clauses.iter().filter(|c| c.body.is_some()).collect();
    let c0 = *live.first()?;
    // the split position
    let elim_con = |c: &QName| em.in_squashed_type(c) || em.in_infinitary_type(c);
    let k = c0
        .pats
        .iter()
        .position(|p| matches!(&p.value, Pattern::Con(c, _) if elim_con(c)))?;
    // (elim_on makes the module import the hub/spoke names the REWRITTEN truncation exports;
    // a library type with its own infinitary constructor exports whatever it declares, and its
    // constructors reach the import list through the case patterns like any other name)
    if let Pattern::Con(c, _) = &c0.pats[k].value
        && em.in_squashed_type(c)
        && let Some((d, _)) = em.ctors.get(c)
    {
        em.elim_on.borrow_mut().insert(d.clone());
    }
    let irrefutable = |p: &Pattern| matches!(p, Pattern::Var(_) | Pattern::Dot(_));
    for cl in &live {
        if cl.pats.len() != c0.pats.len() {
            return None;
        }
        for (j, (p, p0)) in cl.pats.iter().zip(&c0.pats).enumerate() {
            if j == k {
                let Pattern::Con(c, subs) = &p.value else {
                    return None;
                };
                if !elim_con(c) || !subs.iter().all(|a| matches!(a.value, Pattern::Var(_))) {
                    return None;
                }
            } else if !(irrefutable(&p.value)
                && same_shape(&p.value, &p0.value)
                && matches!(p.value, Pattern::Var(_)) == matches!(p0.value, Pattern::Var(_)))
            {
                // (a variable in one clause against a dot pattern in another would misalign the
                // shared names, which are assigned to variables only)
                return None;
            }
        }
    }
    // the motive takes the arguments after position k too where a recursive call varies one of
    // them: only if each is a plain variable in every clause, its binder is hidden or explicit
    // (no level, no interval variable), and no clause matches a truncation's squash constructor
    let later = live.iter().any(|cl| varies_a_later_argument(em, q, k, cl))
        && sig.binders.len() == c0.pats.len()
        && sig.binders[k + 1..]
            .iter()
            .all(|b| matches!(b.slot, Slot::Implicit | Slot::Explicit) && !is_def(&b.ty, INTERVAL))
        && live.iter().all(|cl| {
            cl.pats[k + 1..]
                .iter()
                .all(|p| matches!(p.value, Pattern::Var(_)))
                && !matches!(&cl.pats[k].value,
                    Pattern::Con(c, _) if em.squash_shape(c, em.ctors[c].1).is_some())
        });
    // clause 0 with the split position turned into a fresh variable: names for everything
    // else, the left-hand side, the motive and the truncation type
    let mut base_cl = c0.clone();
    let n0 = base_cl.tel.len();
    base_cl.tel.insert(
        0,
        crate::syntax::Binder {
            name: "x".into(),
            ty: Rc::new(Term::Unknown),
        },
    );
    base_cl.pats[k] = crate::syntax::Arg {
        info: c0.pats[k].info,
        value: Pattern::Var(n0),
    };
    let base = clause_cx(em, sig, &base_cl, taboo, &[]);
    let mut bcx = base.cx.clone();
    let mut pnames: Vec<String> = Vec::new();
    for (j, p) in base_cl.pats.iter().enumerate() {
        if j == k {
            continue;
        }
        visit_leaves(&p.value, &mut |leaf| {
            pnames.push(
                leaf.and_then(|x| bcx.lookup(x).map(|l| l.name.clone()))
                    .unwrap_or_else(|| "·forced".into()),
            );
        });
    }
    let xname = bcx
        .lookup(n0)
        .map(|l| l.name.clone())
        .unwrap_or_else(|| "x".into());
    let lhs_text = lhs(em, local, sig, &base_cl, 0, base_cl.pats.len(), &bcx, m)?;
    // σ over the signature's binders from clause 0's patterns (k := this variable); the split
    // position must be inside the Π-spine and no pattern may lie past it (dimension patterns of
    // a path-valued function would need moving right, which this form does not do)
    if base_cl.pats.len() != sig.binders.len() || k >= sig.binders.len() {
        return None;
    }
    let mut pat_terms: Vec<Term> = Vec::new();
    for p in base_cl.pats.iter().take(sig.binders.len()) {
        pat_terms.push(pattern_as_term(em, &p.value)?);
    }
    let sigma_upto = |upto: usize, with_k: Option<Term>| -> Vec<Rc<Term>> {
        (0..upto)
            .rev()
            .map(|j| {
                Rc::new(if j == k {
                    with_k.clone().unwrap_or_else(|| pat_terms[j].clone())
                } else {
                    pat_terms[j].clone()
                })
            })
            .collect()
    };
    let t_term = db::subst(&sig.binders[k].ty, 0, &sigma_upto(k, None));
    let t_ex = em.term(&t_term, &mut bcx, m);
    // the binders the motive's body stands under: all of them or, with 'later' set, those up to
    // k, the rest being the motive's own Π binders
    let under = if later { k + 1 } else { sig.binders.len() };
    let visible = crate::syntax::ArgInfo {
        visibility: crate::syntax::Visibility::Visible,
        relevant: true,
        omega: true,
    };
    let motive_ty = sig.binders[under..]
        .iter()
        .rev()
        .fold(sig.result.clone(), |cod, b| {
            let dom = crate::syntax::Arg {
                info: visible,
                value: b.ty.clone(),
            };
            Rc::new(Term::Pi(dom, b.name.clone(), cod))
        });
    // with 'later' set, the motive at the matched variable itself: the type of the whole 'elim'
    let whole_ty = later.then(|| {
        antt::show(&em.term(
            &db::subst(&motive_ty, 0, &sigma_upto(under, None)),
            &mut bcx,
            m,
        ))
    });
    let tname = bcx.bind("t", LocalKind::Term(None));
    let sigma_t: Vec<Rc<Term>> = sigma_upto(under, Some(Term::Var(0, vec![])))
        .into_iter()
        .enumerate()
        .map(|(idx, t)| {
            if under - 1 - idx == k {
                t
            } else {
                Rc::new(db::shift(&t, 1, 0))
            }
        })
        .collect();
    let motive_body = em.term(&db::subst(&motive_ty, 0, &sigma_t), &mut bcx, m);
    bcx.pop(1);
    // the later arguments' names, as the left-hand side has them
    let later_names: Vec<String> = base_cl.pats[under..]
        .iter()
        .filter_map(|p| match p.value {
            Pattern::Var(x) => bcx.lookup(x).map(|l| l.name.clone()),
            _ => None,
        })
        .collect();
    let motive = Ex::lam(vec![LamB::Plain(tname)], motive_body);
    // cases
    let mut cases: Vec<String> = Vec::new();
    for cl in &live {
        let Pattern::Con(c, subs) = &cl.pats[k].value else {
            unreachable!()
        };
        let ccx = clause_cx_ps(
            em,
            sig,
            cl,
            taboo,
            &[],
            Some((cl.pats.len(), &pnames)),
            Some(k),
        );
        let mut cx = ccx.cx;
        if let Some(lv) = em.squash_shape(c, em.ctors[c].1) {
            // hub and spoke cases from the evidence in this clause's body
            let dropped: HashSet<usize> = subs
                .iter()
                .filter_map(|a| {
                    if let Pattern::Var(x) = a.value {
                        Some(x)
                    } else {
                        None
                    }
                })
                .collect();
            let ev = em.set_evidence(cl.body.as_ref().unwrap(), &dropped)?;
            let ev_ex = em.term(&ev, &mut cx, m);
            // the case binders wrap pieces rendered already: no name they mention may be reused
            for piece in [&ev_ex, &t_ex, &motive] {
                for cand in ["f", "fᴰ", "s", "i", "f'", "s'", "i'"] {
                    if piece.mentions(cand) {
                        cx.taboo.insert(cand.to_string());
                    }
                }
            }
            let f = cx.bind("f", LocalKind::Term(None));
            let fd = cx.bind("fᴰ", LocalKind::Term(None));
            let s = cx.bind("s", LocalKind::Term(None));
            let i = cx.bind("i", LocalKind::Dim);
            cx.pop(4);
            let hub = em.dep_hub(
                lv,
                t_ex.clone(),
                motive.clone(),
                Ex::name(f.clone()),
                Ex::name(fd.clone()),
            );
            let spoke = em.dep_spoke(
                lv,
                t_ex.clone(),
                motive.clone(),
                ev_ex,
                Ex::name(s.clone()),
                Ex::name(f.clone()),
                Ex::name(fd.clone()),
                Ex::Dim(Dim::Var(i.clone())),
            );
            cases.push(format!("{} ({f} → {fd}) ↦ {}", lv.hub(), antt::show(&hub)));
            cases.push(format!(
                "{} {s} ({f} → {fd}) {i} ↦ {}",
                lv.spoke(),
                antt::show(&spoke)
            ));
        } else {
            let pat = pattern(em, &cl.pats[k].value, &cx, m)?;
            let pat = pat
                .strip_prefix('(')
                .and_then(|s| s.strip_suffix(')'))
                .map(str::to_string)
                .unwrap_or(pat);
            // a recursive call of q through a recursive field y of this constructor — 'q v̄ (y ū)'
            // with every other argument the clause's own variable — is y's induction hypothesis
            // 'yᴰ ū' in the case; the hypotheses a body reaches are bound as '(y → yᴰ)'
            let n = cl.tel.len();
            let mut hyps = HashMap::new();
            for (j, _) in em.recursive_fields(c) {
                if let Some(Pattern::Var(x)) = subs.get(j).map(|a| &a.value)
                    && let Some(l) = cx.lookup(*x)
                {
                    let y = l.name.clone();
                    let h = cx.fresh(&format!("{y}ᴰ"));
                    cx.taboo.insert(h.clone());
                    // (an imported name spelled like the hypothesis is printed qualified)
                    cx.reserved.insert(h.clone());
                    hyps.insert(y, h);
                }
            }
            let expect: Vec<Option<String>> = cl
                .pats
                .iter()
                .map(|p| match p.value {
                    Pattern::Var(x) if x < n => cx.lookup(x).map(|l| l.name.clone()),
                    _ => None,
                })
                .collect();
            *em.rec_hyps.borrow_mut() = Some(super::RecHyps {
                f: q.clone(),
                k,
                expect,
                hyps: hyps.clone(),
                used: HashSet::new(),
                later,
            });
            let body = em.term(cl.body.as_ref().unwrap(), &mut cx, m);
            // the case takes the later arguments, under the names this clause has for them
            let body = Ex::lam(
                cl.pats[under..]
                    .iter()
                    .filter_map(|p| match p.value {
                        Pattern::Var(x) => cx.lookup(x).map(|l| LamB::Plain(l.name.clone())),
                        _ => None,
                    })
                    .collect(),
                body,
            );
            let used = em
                .rec_hyps
                .borrow_mut()
                .take()
                .map(|r| r.used)
                .unwrap_or_default();
            let pat = pat
                .split(' ')
                .map(|tok| match hyps.get(tok) {
                    Some(h) if used.contains(h) => format!("({tok} → {h})"),
                    _ => tok.to_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            cases.push(format!("{pat} ↦ {}", antt::show(&body)));
        }
    }
    em.fired("truncation");
    let elim = format!(
        "elim {xname} as ({}) [ {} ]",
        antt::show(&motive),
        cases.join(" | ")
    );
    // (an 'elim' is checked against a type, never inferred: applied to the later arguments it
    // stands under a 'let' that states its type)
    Some(match whole_ty {
        None => format!("{lhs_text} = {elim}"),
        Some(ty) => {
            let r = bcx.fresh("r");
            format!(
                "{lhs_text} = let {r} : {ty} = {elim} in {r} {}",
                later_names.join(" ")
            )
        }
    })
}

/// Whether some call of q in the clause's body, made through a recursive field of the constructor
/// matched at position k with the clause's own variables before k, gives a position after k
/// something other than the clause's own variable there.
fn varies_a_later_argument(em: &Emitter<'_>, q: &QName, k: usize, cl: &Clause) -> bool {
    let (Pattern::Con(c, subs), Some(body)) = (&cl.pats[k].value, &cl.body) else {
        return false;
    };
    let fields: Vec<usize> = em
        .recursive_fields(c)
        .into_iter()
        .filter_map(|(j, _)| match subs.get(j).map(|a| &a.value) {
            Some(Pattern::Var(x)) => Some(*x),
            _ => None,
        })
        .collect();
    // under d binders of the body, the clause's variable x is d + x
    let own = |j: usize, t: &Term, d: usize| {
        matches!((&cl.pats[j].value, t),
            (Pattern::Var(x), Term::Var(y, ys)) if ys.is_empty() && *y == *x + d)
    };
    let mut found = false;
    visit_calls(body, 0, &mut |f, args, d| {
        found |= f == q
            && args.len() == cl.pats.len()
            && matches!(&*args[k].value, Term::Var(y, _) if *y >= d && fields.contains(&(*y - d)))
            && (0..k).all(|j| own(j, &args[j].value, d))
            && (k + 1..args.len()).any(|j| !own(j, &args[j].value, d));
    });
    found
}

/// Calls 'f' on every application of a definition in 't', with its arguments and the number of
/// binders of 't' it stands under.
fn visit_calls(
    t: &Term,
    d: usize,
    f: &mut impl FnMut(&QName, &[crate::syntax::Arg<Rc<Term>>], usize),
) {
    let each = |args: &[crate::syntax::Arg<Rc<Term>>], f: &mut _| {
        for a in args {
            visit_calls(&a.value, d, f);
        }
    };
    match t {
        Term::Def(g, args) => {
            f(g, args, d);
            each(args, f);
        }
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => each(args, f),
        Term::Lam(_, _, b) => visit_calls(b, d + 1, f),
        Term::Pi(a, _, b) => {
            visit_calls(&a.value, d, f);
            visit_calls(b, d + 1, f);
        }
        Term::PatLam(cs, args) => {
            for c in cs {
                if let Some(b) = &c.body {
                    visit_calls(b, d + c.tel.len(), f);
                }
            }
            each(args, f);
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

/// A pattern as a term (constructor parameters unknown); None for projections / absurd.
fn pattern_as_term(em: &Emitter<'_>, p: &Pattern) -> Option<Term> {
    use crate::syntax::{Arg, ArgInfo, Visibility};
    Some(match p {
        Pattern::Var(x) => Term::Var(*x, vec![]),
        Pattern::Dot(t) => (**t).clone(),
        Pattern::Con(c, ps) => {
            let npars = em.ctors.get(c).map(|(_, n)| *n).unwrap_or(0);
            let mut args: Vec<Arg<Rc<Term>>> = (0..npars)
                .map(|_| Arg {
                    info: ArgInfo {
                        visibility: Visibility::Hidden,
                        relevant: true,
                        omega: true,
                    },
                    value: Rc::new(Term::Unknown),
                })
                .collect();
            for a in ps {
                args.push(Arg {
                    info: a.info,
                    value: Rc::new(pattern_as_term(em, &a.value)?),
                });
            }
            Term::Con(c.clone(), args)
        }
        Pattern::Lit(l) => Term::Lit(l.clone()),
        Pattern::Proj(_) | Pattern::Absurd(_) => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wrapper_s_variable_is_primed_where_its_label_s_spelling_is_taken() {
        use crate::emit::sig::SigBinder;
        let nat = Rc::new(Term::Unknown);
        let binder = |slot, name: &str| SigBinder {
            slot,
            name: name.to_string(),
            ty: nat.clone(),
            mark: None,
        };
        // {item} {item'} {free} (item'' written as a visible binder named item)
        let sig = Sig {
            binders: vec![
                binder(Slot::Implicit, "item"),
                binder(Slot::Implicit, "item'"),
                binder(Slot::Implicit, "free"),
                binder(Slot::Explicit, "item"),
            ],
            result: nat.clone(),
        };
        let taboo: HashSet<String> = ["item".to_string()].into_iter().collect();
        let mut cx = Cx::new(taboo);
        // as open_sig leaves them: implicit binders under their own names, the explicit one fresh
        let mut names: Vec<String> = Vec::new();
        for b in &sig.binders {
            let n = match b.slot {
                Slot::Implicit => {
                    cx.push(b.name.clone(), LocalKind::Term(None));
                    b.name.clone()
                }
                _ => cx.bind(&b.name, LocalKind::Term(None)),
            };
            names.push(n);
        }
        let labels = variables_beside_labels(&sig, &mut names, &mut cx);
        assert_eq!(labels, ["item", "item'", "free", "item''"]);
        // the taken spelling is primed past the binder already called item' and the explicit
        // item''; a label that is free, and one that is not the taken spelling, keep theirs
        assert_eq!(names, ["item'''", "item'", "free", "item''"]);
        let in_scope: Vec<&str> = cx.locals.iter().map(|l| l.name.as_str()).collect();
        assert_eq!(in_scope, ["item'''", "item'", "free", "item''"]);
    }

    // ⊥ (no constructors), Bool, a record Unit with no fields, Σ (record; snd's type applies B
    // to fst r), and F : Bool → Set by clauses — F true = ⊥, F false = Unit — whose emptiness
    // depends on its argument.
    const EMPTINESS: &str = r#"
(entry ["T.⊥" 1 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0) (fixity non unrelated))
(entry ["T.Bool" 2 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0 ["T.Bool.true" 3 9] ["T.Bool.false" 4 9]) (fixity non unrelated))
(entry ["T.Bool.true" 3 9] (type (def ["T.Bool" 2 9])) (data-cons ["T.Bool" 2 9] ω) (fixity non unrelated))
(entry ["T.Bool.false" 4 9] (type (def ["T.Bool" 2 9])) (data-cons ["T.Bool" 2 9] ω) (fixity non unrelated))
(entry ["T.Unit" 5 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (record ["T.Unit.tt" 6 9]) (fixity non unrelated))
(entry ["T.Unit.tt" 6 9] (type (def ["T.Unit" 5 9])) (data-cons ["T.Unit" 5 9] ω) (fixity non unrelated))
(entry ["T.Σ" 7 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi vrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))))) (record ["T.Σ._,_" 8 9] (field vrw ["T.Σ.fst" 9 9]) (field vrw ["T.Σ.snd" 10 9])) (fixity non unrelated))
(entry ["T.Σ._,_" 8 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "a" (var 1) (pi vrw "b" (var 1 (arg vrw (var 0))) (def ["T.Σ" 7 9] (arg vrw (var 3)) (arg vrw (var 2)))))))) (data-cons ["T.Σ" 7 9] ω) (fixity non unrelated))
(entry ["T.Σ.fst" 9 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 2))))) (axiom) (fixity non unrelated))
(entry ["T.Σ.snd" 10 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 1 (arg vrw (def ["T.Σ.fst" 9 9] (arg hrw (var 2)) (arg hrw (var 1)) (arg vrw (var 0))))))))) (axiom) (fixity non unrelated))
(entry ["T.F" 11 9] (type (pi vrw "b" (def ["T.Bool" 2 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (function (clause (tel) (pats (arg vrw (pcon ["T.Bool.true" 3 9]))) (def ["T.⊥" 1 9])) (clause (tel) (pats (arg vrw (pcon ["T.Bool.false" 4 9]))) (def ["T.Unit" 5 9]))) (fixity non unrelated))
"#;

    // F : (A : Set) → Σ (⊥ → A) (λ f → (g : ⊥ → A) → f ≡ g) by 'fst (F A) ()' and
    // 'snd (F A) g i ()' (Empty.Properties' isContr⊥→A); G the same over a family A : ⊥ → Set,
    // its path stated as Agda stores an elaborated ≡, 'PathP (λ i → (x : ⊥) → A x) f g'.
    const ABSURD_FIELDS: &str = r#"
(entry ["T.⊥" 1 9] (type (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (data 0) (fixity non unrelated))
(entry ["T.Σ" 7 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi vrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))))) (record ["T.Σ._,_" 8 9] (field vrw ["T.Σ.fst" 9 9]) (field vrw ["T.Σ.snd" 10 9])) (fixity non unrelated))
(entry ["T.Σ._,_" 8 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "a" (var 1) (pi vrw "b" (var 1 (arg vrw (var 0))) (def ["T.Σ" 7 9] (arg vrw (var 3)) (arg vrw (var 2)))))))) (data-cons ["T.Σ" 7 9] ω) (fixity non unrelated))
(entry ["T.Σ.fst" 9 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 2))))) (axiom) (fixity non unrelated))
(entry ["T.Σ.snd" 10 9] (type (pi hrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (pi hrw "B" (pi vrw "_" (var 0) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (pi vrw "r" (def ["T.Σ" 7 9] (arg vrw (var 1)) (arg vrw (var 0))) (var 1 (arg vrw (def ["T.Σ.fst" 9 9] (arg hrw (var 2)) (arg hrw (var 1)) (arg vrw (var 0))))))))) (axiom) (fixity non unrelated))
(entry ["T.F" 20 9] (type (pi vrw "A" (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))) (def ["T.Σ" 7 9] (arg vrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 1))) (arg vrw (lam v "f" (pi vrw "g" (pi vrw "_" (def ["T.⊥" 1 9]) (var 2)) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (def ["Agda.Primitive.lzero" 30 10880583612240331187])) (arg hrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 3))) (arg vrw (var 1)) (arg vrw (var 0))))))))) (function (absurd-clause (tel (b "A" vrw (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 1)) (arg vrw (pproj ["T.Σ.fst" 9 9])) (arg vrw (pabsurd 0)))) (absurd-clause (tel (b "A" vrw (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (b "g" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (var 1))) (b "i" vrw (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736])) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 3)) (arg vrw (pproj ["T.Σ.snd" 10 9])) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pabsurd 0))))) (fixity non unrelated))
(entry ["T.G" 21 9] (type (pi vrw "A" (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187])))) (def ["T.Σ" 7 9] (arg vrw (pi vrw "x" (def ["T.⊥" 1 9]) (var 1 (arg vrw (var 0))))) (arg vrw (lam v "f" (pi vrw "g" (pi vrw "x" (def ["T.⊥" 1 9]) (var 2 (arg vrw (var 0)))) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (def ["Agda.Primitive.lzero" 30 10880583612240331187])) (arg vrw (lam v "i" (pi vrw "x" (def ["T.⊥" 1 9]) (var 4 (arg vrw (var 0)))))) (arg vrw (var 1)) (arg vrw (var 0))))))))) (function (absurd-clause (tel (b "A" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 1)) (arg vrw (pproj ["T.Σ.fst" 9 9])) (arg vrw (pabsurd 0)))) (absurd-clause (tel (b "A" vrw (pi vrw "_" (def ["T.⊥" 1 9]) (sort (set (def ["Agda.Primitive.lzero" 30 10880583612240331187]))))) (b "g" vrw (pi vrw "x" (def ["T.⊥" 1 9]) (var 1 (arg vrw (var 0))))) (b "i" vrw (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736])) (b "x" vrw (def ["T.⊥" 1 9]))) (pats (arg vrw (pvar 3)) (arg vrw (pproj ["T.Σ.snd" 10 9])) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pabsurd 0))))) (fixity non unrelated))
"#;

    /// The copattern rendering of definition NAME of ABSURD_FIELDS.
    fn absurd_fields(name: &str) -> String {
        use crate::emit::Library;
        use crate::names::Names;
        let lib = Library::parse(ABSURD_FIELDS).unwrap();
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let q = lib.order.iter().find(|x| x.is(name)).cloned().unwrap();
        let Defn::Function(clauses) = &em.entry(&q).unwrap().defn else {
            panic!("not a function")
        };
        let sig = em.sig(&q).unwrap();
        copattern_body(&em, &q, "f", &sig, clauses, &HashSet::new(), "T")
    }

    #[test]
    fn an_absurd_field_beside_a_path_dimension_eliminates_at_the_opened_path_type() {
        // the frames differ: the field type is read under the fst clause (telescope A, x) and
        // printed under the snd clause (A, g, i, x); the empty domain is peeled off '⊥ → A'
        let f = absurd_fields("T.F");
        assert!(
            f.contains(
                "\n  self-snd g i x = let p : ◌≡◌ {0} {A = A} (self-fst x) (g x) = elim x [ ] in p i"
            ),
            "{f}"
        );
        // over a family, stated as PathP over a (constant) line of Π types: the family is
        // opened under the new dimension binder, the later binder instantiated one index out,
        // and the level re-read off 'A x' (still 0 here)
        let g = absurd_fields("T.G");
        assert!(
            g.contains(
                "\n  self-snd g i x = let p : ◌≡◌ {0} {A = A x} (self-fst x) (g x) = elim x [ ] in p i"
            ),
            "{g}"
        );
        // the fst field, with no dimension beside its '()', keeps the plain elimination
        assert!(f.contains("\n  self-fst x = elim x [ ]\n"), "{f}");
    }

    #[test]
    fn the_path_to_an_empty_field_is_found_only_when_emptiness_does_not_depend_on_the_record_value()
    {
        use crate::emit::Library;
        use crate::names::Names;
        let lib = Library::parse(EMPTINESS).unwrap();
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let find = |n: &str| lib.order.iter().find(|q| q.is(n)).cloned().unwrap();
        let (bot, boolt, unit, sg, snd, f) = (
            find("T.⊥"),
            find("T.Bool"),
            find("T.Unit"),
            find("T.Σ"),
            find("T.Σ.snd"),
            find("T.F"),
        );
        let ty = |parts: Vec<Term>| {
            let vis = super::super::cubical::vis;
            Term::Def(
                sg.clone(),
                parts.into_iter().map(|t| vis(Rc::new(t))).collect(),
            )
        };
        let def0 = |q: &QName| Term::Def(q.clone(), vec![]);
        let konst = |t: Term| Term::Lam(crate::syntax::Visibility::Visible, "_".into(), Rc::new(t));
        // Σ Unit (λ _ → ⊥): the second field is ⊥ whatever the first is — '(x).snd'
        assert_eq!(
            absurd_path(&em, &ty(vec![def0(&unit), konst(def0(&bot))])),
            vec![(sg.clone(), snd.clone())]
        );
        // Σ Bool F: the second field's type is F (fst r), empty for r = (true , _) only — which
        // the record value, unknown here, does not decide: no path (antt is left to judge the
        // variable itself, and will refuse it, rather than be handed a field that may be Unit)
        assert_eq!(absurd_path(&em, &ty(vec![def0(&boolt), def0(&f)])), vec![]);
        // F at a constructor resolves through F's clauses: 'F true' is ⊥ itself (the empty
        // path: eliminate the variable), 'F false' is Unit (no path either — nothing empty)
        let vis = super::super::cubical::vis;
        let f_at = |c: &str| Term::Def(f.clone(), vec![vis(Rc::new(Term::Con(find(c), vec![])))]);
        assert_eq!(absurd_path(&em, &f_at("T.Bool.true")), vec![]);
        assert_eq!(absurd_path(&em, &f_at("T.Bool.false")), vec![]);
        // and under Σ: Σ Unit (λ _ → F true) finds snd, Σ Unit (λ _ → F false) finds nothing
        assert_eq!(
            absurd_path(&em, &ty(vec![def0(&unit), konst(f_at("T.Bool.true"))])),
            vec![(sg.clone(), snd.clone())]
        );
        assert_eq!(
            absurd_path(&em, &ty(vec![def0(&unit), konst(f_at("T.Bool.false"))])),
            vec![]
        );
    }

    #[test]
    fn the_dimension_moves_innermost_past_two_binders() {
        // under (g, i, y₁, y₂): g = 3, i = 2, y₁ = 1, y₂ = 0; after: (g, y₁, y₂, i): g = 3,
        // y₁ = 2, y₂ = 1, i = 0
        let v = |i: usize| Rc::new(Term::Var(i, vec![]));
        let arg = |t: Rc<Term>| crate::syntax::Arg {
            info: crate::syntax::ArgInfo {
                visibility: crate::syntax::Visibility::Visible,
                relevant: true,
                omega: true,
            },
            value: t,
        };
        let e = Term::Var(3, vec![arg(v(2)), arg(v(1)), arg(v(0))]); // g i y₁ y₂
        assert_eq!(
            dim_innermost(&e, 2),
            Term::Var(3, vec![arg(v(0)), arg(v(2)), arg(v(1))]) // g i y₁ y₂ with new indices
        );
        // k = 1: (g, i, y) → (g, y, i): a swap
        let e1 = Term::Var(2, vec![arg(v(1)), arg(v(0))]);
        assert_eq!(
            dim_innermost(&e1, 1),
            Term::Var(2, vec![arg(v(0)), arg(v(1))])
        );
    }
}
