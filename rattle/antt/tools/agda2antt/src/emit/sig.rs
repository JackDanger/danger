// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an Agda type's Π-spine becomes an antt signature: which binders are level parameters
//! (hoisted into the prenex '{ℓ…}' group wherever they stand), which hidden binders may stay
//! implicit (antt checks determinedness at the declaration, so an undetermined one must be
//! demoted to explicit here or the whole declaration is refused), which are dropped (IsOne
//! proofs, never written in antt), and which are explicit.

use crate::syntax::{Defn, Entry, QName, Term, Visibility};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    Level,
    Implicit,
    Explicit,
    /// an IsOne proof: no binder, no argument
    Dropped,
}

#[derive(Clone, Debug)]
pub struct SigBinder {
    pub slot: Slot,
    /// Agda's binder name (unsanitized)
    pub name: String,
    pub ty: Rc<Term>,
    /// What Agda's mark on the binder says, if it has one (crate::syntax::ArgInfo::mark). (An IsOne
    /// proof is irrelevant in Agda; it is Slot::Dropped, which has no binder, and its mark is not read.)
    pub mark: Option<&'static str>,
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub binders: Vec<SigBinder>,
    /// the codomain after all binders (de Bruijn: binder k is Var(len-1-k) here)
    pub result: Rc<Term>,
}

pub const LEVEL: &str = "Agda.Primitive.Level";
pub const ISONE: &str = "Agda.Primitive.Cubical.IsOne";
pub const INTERVAL: &str = "Agda.Primitive.Cubical.I";

pub fn is_def(t: &Term, name: &str) -> bool {
    matches!(t, Term::Def(q, _) if q.is(name))
}

/// Names whose applications keep an implicit's occurrence "in pattern position" for antt's
/// determinedness check: data and record type constructors, and the builtin type formers that
/// unfold to antt's rigid Ext/× types.
pub fn rigid_head(q: &QName, entries: &HashMap<QName, Entry>) -> bool {
    const BUILTIN_RIGID: &[&str] = &[
        "Agda.Primitive.Cubical.PathP",
        "Agda.Builtin.Cubical.Path._≡_",
        "Cubical.Core.Primitives.Path",
        "Cubical.Core.Primitives._[_≡_]",
        "Agda.Builtin.Cubical.Sub.Sub",
        "Cubical.Core.Primitives._[_↦_]",
        "Agda.Builtin.Sigma.Σ",
        "Cubical.Core.Primitives.Σ-syntax",
    ];
    if BUILTIN_RIGID.contains(&&*q.text) && q.genuine() {
        return true;
    }
    matches!(
        entries.get(q).map(|e| &e.defn),
        Some(Defn::Data { .. } | Defn::Record { .. })
    )
}

/// Does variable 'x' (index relative to the root of 't', i.e. x + m under m local binders)
/// occur in a position antt's determinedness check accepts? 'explicit_outer[i]' says whether
/// outer variable i (same indexing as x) is an explicit binder of the signature (such heads
/// count while applied). Conservative: any doubt returns false.
fn determining(
    t: &Term,
    x: usize,
    m: usize,
    explicit_outer: &dyn Fn(usize) -> bool,
    entries: &HashMap<QName, Entry>,
) -> bool {
    let args_ok = |args: &[crate::syntax::Arg<Rc<Term>>], m: usize| {
        args.iter()
            .any(|a| determining(&a.value, x, m, explicit_outer, entries))
    };
    match t {
        Term::Var(i, args) => {
            if *i == x + m {
                // bare, or applied to pairwise-distinct variables bound inside
                let mut seen = Vec::new();
                args.iter().all(|a| match &*a.value {
                    Term::Var(j, inner) if *j < m && inner.is_empty() && !seen.contains(j) => {
                        seen.push(*j);
                        true
                    }
                    _ => false,
                })
            } else if *i < m || explicit_outer(*i - m) {
                // bound inside, or an explicit binder the use supplies: its arguments count
                args_ok(args, m)
            } else {
                false
            }
        }
        Term::Def(f, args) => rigid_head(f, entries) && args_ok(args, m),
        Term::Con(_, args) => args_ok(args, m),
        // what stands under a cofibration hypothesis (IsOne φ → …) does not count for antt
        Term::Pi(a, _, _) if is_def(&a.value, ISONE) => false,
        Term::Pi(a, _, b) => {
            determining(&a.value, x, m, explicit_outer, entries)
                || determining(b, x, m + 1, explicit_outer, entries)
        }
        Term::Lam(_, _, b) => determining(b, x, m + 1, explicit_outer, entries),
        _ => false,
    }
}

/// Compute the signature of a type. 'force_explicit' demotes every non-level hidden binder
/// (the zero-risk mode).
pub fn compute(ty: &Rc<Term>, entries: &HashMap<QName, Entry>, force_explicit: bool) -> Sig {
    // collect the spine
    let mut spine: Vec<(Visibility, String, Rc<Term>)> = Vec::new();
    let mut marks = Vec::new();
    let mut cur = ty.clone();
    while let Term::Pi(a, x, b) = &*cur {
        spine.push((a.info.visibility, x.clone(), a.value.clone()));
        marks.push(a.info.mark());
        cur = b.clone();
    }
    let result = cur;
    let n = spine.len();
    let mut binders = Vec::with_capacity(n);
    for (k, (vis, name, dom)) in spine.iter().enumerate() {
        let slot = if is_def(dom, LEVEL) {
            Slot::Level
        } else if is_def(dom, ISONE) {
            Slot::Dropped
        } else if *vis == Visibility::Visible
            || force_explicit
            || is_def(dom, INTERVAL)
            || name == "_"
        {
            Slot::Explicit
        } else {
            // determined by a LATER VISIBLE binder's domain or by the result?
            let explicit_before = |j: usize, from: usize| -> bool {
                // outer variable j as seen from binder 'from' (0 = the binder just before)
                // refers to spine[from - 1 - j]
                from.checked_sub(1 + j)
                    .map(|i| spine[i].0 == Visibility::Visible)
                    .unwrap_or(false)
            };
            let mut ok = false;
            for (j, (vis_j, _, dom_j)) in spine.iter().enumerate().skip(k + 1) {
                if *vis_j != Visibility::Visible {
                    continue;
                }
                // at binder j, binder k is Var(j - 1 - k)
                let x = j - 1 - k;
                if determining(dom_j, x, 0, &|o| explicit_before(o, j), entries) {
                    ok = true;
                    break;
                }
            }
            if !ok {
                let x = n - 1 - k;
                ok = determining(&result, x, 0, &|o| explicit_before(o, n), entries);
            }
            if ok { Slot::Implicit } else { Slot::Explicit }
        };
        binders.push(SigBinder {
            slot,
            name: name.clone(),
            ty: dom.clone(),
            mark: marks[k],
        });
    }
    // an implicit whose name another binder of the signature shares would be ambiguous
    // by name (where-helpers lift the parent's x, y beside their own {x y}): demote it
    // (an unnamed binder "_" gets a fresh name at printing and collides with nothing)
    let names: Vec<Option<String>> = binders
        .iter()
        .map(|b| (b.name != "_").then(|| imp_name(&b.name)))
        .collect();
    for (k, b) in binders.iter_mut().enumerate() {
        if b.slot == Slot::Implicit
            && names
                .iter()
                .enumerate()
                .any(|(j, n)| j != k && n.is_some() && *n == names[k])
        {
            b.slot = Slot::Explicit;
        }
    }
    Sig { binders, result }
}

/// The antt spelling of an implicit binder's name, fixed by the Agda name alone so that the
/// declaration and every call site agree: the last dotted segment of a generated name
/// ("y.A" is A), sanitized.
pub fn imp_name(raw: &str) -> String {
    let last = raw.rsplit('.').find(|s| !s.is_empty()).unwrap_or(raw);
    crate::names::sanitize_binder(last)
}
