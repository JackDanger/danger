// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! With debug assertions alone: what is derived from a data declaration says what its signature says.

use super::*;

/// The error for a declaration, named by its first sort, when the session's copy of `what` is not
/// what the signature states ([`check_transcription`]).
#[cold]
fn not_as_stated(sort: &str, what: &str) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!(
            "antt's own copy of the {what} differs from what the declaration of `{sort}` states: a bug in antt, not in the declaration; please report this (nothing was admitted)"
        ),
    )
}

/// What [`check_transcription`]'s comparisons read and charge.
struct Comparing<'a, 'v> {
    ts: &'a Terms,
    st: &'a mut Store<'v>,
    id: DataId,
    /// The numbers of parameters and of level parameters.
    np: usize,
    nlevels: usize,
}

impl Comparing<'_, '_> {
    /// [`is_placed`], each pair of nodes looked at a step.
    fn placed(&mut self, written: TmId, copy: TmId, levels: &[usize], depth: usize) -> bool {
        use crate::store::Tables as _;
        let (is, looked_at) = is_placed(self.ts, written, copy, Placing { levels, depth });
        self.st.step_by(looked_at);
        is
    }

    /// Whether `t`, `depth` deep, is `X_sort{ᾱ} ps ē` for the written index terms `ē`, whose context
    /// stands at `levels`.
    fn is_instance(
        &mut self,
        t: TmId,
        sort: u32,
        written: &[TmId],
        levels: &[usize],
        depth: usize,
    ) -> bool {
        let (ts, np) = (self.ts, self.np);
        let (head, args) = spine(ts, t);
        let own = |ls: LevelArgs| {
            let alpha = |a: usize| Level::param(crate::level::LevelParam(a as u32), 0);
            ls.len() == self.nlevels && (0..ls.len()).all(|a| ts.level_arg(ls, a) == alpha(a))
        };
        let at = SortRef {
            data: self.id,
            sort,
        };
        matches!(ts.get(head), Tm::DataTy(s, ls) if s == at && own(ls))
            && args.len() == np + written.len()
            && (0..np).all(|l| ts.get(args[l]) == Tm::Var(Ix((depth - 1 - l) as u32)))
            && (written.iter().zip(&args[np..])).all(|(&e, &a)| self.placed(e, a, levels, depth))
    }
}

/// The INSTALLED declaration `id` against the CHECKED signature `sig`: every term the signature
/// states — parameter types, index telescopes, field types, infinitary domains, instance and
/// target index terms, faces — is compared with the term the declaration holds in its place, and
/// the counts, stored names, sorts, field kinds and faces' equations beside them. Whether each
/// field's type mentions an earlier field ([`ConDecl::composes`]) is read again off the written type.
///
/// Why. A kernel is given the signature, while prints, hashes, the export and mentions go by what [`derive`] placed in fuller
/// contexts ([`rescope`]). A build without debug assertions trusts this of `derive`.
///
/// How. Placing a term only renumbers its free variables, so the comparison is literal
/// ([`is_placed`]), under a level map made here: a written term sees the parameters, the
/// constructor's earlier EXTERNAL fields and the binders entered (R1), its copy all the earlier
/// fields. Nothing is evaluated: a type may hold a computation that typing never ran. A failure
/// is a bug in `derive`, reported as `ErrorKind::Internal`.
pub(crate) fn check_transcription(
    view: View<'_>,
    st: &mut Store<'_>,
    id: DataId,
    sig: &DataSig,
) -> Result<(), Error> {
    use crate::store::Tables as _;
    let decl = (view.items.data(id)).expect("the view shows the declaration being checked");
    let ts = view.terms;
    let np = sig.params.len();
    let differs = |what: &dyn Fn() -> String| not_as_stated(&sig.sorts[0].name, &what());
    let level_names = decl.level_names.iter().map(|n| &**n);
    let counts = decl.level == sig.level
        && decl.level_params as usize == sig.level_names.len()
        && level_names.eq(sig.level_names.iter().map(String::as_str))
        && decl.params.len() == np
        && decl.sorts.len() == sig.sorts.len()
        && decl.cons.len() == sig.cons.len();
    if !counts {
        return Err(differs(&|| {
            "universe, level parameters or number of parameters, sorts or constructors".into()
        }));
    }
    let mut cmp = Comparing {
        ts,
        st,
        id,
        np,
        nlevels: sig.level_names.len(),
    };
    // where both sides see the same variables, level l is level l (and one handle is one term:
    // so the parameters and the faces)
    let widest = (sig.cons.iter().map(|c| c.fields.len() + c.dims.len()))
        .max()
        .unwrap_or(0);
    let same: Vec<usize> = (0..np + widest).collect();
    for (k, (x, a)) in sig.params.iter().enumerate() {
        let (name, held) = ts.field(decl.params, k);
        if name != ts.name(x) || !(*a == held || cmp.placed(*a, held, &same[..k], k)) {
            return Err(differs(&|| format!("parameter `{x}`")));
        }
    }
    // each formation type is (ps : Γ_P) → (δ : Δ) → Type ℓ
    for (si, (s, w)) in decl.sorts.iter().zip(&sig.sorts).enumerate() {
        let cons_of =
            (0..sig.cons.len() as u32).filter(|&c| sig.cons[c as usize].sort as usize == si);
        if *s.name != *w.name
            || s.nindices as usize != w.indices.len()
            || !cons_of.eq(s.cons.iter().copied())
        {
            return Err(differs(&|| format!("sort `{}`", w.name)));
        }
        let telescope = sig.params.iter().chain(&w.indices).map(|&(_, a)| a);
        let (is, looked_at) = is_formation_type(ts, s.formation_ty, telescope, &sig.level);
        cmp.st.step_by(looked_at);
        if !is {
            return Err(differs(&|| format!("formation type of `{}`", w.name)));
        }
    }
    for (ci, (c, w)) in decl.cons.iter().zip(&sig.cons).enumerate() {
        let of_con = |what: &str| format!("{what} of constructor `{}`", w.name);
        let (nf, nd) = (w.fields.len(), w.dims.len());
        let indexed_hyps = (w.fields.iter())
            .any(|f| matches!(f, FieldSig::Rec { indices, .. } if !indices.is_empty()));
        if c.method_index as usize != ci || c.indexed_hyps != indexed_hyps {
            return Err(differs(&|| {
                of_con("method's position, or whether a hypothesis has indices,")
            }));
        }
        let shape = *c.name == *w.name
            && c.sort == w.sort
            && c.dims as usize == nd
            && c.fields.len() == nf
            && c.kinds.len() == nf
            && c.composes.len() == nf
            && c.target_indices.len() == w.target_indices.len()
            && c.path.is_some() == (nd > 0)
            && c.path.as_ref().is_none_or(|p| {
                p.boundary.len() == w.boundary.len()
                    && p.dims.iter().copied().eq(w.dims.iter().map(|i| ts.name(i)))
            });
        if !shape {
            return Err(differs(&|| {
                of_con("name, sort, dimensions or number of fields, indices or faces")
            }));
        }
        // a written term's context in its copy's: the parameters, then the EXTERNAL fields so far
        let mut seen: Vec<usize> = (0..np).collect();
        for (k, fw) in w.fields.iter().enumerate() {
            let (x, a) = ts.field(c.fields, k);
            let (FieldSig::Ext { name, .. } | FieldSig::Rec { name, .. }) = fw;
            let as_stated = match (fw, c.kinds[k]) {
                (FieldSig::Ext { ty, .. }, FieldKind::Ext) => cmp.placed(*ty, a, &seen, np + k),
                (
                    FieldSig::Rec {
                        doms,
                        sort,
                        indices,
                        ..
                    },
                    FieldKind::Rec {
                        sort: placed_sort,
                        arity,
                        indices: held,
                    },
                ) => {
                    // (ȳ : Ā) → X_sort ps ē′: each binder entered stands next on both sides (pushed
                    // on the one map for this field and taken off after it, not on a copy of it)
                    let externals = seen.len();
                    let mut t = a;
                    let is = *sort == placed_sort
                        && arity as usize == doms.len()
                        && held.len() == indices.len()
                        && doms.iter().all(|&(_, dom)| match ts.get(t) {
                            Tm::Pi(_, copy, rest) => {
                                let depth = np + k + (seen.len() - externals);
                                let is = cmp.placed(dom, copy, &seen, depth);
                                seen.push(depth);
                                t = rest;
                                is
                            }
                            _ => false,
                        })
                        && cmp.is_instance(t, *sort, indices, &seen, np + k + doms.len())
                        // and the copy of ē′ the ι-rule states the hypothesis by
                        && (indices.iter().zip(ts.arg_vec(held)))
                            .all(|(&e, h)| cmp.placed(e, h, &seen, np + k + doms.len()));
                    seen.truncate(externals);
                    is
                }
                _ => false,
            };
            if x != ts.name(name) || !as_stated {
                return Err(differs(&|| of_con(&format!("field `{name}`"))));
            }
            // Whether the field's type as WRITTEN mentions an earlier field. A written term sees the
            // earlier external fields just outside the binders it stands under.
            let earlier = (seen.len() - np) as u32;
            let mut mentions = |t: TmId, binders: usize| {
                let (found, looked_at) =
                    mentions_between(ts, t, binders as u32..binders as u32 + earlier);
                cmp.st.step_by(looked_at);
                found
            };
            let mentions_one = match fw {
                FieldSig::Ext { ty, .. } => mentions(*ty, 0),
                FieldSig::Rec { doms, indices, .. } => {
                    (doms.iter().enumerate()).any(|(j, &(_, a))| mentions(a, j))
                        || indices.iter().any(|&e| mentions(e, doms.len()))
                }
            };
            if c.composes[k] != Composes::when_it_mentions_one(mentions_one) {
                return Err(differs(&|| {
                    of_con(&format!("dependence of field `{name}` on earlier fields"))
                }));
            }
            if let FieldSig::Ext { .. } = fw {
                seen.push(np + k);
            }
        }
        let target = (w.target_indices.iter().zip(ts.arg_vec(c.target_indices)))
            .all(|(&e, h)| cmp.placed(e, h, &seen, np + nf));
        let sort_tm = c
            .path
            .as_ref()
            .is_none_or(|p| cmp.is_instance(p.sort_tm, w.sort, &w.target_indices, &seen, np + nf));
        if !target || !sort_tm {
            return Err(differs(&|| of_con("target")));
        }
        // the faces see what their copies see: the parameters, all the fields, the dimensions
        let Some(p) = &c.path else { continue };
        for (k, (&(f, m), &(phi, stated))) in p.boundary.iter().zip(&w.boundary).enumerate() {
            let depth = np + nf + nd;
            // (the equation against `Face::cof_tm`, which spells the stored face out again, and not
            // by reading it a second time as `derive` did; it may be written either way round)
            let sides = |t| match ts.get(t) {
                Tm::CofEq(a, b) => Some((ts.get(a), ts.get(b))),
                _ => None,
            };
            let has_them = match f {
                Face::End { dim, .. } => (dim as usize) < nd,
                Face::Diag { lo, hi } => lo < hi && (hi as usize) < nd,
            };
            let (is, used) = (
                sides(phi),
                has_them.then(|| f.cof_tm(ts, nd)).and_then(sides),
            );
            let same_equation = is.is_some() && (is == used || is == used.map(|(a, b)| (b, a)));
            let same_term = stated == m || cmp.placed(stated, m, &same[..depth], depth);
            if !same_equation || !same_term {
                return Err(differs(&|| {
                    of_con(&format!("face number {} (counting from 1)", k + 1))
                }));
            }
        }
    }
    Ok(())
}

/// Where a written term's context stands in the context of the kernel's copy of it: the written
/// context's variable at level `l` is the copy's at level `levels[l]`, and the copy's context is
/// `depth` deep.
#[derive(Clone, Copy)]
struct Placing<'a> {
    pub(crate) levels: &'a [usize],
    pub(crate) depth: usize,
}

/// Whether `copy` is `written` with its free variables renumbered as `to` says and nothing else
/// changed, and how many pairs of nodes were looked at to tell. The two are walked together: a
/// bound variable is the same index on both sides, a free one is related by `to`, and any other
/// node has the same form, the same references, levels and field names, and children that
/// correspond in turn. Binder names are printing hints and are not compared. Nothing is
/// evaluated. It uses a work list, not recursion, so a term as deep as flat source can make it
/// does not overflow the stack. A pair met again under the same number of binders is skipped, so
/// the cost follows the terms' graphs (times the binder depths a shared node is met at), not
/// their trees.
fn is_placed(ts: &Terms, written: TmId, copy: TmId, to: Placing<'_>) -> (bool, u64) {
    let same_levels = |k: LevelArgs, l: LevelArgs| {
        k.len() == l.len() && (0..k.len()).all(|i| ts.level_arg(k, i) == ts.level_arg(l, i))
    };
    let same_names = |f: Fields, g: Fields| {
        f.len() == g.len() && (0..f.len()).all(|i| ts.field(f, i).0 == ts.field(g, i).0)
    };
    let mut met: std::collections::HashSet<(TmId, TmId, u32), crate::store::FixedState> =
        Default::default();
    let mut work = vec![(written, copy, 0u32)];
    while let Some((w, c, under)) = work.pop() {
        if !met.insert((w, c, under)) {
            continue;
        }
        // What a node holds besides its children and its binders' names. Exhaustive on the written
        // node, with no catch-all: a new form of term does not compile until it is placed here.
        let copy = ts.get(c);
        let agree = match ts.get(w) {
            Tm::Var(i) if i.0 < under => copy == Tm::Var(i),
            Tm::Var(i) => {
                // the written variable's level, and the level the copy's index names
                let level_of =
                    |depth: usize, free: u32| (depth as u32).checked_sub(free)?.checked_sub(1);
                let l = level_of(to.levels.len(), i.0 - under);
                let at = match copy {
                    Tm::Var(j) if j.0 >= under => level_of(to.depth, j.0 - under),
                    _ => None,
                };
                l.is_some() && l.map(|l| to.levels[l as usize] as u32) == at
            }
            Tm::Def(d, k) => matches!(copy, Tm::Def(e, l) if d == e && same_levels(k, l)),
            Tm::DataTy(s, k) => matches!(copy, Tm::DataTy(t, l) if s == t && same_levels(k, l)),
            Tm::Elim(s, k) => matches!(copy, Tm::Elim(t, l) if s == t && same_levels(k, l)),
            Tm::PathCon(a, k) => matches!(copy, Tm::PathCon(b, l) if a == b && same_levels(k, l)),
            Tm::RecordTy(r, k) => matches!(copy, Tm::RecordTy(s, l) if r == s && same_levels(k, l)),
            Tm::Type(k) => matches!(copy, Tm::Type(l) if ts.get_level(k) == ts.get_level(l)),
            Tm::Con(a, _) => matches!(copy, Tm::Con(b, _) if a == b),
            Tm::Proj(_, f) => matches!(copy, Tm::Proj(_, g) if f == g),
            Tm::RecTy(f) => matches!(copy, Tm::RecTy(g) if same_names(f, g)),
            Tm::Rec(f) => matches!(copy, Tm::Rec(g) if same_names(f, g)),
            // (a hole in a face is the scope pass's to refuse, when the face is typed)
            written @ (Tm::Lit(_) | Tm::Meta(_) | Tm::CofSym(_)) => written == copy,
            // nothing but children and binder names: the same form
            written @ (Tm::Let(..)
            | Tm::The(..)
            | Tm::Pi(..)
            | Tm::Lam(..)
            | Tm::App(..)
            | Tm::IType
            | Tm::I0
            | Tm::I1
            | Tm::CofType
            | Tm::CofEq(..)
            | Tm::CofAnd(..)
            | Tm::CofOr(..)
            | Tm::CofTop
            | Tm::CofBot
            | Tm::PrfType(..)
            | Tm::Prf
            | Tm::Bind(..)
            | Tm::ILam(..)
            | Tm::CLam(..)
            | Tm::LamP(..)
            | Tm::Ext(..)
            | Tm::ExtBody(..)
            | Tm::ExtLam(..)
            | Tm::ExtApp(..)
            | Tm::SubTy(..)
            | Tm::InS(..)
            | Tm::OutS(..)
            | Tm::Sys(..)
            | Tm::Coe(..)
            | Tm::FCoe(..)
            | Tm::TCoe(..)
            | Tm::Spec(..)
            | Tm::HCom(..)
            | Tm::V(..)
            | Tm::VIn(..)
            | Tm::VProj(..)
            | Tm::Box(..)
            | Tm::Cap(..)) => std::mem::discriminant(&written) == std::mem::discriminant(&copy),
        };
        let (kids_w, kids_c) = (ts.children_under(w), ts.children_under(c));
        if !agree || kids_w.len() != kids_c.len() {
            return (false, met.len() as u64);
        }
        for (&(w, binds), &(c, binds_c)) in kids_w.iter().zip(&kids_c) {
            if binds != binds_c {
                return (false, met.len() as u64);
            }
            work.push((w, c, under + binds));
        }
    }
    (true, met.len() as u64)
}

/// Whether the closed term `formation_ty` is literally `(x̄ : telescope) → Type level`, each type of
/// `telescope` scoped in the earlier ones, and how many pairs of nodes were looked at to tell
/// ([`is_placed`]; one handle is one term). A declared type former is typed by its formation type,
/// while what stands under it (a constructor's or a record's fields) is checked over the
/// telescope, so the two must agree.
fn is_formation_type(
    ts: &Terms,
    formation_ty: TmId,
    telescope: impl Iterator<Item = TmId>,
    level: &Level,
) -> (bool, u64) {
    let (mut t, mut looked_at) = (formation_ty, 0);
    let mut same = Vec::new(); // both sides see the same variables: level l is level l
    for a in telescope {
        let Tm::Pi(_, dom, rest) = ts.get(t) else {
            return (false, looked_at);
        };
        if a != dom {
            let to = Placing {
                levels: &same,
                depth: same.len(),
            };
            let (is, pairs) = is_placed(ts, a, dom, to);
            looked_at += pairs;
            if !is {
                return (false, looked_at);
            }
        }
        same.push(same.len());
        t = rest;
    }
    let is = matches!(ts.get(t), Tm::Type(l) if ts.get_level(l) == *level);
    (is, looked_at)
}
