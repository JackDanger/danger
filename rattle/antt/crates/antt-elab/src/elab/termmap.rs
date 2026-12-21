// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Structural maps over kernel terms: rebuild a term with some nodes replaced, under binders and through every form. The cubical fragment goes through the kernel's own `Terms::map_shape`.
//!
//! Every pass counts one step for each node that it visits ([`Steps`]): the terms are shared graphs, and a chain of solutions that each name the next twice is a tree of 2ⁿ nodes over n stored ones.

use crate::hash::Map;
use antt_terms::StackBudget;
use antt_terms::level::Level;
use antt_terms::store::Tables;
use antt_terms::syntax::{Ix, LevelArgs, Name, Terms, Tm, TmId};
use antt_terms::value::Store;
pub use antt_text::copy::of_one_kind;

/// A per-node memo for [`map_term`] (hashed by the kernel's fixed, cheap hasher).
pub(crate) type NodeMemo = Map<TmId, TmId>;

/// Where a term pass counts its steps: the task's store ([`Tables::step`], which refuses past
/// the task's limit exactly as the kernel's own sites do), or — for the passes that run
/// outside any task — nowhere ([`Uncounted`]), or against a count of the caller's own ([`Charged`]). Either way the pass checks the stack at every node.
pub(crate) trait Steps {
    fn step(&mut self);
    /// Checks the stack, and counts nothing: for a pass that recurses somewhere else than from node to node.
    fn probe(&mut self);
}

impl Steps for Store<'_> {
    #[inline]
    fn step(&mut self) {
        Tables::step(self);
        // (a pass recurses a frame per level, and no probed descent went down a numeral's term first)
        self.probe_stack();
    }
    #[inline]
    fn probe(&mut self) {
        self.probe_stack();
    }
}

/// Counts no steps: only for a walk already bounded by the nodes that exist, such as a
/// [`map_term`] with a memo, or a walk over the tree of a term that has just been read back as a tree (not as a graph). It still checks the stack at every node and unwinds below the
/// budget, so outside a task get one from [`outside_a_task`], which catches that.
pub(crate) struct Uncounted(StackBudget);

impl Uncounted {
    /// For a pass inside a kernel task, which catches the unwind as its declaration's refusal.
    /// `stack`: the task's.
    pub(crate) fn in_a_task(stack: StackBudget) -> Uncounted {
        Uncounted(stack)
    }

    #[inline(always)]
    fn probe_stack(&self) {
        if self.0.exhausted() {
            super::meta::stack_exhausted(self.0);
        }
    }
}

impl Steps for Uncounted {
    #[inline]
    fn step(&mut self) {
        self.probe_stack();
    }
    #[inline]
    fn probe(&mut self) {
        self.probe_stack();
    }
}

/// Counts the nodes that a pass visits against a count of its own, and gives the pass up past that: [`visiting_at_most`]. It checks the stack as [`Uncounted`] does.
pub(crate) struct Bounded(Uncounted, u64);

impl Steps for Bounded {
    #[inline]
    fn step(&mut self) {
        self.0.probe_stack();
        match self.1.checked_sub(1) {
            Some(left) => self.1 = left,
            // (as a limit on steps is raised: no panic hook runs, so nothing is printed)
            None => std::panic::resume_unwind(Box::new(antt_terms::store::ResourceLimitExceeded {
                resource: antt_terms::store::Resource::Steps,
                bytes: 0,
                limit: 0,
                steps: 0,
            })),
        }
    }
    #[inline]
    fn probe(&mut self) {
        self.0.probe_stack();
    }
}

/// Runs `pass` inside a kernel task, whose stack is `stack`, without counting its steps as the task's: for a pass that only makes a term to show. `None`: it came to visit more than
/// `most` nodes, and was given up. (What the unwind leaves is harmless, as in [`outside_a_task`].)
pub(crate) fn visiting_at_most<R>(
    stack: StackBudget,
    most: u64,
    pass: impl FnOnce(&mut Bounded) -> R,
) -> Option<R> {
    let mut bounded = Bounded(Uncounted(stack), most);
    match antt_terms::store::catch_resource_limit(|| pass(&mut bounded)) {
        Ok(made) => Some(made),
        // (its own: the pass counts no step of the task's, so it meets no other limit on steps)
        Err(limit) if limit.resource == antt_terms::store::Resource::Steps => None,
        Err(limit) => std::panic::resume_unwind(Box::new(limit)),
    }
}

/// Runs `pass` with `stack` as its budget. `Err`: the `ResourceLimit` error a task would give if the
/// walk runs out of stack or fills the term arena. Panics if `stack` was measured on another thread.
pub(crate) fn outside_a_task<R>(
    stack: StackBudget,
    pass: impl FnOnce(&mut Uncounted) -> R,
) -> Result<R, antt_text::refusal::Refusal> {
    stack.check_thread();
    // (what the unwind leaves is harmless: nodes that nothing names, a memo that is dropped, and of an admission an id that is spent in a group that is withdrawn)
    antt_terms::store::catch_resource_limit(|| pass(&mut Uncounted(stack))).map_err(|limit| {
        let mut e = antt_text::refusal::Refusal::new(
            antt_terms::ErrorKind::ResourceLimit,
            antt_text::words::in_words(&limit).to_string(),
        );
        e.limit = Some(limit.resource);
        e
    })
}

/// The binders of a telescope type `Π Δ. B` (name and domain term, outermost first) and `B`.
pub(crate) fn peel_telescope(ts: &Terms, mut t: TmId) -> (Vec<(Name, TmId)>, TmId) {
    let mut doms = Vec::new();
    while let Tm::Pi(x, dom, body) = ts.get(t) {
        doms.push((x, dom));
        t = body;
    }
    (doms, t)
}

/// `λ Δ. body` over the binders of `doms` ([`peel_telescope`]), each λ of its domain's sort.
pub(crate) fn lambdas_over(ts: &Terms, doms: &[(Name, TmId)], mut body: TmId) -> TmId {
    for (x, dom) in doms.iter().rev() {
        body = ts.add(match ts.get(*dom) {
            Tm::IType => Tm::ILam(*x, body),
            Tm::CofType => Tm::CLam(*x, body),
            Tm::PrfType(p) => Tm::LamP(p, body),
            _ => Tm::Lam(*x, body),
        });
    }
    body
}

/// `t` with, bottom-up: every node for which `replace` answers `Some` replaced by that (and not
/// descended into), and every level-argument list for which `largs` answers `Some` swapped.
/// Subterms in which nothing changes are shared, not copied. With a `memo`, a node met again
/// (the term is a graph: a zonk's output shares subterms) is answered from it, so the pass is
/// linear in the graph, not in the tree it unfolds to — for replacements that depend on the node
/// alone.
pub(crate) fn map_term<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    mut memo: Option<&mut NodeMemo>,
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
) -> TmId {
    if let Some(memo) = &memo
        && let Some(&r) = memo.get(&t)
    {
        return r;
    }
    s.step();
    let r = map_term_node(ts, s, t, memo.as_deref_mut(), replace, largs);
    if let Some(memo) = memo {
        memo.insert(t, r);
    }
    r
}

fn map_term_node<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    mut memo: Option<&mut NodeMemo>,
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
) -> TmId {
    if let Some(r) = replace(ts, s, t) {
        return r;
    }
    let mut go = |c: TmId| map_term(ts, s, c, memo.as_deref_mut(), replace, largs);
    match ts.get(t) {
        Tm::Var(_) | Tm::Meta(_) | Tm::Type(_) => t,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::Def(d, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::Def(d, ls)),
            None => t,
        },
        Tm::DataTy(s, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::DataTy(s, ls)),
            None => t,
        },
        Tm::Elim(s, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::Elim(s, ls)),
            None => t,
        },
        Tm::RecordTy(r, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::RecordTy(r, ls)),
            None => t,
        },
        Tm::PathCon(c, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::PathCon(c, ls)),
            None => t,
        },
        Tm::Let(x, a, d, u) => {
            let (a2, d2, u2) = (go(a), go(d), go(u));
            if (a2, d2, u2) == (a, d, u) {
                t
            } else {
                ts.add(Tm::Let(x, a2, d2, u2))
            }
        }
        Tm::The(a, u) => {
            let (a2, u2) = (go(a), go(u));
            if (a2, u2) == (a, u) {
                t
            } else {
                ts.add(Tm::The(a2, u2))
            }
        }
        Tm::Pi(x, a, b) => {
            let (a2, b2) = (go(a), go(b));
            if (a2, b2) == (a, b) {
                t
            } else {
                ts.add(Tm::Pi(x, a2, b2))
            }
        }
        Tm::Lam(x, b) => {
            let b2 = go(b);
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
        }
        Tm::App(f, u) => {
            let (f2, u2) = (go(f), go(u));
            if (f2, u2) == (f, u) {
                t
            } else {
                ts.add(Tm::App(f2, u2))
            }
        }
        Tm::RecTy(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::RecTy(ts.fields(&new)))
            }
        }
        Tm::Rec(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Rec(ts.fields(&new)))
            }
        }
        Tm::Proj(u, f) => {
            let u2 = go(u);
            if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) }
        }
        Tm::Con(c, args) => {
            let old: Vec<_> = (0..args.len()).map(|k| ts.arg(args, k)).collect();
            let new: Vec<_> = old.iter().map(|&a| go(a)).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Con(c, ts.args(&new)))
            }
        }
        // the cubical fragment: the kernel's generic rebuild over the node's shape (it allocates
        // the node anew; its children are shared when unchanged)
        _ => ts
            .map_shape(t, &mut |c, _binders| go(c))
            .expect("every remaining form is a cubical-fragment form with a shape"),
    }
}

/// Whether `b` is `a`, node for node, but for the names of binders and for what `b` has passed over: an empty system `[]` in `b` stands for
/// whatever `a` has there.
pub(crate) fn alike_where_read<S: Steps>(ts: &Terms, s: &mut S, a: TmId, b: TmId) -> bool {
    let empty = |t: TmId| matches!(ts.get(t), Tm::Sys(faces) if faces.is_empty());
    let mut seen: crate::hash::Set<(TmId, TmId)> = crate::hash::Set::default();
    let mut pairs = vec![(a, b)];
    while let Some((x, y)) = pairs.pop() {
        if x == y || empty(y) || !seen.insert((x, y)) {
            continue;
        }
        s.step();
        let (xs, ys) = (ts.children(x), ts.children(y));
        if !of_one_kind(ts, x, y) || xs.len() != ys.len() {
            return false;
        }
        // (an extension type with no face has an empty system that was not passed over)
        if matches!(ts.get(y), Tm::ExtBody(..)) && empty(xs[1]) != empty(ys[1]) {
            return false;
        }
        pairs.extend(xs.into_iter().zip(ys));
    }
    true
}

/// The level of the variable `ix`, met beneath `under` binders of a term whose context has `depth` entries. `None`: one of those binders binds it.
pub(crate) fn level_if_free(depth: u32, under: u32, ix: Ix) -> Option<u32> {
    // (this test comes first: in an empty context `depth - 1` overflows)
    let free = ix.0.checked_sub(under)?;
    Some(depth - 1 - free)
}

/// `t` with every variable occurrence rewritten by `f(under, ix)` — `under` being how many of
/// `t`'s own binders enclose the occurrence — through every form (`data::rescope`'s traversal,
/// with the arithmetic left to `f`). `f` returns the replacement TERM for the occurrence, or
/// `None` to leave it as it is (a bound occurrence, `ix < under`, usually) — so that a subterm
/// in which no occurrence changes is shared, not copied (up to the first cubical-fragment node
/// above it: the kernel's generic rebuild of those allocates anew).
pub(crate) fn map_vars<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_vars_with(ts, s, t, under, true, f)
}

/// [`map_vars`], choosing whether a β-redex the rewrite creates is contracted (`contract`, what a
/// term for the kernel needs) or left standing (what a term for display wants: the caller
/// reduces under its own budget).
pub(crate) fn map_vars_with<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_nodes(
        ts,
        s,
        t,
        under,
        contract,
        &mut |s, under, t| match ts.get(t) {
            Tm::Var(i) => f(s, under, i),
            _ => None,
        },
    )
}

/// [`map_vars_with`] for a rewrite of whole subterms: `f(under, node)` is asked at every node on the way down (but a cubical form's bare
/// binder: at its body), and a node it answers for is replaced by the answer and not entered.
pub(crate) fn map_nodes<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, under, contract, f, None)
}

/// [`map_vars`] of a term that is a graph: a node that is met again under as
/// many binders is answered as it was, for one step. So the pass is linear in the graph, and what it builds is as shared.
pub(crate) fn map_vars_of_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(
        ts,
        s,
        t,
        0,
        true,
        &mut |s, under, t| match ts.get(t) {
            Tm::Var(i) => f(s, under, i),
            _ => None,
        },
        Some(&mut Default::default()),
    )
}

/// [`map_nodes`] of a term that is a graph, as [`map_vars_of_a_graph`]: `f` is asked once of a node under so many binders.
pub(crate) fn map_nodes_of_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, 0, contract, f, Some(&mut Default::default()))
}

/// [`map_nodes_of_a_graph`] of a term that stands under `under` binders of a larger one: `f` is told those too.
pub(crate) fn map_nodes_of_a_graph_under<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, under, false, f, Some(&mut Default::default()))
}

/// [`shift`] of a term that is a graph, as [`map_vars_of_a_graph`].
pub(crate) fn shift_a_graph<S: Steps>(ts: &Terms, s: &mut S, t: TmId, by: u32) -> TmId {
    if by == 0 {
        return t;
    }
    map_vars_of_a_graph(ts, s, t, &mut |_, under, i| {
        (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by))))
    })
}

/// `Terms::shift` that keeps what is shared: the terms that the core tells are graphs.
pub(crate) fn shifted(ts: &Terms, t: TmId, above: u32, by: u32) -> TmId {
    if by == 0 {
        return t;
    }
    let Ok(t) = ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
        let index = i + under + if i < above { 0 } else { by };
        Ok::<_, std::convert::Infallible>(ts.add(Tm::Var(Ix(index))))
    });
    t
}

/// What [`map_nodes`] has answered for a node under so many binders.
pub(crate) type Answered = crate::hash::Map<(TmId, u32), TmId>;

/// [`instantiate`] of a `body` that is a graph: a node that is met again under as many binders is answered as it was, for one step. `answered` holds what earlier calls
/// with EQUAL `args` have answered, whatever body they were given, and is added to: what is written for a node turns on the node, the binders above it and the arguments
/// alone. So a node that several bodies share is written once for those arguments, and stands as one node in what is built. A variable that is put in for itself leaves
/// its node as it is, so that a part in which nothing else changes is shared with `body`, and not copied.
pub(crate) fn instantiate_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    args: &[TmId],
    answered: &mut Answered,
) -> TmId {
    let k = args.len() as u32;
    map_nodes_remembering(
        ts,
        s,
        body,
        0,
        true,
        &mut |s, under, node| match ts.get(node) {
            Tm::Var(i) if i.0 >= under => {
                let j = i.0 - under; // 0 is xₖ, k-1 is x₁
                assert!(j < k, "a closed solution mentions only its own binders");
                let arg = args[(k - 1 - j) as usize];
                Some(match ts.get(arg) {
                    Tm::Var(a) if a.0 + under == i.0 => node,
                    _ => shift_a_graph(ts, s, arg, under),
                })
            }
            _ => None,
        },
        Some(answered),
    )
}

/// [`map_nodes`]; with `answered`, a node that is met again under as many binders is answered from it.
fn map_nodes_remembering<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    mut answered: Option<&mut Answered>,
) -> TmId {
    s.step();
    if let Some(answered) = &answered
        && let Some(&r) = answered.get(&(t, under))
    {
        return r;
    }
    let r = map_a_node(ts, s, t, under, contract, f, answered.as_deref_mut());
    if let Some(answered) = answered {
        answered.insert((t, under), r);
    }
    r
}

/// [`map_nodes_remembering`] of a node that is not answered yet.
fn map_a_node<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    mut answered: Option<&mut Answered>,
) -> TmId {
    if let Some(r) = f(s, under, t) {
        return r;
    }
    let mut g = |c: TmId, k: u32, f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>| {
        map_nodes_remembering(ts, s, c, under + k, contract, f, answered.as_deref_mut())
    };
    match ts.get(t) {
        Tm::Var(_) => t,
        Tm::Def(..)
        | Tm::Type(_)
        | Tm::Meta(_)
        | Tm::DataTy(..)
        | Tm::Elim(..)
        | Tm::PathCon(..)
        | Tm::RecordTy(..) => t,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::Let(x, a, d, u) => {
            let (a2, d2, u2) = (g(a, 0, f), g(d, 0, f), g(u, 1, f));
            if (a2, d2, u2) == (a, d, u) {
                t
            } else {
                ts.add(Tm::Let(x, a2, d2, u2))
            }
        }
        Tm::The(a, u) => {
            let (a2, u2) = (g(a, 0, f), g(u, 0, f));
            if (a2, u2) == (a, u) {
                t
            } else {
                ts.add(Tm::The(a2, u2))
            }
        }
        Tm::Pi(x, a, b) => {
            let (a2, b2) = (g(a, 0, f), g(b, 1, f));
            if (a2, b2) == (a, b) {
                t
            } else {
                ts.add(Tm::Pi(x, a2, b2))
            }
        }
        Tm::Lam(x, b) => {
            let b2 = g(b, 1, f);
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
        }
        Tm::App(h, u) => {
            let (h2, u2) = (g(h, 0, f), g(u, 0, f));
            if (h2, u2) == (h, u) {
                return t;
            }
            // β: the rewrite put an abstraction where a variable stood in head position
            // (`instantiate`/`subst0` on a body that applies its parameter,
            // the parameter now a λ). The kernel infers an application's head and a λ is
            // checkable only, so the redex must go — hereditarily: `subst0` comes back here.
            // (Any rebuilt application with an abstraction for its head is reduced, so a
            // redex already written whose argument changed goes too — β-equal, and the terms
            // that come through here are read back from values or built by the elaborator,
            // neither of which writes a redex; an unchanged one is returned as it was above.)
            // The abstraction may stand under the leading `let`s of an inlined lifted
            // definition (`under_lets`): reduced beneath them.
            let (lets, core) = under_lets(ts, h2);
            if contract
                && let Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) =
                    ts.get(core)
            {
                let a = shift(ts, s, u2, lets.len() as u32);
                let r = subst0(ts, s, b, a);
                rewrap_lets(ts, lets, r)
            } else {
                ts.add(Tm::App(h2, u2))
            }
        }
        Tm::RecTy(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old
                .iter()
                .enumerate()
                .map(|(k, &(n, a))| (n, g(a, k as u32, f)))
                .collect();
            if new == old {
                t
            } else {
                ts.add(Tm::RecTy(ts.fields(&new)))
            }
        }
        Tm::Rec(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old.iter().map(|&(n, a)| (n, g(a, 0, f))).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Rec(ts.fields(&new)))
            }
        }
        Tm::Proj(u, fld) => {
            let u2 = g(u, 0, f);
            if u2 == u {
                return t;
            }
            // ι, for the same reason: a record literal under a projection is not inferred
            let (lets, core) = under_lets(ts, u2);
            if contract
                && let Tm::Rec(fs) = ts.get(core)
                && let Some(i) = (0..fs.len()).find(|&i| ts.field(fs, i).0 == fld)
            {
                rewrap_lets(ts, lets, ts.field(fs, i).1)
            } else {
                ts.add(Tm::Proj(u2, fld))
            }
        }
        Tm::Con(c, args) => {
            let old: Vec<_> = (0..args.len()).map(|k| ts.arg(args, k)).collect();
            let new: Vec<_> = old.iter().map(|&a| g(a, 0, f)).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Con(c, ts.args(&new)))
            }
        }
        _ => {
            let r = ts
                .map_shape(t, &mut |c, k| g(c, k, f))
                .expect("every remaining form is a cubical-fragment form with a shape");
            if r == t || !contract {
                return r;
            }
            // the other two eliminations the kernel INFERS the principal of, reduced when the
            // rewrite put an introduction there, for the same reason as `App` and `Proj` above —
            // App, Proj, ExtApp and OutS are the complete list
            // (`vproj`, `cap` and the Kan operations check their principal against the type they
            // carry, and a constructor under its eliminator is a checked argument):
            // `(⟨ī⟩ t) @ r̄` (one abstraction peeled per dimension; rebuilt if it runs out) and
            // `out_s (in_s t)`
            // (both, too, beneath the leading `let`s of an inlined lifted definition)
            match ts.get(r) {
                Tm::ExtApp(args) => {
                    let v = ts.arg_vec(args);
                    let (head, dims) = (v[0], &v[1..]);
                    let (lets, core) = under_lets(ts, head);
                    let n = lets.len() as u32;
                    let mut peeled = Some(core);
                    for &d in dims {
                        peeled = match peeled.map(|p| ts.get(p)) {
                            Some(Tm::ExtLam(_, b)) => {
                                let d = shift(ts, s, d, n);
                                Some(subst0(ts, s, b, d))
                            }
                            _ => None,
                        };
                    }
                    match peeled {
                        Some(p) => rewrap_lets(ts, lets, p),
                        None => r,
                    }
                }
                Tm::OutS(p) => {
                    let (lets, core) = under_lets(ts, p);
                    match ts.get(core) {
                        Tm::InS(x) => rewrap_lets(ts, lets, x),
                        _ => r,
                    }
                }
                _ => r,
            }
        }
    }
}

/// The leading `let`s of `t` and the term beneath them: a lifted `where`-bound function's
/// inlined solution is `let x̄ ≔ ē in u` (its context's defined entries after its telescope), and an introduction `u` under them meets its elimination as if
/// the `let`s were not there — `(let x̄ ≔ ē in λ v. b) a` is `let x̄ ≔ ē in b[a/v]`, the
/// argument weakened past `x̄` — where the unreduced form is, again, not one the kernel infers.
fn under_lets(ts: &Terms, mut t: TmId) -> (Vec<(Name, TmId, TmId)>, TmId) {
    let mut lets = Vec::new();
    while let Tm::Let(x, a, d, u) = ts.get(t) {
        lets.push((x, a, d));
        t = u;
    }
    (lets, t)
}

fn rewrap_lets(ts: &Terms, lets: Vec<(Name, TmId, TmId)>, mut t: TmId) -> TmId {
    for (x, a, d) in lets.into_iter().rev() {
        t = ts.add(Tm::Let(x, a, d, t));
    }
    t
}

/// The number of nodes in `t` (shared subterms counted each time they are reached) if it is at
/// most `limit`, else `None` — decided without visiting more than `limit + 1` nodes. Not
/// counted against the step budget: bounded by `limit`.
pub(crate) fn size_at_most(ts: &Terms, t: TmId, limit: usize) -> Option<usize> {
    let mut stack = vec![t];
    let mut n = 0usize;
    while let Some(u) = stack.pop() {
        n += 1;
        if n > limit {
            return None;
        }
        ts.each_child(u, &mut |part| stack.push(part));
    }
    Some(n)
}

/// Whether `t` has at most `limit` nodes once its `let`s are written out and each λ that is applied and each record literal that is projected is reduced. The nodes that
/// go in those steps count too. Nothing is built, and at most `limit` nodes are visited.
pub(crate) fn written_out_at_most(ts: &Terms, t: TmId, limit: usize) -> bool {
    /// A term, and its innermost binders' place in `scopes`.
    type At = (TmId, usize);
    enum Around {
        Argument(At),
        Field(Name),
    }
    // (what the binder's variable stands for, if it is written out; how many binders; the place of the next ones further out)
    let mut scopes: Vec<(Option<At>, u32, usize)> = vec![(None, u32::MAX, 0)];
    let (mut todo, mut left) = (vec![(t, 0)], limit);
    let (mut around, mut parts) = (Vec::new(), Vec::new());
    while let Some((mut t, mut scope)) = todo.pop() {
        loop {
            if todo.len() >= left {
                return false;
            }
            left -= 1;
            let (next, bound) = match (ts.get(t), around.last()) {
                (Tm::The(_, it), _) => (it, None),
                (Tm::Let(_, _, value, body), _) => (body, Some((value, scope))),
                (Tm::App(f, u), _) => {
                    around.push(Around::Argument((u, scope)));
                    (f, None)
                }
                (Tm::Proj(of, label), _) => {
                    around.push(Around::Field(label));
                    (of, None)
                }
                (
                    Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) | Tm::LamP(_, body),
                    Some(&Around::Argument(u)),
                ) => {
                    around.pop();
                    (body, Some(u))
                }
                (Tm::Rec(all), Some(&Around::Field(label)))
                    if let Some(field) = (0..all.len())
                        .map(|k| ts.field(all, k))
                        .find(|it| it.0 == label) =>
                {
                    around.pop();
                    (field.1, None)
                }
                (Tm::Var(Ix(mut i)), _) => {
                    let mut at = scope;
                    while i >= scopes[at].1 {
                        (i, at) = (i - scopes[at].1, scopes[at].2);
                    }
                    let Some((value, its)) = scopes[at].0 else {
                        break;
                    };
                    scope = its;
                    (value, None)
                }
                _ => break,
            };
            t = next;
            if bound.is_some() {
                scopes.push((bound, 1, scope));
                scope = scopes.len() - 1;
            }
        }
        todo.extend(around.drain(..).filter_map(|it| match it {
            Around::Argument(u) => Some(u),
            Around::Field(_) => None,
        }));
        ts.push_children_under(t, 0, &mut parts);
        for (part, binders) in parts.drain(..) {
            scopes.extend((binders > 0).then_some((None, binders, scope)));
            todo.push((part, if binders > 0 { scopes.len() - 1 } else { scope }));
        }
    }
    true
}

/// What [`measure`] has found of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Measure {
    /// its nodes, shared subterms counted each time they are reached (it stops counting at `u32::MAX`)
    pub tree: u32,
    /// one more than its greatest free index; 0: it has no free variable
    pub free: u32,
}

/// What has been measured, by node. (A node never changes, so an entry holds for as long as the terms do.)
pub(crate) type Measures = Map<TmId, Measure>;

/// Measures `t`, and with it each of its subterms that is not in `known` yet, where they are entered. The second answer: how many nodes were visited for that, which is none
/// if `t` was known. No answer if that would be more than `limit`. In stack that does not grow with the term.
pub(crate) fn measure(
    ts: &Terms,
    t: TmId,
    known: &mut Measures,
    limit: usize,
) -> (Option<Measure>, usize) {
    // (a node, and whether its children have been seen to)
    let mut work = vec![(t, false)];
    let mut visited = 0;
    while let Some((node, seen_to)) = work.pop() {
        if known.contains_key(&node) {
            continue;
        }
        let children = ts.children_under(node);
        if !seen_to {
            visited += 1;
            if visited > limit {
                return (None, visited);
            }
            work.push((node, true));
            work.extend(children.iter().map(|(child, _)| (*child, false)));
            continue;
        }
        let mut all = Measure {
            tree: 1,
            free: match ts.get(node) {
                Tm::Var(Ix(i)) => i.saturating_add(1),
                _ => 0,
            },
        };
        for (child, binds) in children {
            let its = known[&child];
            all.tree = all.tree.saturating_add(its.tree);
            all.free = all.free.max(its.free.saturating_sub(binds));
        }
        known.insert(node, all);
    }
    (known.get(&t).copied(), visited)
}

/// What a pass goes by that spares itself work ([`shift_sparing`] and its kin): what has been measured, and how many nodes may still be visited (for the printer's walk that is
/// `Unfolded::trees`, what is left of all that it may look at; not `Unfolded::left`, its room).
#[derive(Clone, Copy)]
pub(crate) struct Sparing<'a> {
    pub known: &'a Measures,
    pub left: &'a std::cell::Cell<usize>,
}

impl Sparing<'_> {
    /// Whether the pass does not enter `t`: `t` is known to have no free variable, so it is the same under any binders. Or nothing is left to visit: then what the
    /// pass answers is not what it was asked for, and [`outside_a_task_at_a_charge`] says so.
    fn passes_by(&self, t: TmId) -> bool {
        self.left.get() == 0 || self.known.get(&t).is_some_and(|its| its.free == 0)
    }
}

/// Charges each node that a pass visits, whatever pass it is, to a count of what may still be visited. It checks the stack as [`Uncounted`] does.
pub(crate) struct Charged<'a>(&'a mut Uncounted, &'a std::cell::Cell<usize>);

impl Steps for Charged<'_> {
    #[inline]
    fn step(&mut self) {
        self.0.probe_stack();
        self.1.set(self.1.get().saturating_sub(1));
    }
    #[inline]
    fn probe(&mut self) {
        self.0.probe_stack();
    }
}

/// [`outside_a_task`] for passes that are charged to `spare.left`. `Ok(None)`: nothing was left before the end, so there is no answer.
pub(crate) fn outside_a_task_at_a_charge<R>(
    stack: StackBudget,
    spare: Sparing<'_>,
    pass: impl FnOnce(&mut Charged<'_>) -> R,
) -> Result<Option<R>, antt_text::refusal::Refusal> {
    let answer = outside_a_task(stack, |s| pass(&mut Charged(s, spare.left)))?;
    Ok((spare.left.get() > 0).then_some(answer))
}

/// [`shift`] that passes by what `spare` says ([`Sparing::passes_by`]).
pub(crate) fn shift_sparing<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    by: u32,
    spare: Sparing<'_>,
) -> TmId {
    if by == 0 {
        return t;
    }
    map_nodes(
        ts,
        s,
        t,
        0,
        true,
        &mut |_, under, node| match ts.get(node) {
            _ if spare.passes_by(node) => Some(node),
            Tm::Var(i) => (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by)))),
            _ => None,
        },
    )
}

/// One shift, of several terms of one context and all by the same number, which remembers what it made of each node.
#[derive(Default)]
pub(crate) struct Moved {
    answered: Answered,
    from: crate::hash::Map<TmId, TmId>,
}

impl Moved {
    /// `t`, which stands under `under` binders, shifted by `by` past them, sparing as [`shift_sparing`] does. A node that was shifted before becomes the same node again.
    pub fn shift<S: Steps>(
        &mut self,
        ts: &Terms,
        s: &mut S,
        (t, under): (TmId, u32),
        by: u32,
        spare: Sparing<'_>,
    ) -> TmId {
        let mut met = Vec::new();
        let shifted = &mut |_: &mut S, under: u32, node| {
            met.push((node, under));
            match ts.get(node) {
                _ if spare.passes_by(node) => Some(node),
                Tm::Var(i) => (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by)))),
                _ => None,
            }
        };
        let made = map_nodes_remembering(ts, s, t, under, false, shifted, Some(&mut self.answered));
        for it in met {
            match spare.left.get() {
                // (a pass that was cut short has left nodes unshifted)
                0 => self.answered.remove(&it),
                _ => self.from.insert(self.answered[&it], it.0),
            };
        }
        made
    }

    /// The node of which the shift made `t`, or `t`.
    pub fn was(&self, t: TmId) -> TmId {
        self.from.get(&t).copied().unwrap_or(t)
    }
}

/// [`instantiate`], sparing as [`shift_sparing`] is, in `body` and in `args`.
pub(crate) fn instantiate_sparing<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    args: &[TmId],
    spare: Sparing<'_>,
) -> TmId {
    let k = args.len() as u32;
    map_nodes(
        ts,
        s,
        body,
        0,
        true,
        &mut |s, under, node| match ts.get(node) {
            _ if spare.passes_by(node) => Some(node),
            Tm::Var(i) => (i.0 >= under).then(|| {
                let j = i.0 - under; // 0 is xₖ, k-1 is x₁
                assert!(j < k, "a closed solution mentions only its own binders");
                shift_sparing(ts, s, args[(k - 1 - j) as usize], under, spare)
            }),
            _ => None,
        },
    )
}

/// [`instantiate_sparing`] for the body of an OPEN `λ x₁ … xₖ. body`: an index of `body` past its own binders is a variable of the place where the application stands, and comes
/// down by `k`. One pass, where a [`subst0`] for each λ would walk what the earlier ones put in again.
pub(crate) fn instantiate_open_sparing<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    args: &[TmId],
    spare: Sparing<'_>,
) -> TmId {
    let k = args.len() as u32;
    map_nodes(
        ts,
        s,
        body,
        0,
        true,
        &mut |s, under, node| match ts.get(node) {
            _ if spare.passes_by(node) => Some(node),
            Tm::Var(i) => (i.0 >= under).then(|| match i.0 - under {
                // (0 is xₖ, k-1 is x₁)
                j if j < k => shift_sparing(ts, s, args[(k - 1 - j) as usize], under, spare),
                _ => ts.add(Tm::Var(Ix(i.0 - k))),
            }),
            _ => None,
        },
    )
}

/// `t` weakened past `by` new binders: every free index grows by `by`.
pub(crate) fn shift<S: Steps>(ts: &Terms, s: &mut S, t: TmId, by: u32) -> TmId {
    shift_with(ts, s, t, by, true)
}

/// [`shift`], choosing like [`map_vars_with`] whether a redex the renumbering rebuilds is
/// contracted.
pub(crate) fn shift_with<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    by: u32,
    contract: bool,
) -> TmId {
    if by == 0 {
        return t;
    }
    map_vars_with(ts, s, t, 0, contract, &mut |_, under, i| {
        (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by))))
    })
}

/// The body of the closed `λ x₁ … xₖ. body` with the `xⱼ` replaced by `args` (`args[0]` for
/// `x₁`; all scoped where the application stands): the β-reduct of the application, computed on
/// terms. `body` has exactly `args.len()` free indices.
pub(crate) fn instantiate<S: Steps>(ts: &Terms, s: &mut S, body: TmId, args: &[TmId]) -> TmId {
    instantiate_with(ts, s, body, args, true)
}

/// [`instantiate`] that leaves created β-redexes standing (`contract` false), as [`subst0_with`].
pub(crate) fn instantiate_with<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    args: &[TmId],
    contract: bool,
) -> TmId {
    let k = args.len() as u32;
    map_vars_with(ts, s, body, 0, contract, &mut |s, under, i| {
        (i.0 >= under).then(|| {
            let j = i.0 - under; // 0 is xₖ, k-1 is x₁
            assert!(j < k, "a closed solution mentions only its own binders");
            shift_with(ts, s, args[(k - 1 - j) as usize], under, contract)
        })
    })
}

/// `t`, a term of a definition with `at.len()` level parameters, with each parameter replaced by its level argument in `at`.
pub(crate) fn at_levels<S: Steps>(ts: &Terms, s: &mut S, t: TmId, at: &[Level]) -> TmId {
    if at.is_empty() {
        return t;
    }
    let there = |l: &Level| {
        let (constant, summands) = l.summands();
        let small = |n: u64| u32::try_from(n).expect("levels in terms are small");
        (summands.iter()).fold(Level::constant(small(constant)), |sum, &(p, n)| {
            // (the kernel has evaluated the definition at these arguments)
            let part = (at[p.0 as usize].plus(small(n)))
                .expect("a substituted level stays below the arithmetic bound");
            sum.max(&part)
        })
    };
    map_term(
        ts,
        s,
        t,
        Some(&mut NodeMemo::default()),
        &mut |ts, _, node| match ts.get(node) {
            Tm::Type(l) => Some(ts.add(Tm::Type(ts.level(there(&ts.get_level(l)))))),
            _ => None,
        },
        &mut |ts, args: LevelArgs| {
            let ids: Vec<_> = (0..args.len())
                .map(|i| ts.level(there(&ts.level_arg(args, i))))
                .collect();
            Some(ts.level_args(&ids))
        },
    )
}

/// Whether `t` is `let _ : A = x in u` with `x` the innermost variable: directly under `λ x.`, what the core makes of `λ (x : A). u` in a body (spec
/// §4.4, "A typed binder's annotation stays in a body").
pub(crate) fn keeps_an_annotation(ts: &Terms, t: TmId) -> bool {
    matches!(ts.get(t), Tm::Let(x, _, d, _) if &*ts.name_str(x) == "_" && ts.get(d) == Tm::Var(Ix(0)))
}

/// `u` of such a `t` ([`keeps_an_annotation`]) as a term of `t`'s own context: the ζ-reduct. For what is shown: a matcher or a printer that goes by the
/// λs at the head of a definition's body passes the annotations so.
pub(crate) fn past_the_annotation<S: Steps>(ts: &Terms, s: &mut S, t: TmId) -> Option<TmId> {
    match ts.get(t) {
        Tm::Let(_, _, d, u) if keeps_an_annotation(ts, t) => Some(subst0_with(ts, s, u, d, false)),
        _ => None,
    }
}

/// `body[a/0]`: the body of a λ met by an argument — index 0 replaced by `a` (weakened where it
/// lands under `body`'s own binders), the other free indices lowered by one. Both scoped where
/// the redex stands.
pub(crate) fn subst0<S: Steps>(ts: &Terms, s: &mut S, body: TmId, a: TmId) -> TmId {
    subst0_with(ts, s, body, a, true)
}

/// [`subst0`] that leaves any β-redex the substitution creates standing (`contract` false): for
/// display, where the caller reduces under its own budget; its cost is then exactly a step per
/// node of `body` and of each copy of `a` placed.
pub(crate) fn subst0_with<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    a: TmId,
    contract: bool,
) -> TmId {
    map_vars_with(
        ts,
        s,
        body,
        0,
        contract,
        &mut |s, under, i| match i.0.cmp(&under) {
            std::cmp::Ordering::Less => None,
            std::cmp::Ordering::Equal => Some(shift_with(ts, s, a, under, contract)),
            std::cmp::Ordering::Greater => Some(ts.add(Tm::Var(Ix(i.0 - 1)))),
        },
    )
}

/// What tells a node of a term from another of the same kind, its parts aside.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Mark {
    Var(Ix),
    Meta(antt_terms::syntax::MetaId),
    Def(antt_terms::syntax::DefId, Vec<antt_terms::level::Level>),
    Sort(antt_terms::syntax::SortRef, Vec<antt_terms::level::Level>),
    Con(antt_terms::syntax::ConRef, Vec<antt_terms::level::Level>),
    Record(antt_terms::syntax::RecordId, Vec<antt_terms::level::Level>),
    Type(antt_terms::level::Level),
    Lit(antt_terms::syntax::LitId),
    Fields(Vec<antt_terms::syntax::Name>),
    None,
}

fn mark(ts: &Terms, t: TmId) -> Mark {
    let levels =
        |ls: antt_terms::syntax::LevelArgs| (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect();
    let names = |fs: antt_terms::syntax::Fields| (0..fs.len()).map(|i| ts.field(fs, i).0).collect();
    match ts.get(t) {
        Tm::Var(i) => Mark::Var(i),
        Tm::Meta(m) => Mark::Meta(m),
        Tm::Def(d, ls) => Mark::Def(d, levels(ls)),
        // (a proposition symbol `Υ d`, which has no parts and no level arguments: the kind of node tells it from a call of `d`)
        Tm::CofSym(d) => Mark::Def(d, Vec::new()),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => Mark::Sort(s, levels(ls)),
        Tm::Con(c, _) => Mark::Con(c, Vec::new()),
        Tm::PathCon(c, ls) => Mark::Con(c, levels(ls)),
        Tm::RecordTy(r, ls) => Mark::Record(r, levels(ls)),
        Tm::Type(l) => Mark::Type(ts.get_level(l)),
        Tm::Lit(l) => Mark::Lit(l),
        Tm::RecTy(fs) | Tm::Rec(fs) => Mark::Fields(names(fs)),
        Tm::Proj(_, f) => Mark::Fields(vec![f]),
        _ => Mark::None,
    }
}

/// Whether two nodes of two terms are of one kind, are told alike ([`mark`]) and have as many parts.
pub(crate) fn same_node(ts: &Terms, a: TmId, b: TmId) -> bool {
    let parts = |t| {
        let mut parts = 0;
        ts.each_child(t, &mut |_| parts += 1);
        parts
    };
    std::mem::discriminant(&ts.get(a)) == std::mem::discriminant(&ts.get(b))
        && mark(ts, a) == mark(ts, b)
        && parts(a) == parts(b)
}
