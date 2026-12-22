// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of the nodes: a split and an `ind` node (5.1, 11.6), an opening (8.1), a `rec` node (11.7), a
//! leaf (9.7). The order of binders and arguments is 9.4's table.

use std::cell::RefCell;

use crate::deriv::{CaseStart, LeafAt, Opening, Rec, Split};
use crate::sem::{
    Ask, At, Bound, Copied, Derived, ElimHead, Hint, Lv, SegEntry, Segment, Sem, Sort, Tm, Typed,
    Types, V, Var,
};
use crate::state::{Entry, EquationAt, Named};

use super::carry::{self, Family};
use super::{
    apply, apply_over, args_of, lam_all, lam_over, level_over, pi_all, pi_over, quote_all,
};

/// ȳ over X's index telescope, and `x' : X ps ȳ`, fresh, in the scope in which this is called: what a motive and
/// 11.7's step bind first.
pub fn indices_and_scrutinee<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
) -> Ask<(Vec<Bound<S::T>>, Bound<S::T>)> {
    let p = split.parts();
    let family = Family::new(&p.data, &p.index_levels, &p.rests_on);
    let ys = carry::index_variables(s, &family, &[], family.rests_on.len())?;
    let at: Vec<V<S>> = ys.iter().map(|y| y.value).collect();
    let ty = family.at(s, &at);
    Ok((ys, Bound::fresh(s, ty, Hint::Like(p.x.var))))
}

/// The motive of a split or a recursion node, with its level (5.1, 9.3 to 9.5, 11.6). The caller makes it once
/// for a node and passes it on as `head` to [`split`], [`rec`] and [`below_type`].
///
/// `λ ȳ x'. Π Σ°. (q̄ : ȳ ≃ ē[ρ]) → Π Δ₂[ρ, x̂/x]. G[ρ, x̂/x]`. Nothing before x, or before the reach, is
/// bound again; `ps` and `ē` are spelled and not abstracted. If X's declaration has no index there is no
/// ȳ and no q̄, and x̂ is x'. Δ₂ is less what is kept (5.4).
pub fn motive<S: Sem>(s: &mut S, split: &Split<S::T>) -> Ask<ElimHead<S::T>> {
    let p = split.parts();
    let family = Family::new(&p.data, &p.index_levels, &p.rests_on);
    let after = split.bound_again();
    let motive = s.scope(|s| {
        let (ys, scrutinee) = indices_and_scrutinee(s, split)?;
        let from: Vec<V<S>> = ys.iter().map(|y| y.value).collect();
        let reach = Segment {
            entries: p.reach.iter().map(Entry::in_a_segment).collect(),
        };
        let Copied { rho, copies } = s.copy(&reach)?;
        let mut to = Vec::with_capacity(p.indices.len());
        for e in &p.indices {
            to.push(s.under(e.value, &rho)?);
        }
        let equations = carry::equations(s, &family, &from, &to)?;
        let equations: Vec<Bound<S::T>> = equations.iter().map(|e| e.q).collect();
        let along: Vec<V<S>> = equations.iter().map(|q| q.value).collect();
        let hat = carry::carried(s, &family, scrutinee.value, &from, &to, &along)?;
        let mut puts = rho.puts().to_vec();
        puts.push((p.x.var, hat));
        let body = pi_over(s, puts, &after, p.frame.goal)?;
        let body = pi_all(s, &equations, body)?;
        let mut body = body;
        for copy in copies.entries.iter().rev() {
            body = match copy {
                SegEntry::Variable(copy) => pi_all(s, &[*copy], body)?,
                // (a cube in a reach has no face: 11.5, 2)
                SegEntry::Cube(dims) => {
                    let dims: Vec<Var<S>> = dims.iter().map(|i| i.0).collect();
                    s.ext(&dims, body, Vec::new())
                }
            };
        }
        let binders = ys.iter().map(|y| y.var).chain([scrutinee.var]);
        Ok(lam_all(s, binders, body))
    })?;
    // 9.5: κ is κ₀ joined with the level of each type that is bound; an `Id T a b` has T's level.
    let mut kappa = level_over(s, &after, p.frame.goal_level);
    for level in &p.index_levels {
        kappa = s.lv_join(kappa, *level);
    }
    let kappa = level_over(s, &p.reach, kappa);
    Ok(ElimHead {
        sort: p.data.sort,
        levels: p.data.levels.clone(),
        motive_level: kappa,
        ps: quote_all(s, p.data.ps.iter().map(|param| param.value))?,
        motive,
        // A block of functions declared together fills them in, once every member's motive is made (11.9.6).
        siblings: Vec::new(),
    })
}

/// A method: the λs of 9.4's second row round the case's term: Δc, each hypothesis straight after its
/// field; c's dimensions; Σ°; q̄; Δ₂, less what is kept (5.4). **This is the order of the case's state** (5.2).
pub fn method<S: Sem>(s: &mut S, case: &CaseStart<S::T>, body: Tm<S>) -> Ask<Tm<S>> {
    let body = match case.kept.is_empty() {
        true => body,
        false => s.renamed(case.kept.clone(), body),
    };
    let body = beneath_the_front(s, &case.copies, &case.equations, &case.after, body);
    let body = match &case.cube {
        // After c's fields the method's type is an extension type (14.2).
        Some(cube) => {
            let dims: Vec<_> = cube.dims.iter().map(|i| i.0).collect();
            s.ext_lam(&dims, body)
        }
        None => body,
    };
    let hypotheses = case.hypotheses.iter().map(|h| (h.0, h.1.var));
    let fields = case.fields.iter().map(|z| z.var);
    Ok(over_the_fields(s, fields, hypotheses, body))
}

/// `λ Δc⁺. body`: the fields in order, each hypothesis straight after its field, whose position it comes with (9.4).
pub fn over_the_fields<S: Sem>(
    s: &mut S,
    fields: impl Iterator<Item = Var<S>>,
    hypotheses: impl Iterator<Item = (usize, Var<S>)> + Clone,
    body: Tm<S>,
) -> Tm<S> {
    let mut binders = Vec::new();
    for (k, field) in fields.enumerate() {
        binders.push(field);
        binders.extend(hypotheses.clone().filter(|h| h.0 == k).map(|h| h.1));
    }
    lam_all(s, binders.into_iter(), body)
}

/// An elimination applied to what follows its scrutinee (9.4's third row): Σ, `refl` for each q, Δ₂.
fn at_the_spine<S: Sem>(s: &mut S, split: &Split<S::T>, elimination: Tm<S>) -> Tm<S> {
    let p = split.parts();
    let after = split.bound_again();
    at_its_arguments(s, elimination, &p.reach, p.rests_on.len(), &after)
}

/// `f Σ refl̄ Δ₂`; in one application as far as no cube stands between.
fn at_its_arguments<S: Sem>(
    s: &mut S,
    f: Tm<S>,
    reach: &[Entry<S::T>],
    equations: usize,
    after: &[Entry<S::T>],
) -> Tm<S> {
    let plain_from = (reach.iter().rposition(|e| e.as_cube().is_some())).map_or(0, |k| k + 1);
    let f = apply_over(s, f, Vec::new(), &reach[..plain_from]);
    let mut args = args_of(s, &reach[plain_from..]);
    args.extend((0..equations).map(|_| s.refl()));
    apply_over(s, f, args, after)
}

/// The elimination, applied (9.4's third row): `elim_X {ℓ̄ κ} ps P m̄ ē x Σ refl̄ Δ₂`.
pub fn split<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
    head: &ElimHead<S::T>,
    methods: Vec<Tm<S>>,
) -> Ask<Tm<S>> {
    let p = split.parts();
    let indices = quote_all(s, p.indices.iter().map(|e| e.value))?;
    let x = s.var(p.x.var);
    let elim = s.elim(head, methods, indices, x);
    Ok(at_the_spine(s, split, elim))
}

/// Where the split is the root's node: the position in `delta`, the root's telescope, of the first entry that the elimination
/// is applied to: the reach's first, or x. The motive and the methods name nothing from there on, since all of it is
/// bound again in them (9.3), unless an entry after x STAYS (15.2): then there is no such position.
pub fn bound_beneath_the_eliminator<T: Types>(
    split: &Split<T>,
    delta: &[Entry<T>],
) -> Option<usize> {
    let p = split.parts();
    let is_one_of = |entries: &[Entry<T>], e: &Entry<T>| entries.iter().any(|x| x.key() == e.key());
    let applied_to =
        |e: &Entry<T>| e.binds(p.x.var) || is_one_of(&p.reach, e) || is_one_of(&p.frame.xi, e);
    let from = delta.iter().position(applied_to)?;
    delta[from..].iter().all(applied_to).then_some(from)
}

/// [`split`] at a function's root (9.4): `let e : (ȳ) (x' : X ps ȳ) → P ȳ x' = elim_X {ℓ̄ κ} ps P m̄ in λ Σ x Δ₂. e ē x Σ refl̄ Δ₂`, where
/// `beneath` is Σ, x and Δ₂ as the root's telescope has them ([`bound_beneath_the_eliminator`]). So the eliminator with its
/// motive and methods is one value for all the calls of the function at one list of earlier arguments.
pub fn split_at_the_root<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
    head: &ElimHead<S::T>,
    methods: Vec<Tm<S>>,
    beneath: &[Entry<S::T>],
) -> Ask<Tm<S>> {
    let (e, ty, body) = named_at_the_root(s, split, head, beneath)?;
    Ok(s.let_eliminator(e, ty, head, methods, body))
}

/// [`split`] of y' directly beneath a `rec` node's step: `e y' H Σ° Δ₂`. The eliminator is left in `named`, and [`named_above`] binds it above the step's λs. So it is one value for all the
/// levels of the recursion.
pub fn split_in_a_step<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
    head: ElimHead<S::T>,
    methods: Vec<Tm<S>>,
    named: &RefCell<Option<Named<S::T>>>,
) -> Ask<Tm<S>> {
    let (e, ty, applied) = named_at_the_root(s, split, &head, &[])?;
    named.replace(Some(Named {
        e,
        ty,
        head,
        methods,
    }));
    Ok(applied)
}

/// `step` beneath a `let` for each eliminator that it names ([`split_in_a_step`]).
pub fn named_above<S: Sem>(s: &mut S, named: Vec<Named<S::T>>, step: Tm<S>) -> Tm<S> {
    (named.into_iter().rev()).fold(step, |step, n| {
        s.let_eliminator(n.e, n.ty, &n.head, n.methods, step)
    })
}

/// What the root's `let` binds, its type, and the body `λ Σ x Δ₂. e ē x Σ refl̄ Δ₂`.
pub fn named_at_the_root<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
    head: &ElimHead<S::T>,
    beneath: &[Entry<S::T>],
) -> Ask<(Var<S>, Tm<S>, Tm<S>)> {
    let p = split.parts();
    let ty = s.scope(|s| {
        let (ys, scrutinee) = indices_and_scrutinee(s, split)?;
        let binders: Vec<Bound<S::T>> = ys.into_iter().chain([scrutinee]).collect();
        let at_them = crate::split::motive_at(s, &head.motive, &binders)?;
        pi_all(s, &binders, at_them)
    })?;
    let at = s.eval(&ty)?;
    let e = Bound::fresh(s, at, Hint::Eliminator);
    let mut args = quote_all(s, p.indices.iter().map(|e| e.value))?;
    args.push(s.var(p.x.var));
    let eliminator = s.var(e.var);
    let elimination = apply(s, eliminator, args);
    let applied = at_the_spine(s, split, elimination);
    let body = crate::tree::over_the_root(s, beneath, applied);
    Ok((e.var, ty, body))
}

/// 8.1's term, at a node of the tree and in the equations (8.2): a β-redex at a stated type,
/// `the (Π c̄. Π Ξ[⟨c̄⟩/x]. G[⟨c̄⟩/x]) (λ c̄ Ξ. rest) x.f₁ … x.fₙ Ξ`.
///
/// The same `Var`s may be bound in both the Π and the λ, because `Sem::pi` and `Sem::lam` each close over the
/// variable in their own term.
pub fn opening<S: Sem>(s: &mut S, opening: &Opening<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
    let p = opening.parts();
    let components: Vec<V<S>> = p.components.iter().map(|c| c.value).collect();
    let tuple = s.tuple(p.x.ty, &components);
    let ty = pi_over(s, vec![(p.x.var, tuple)], &p.frame.xi, p.frame.goal)?;
    let ty = pi_all(s, &p.components, ty)?;
    let body = lam_over(s, &p.rebound, rest);
    let body = lam_all(s, p.components.iter().map(|c| c.var), body);
    let stated = s.ascribe(ty, body);
    let mut args = Vec::with_capacity(p.fields.len());
    for f in &p.fields {
        let x = s.var(p.x.var);
        args.push(s.proj(x, *f));
    }
    Ok(apply_over(s, stated, args, &p.frame.xi))
}

/// `{ℓ̄ κ}`: the levels of `X.Below` and `X.rec_below` at a motive. κ is the level of P's result, and is not
/// joined with X's own level (9.5, 11.7).
fn below_levels<S: Sem>(head: &ElimHead<S::T>) -> Vec<Lv<S>> {
    let mut levels = head.levels.clone();
    levels.push(head.motive_level);
    levels
}

/// `X.Below {ℓ̄ κ} ps P̄ ȳ y'`, as a value: the type at which 11.7's H is bound. P̄ is `head`'s.
pub fn below_type<S: Sem>(
    s: &mut S,
    head: &ElimHead<S::T>,
    indices: &[V<S>],
    scrutinee: V<S>,
    at: At<S>,
) -> Ask<V<S>> {
    let below = s.derived(head.sort, Derived::Below, &below_levels::<S>(head), at)?;
    let mut args = head.ps.clone();
    args.extend(s.motives(head));
    args.extend(quote_all(s, indices.iter().copied())?);
    args.push(s.quote(scrutinee)?);
    let ty = apply(s, below, args);
    s.eval(&ty)
}

/// 11.7's step: `λ ȳ y' H. λ Σ° q̄ Δ₂. rest`.
pub fn step_of<S: Sem>(s: &mut S, rec: &Rec<S::T>, rest: Tm<S>) -> Tm<S> {
    let r = rec.parts();
    let body = beneath_the_front(s, &r.copies, &r.equations, &r.after, rest);
    let front = r.index_variables.iter().map(|y| y.var);
    lam_all(s, front.chain([r.scrutinee.var, r.below.var]), body)
}

/// 11.7's term: `X.rec_below {ℓ̄ κ} ps P step ē y Σ refl̄ Δ₂`. `head` is what [`motive`] gave for the node's [`Split`];
/// `step` is [`step_of`]'s, or a name for it; `at` is the node's span.
pub fn rec<S: Sem>(
    s: &mut S,
    rec: &Rec<S::T>,
    head: &ElimHead<S::T>,
    step: Tm<S>,
    at: At<S>,
) -> Ask<Tm<S>> {
    let recursion = rec_below(s, head, (step, &[]), at)?;
    member(s, &rec.parts().at, recursion, None, None)
}

/// `λ Σ° q̄ Δ₂. rest`: what 11.7's step has beneath ȳ , y' , H; in a block of functions declared together, a
/// member's component of it (11.9.6).
pub fn beneath_the_front<S: Sem>(
    s: &mut S,
    copies: &[Entry<S::T>],
    equations: &[EquationAt<S::T>],
    after: &[Entry<S::T>],
    rest: Tm<S>,
) -> Tm<S> {
    let body = lam_over(s, after, rest);
    let body = lam_all(s, equations.iter().map(|q| q.q.var), body);
    lam_over(s, copies, body)
}

/// `X.rec_below {ℓ̄ κ} ps P̄ step̄`, with X's own step, and those that are given for the other sorts of its signature.
pub fn rec_below<S: Sem>(
    s: &mut S,
    head: &ElimHead<S::T>,
    (step, given): (Tm<S>, &[(Sort<S>, Tm<S>)]),
    at: At<S>,
) -> Ask<Tm<S>> {
    let derived = s.derived(head.sort, Derived::RecBelow, &below_levels::<S>(head), at)?;
    let mut args = head.ps.clone();
    args.extend(s.motives(head));
    args.extend(s.steps_beside(head, given));
    args.push(step);
    Ok(apply(s, derived, args))
}

/// ē, y, Σ and Δ₂ as a member of a block names them in its own term (11.9.6). In a block with a parameter column the
/// split's own are stated over p̄ and over binders that 11.9.4 made anew; a member's term stands outside those, over
/// the binders of its own root.
pub struct OwnArguments<'a, T: Types> {
    /// ē.
    pub indices: &'a [Typed<T::V>],
    /// y.
    pub y: T::Var,
    /// Σ.
    pub reach: &'a [Entry<T>],
    /// Δ₂'s movable entries.
    pub after: &'a [Entry<T>],
}

/// `(b ē y).j Σ refl̄ Δ₂`: a recursion, or in a block an elimination, `b`, at a function's own arguments (11.7;
/// 11.9.6). `component` is j; none where there is no tuple. `own`: none where the arguments are the split's own.
pub fn member<S: Sem>(
    s: &mut S,
    split: &Split<S::T>,
    b: Tm<S>,
    component: Option<usize>,
    own: Option<&OwnArguments<'_, S::T>>,
) -> Ask<Tm<S>> {
    let p = split.parts();
    let the_splits = OwnArguments {
        indices: &p.indices,
        y: p.x.var,
        reach: &p.reach,
        after: &p.frame.xi,
    };
    let own = own.unwrap_or(&the_splits);
    let mut args = quote_all(s, own.indices.iter().map(|e| e.value))?;
    args.push(s.var(own.y));
    let mut at_y = apply(s, b, args);
    if let Some(j) = component {
        at_y = s.proj_nth(at_y, j);
    }
    Ok(at_its_arguments(
        s,
        at_y,
        own.reach,
        p.rests_on.len(),
        own.after,
    ))
}

/// `Π Δᵍ. G` (15.4), "the type that was left", against which a leaf's body is checked: a variable of Δᵍ by a Π,
/// a dimension by the Π at 𝕀, which is a pretype and no line. None where Δᵍ is empty: the type is G.
pub fn left_type<S: Sem>(s: &mut S, goal: V<S>, brought_in: &[Entry<S::T>]) -> Ask<Option<Tm<S>>> {
    if brought_in.is_empty() {
        return Ok(None);
    }
    let mut ty = s.quote_type(goal)?;
    for entry in brought_in.iter().rev() {
        ty = match entry {
            Entry::Variable(v) => {
                let dom = s.quote_type(v.bound.ty)?;
                s.pi(v.bound.var, dom, ty)
            }
            Entry::Cube(c) => c.dims.iter().rev().fold(ty, |ty, dim| s.pi_dim(dim.0, ty)),
        };
    }
    Ok(Some(ty))
}

/// 9.7's term: the body's. Where 3.8's rider brought a Δᵍ in (15.4) it is `the (Π Δᵍ. G) e Δᵍ`, `stated` being
/// what [`left_type`] gave: e is most often a λ, which the kernel checks and does not infer, so the head of the
/// application states its type, as 8.1's and 12.3's do. The application is the plain one, at a dimension too.
pub fn leaf<S: Sem>(
    s: &mut S,
    leaf: &LeafAt<S::T>,
    stated: Option<Tm<S>>,
    body: Tm<S>,
) -> Ask<Tm<S>> {
    let Some(stated) = stated else {
        return Ok(body);
    };
    let head = s.ascribe(stated, body);
    let args = args_of(s, &leaf.brought_in);
    Ok(apply(s, head, args))
}
