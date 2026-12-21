// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of the steps (7.1 to 7.9; 8.2's is [`super::nodes::opening`]).
//!
//! **Every step's term has the type `Π Ξ. G` and is applied to Ξ** (7.0), whether or not anything names
//! what is bound again. *rest* is the term of the state that the step leaves; it stands under `λ Ξ`, over
//! the new binders that the step's record holds as `rebound`.

use crate::deriv::{
    ConflictParts, CycleParts, DataHead, Emitted, Frame, HeadsParts, OneElementParts, RecordParts,
    SolutionParts, Step,
};
use crate::sem::{Ask, At, Bound, Derived, Hint, JForm, Lv, Sem, Side, Tele, Tm, Types, V};
use crate::state::{Entry, EquationAt};

use super::family;
use super::nodes::opening;
use super::{apply_over, lam_all, lam_over, level_over, pi_all, pi_over, quote_all};

/// One step's term (7.1 to 7.9, 8.2), of type `Π Ξ. G` and applied to Ξ (7.0). `rest` is the term of the state
/// that the step leaves; a step that refutes takes none. `at` is the span of the split or of the node whose
/// equations these are: derived definitions are asked for on its account.
pub fn step<S: Sem>(s: &mut S, step: &Step<S::T>, rest: Option<Tm<S>>, at: At<S>) -> Ask<Tm<S>> {
    let rest = || rest.expect("a step that does not refute leaves a state, and has its term (7.0)");
    match step {
        Step::OneElement(x) => one_element(s, x.parts(), rest()),
        Step::Record(x) => record(s, x.parts(), rest()),
        Step::Conflict(x) => conflict(s, x.parts(), at),
        Step::Cycle(x) => cycle(s, x.parts(), at),
        Step::Solution(x) => solution(s, x.parts(), rest()),
        Step::Heads(x) => heads(s, x.parts(), rest(), at),
        Step::Opening(x) => opening(s, x, rest()),
    }
}

/// The steps wrapped round `rest`, the last step innermost. `rest` is `None` exactly where the last
/// step refutes.
pub fn steps<S: Sem>(
    s: &mut S,
    steps: &[Step<S::T>],
    rest: Option<Tm<S>>,
    at: At<S>,
) -> Ask<Tm<S>> {
    let mut term = rest;
    for one in steps.iter().rev() {
        term = Some(step(s, one, term, at)?);
    }
    Ok(term.expect("no step and no rest: a case that is neither refuted nor has a subtree (5.3)"))
}

/// `Id T v u`: the target's side is spelled first (5.1).
fn id_of<S: Sem>(s: &mut S, q: &EquationAt<S::T>) -> V<S> {
    let e = &q.equation;
    s.id_type(e.level, e.ty, e.target.value, e.scrutinee.value)
}

/// κ_R, the level of `Π Ξ. G` (9.5).
fn level_of_the_frame<S: Sem>(s: &mut S, frame: &Frame<S::T>) -> Lv<S> {
    level_over(s, &frame.xi, frame.goal_level)
}

// ---------------------------------------------------------------------------------------------
// 7.1, 7.9
// ---------------------------------------------------------------------------------------------

/// 7.1: `J T v (λ _ q'. Π Ξ[q'/q]. G[q'/q]) (λ Ξ. rest) u q Ξ`. The end that J generalizes is bound and
/// never named.
fn one_element<S: Sem>(s: &mut S, p: &OneElementParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
    let e = &p.q.equation;
    let kappa = level_of_the_frame(s, &p.frame);
    let motive = s.scope(|s| {
        let end = Bound::fresh(s, e.ty, Hint::Nothing);
        let q_ty = s.id_type(e.level, e.ty, e.target.value, end.value);
        let q = Bound::fresh(s, q_ty, Hint::Like(p.q.q.var));
        let puts = vec![(p.q.q.var, q.value)];
        let body = pi_over(s, puts, &p.frame.xi, p.frame.goal)?;
        Ok(lam_all(s, [end.var, q.var].into_iter(), body))
    })?;
    let base = lam_over(s, &p.rebound, rest);
    let ty = s.quote_type(e.ty)?;
    let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
    let q = s.var(p.q.q.var);
    let j = s.j(JForm::J, e.level, kappa, ty, v, motive, base, u, q);
    Ok(apply_over(s, j, Vec::new(), &p.frame.xi))
}

/// 7.9: `J T a' (λ w' q'. Π Ξ[w', q']. G[w', q']) (λ Ξ. rest) w q Ξ`, or J': it goes by where w is
/// spelled.
fn solution<S: Sem>(s: &mut S, p: &SolutionParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
    let level = p.q.equation.level;
    let kappa = level_of_the_frame(s, &p.frame);
    let motive = s.scope(|s| {
        let w = Bound::fresh(s, p.ty, Hint::Like(p.w));
        let q_ty = match p.side {
            Side::Scrutinee => s.id_type(level, p.ty, p.witness, w.value),
            Side::Target => s.id_type(level, p.ty, w.value, p.witness),
        };
        let q = Bound::fresh(s, q_ty, Hint::Like(p.q.q.var));
        let puts = vec![(p.w, w.value), (p.q.q.var, q.value)];
        let body = pi_over(s, puts, &p.frame.xi, p.frame.goal)?;
        Ok(lam_all(s, [w.var, q.var].into_iter(), body))
    })?;
    let base = lam_over(s, &p.rebound, rest);
    let (ty, a) = (s.quote_type(p.ty)?, s.quote(p.witness)?);
    let (w, q) = (s.var(p.w), s.var(p.q.q.var));
    let j = s.j(p.side.into(), level, kappa, ty, a, motive, base, w, q);
    Ok(apply_over(s, j, Vec::new(), &p.frame.xi))
}

// ---------------------------------------------------------------------------------------------
// The step on a coherence α (7.2, 7.7)
// ---------------------------------------------------------------------------------------------

/// `λ α. J' (Id T v u) ap (λ e' _. Π Ξ[e'/q]. G[e'/q]) (λ Ξ. rest) q α`: the end of 7.2's and of 7.7's
/// continuation. With `padding` the continuation has a last argument `_ : Unit {ℓ_Y}` (9.5).
fn on_the_coherence<S: Sem>(
    s: &mut S,
    q: &EquationAt<S::T>,
    ap: &Emitted<S::T>,
    frame: &Frame<S::T>,
    rebound: &[Entry<S::T>],
    rest: Tm<S>,
    padding: Option<Lv<S>>,
) -> Ask<Tm<S>> {
    // `Id T v u` has T's level (9.5).
    let level = q.equation.level;
    let id = id_of(s, q);
    let kappa = level_of_the_frame(s, frame);
    let motive = s.scope(|s| {
        let e = Bound::fresh(s, id, Hint::Like(q.q.var));
        let blank_ty = s.id_type(level, id, e.value, ap.value);
        let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
        let body = pi_over(s, vec![(q.q.var, e.value)], &frame.xi, frame.goal)?;
        Ok(lam_all(s, [e.var, blank.var].into_iter(), body))
    })?;
    let base = lam_over(s, rebound, rest);
    s.scope(|s| {
        let alpha_ty = s.id_type(level, id, q.q.value, ap.value);
        let alpha = Bound::fresh(s, alpha_ty, Hint::Coherence);
        let id = s.quote(id)?;
        let (e, a) = (s.var(q.q.var), s.var(alpha.var));
        let mut term = s.j(
            JForm::JPrime,
            level,
            kappa,
            id,
            ap.tm.clone(),
            motive,
            base,
            e,
            a,
        );
        if let Some(level) = padding {
            let unit = s.unit(level);
            let unit = s.eval(&unit)?;
            let blank = Bound::fresh(s, unit, Hint::Nothing);
            term = s.lam(blank.var, term);
        }
        Ok(s.lam(alpha.var, term))
    })
}

// ---------------------------------------------------------------------------------------------
// 7.4, 7.7: no_confusion
// ---------------------------------------------------------------------------------------------

/// `Y.no_confusion {ℓ̄ κ}`, its arguments `ps_Y R v u q`, and ℓ_Y if R is padded (9.5): R is
/// `Π Ξ. G`, κ its level κ_R. If Y is declared in `Type 0`, R is passed as it is. Otherwise `Unit {ℓ_Y} → R` is:
/// 7.7's continuation is then `λ q̄'' α _. J' …`, and `record {}` is passed before Ξ. The formulas at `conflict`
/// and `heads` show the form without padding.
fn no_confusion<S: Sem>(
    s: &mut S,
    q: &EquationAt<S::T>,
    data: &DataHead<S::T>,
    frame: &Frame<S::T>,
    which: Derived<S::T>,
    at: At<S>,
) -> Ask<(Tm<S>, Vec<Tm<S>>, Option<Lv<S>>)> {
    let kappa = level_of_the_frame(s, frame);
    let mut r = pi_over(s, Vec::new(), &frame.xi, frame.goal)?;
    let padding = (!s.declared(data.sort, at)?.in_type_zero).then_some(data.level);
    if let Some(level) = padding {
        r = s.scope(|s| {
            let unit = s.unit(level);
            let unit_value = s.eval(&unit)?;
            let blank = Bound::fresh(s, unit_value, Hint::Nothing);
            Ok(s.pi(blank.var, unit, r))
        })?;
    }
    let mut levels = data.levels.clone();
    levels.push(kappa);
    let head = s.derived(data.sort, which, &levels, at)?;
    let mut args = quote_all(s, data.ps.iter().map(|p| p.value))?;
    args.push(r);
    args.push(s.quote(q.equation.target.value)?);
    args.push(s.quote(q.equation.scrutinee.value)?);
    args.push(s.var(q.q.var));
    Ok((head, args, padding))
}

/// `Y.no_confusion` applied to its arguments, to `record {}` if R was padded (9.5), and to Ξ.
fn apply_no_confusion<S: Sem>(
    s: &mut S,
    head: Tm<S>,
    mut args: Vec<Tm<S>>,
    padding: Option<Lv<S>>,
    frame: &Frame<S::T>,
) -> Tm<S> {
    if padding.is_some() {
        args.push(s.tuple_tm(Vec::new()));
    }
    apply_over(s, head, args, &frame.xi)
}

/// 7.4, conflict: `Y.no_confusion ps_Y (Π Ξ. G) v u q Ξ`.
fn conflict<S: Sem>(s: &mut S, p: &ConflictParts<S::T>, at: At<S>) -> Ask<Tm<S>> {
    // 7.3: `J T v (λ y _. Is_c ps (Π Ξ. G) ī y) (λ r. r) u q Ξ`, c being u's head
    if let Some(indices) = &p.indices {
        let (e, kappa) = (&p.q.equation, level_of_the_frame(s, &p.frame));
        let is = family::is(s, &p.data, p.heads.1, kappa, at)?;
        let mut args = vec![pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?];
        args.extend(quote_all(s, indices.iter().copied())?);
        let (motive, base) = s.scope(|s| {
            let [y, blank] = [(); 2].map(|_| s.fresh(e.ty, Hint::Nothing).0);
            let y_tm = s.var(y);
            args.push(y_tm.clone());
            let body = s.app(is, args);
            (lam_all(s, [y, blank].into_iter(), body), s.lam(y, y_tm))
        });
        let ty = s.quote_type(e.ty)?;
        let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
        let q = s.var(p.q.q.var);
        let j = s.j(JForm::J, e.level, kappa, ty, v, motive, base, u, q);
        return Ok(apply_over(s, j, Vec::new(), &p.frame.xi));
    }
    let which = Derived::NoConfusion;
    let (head, args, padding) = no_confusion(s, &p.q, &p.data, &p.frame, which, at)?;
    Ok(apply_no_confusion(s, head, args, padding, &p.frame))
}

/// 7.7: `Y.no_confusion ps_Y (Π Ξ. G) v u q (λ q̄'' α. J' … (λ Ξ. rest) q α) Ξ`. The continuation is
/// passed even where q̄'' is empty, for a constructor with no field.
fn heads<S: Sem>(s: &mut S, p: &HeadsParts<S::T>, rest: Tm<S>, at: At<S>) -> Ask<Tm<S>> {
    // 7.12: `headsⁿ a b n (λ e. Π Ξ[e/q]. G[e/q]) (λ q'' Ξ. rest) q Ξ`, or `sameⁿ n (λ e. …) (λ Ξ. rest) q Ξ`.
    // 7.3 likewise: `J … u q (λ e. Π Ξ[e/q]. G[e/q]) (λ q'' Ξ. rest) Ξ`.
    if p.layers.is_some() || p.invertible.is_some() {
        let kappa = level_of_the_frame(s, &p.frame);
        let (head, mut args) = match (&p.layers, &p.invertible) {
            (Some(layers), _) => {
                let sides = [layers.target, layers.scrutinee, layers.count];
                let from = if layers.same { 2 } else { 0 };
                let head = s.heads_at_once(layers, kappa);
                (head, quote_all(s, sides[from..].iter().copied())?)
            }
            (None, c) => {
                let target: Vec<V<S>> = p.target_fields.iter().map(|b| b.value).collect();
                let c = c.as_ref().expect("one of the two");
                let head = family::inverted(s, &p.data, c, &p.q, &target, kappa, at)?;
                (head, Vec::new())
            }
        };
        let id = id_of(s, &p.q);
        args.push(s.scope(|s| -> Ask<Tm<S>> {
            let e = Bound::fresh(s, id, Hint::Like(p.q.q.var));
            let body = pi_over(s, vec![(p.q.q.var, e.value)], &p.frame.xi, p.frame.goal)?;
            Ok(s.lam(e.var, body))
        })?);
        let beneath = lam_over(s, &p.rebound, rest);
        args.push(lam_all(s, p.parts.iter().map(|part| part.q.var), beneath));
        if p.layers.is_some() {
            args.push(s.var(p.q.q.var));
        }
        return Ok(apply_over(s, head, args, &p.frame.xi));
    }
    let which = Derived::NoConfusionAt(p.con);
    let (head, mut args, padding) = no_confusion(s, &p.q, &p.data, &p.frame, which, at)?;
    let end = on_the_coherence(s, &p.q, &p.ap, &p.frame, &p.rebound, rest, padding)?;
    args.push(lam_all(s, p.parts.iter().map(|part| part.q.var), end));
    Ok(apply_no_confusion(s, head, args, padding, &p.frame))
}

// ---------------------------------------------------------------------------------------------
// 7.4: the cycle
// ---------------------------------------------------------------------------------------------

/// 7.4, cycle: `Y.rec_below {ℓ̄ κ'} ps_Y P F x q Ξ`, with
/// `P = λ z. Id T C[z] z → Π Ξ. G` and
/// `F = λ z H q'. (J' T z (λ y _. Y.Below {ℓ̄ κ'} ps_Y P y) H C[z] q').π q'`
/// where x is on the scrutinee's side; the equation the other way round, and J, where it is on the
/// target's. `Π Ξ. G` is not generalized.
fn cycle<S: Sem>(s: &mut S, p: &CycleParts<S::T>, at: At<S>) -> Ask<Tm<S>> {
    let (ty, level) = (p.q.equation.ty, p.q.equation.level);
    // 9.5: κ' is P's own level, ℓ_Y ⊔ κ_R; no padding.
    let kappa_r = level_of_the_frame(s, &p.frame);
    let kappa_prime = s.lv_join(p.data.level, kappa_r);
    let mut levels = p.data.levels.clone();
    levels.push(kappa_prime);
    let ps_values: Vec<V<S>> = p.data.ps.iter().map(|p| p.value).collect();
    let ps = quote_all(s, ps_values.iter().copied())?;
    let r = pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?;
    // C[z]: t with z at the position that the search found, and there alone.
    let around = |s: &mut S, z: V<S>| {
        p.path.iter().rev().fold(z, |inner, layer| {
            let mut fields: Vec<V<S>> = layer.fields.iter().map(|f| f.value).collect();
            fields[layer.position] = inner;
            s.con(layer.con, &p.data.levels, &ps_values, &fields)
        })
    };
    let equation_at = |s: &mut S, z: V<S>| {
        let c = around(s, z);
        match p.side {
            Side::Scrutinee => s.id_type(level, ty, c, z),
            Side::Target => s.id_type(level, ty, z, c),
        }
    };
    let motive = s.scope(|s| {
        let z = Bound::fresh(s, ty, Hint::Like(p.x));
        let q_ty = equation_at(s, z.value);
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        let body = pi_all(s, &[q], r)?;
        Ok(s.lam(z.var, body))
    })?;
    let below = s.derived(p.data.sort, Derived::Below, &levels, at)?;
    let below_at = |s: &mut S, y: Tm<S>| {
        let mut args = ps.clone();
        args.push(motive.clone());
        args.push(y);
        s.app(below.clone(), args)
    };
    let f = s.scope(|s| {
        let z = Bound::fresh(s, ty, Hint::Like(p.x));
        let z_tm = s.var(z.var);
        let h_ty = below_at(s, z_tm.clone());
        let h_ty = s.eval(&h_ty)?;
        let h = Bound::fresh(s, h_ty, Hint::Below);
        let q_ty = equation_at(s, z.value);
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        let family = s.scope(|s| {
            let y = Bound::fresh(s, ty, Hint::Nothing);
            let blank_ty = match p.side {
                Side::Scrutinee => s.id_type(level, ty, y.value, z.value),
                Side::Target => s.id_type(level, ty, z.value, y.value),
            };
            let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
            let y_tm = s.var(y.var);
            let body = below_at(s, y_tm);
            lam_all(s, [y.var, blank.var].into_iter(), body)
        });
        // What is generalized is C[z], which stands on the side that x does not.
        let form = JForm::from(p.side.other());
        let c = around(s, z.value);
        let (ty, c) = (s.quote(ty)?, s.quote(c)?);
        let (h_tm, q_tm) = (s.var(h.var), s.var(q.var));
        // `Y.Below {ℓ̄ κ'} …` lands in `Type (κ' ⊔ ℓ_Y)`, which is κ' here: κ' = ℓ_Y ⊔ κ_R.
        let mut part = s.j(
            form,
            level,
            kappa_prime,
            ty,
            z_tm,
            family,
            h_tm,
            c,
            q_tm.clone(),
        );
        // π: `.(2n+1)` for each layer above, `.(2n)` at the last, n being the layer's `nth` (9.6).
        for (i, layer) in p.path.iter().enumerate() {
            let last = i + 1 == p.path.len();
            part = s.proj_nth(part, 2 * layer.nth + usize::from(!last));
        }
        let body = s.app(part, vec![q_tm]);
        Ok(lam_all(s, [z.var, h.var, q.var].into_iter(), body))
    })?;
    let head = s.derived(p.data.sort, Derived::RecBelow, &levels, at)?;
    let mut args = ps;
    args.extend([motive, f, s.var(p.x), s.var(p.q.q.var)]);
    Ok(apply_over(s, head, args, &p.frame.xi))
}

// ---------------------------------------------------------------------------------------------
// 7.2: Record
// ---------------------------------------------------------------------------------------------

/// The head form of the record type T at which a Record step stands, with the levels that its terms
/// carry. It is filled from head forms that the deciding code has asked: the emitting code asks no head
/// form and no sort.
pub struct RecordShape<'a, T: Types> {
    /// The fields of T's OWN head form, f₁ … fₙ, n ≥ 1.
    pub fields: &'a [T::Field],
    /// Their types.
    pub tele: &'a Tele<T>,
    /// The fields of the head form of L, the later fields as one type. Empty with two fields or fewer.
    pub later: &'a [T::Field],
    /// The level of A₁.
    pub first_level: T::Lv,
    /// The level of L; none at n = 1.
    pub rest_level: Option<T::Lv>,
}

/// What 7.2's formulas are stated over: T, v, A₁, v₁ and v⁺.
struct Record<'a, S: Sem> {
    shape: &'a RecordShape<'a, S::T>,
    ty: V<S>,
    level: Lv<S>,
    v: V<S>,
    a1: V<S>,
    v1: V<S>,
    /// v⁺ with L's level; none at n = 1.
    rest: Option<(V<S>, Lv<S>)>,
}

impl<'a, S: Sem> Record<'a, S> {
    fn new(s: &mut S, q: &EquationAt<S::T>, shape: &'a RecordShape<'a, S::T>) -> Ask<Self> {
        let v = q.equation.target.value;
        let mut record = Record {
            shape,
            ty: q.equation.ty,
            level: q.equation.level,
            v,
            a1: s.tele_type(shape.tele, &[])?,
            v1: s.project(v, shape.fields[0])?,
            rest: None,
        };
        if let Some(level) = shape.rest_level {
            record.rest = Some((record.later_of(s, v)?, level));
        }
        Ok(record)
    }

    /// `L[x]`.
    fn later_type(&self, s: &mut S, x: V<S>) -> Ask<V<S>> {
        s.tele_rest(self.shape.tele, &[x])
    }

    /// w⁺: `w.f₂` at n = 2; otherwise the tuple of the later fields.
    fn later_of(&self, s: &mut S, w: V<S>) -> Ask<V<S>> {
        let later = &self.shape.fields[1..];
        if let [only] = later {
            return s.project(w, *only);
        }
        let w1 = s.project(w, self.shape.fields[0])?;
        let ty = self.later_type(s, w1)?;
        let parts: Vec<V<S>> = later.iter().map(|f| s.project(w, *f)).collect::<Ask<_>>()?;
        Ok(s.tuple(ty, &parts))
    }

    /// `⟨x , r⟩`, or `⟨x⟩` at n = 1.
    fn pair(&self, s: &mut S, x: V<S>, r: Option<V<S>>) -> Ask<V<S>> {
        let mut parts = vec![x];
        match r {
            Some(r) if self.shape.fields.len() > 2 => {
                for f in self.shape.later {
                    parts.push(s.project(r, *f)?);
                }
            }
            Some(r) => parts.push(r),
            None => {}
        }
        Ok(s.tuple(self.ty, &parts))
    }

    /// `Id T v ⟨x , r⟩`, read back.
    fn id_to_pair(&self, s: &mut S, x: V<S>, r: Option<V<S>>) -> Ask<Tm<S>> {
        let pair = self.pair(s, x, r)?;
        let id = s.id_type(self.level, self.ty, self.v, pair);
        s.quote(id)
    }

    /// `Id A₁ v₁ b`.
    fn first_equation(&self, s: &mut S, b: V<S>) -> V<S> {
        s.id_type(self.shape.first_level, self.a1, self.v1, b)
    }

    /// `Q₂(b, r, e) = Id L[b] (J A₁ v₁ (λ k _. L[k]) v⁺ b e) r`. **The carrying stands always**, also where
    /// L does not depend on its variable.
    fn second_equation(&self, s: &mut S, b: V<S>, r: V<S>, e: V<S>) -> Ask<V<S>> {
        let (v_rest, rest_level) = self.rest.expect("Q₂ is stated with two fields or more");
        let family = s.scope(|s| {
            let k = Bound::fresh(s, self.a1, Hint::Component(self.shape.fields[0]));
            let blank_ty = self.first_equation(s, k.value);
            let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
            let body = self.later_type(s, k.value)?;
            let body = s.quote(body)?;
            Ok(lam_all(s, [k.var, blank.var].into_iter(), body))
        })?;
        let (a1, v1) = (s.quote(self.a1)?, s.quote(self.v1)?);
        let (base, b_tm, e) = (s.quote(v_rest)?, s.quote(b)?, s.quote(e)?);
        let first_level = self.shape.first_level;
        let moved = s.j(
            JForm::J,
            first_level,
            rest_level,
            a1,
            v1,
            family,
            base,
            b_tm,
            e,
        );
        let moved = s.eval(&moved)?;
        let ty = self.later_type(s, b)?;
        Ok(s.id_type(rest_level, ty, moved, r))
    }

    /// `ap(u', q₁, q₂)`, all by J (9.1).
    fn ap(&self, s: &mut S, u: V<S>, q1: V<S>, q2: Option<V<S>>) -> Ask<Tm<S>> {
        let first_level = self.shape.first_level;
        let first = Hint::Component(self.shape.fields[0]);
        let u1 = s.project(u, self.shape.fields[0])?;
        let (a1, v1) = (s.quote(self.a1)?, s.quote(self.v1)?);
        let (u1, q1) = (s.quote(u1)?, s.quote(q1)?);
        let Some((v_rest, rest_level)) = self.rest else {
            // n = 1: J A₁ v₁ (λ b _. Id T v ⟨b⟩) refl u'₁ q₁
            let motive = s.scope(|s| {
                let b = Bound::fresh(s, self.a1, first);
                let blank_ty = self.first_equation(s, b.value);
                let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
                let body = self.id_to_pair(s, b.value, None)?;
                Ok(lam_all(s, [b.var, blank.var].into_iter(), body))
            })?;
            let refl = s.refl();
            return Ok(s.j(
                JForm::J,
                first_level,
                self.level,
                a1,
                v1,
                motive,
                refl,
                u1,
                q1,
            ));
        };
        // λ b e. (r : L[b]) → Q₂(b, r, e) → Id T v ⟨b , r⟩
        let motive = s.scope(|s| {
            let b = Bound::fresh(s, self.a1, first);
            let e_ty = self.first_equation(s, b.value);
            let e = Bound::fresh(s, e_ty, Hint::Equation);
            let r_ty = self.later_type(s, b.value)?;
            let r = Bound::fresh(s, r_ty, Hint::Nothing);
            let e2_ty = self.second_equation(s, b.value, r.value, e.value)?;
            let e2 = Bound::fresh(s, e2_ty, Hint::Equation);
            let body = self.id_to_pair(s, b.value, Some(r.value))?;
            let body = pi_all(s, &[r, e2], body)?;
            Ok(lam_all(s, [b.var, e.var].into_iter(), body))
        })?;
        // λ r e₂. J L[v₁] v⁺ (λ r' _. Id T v ⟨v₁ , r'⟩) refl r e₂
        let at_v1 = self.later_type(s, self.v1)?;
        let base = s.scope(|s| {
            let r = Bound::fresh(s, at_v1, Hint::Nothing);
            let e2_ty = s.id_type(rest_level, at_v1, v_rest, r.value);
            let e2 = Bound::fresh(s, e2_ty, Hint::Equation);
            let inner = s.scope(|s| {
                let r = Bound::fresh(s, at_v1, Hint::Nothing);
                let blank_ty = s.id_type(rest_level, at_v1, v_rest, r.value);
                let blank = Bound::fresh(s, blank_ty, Hint::Nothing);
                let body = self.id_to_pair(s, self.v1, Some(r.value))?;
                Ok(lam_all(s, [r.var, blank.var].into_iter(), body))
            })?;
            let (ty, from) = (s.quote(at_v1)?, s.quote(v_rest)?);
            let (refl, to, along) = (s.refl(), s.var(r.var), s.var(e2.var));
            let body = s.j(
                JForm::J,
                rest_level,
                self.level,
                ty,
                from,
                inner,
                refl,
                to,
                along,
            );
            Ok(lam_all(s, [r.var, e2.var].into_iter(), body))
        })?;
        let motive_level = s.lv_join(rest_level, self.level);
        let j = s.j(
            JForm::J,
            first_level,
            motive_level,
            a1,
            v1,
            motive,
            base,
            u1,
            q1,
        );
        let u_rest = self.later_of(s, u)?;
        let q2 = q2.expect("with two fields or more there is a q₂ (7.2)");
        let spine = vec![s.quote(u_rest)?, s.quote(q2)?];
        Ok(s.app(j, spine))
    }

    /// `(q₁ : Id A₁ v₁ u'₁) (q₂ : Q₂(u'₁, u'⁺, q₁)) (α : Id (Id T v u') e' (ap(u', q₁, q₂))) → R`: the type of
    /// the continuation at (u', e').
    fn continuation_type(&self, s: &mut S, u: V<S>, e: V<S>, r: &Tm<S>) -> Ask<Tm<S>> {
        s.scope(|s| {
            let u1 = s.project(u, self.shape.fields[0])?;
            let q1_ty = self.first_equation(s, u1);
            let q1 = Bound::fresh(s, q1_ty, Hint::Equation);
            let q2 = if self.rest.is_some() {
                let u_rest = self.later_of(s, u)?;
                let q2_ty = self.second_equation(s, u1, u_rest, q1.value)?;
                Some(Bound::fresh(s, q2_ty, Hint::Equation))
            } else {
                None
            };
            let ap = self.ap(s, u, q1.value, q2.map(|q2| q2.value))?;
            let ap = s.eval(&ap)?;
            let id = s.id_type(self.level, self.ty, self.v, u);
            let alpha_ty = s.id_type(self.level, id, e, ap);
            let alpha = Bound::fresh(s, alpha_ty, Hint::Coherence);
            let binders: Vec<_> = [Some(q1), q2, Some(alpha)].into_iter().flatten().collect();
            pi_all(s, &binders, r.clone())
        })
    }
}

/// 7.2's `ap(u, q₁, q₂)`, which the deciding code needs as a value before the step is made: the state
/// goes through `[ap(u, q₁, q₂)/q]`. `parts` is q₁, and q₂ unless T has one field.
pub fn record_ap<S: Sem>(
    s: &mut S,
    q: &EquationAt<S::T>,
    shape: &RecordShape<'_, S::T>,
    parts: &[EquationAt<S::T>],
) -> Ask<Emitted<S::T>> {
    let record = Record::new(s, q, shape)?;
    let u = q.equation.scrutinee.value;
    let tm = record.ap(s, u, parts[0].q.value, parts.get(1).map(|q2| q2.q.value))?;
    let value = s.eval(&tm)?;
    Ok(Emitted { tm, value })
}

/// 7.2's `Q₂(u₁, u⁺, q₁)`: the type at which q₂ is bound. It stands at the scrutinee's side's type, and the
/// target's side's rest is carried forward into it. T has two fields or more.
pub fn record_rest_type<S: Sem>(
    s: &mut S,
    q: &EquationAt<S::T>,
    shape: &RecordShape<'_, S::T>,
    q1: V<S>,
) -> Ask<V<S>> {
    let record = Record::new(s, q, shape)?;
    let u = q.equation.scrutinee.value;
    let u1 = s.project(u, shape.fields[0])?;
    let u_rest = record.later_of(s, u)?;
    record.second_equation(s, u1, u_rest, q1)
}

/// 7.2:
/// `J T v (λ u' e'. ((q₁ …) (q₂ …) (α …) → R) → R) (λ k. k refl refl refl) u q (λ q₁ q₂ α. J' … q α) Ξ`,
/// R being `Π Ξ. G`.
fn record<S: Sem>(s: &mut S, p: &RecordParts<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
    let shape = RecordShape {
        fields: &p.fields,
        tele: &p.tele,
        later: &p.later,
        first_level: p.parts[0].equation.level,
        rest_level: p.parts.get(1).map(|q2| q2.equation.level),
    };
    let record = Record::new(s, &p.q, &shape)?;
    let (ty, level, v) = (record.ty, record.level, record.v);
    let r = pi_over(s, Vec::new(), &p.frame.xi, p.frame.goal)?;
    // 9.5: the motive binds q₁, q₂ and α, so its level is κ_R joined with the levels of their types.
    let mut motive_level = level_of_the_frame(s, &p.frame);
    for l in [Some(shape.first_level), shape.rest_level, Some(level)]
        .into_iter()
        .flatten()
    {
        motive_level = s.lv_join(motive_level, l);
    }
    let motive = s.scope(|s| {
        let u = Bound::fresh(s, ty, Hint::Nothing);
        let e_ty = s.id_type(level, ty, v, u.value);
        let e = Bound::fresh(s, e_ty, Hint::Like(p.q.q.var));
        let k_ty = record.continuation_type(s, u.value, e.value, &r)?;
        let k_value = s.eval(&k_ty)?;
        let k = Bound::fresh(s, k_value, Hint::Nothing);
        let body = s.pi(k.var, k_ty, r.clone());
        Ok(lam_all(s, [u.var, e.var].into_iter(), body))
    })?;
    let base = s.scope(|s| {
        let refl = s.refl_at(ty, v);
        let k_ty = record.continuation_type(s, v, refl, &r)?;
        let k_ty = s.eval(&k_ty)?;
        let k = Bound::fresh(s, k_ty, Hint::Nothing);
        let refls = (0..=p.parts.len()).map(|_| s.refl()).collect();
        let k_tm = s.var(k.var);
        let body = s.app(k_tm, refls);
        Ok(s.lam(k.var, body))
    })?;
    let end = on_the_coherence(s, &p.q, &p.ap, &p.frame, &p.rebound, rest, None)?;
    let continuation = lam_all(s, p.parts.iter().map(|part| part.q.var), end);
    let (ty, v, u) = (
        s.quote(ty)?,
        s.quote(v)?,
        s.quote(p.q.equation.scrutinee.value)?,
    );
    let q = s.var(p.q.q.var);
    let j = s.j(JForm::J, level, motive_level, ty, v, motive, base, u, q);
    Ok(apply_over(s, j, vec![continuation], &p.frame.xi))
}
