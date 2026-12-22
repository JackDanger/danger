// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Carrying forward (9.2), and the telescopic equations that it is stated along (5.1).
//!
//! Let `(y₁ : I₁) … (y_j : I_j)` be X's index telescope, s̄ and t̄ two instances of it. The equations are
//! `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`: each stands at the type of the side that `Id` spells second, and the
//! side spelled first is carried into that type along the equations of the positions on which I_k
//! rests (2.8). `car(F ; v)` takes `v : F[s̄]` to `F[t̄]`, by J on the first equation outermost.
//!
//! Every carrying is by J (9.1). `Prim.tr` is never emitted.

use crate::deriv::DataHead;
use crate::sem::{Ask, Bound, Hint, JForm, Lv, Sem, Tele, TeleOf, Tm, Types, V};

use super::{apply, lam_all, pi_all, quote_all};

/// X at levels and parameters, with what its declaration says of its index positions.
pub struct Family<T: Types> {
    /// X.
    pub sort: T::Sort,
    /// ℓ̄.
    pub levels: Vec<T::Lv>,
    /// ps.
    pub ps: Vec<T::V>,
    /// ℓ_X, where `X ps ī : Type ℓ_X`.
    pub level: T::Lv,
    /// The level of each index's type (9.5).
    pub index_levels: Vec<T::Lv>,
    /// For each index position, the earlier ones on which it rests (2.8), in order. Its length is the number of X's
    /// indices **as declared**: whether there are equations at all is read from here, never from ē (5.1).
    pub rests_on: Vec<Vec<usize>>,
}

impl<T: Types> Family<T> {
    /// From the head form of a type, the levels of its indices' types, and [`crate::sem::Declared::rests_on`].
    pub fn new(data: &DataHead<T>, index_levels: &[T::Lv], rests_on: &[Vec<usize>]) -> Family<T> {
        Family {
            sort: data.sort,
            levels: data.levels.clone(),
            ps: data.ps.iter().map(|p| p.value).collect(),
            level: data.level,
            index_levels: index_levels.to_vec(),
            rests_on: rests_on.to_vec(),
        }
    }

    /// X's index telescope at ps.
    pub fn tele(&self) -> Tele<T> {
        Tele {
            of: TeleOf::Indices {
                sort: self.sort,
                levels: self.levels.clone(),
                ps: self.ps.clone(),
            },
            len: self.rests_on.len(),
        }
    }

    /// `X ps ī`.
    pub fn at<S: Sem<T = T>>(&self, s: &mut S, indices: &[T::V]) -> T::V {
        s.data_type(self.sort, &self.levels, &self.ps, indices)
    }
}

/// An equation of 5.1's `q̄`, with the type at which it stands.
pub struct Put<T: Types> {
    /// q_k, at its emitted type `Id I_k[t̄_{<k}] ŝ_k t_k`.
    pub q: Bound<T>,
    /// `I_k[t̄_{<k}]`: the type at which the equation stands.
    pub ty: T::V,
}
copy_type!(Put);

/// 9.2's F: the type over the index telescope in which something is carried.
#[derive(Clone, Copy)]
enum Over {
    /// `X ps ī`: for x̂.
    Whole,
    /// `I_k`: for ŝ_k.
    Index(usize),
}

impl Over {
    /// `F[ī]` (9.2): F over X's index telescope, at the indices ī.
    fn at<S: Sem>(self, s: &mut S, x: &Family<S::T>, indices: &[V<S>]) -> Ask<V<S>> {
        match self {
            Over::Whole => Ok(x.at(s, indices)),
            Over::Index(k) => s.tele_type(&x.tele(), &indices[..k]),
        }
    }
}

/// Fresh index variables for the positions from `before.len()` up to `upto`, each typed over `before` and
/// the earlier ones.
pub(super) fn index_variables<S: Sem>(
    s: &mut S,
    x: &Family<S::T>,
    before: &[V<S>],
    upto: usize,
) -> Ask<Vec<Bound<S::T>>> {
    let tele = x.tele();
    let mut values = before.to_vec();
    let mut made = Vec::new();
    for k in before.len()..upto {
        let ty = s.tele_type(&tele, &values)?;
        let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
        values.push(z.value);
        made.push(z);
    }
    Ok(made)
}

/// s̄, t̄ and ē (9.2), by position. Where an outer J has taken a position's equation, `to` holds s there. At a position on which F does not rest, `to` need not be well typed. An equation that is not yet made, or that a J has taken, is `None`.
struct Between<'a, T: Types> {
    from: &'a [T::V],
    to: Vec<T::V>,
    eqs: Vec<Option<T::V>>,
}

impl<'a, T: Types> Between<'a, T> {
    /// With `to` and `eq` at `first`, and new binders z̄ and ε̄ for the index and the equation at each of `bound`. `along`: the positions whose equations no J has taken.
    fn binding<S: Sem<T = T>>(
        &self,
        s: &mut S,
        x: &Family<T>,
        (first, to, eq): (usize, T::V, Option<T::V>),
        bound: &[usize],
        along: &[usize],
    ) -> Ask<(Between<'a, T>, Vec<Bound<T>>)> {
        let mut with = Between {
            from: self.from,
            to: self.to.clone(),
            eqs: self.eqs.clone(),
        };
        (with.to[first], with.eqs[first]) = (to, eq);
        let mut binders = Vec::new();
        for &k in bound {
            let ty = Over::Index(k).at(s, x, &with.to)?;
            let z = Bound::fresh(s, ty, Hint::Index(x.sort, k));
            with.to[k] = z.value;
            binders.push(z);
        }
        for &k in bound {
            binders.push(with.equation(s, x, k, along)?.q);
        }
        Ok((with, binders))
    }

    /// A binder for `e_k : Id I_k[t̄_{<k}] ŝ_k t_k`.
    fn equation<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        x: &Family<T>,
        k: usize,
        along: &[usize],
    ) -> Ask<Put<T>> {
        let ty = Over::Index(k).at(s, x, &self.to)?;
        let along: Vec<usize> = (x.rests_on[k].iter().copied())
            .filter(|j| along.contains(j))
            .collect();
        let moved = if along.is_empty() {
            self.from[k]
        } else {
            let v = s.quote(self.from[k])?;
            let tm = car(s, x, Over::Index(k), v, self, &along)?;
            s.eval(&tm)?
        };
        let q_ty = s.id_type(x.index_levels[k], ty, moved, self.to[k]);
        let q = Bound::fresh(s, q_ty, Hint::Equation);
        self.eqs[k] = Some(q.value);
        Ok(Put { q, ty })
    }
}

/// `car(F ; v ; s̄ ; t̄ ; ē)` (9.2), along the equations at the positions `along`. Each position on which F or one of those rests is among them, or an outer J has taken its equation.
fn car<S: Sem>(
    s: &mut S,
    x: &Family<S::T>,
    over: Over,
    v: Tm<S>,
    between: &Between<'_, S::T>,
    along: &[usize],
) -> Ask<Tm<S>> {
    // It goes as deep as X has indices.
    s.probe_stack();
    let Some((&first, rest)) = along.split_first() else {
        return Ok(v);
    };
    let eq =
        |k: usize| between.eqs[k].expect("an equation is made before what is carried along it");
    let (s1, t1) = (between.from[first], between.to[first]);
    let i1 = Over::Index(first).at(s, x, &between.to)?;
    let i1_level = x.index_levels[first];
    let bound: Vec<usize> = (rest.iter().copied())
        .filter(|&k| x.rests_on[k].contains(&first))
        .collect();
    // 9.5: the motive lands at F's level, joined with that of each type that it binds.
    let mut motive_level: Lv<S> = match over {
        Over::Whole => x.level,
        Over::Index(k) => x.index_levels[k],
    };
    for &k in &bound {
        motive_level = s.lv_join(motive_level, x.index_levels[k]);
    }
    // λ a e. (z̄ : the indices that rest on the first) (ε̄ : their equations at (a , e)) → F[a , z̄]
    let motive = s.scope(|s| {
        let a = Bound::fresh(s, i1, Hint::Index(x.sort, first));
        let e_ty = s.id_type(i1_level, i1, s1, a.value);
        let e = Bound::fresh(s, e_ty, Hint::Equation);
        let at_a = (first, a.value, Some(e.value));
        let (with, binders) = between.binding(s, x, at_a, &bound, along)?;
        let ty = over.at(s, x, &with.to)?;
        let ty = s.quote_type(ty)?;
        let ty = pi_all(s, &binders, ty)?;
        Ok(lam_all(s, [a.var, e.var].into_iter(), ty))
    })?;
    // λ z̄ ε̄. car(F[s₁] ; v ; s̄' ; t̄'[z̄] ; ē'[ε̄])
    let base = s.scope(|s| {
        let (with, binders) = between.binding(s, x, (first, s1, None), &bound, rest)?;
        let inner = car(s, x, over, v, &with, rest)?;
        Ok(lam_all(s, binders.iter().map(|z| z.var), inner))
    })?;
    let spine = (bound.iter().map(|&k| between.to[k])).chain(bound.iter().map(|&k| eq(k)));
    let spine = quote_all(s, spine)?;
    let (ty, a, b) = (s.quote_type(i1)?, s.quote(s1)?, s.quote(t1)?);
    let q = s.quote(eq(first))?;
    let j = s.j(JForm::J, i1_level, motive_level, ty, a, motive, base, b, q);
    Ok(apply(s, j, spine))
}

/// 5.1's `q̄ : s̄ ≃ t̄`: a new binder for each index of X's declaration, in its order. `from` is the target's
/// side (the motive's ȳ; in a case, ū), `to` the scrutinee's (ē). The binders live in the scope in
/// which this is called.
pub fn equations<S: Sem>(
    s: &mut S,
    x: &Family<S::T>,
    from: &[V<S>],
    to: &[V<S>],
) -> Ask<Vec<Put<S::T>>> {
    let (to, eqs) = (to.to_vec(), vec![None; from.len()]);
    let (mut between, all) = (Between { from, to, eqs }, Vec::from_iter(0..from.len()));
    (all.iter().map(|&k| between.equation(s, x, k, &all))).collect()
}

/// x̂ (5.1): `v : X ps s̄` carried forward along the equations, of type `X ps t̄`, as a value: it is put for x
/// in types and in the goal, and is emitted only by their read-back. With no index it is v.
pub fn carried<S: Sem>(
    s: &mut S,
    x: &Family<S::T>,
    v: V<S>,
    from: &[V<S>],
    to: &[V<S>],
    eqs: &[V<S>],
) -> Ask<V<S>> {
    if from.is_empty() {
        return Ok(v);
    }
    let (to, eqs) = (to.to_vec(), eqs.iter().copied().map(Some).collect());
    let tm = s.quote(v)?;
    let all = Vec::from_iter(0..from.len());
    let tm = car(s, x, Over::Whole, tm, &Between { from, to, eqs }, &all)?;
    s.eval(&tm)
}
