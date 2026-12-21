// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms of conflict and injectivity at an indexed family (7.3). They are made of eliminators and J where a step wants them, over the family's declared parameters.

use std::rc::Rc;

use crate::deriv::{DataHead, Invertible};
use crate::judge;
use crate::sem::{
    Ask, At, AtAFamily, Bound, ConDecl, Declared, ElimHead, Hint, JForm, Lv, Place, Sem, SortOf,
    Tele, TeleOf, Tm, TypeHead, Types, V,
};

use super::{apply, lam_all, over_the_fields, pi_all, quote_all};

/// The level of `Type a`.
fn above<S: Sem>(s: &mut S, a: Lv<S>) -> Ask<Lv<S>> {
    let universe = s.universe(a);
    let universe = s.eval(&universe)?;
    level(s, universe, a)
}

/// ℓ, where `ty : Type ℓ`. No field and no universe is a pretype; were one, the kernel would refuse the term that is made with `or`.
fn level<S: Sem>(s: &mut S, ty: V<S>, or: Lv<S>) -> Ask<Lv<S>> {
    Ok(match s.sort(ty)? {
        SortOf::Kan(level) => level,
        SortOf::Pretype => or,
    })
}

/// A data type at levels and parameters.
struct Sorted<T: Types> {
    sort: T::Sort,
    levels: Vec<T::Lv>,
    ps: Vec<T::V>,
    declared: Rc<Declared<T>>,
}

impl<T: Types> Sorted<T> {
    fn index_type<S: Sem<T = T>>(&self, s: &mut S, earlier: &[T::V]) -> Ask<T::V> {
        let of = TeleOf::Indices {
            sort: self.sort,
            levels: self.levels.clone(),
            ps: self.ps.clone(),
        };
        let len = self.declared.indices;
        s.tele_type(&Tele { of, len }, earlier)
    }

    /// ī and `t : Y ps ī`, made in the scope in which this is called.
    fn indices_and_element<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Vec<Bound<T>>> {
        let (mut made, mut values) = (Vec::new(), Vec::new());
        for k in 0..self.declared.indices {
            let ty = self.index_type(s, &values)?;
            made.push(Bound::fresh(s, ty, Hint::Index(self.sort, k)));
            values.push(made[k].value);
        }
        let ty = s.data_type(self.sort, &self.levels, &self.ps, &values);
        made.push(Bound::fresh(s, ty, Hint::Nothing));
        Ok(made)
    }

    /// The eliminator at `motive`, a λ over ī and t into `Type motive_level`; `case` gives what each method has beneath its fields, from those and the indices of its target.
    fn elim<S: Sem<T = T>>(
        &self,
        s: &mut S,
        (motive, motive_level): (T::Tm, T::Lv),
        of: &[Bound<T>],
        case: &mut dyn FnMut(&mut S, &ConDecl<T>, &[Bound<T>], &[T::V]) -> Ask<T::Tm>,
    ) -> Ask<T::Tm> {
        let mut methods = Vec::new();
        for c in &self.declared.cons {
            methods.push(s.scope(|s| {
                let tele = s.con_tele(c.con, &self.levels, &self.ps)?;
                let (mut fields, mut values, mut hypotheses) = (Vec::new(), Vec::new(), Vec::new());
                for (k, field) in c.fields.iter().enumerate() {
                    let ty = s.tele_type(&tele.fields, &values)?;
                    let z = Bound::fresh(s, ty, Hint::Field(c.con, k));
                    // (no method names a hypothesis, so its binder's type is never read)
                    if field.recursive.is_some() {
                        hypotheses.push((k, s.fresh(ty, Hint::Hypothesis(z.var)).0));
                    }
                    fields.push(z);
                    values.push(z.value);
                }
                let target = s.con_target(&tele, &values)?;
                let target: Vec<T::V> = target.iter().map(|u| u.value).collect();
                let body = case(s, c, &fields, &target)?;
                let (fields, hypotheses) = (fields.iter().map(|z| z.var), hypotheses.into_iter());
                Ok(over_the_fields(s, fields, hypotheses, body))
            })?);
        }
        let head = ElimHead {
            sort: self.sort,
            levels: self.levels.clone(),
            motive_level,
            ps: quote_all(s, self.ps.iter().copied())?,
            motive,
            siblings: Vec::new(),
        };
        let mut of: Vec<T::Tm> = of.iter().map(|x| s.var(x.var)).collect();
        let element = of.pop().expect("ī and t");
        Ok(s.elim(&head, methods, of, element))
    }

    /// The value of `place`, if it is `cⁿ z` for an n over 1 and Y has those two constructors alone: c over Y itself, and z with no field.
    fn numeral<S: Sem<T = T>>(&self, s: &mut S, mut place: &Place<T>) -> Option<T::V> {
        let over_itself = |c: &&ConDecl<T>| matches!(&c.fields[..], [one] if one.recursive.is_some_and(|r| r.binders == 0));
        let (cons, mut layers) = (&self.declared.cons, 0);
        let c = cons.iter().find(over_itself)?.con;
        if cons.len() != 2 || self.declared.mutual() {
            return None;
        }
        let z = loop {
            match place {
                Place::Con(con, parts) if *con == c => (place, layers) = (&parts[0], layers + 1),
                Place::Con(z, parts) if parts.is_empty() && layers > 1 => break *z,
                _ => return None,
            }
        };
        let z = s.con(z, &self.levels, &self.ps, &[]);
        Some((0..layers).fold(z, |n, _| s.con(c, &self.levels, &self.ps, &[n])))
    }

    /// `by n : (M : Y → Type κ) → M n → ((k : Y) → M k) → (i : Y) → M i`, at such a Y: its second argument where i is n, and its third at i elsewhere. It recurses on n, which stands in the term once.
    fn by_a_numeral<S: Sem<T = T>>(
        &self,
        s: &mut S,
        ty: T::V,
        n: T::V,
        kappa: T::Lv,
    ) -> Ask<T::Tm> {
        let (above_kappa, own) = (above(s, kappa)?, level(s, ty, kappa)?);
        let (y, n) = (s.quote_type(ty)?, s.quote(n)?);
        // (no value is made over these binders, so their types are never read)
        let fresh = |s: &mut S| s.fresh(ty, Hint::Nothing).0;
        let at = |s: &mut S, f: T::Var, x: T::Tm| {
            let f = s.var(f);
            s.app(f, vec![x])
        };
        let elim = |s: &mut S, motive, motive_level, methods, element| -> Ask<T::Tm> {
            let head = ElimHead {
                sort: self.sort,
                levels: self.levels.clone(),
                motive_level,
                ps: quote_all(s, self.ps.iter().copied())?,
                motive,
                siblings: Vec::new(),
            };
            Ok(s.elim(&head, methods, Vec::new(), element))
        };
        s.scope(|s| {
            let [m, ih, family, there, other, i, j, blank, k] = [(); 9].map(|_| fresh(s));
            let at_all = |s: &mut S, x| {
                let x_tm = s.var(x);
                let body = at(s, family, x_tm);
                (s.lam(x, body.clone()), s.pi(x, y.clone(), body))
            };
            let ((inner_motive, result), (_, others)) = (at_all(s, i), at_all(s, k));
            let (m_tm, universe) = (s.var(m), s.universe(kappa));
            let (at_m, families) = (at(s, family, m_tm), s.pi(k, y.clone(), universe));
            let motive = [(other, others), (there, at_m), (family, families)]
                .into_iter()
                .fold(result, |cod, (x, dom)| s.pi(x, dom, cod));
            let motive = s.lam(m, motive);
            let mut methods = Vec::new();
            for of_n in &self.declared.cons {
                let mut cases = Vec::new();
                for of_i in &self.declared.cons {
                    let over = |s: &mut S, x| {
                        let fields = of_i.fields.iter().map(|_| s.var(x)).collect();
                        s.con_tm(of_i.con, &[], Vec::new(), fields)
                    };
                    let body = match (of_n.con == of_i.con, of_i.fields.is_empty()) {
                        (true, true) => s.var(there),
                        (true, false) => {
                            let [family, other] = [family, other].map(|f| {
                                let c_k = over(s, k);
                                let body = at(s, f, c_k);
                                s.lam(k, body)
                            });
                            let (ih, there, j) = (s.var(ih), s.var(there), s.var(j));
                            s.app(ih, vec![family, there, other, j])
                        }
                        (false, _) => {
                            let whole = over(s, j);
                            at(s, other, whole)
                        }
                    };
                    let bound = of_i.fields.iter().flat_map(|_| [j, blank]);
                    cases.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
                }
                let i_tm = s.var(i);
                let body = elim(s, inner_motive.clone(), kappa, cases, i_tm)?;
                let bound =
                    (of_n.fields.iter().flat_map(|_| [m, ih])).chain([family, there, other, i]);
                methods.push(lam_all(s, bound.collect::<Vec<_>>().into_iter(), body));
            }
            let motive_level = s.lv_join(own, above_kappa);
            elim(s, motive, motive_level, methods, n)
        })
    }
}

/// `make`'s term and type, over the family's declared parameters: made once, and applied to `ps`.
fn over_the_parameters<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    (which, kappa): (AtAFamily<S::T>, Lv<S>),
    ps: &[V<S>],
    at: At<S>,
    make: impl FnOnce(&mut S, &Sorted<S::T>) -> Ask<(Tm<S>, Tm<S>)>,
) -> Ask<Tm<S>> {
    let mut levels = data.levels.clone();
    levels.push(kappa);
    let made = s.made_once(which, &levels, |s| {
        let declared = s.declared(data.sort, at)?;
        let (term, ty) = s.scope(|s| {
            let (sort, levels) = (data.sort, data.levels.clone());
            let of = TeleOf::Parameters { sort, levels };
            let tele = Tele { of, len: ps.len() };
            let (mut bound, mut values) = (Vec::new(), Vec::new());
            for _ in ps {
                let ty = s.tele_type(&tele, &values)?;
                let p = Bound::fresh(s, ty, Hint::Nothing);
                bound.push(p);
                values.push(p.value);
            }
            let y = Sorted {
                sort,
                levels: data.levels.clone(),
                ps: values,
                declared,
            };
            let (term, ty) = make(s, &y)?;
            let term = lam_all(s, bound.iter().map(|p| p.var), term);
            Ok((term, pi_all(s, &bound, ty)?))
        })?;
        let named = s.shared(term, ty.clone())?;
        Ok(s.ascribe(ty, named))
    })?;
    let ps = quote_all(s, ps.iter().copied())?;
    Ok(apply(s, made, ps))
}

/// `Is_c ps : (R : Type κ) (ī) (t : Y ps ī) → Type κ`: R at c, and `R → R` at every other constructor.
pub(super) fn is<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: crate::sem::Con<S>,
    kappa: Lv<S>,
    at: At<S>,
) -> Ask<Tm<S>> {
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    over_the_parameters(s, data, (AtAFamily::Is(c), kappa), &ps, at, |s, y| {
        let universe = s.universe(kappa);
        let r_ty = s.eval(&universe)?;
        let r = Bound::fresh(s, r_ty, Hint::Nothing);
        let of = y.indices_and_element(s)?;
        let motive = lam_all(s, of.iter().map(|x| x.var), universe.clone());
        let motive = (motive, above(s, kappa)?);
        let body = y.elim(s, motive, &of, &mut |s, d, _, _| {
            let r_tm = s.var(r.var);
            if d.con == c {
                return Ok(r_tm);
            }
            let blank = Bound::fresh(s, r.value, Hint::Nothing);
            Ok(s.pi(blank.var, r_tm.clone(), r_tm))
        })?;
        let all: Vec<Bound<S::T>> = [r].into_iter().chain(of).collect();
        let term = lam_all(s, all.iter().map(|x| x.var), body);
        Ok((term, pi_all(s, &all, universe)?))
    })
}

/// c at values for its forced fields: the type Σ of its free ones, and c as a function of Σ.
struct AtTheForced<T: Types> {
    con: T::Con,
    /// by position: a forced field's value
    forced: Vec<Option<T::Tm>>,
    /// Σ as a term and as a value, and its level; none where no field is free
    sigma: Option<(T::Tm, T::V, T::Lv)>,
}

impl<T: Types> AtTheForced<T> {
    fn new<S: Sem<T = T>>(
        s: &mut S,
        data: &DataHead<T>,
        ps: &[T::V],
        con: T::Con,
        forced: &[Option<T::V>],
    ) -> Ask<AtTheForced<T>> {
        let tele = s.con_tele(con, &data.levels, ps)?;
        let sigma = s.scope(|s| {
            let (mut parts, mut values) = (Vec::new(), Vec::new());
            for value in forced {
                values.push(match value {
                    Some(value) => *value,
                    None => {
                        let ty = s.tele_type(&tele.fields, &values)?;
                        let x = Bound::fresh(s, ty, Hint::Field(con, values.len()));
                        parts.push((x.var, s.quote_type(ty)?));
                        x.value
                    }
                });
            }
            Ok(match parts.len() {
                0 | 1 => parts.pop().map(|one| one.1),
                _ => Some(s.sigma(parts)),
            })
        })?;
        let sigma = match sigma {
            Some(tm) => {
                let value = s.eval(&tm)?;
                Some((tm, value, level(s, value, data.level)?))
            }
            None => None,
        };
        let mut quoted = Vec::new();
        for value in forced {
            quoted.push(value.map(|value| s.quote(value)).transpose()?);
        }
        Ok(AtTheForced {
            con,
            forced: quoted,
            sigma,
        })
    }

    /// `c f̄ a.0 a.1 …`
    fn con<S: Sem<T = T>>(&self, s: &mut S, a: Option<&T::Tm>) -> T::Tm {
        let (free, mut nth) = (self.forced.iter().filter(|f| f.is_none()).count(), 0);
        let fields = (self.forced.iter())
            .map(|forced| match (forced, a) {
                (Some(value), _) => value.clone(),
                (None, Some(a)) if free == 1 => a.clone(),
                (None, a) => {
                    nth += 1;
                    s.proj_nth(a.expect("a field is free").clone(), nth - 1)
                }
            })
            .collect();
        s.con_tm(self.con, &[], Vec::new(), fields)
    }

    /// The free ones among `fields`, as one element of Σ.
    fn free<S: Sem<T = T>>(&self, s: &mut S, fields: &[T::V]) -> Ask<Option<T::Tm>> {
        let free = (self.forced.iter().zip(fields)).filter(|(forced, _)| forced.is_none());
        let mut free = quote_all(s, free.map(|(_, value)| *value))?;
        Ok(match free.len() {
            0 | 1 => free.pop(),
            _ => Some(s.tuple_tm(free)),
        })
    }

    /// `ap (c f̄) q : Id T (c f̄ a) (c f̄ b)`, of `q : Id Σ a b`.
    fn ap<S: Sem<T = T>>(
        &self,
        s: &mut S,
        (ty, ty_level): (&T::Tm, T::Lv),
        [a, b, q]: [T::Tm; 3],
    ) -> Ask<T::Tm> {
        let (sigma, value, sigma_level) = self.sigma.clone().expect("a field is free");
        let motive = s.scope(|s| {
            let y = Bound::fresh(s, value, Hint::Nothing);
            let blank = Bound::fresh(s, value, Hint::Equation);
            let y_tm = s.var(y.var);
            let (at_a, at_y) = (self.con(s, Some(&a)), self.con(s, Some(&y_tm)));
            let body = s.id(ty_level, ty.clone(), at_a, at_y);
            lam_all(s, [y.var, blank.var].into_iter(), body)
        });
        let refl = s.refl();
        let (j, levels) = (JForm::J, (sigma_level, ty_level));
        Ok(s.j(j, levels.0, levels.1, sigma, a, motive, refl, b, q))
    }
}

fn forced_among<T: Types>(c: &Invertible<T>, fields: &[T::V]) -> Vec<Option<T::V>> {
    (fields.iter().enumerate())
        .map(|(k, value)| (!c.free.contains(&k)).then_some(*value))
        .collect()
}

/// Σ with its level, and the free fields of the target's side and of the scrutinee's as elements of it; none where no field is free.
pub fn the_free_fields<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: &Invertible<S::T>,
    [target, scrutinee]: [&[V<S>]; 2],
) -> Ask<Option<(V<S>, Lv<S>, [V<S>; 2])>> {
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let at = AtTheForced::new(s, data, &ps, c.con, &forced_among(c, target))?;
    let Some((_, sigma, level)) = at.sigma.clone() else {
        return Ok(None);
    };
    let mut side = |fields: &[V<S>]| {
        let free = at.free(s, fields)?.expect("a field is free");
        s.eval(&free)
    };
    Ok(Some((sigma, level, [side(target)?, side(scrutinee)?])))
}

/// What stands for q once the step is taken: `ap (c f̄) q'`, or `refl` where no field is free.
pub fn ap_at_the_forced<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: &Invertible<S::T>,
    ty: V<S>,
    [target, scrutinee]: [&[V<S>]; 2],
    part: Option<Tm<S>>,
) -> Ask<Tm<S>> {
    let Some(q) = part else {
        return Ok(s.refl());
    };
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let at = AtTheForced::new(s, data, &ps, c.con, &forced_among(c, target))?;
    let a = at.free(s, target)?.expect("a field is free");
    let b = at.free(s, scrutinee)?.expect("a field is free");
    let ty = s.quote_type(ty)?;
    at.ap(s, (&ty, data.level), [a, b, q])
}

/// How far c's pattern has been gone through.
struct Along<'p, T: Types> {
    indices: Vec<T::V>,
    /// the constructors of the pattern that are being gone through, the innermost last
    open: Vec<Open<'p, T>>,
    forced: Vec<Option<T::V>>,
}

struct Open<'p, T: Types> {
    con: T::Con,
    of: Rc<Sorted<T>>,
    parts: &'p [Place<T>],
    done: Vec<T::V>,
}

impl<T: Types> Clone for Along<'_, T> {
    fn clone(&self) -> Self {
        let open = self.open.iter().map(|open| Open {
            con: open.con,
            of: open.of.clone(),
            parts: open.parts,
            done: open.done.clone(),
        });
        Along {
            indices: self.indices.clone(),
            open: open.collect(),
            forced: self.forced.clone(),
        }
    }
}

/// A function of ī and t by cases on ī, along c's pattern.
struct ByThePattern<'p, S: Sem> {
    y: &'p Sorted<S::T>,
    pattern: &'p [Place<S::T>],
    /// the type of its value, and that type's level
    into: Tm<S>,
    level: Lv<S>,
    /// its value where ī is the pattern, at the forced fields, and t with its type
    there: &'p dyn Fn(&mut S, &[Option<V<S>>], Bound<S::T>) -> Ask<Tm<S>>,
    elsewhere: Tm<S>,
    at: At<S>,
}

/// What is made of the places that are left, their patterns not looked at.
#[derive(Clone, Copy)]
enum Left {
    TheirType,
    Elsewhere,
}

impl<'p, S: Sem> ByThePattern<'p, S> {
    /// The next place, with its type.
    fn next(&self, s: &mut S, along: &Along<'p, S::T>) -> Ask<Option<(&'p Place<S::T>, V<S>)>> {
        Ok(match along.open.last() {
            Some(open) => {
                let tele = s.con_tele(open.con, &open.of.levels, &open.of.ps)?;
                let ty = s.tele_type(&tele.fields, &open.done)?;
                Some((&open.parts[open.done.len()], ty))
            }
            None => match self.pattern.get(along.indices.len()) {
                Some(place) => Some((place, self.y.index_type(s, &along.indices)?)),
                None => None,
            },
        })
    }

    /// With `value` at the next place.
    fn with(&self, s: &mut S, along: &Along<'p, S::T>, mut value: V<S>) -> Along<'p, S::T> {
        let mut along = along.clone();
        while let Some(open) = along.open.last_mut() {
            open.done.push(value);
            if open.done.len() < open.parts.len() {
                return along;
            }
            value = s.con(open.con, &open.of.levels, &open.of.ps, &open.done);
            along.open.pop();
        }
        along.indices.push(value);
        along
    }

    fn element(&self, s: &mut S, along: &Along<'p, S::T>) -> Bound<S::T> {
        let ty = s.data_type(self.y.sort, &self.y.levels, &self.y.ps, &along.indices);
        Bound::fresh(s, ty, Hint::Nothing)
    }

    fn left(&self, s: &mut S, along: &Along<'p, S::T>, what: Left) -> Ask<Tm<S>> {
        s.scope(|s| {
            let (mut along, mut bound) = (along.clone(), Vec::new());
            while let Some((_, ty)) = self.next(s, &along)? {
                let x = Bound::fresh(s, ty, Hint::Nothing);
                along = self.with(s, &along, x.value);
                bound.push(x);
            }
            let t = self.element(s, &along);
            bound.push(t);
            match what {
                Left::TheirType => pi_all(s, &bound, self.into.clone()),
                Left::Elsewhere => {
                    let bound = bound.iter().map(|x| x.var);
                    Ok(lam_all(s, bound, self.elsewhere.clone()))
                }
            }
        })
    }

    /// A function of the places that are left. `given` are variables that stand at the first of them.
    fn from(&self, s: &mut S, along: &Along<'p, S::T>, given: &[Bound<S::T>]) -> Ask<Tm<S>> {
        // It goes as deep as the pattern has places.
        s.probe_stack();
        let Some((place, ty)) = self.next(s, along)? else {
            return s.scope(|s| {
                let t = self.element(s, along);
                let there = (self.there)(s, &along.forced, t)?;
                Ok(s.lam(t.var, there))
            });
        };
        let Some((x, later)) = given.split_first() else {
            return s.scope(|s| {
                let x = Bound::fresh(s, ty, Hint::Nothing);
                let body = self.from(s, along, &[x])?;
                Ok(s.lam(x.var, body))
            });
        };
        let Place::Con(con, parts) = place else {
            let mut along = self.with(s, along, x.value);
            if let Place::Field(k, _) = place {
                along.forced[*k] = Some(x.value);
            }
            return self.from(s, &along, later);
        };
        let (
            TypeHead::Data {
                sort, levels, ps, ..
            },
            _,
        ) = judge::type_head_or_none(s, ty)?
        else {
            unreachable!("a constructor stands at its own data type")
        };
        let of = Rc::new(Sorted {
            sort,
            levels,
            ps: ps.iter().map(|p| p.value).collect(),
            declared: s.declared(sort, self.at)?,
        });
        let at_any_value = |s: &mut S, what| {
            s.scope(|s| {
                let x = Bound::fresh(s, ty, Hint::Nothing);
                let with = self.with(s, along, x.value);
                let left = self.left(s, &with, what)?;
                Ok(s.lam(x.var, left))
            })
        };
        let motive = at_any_value(s, Left::TheirType)?;
        let later = later.iter().map(|z| s.var(z.var)).collect();
        if let Some(n) = of.numeral(s, place) {
            let with = self.with(s, along, n);
            let there = self.from(s, &with, &[])?;
            let elsewhere = at_any_value(s, Left::Elsewhere)?;
            let by = of.by_a_numeral(s, ty, n, self.level)?;
            let x = s.var(x.var);
            let cases = s.app(by, vec![motive, there, elsewhere, x]);
            return Ok(apply(s, cases, later));
        }
        let cases = of.elim(s, (motive, self.level), &[*x], &mut |s, d, fields, _| {
            if d.con == *con && !parts.is_empty() {
                let mut along = along.clone();
                along.open.push(Open {
                    con: *con,
                    of: of.clone(),
                    parts,
                    done: Vec::new(),
                });
                return self.from(s, &along, fields);
            }
            let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
            let value = s.con(d.con, &of.levels, &of.ps, &values);
            let with = self.with(s, along, value);
            match d.con == *con {
                true => self.from(s, &with, &[]),
                false => self.left(s, &with, Left::Elsewhere),
            }
        })?;
        Ok(apply(s, cases, later))
    }

    /// The function, and its type.
    fn whole(&self, s: &mut S, fields: usize) -> Ask<(Tm<S>, Tm<S>)> {
        let along = Along {
            indices: Vec::new(),
            open: Vec::new(),
            forced: vec![None; fields],
        };
        let term = self.from(s, &along, &[])?;
        Ok((term, self.left(s, &along, Left::TheirType)?))
    }
}

/// a and `e : Id T (c f̄ a) t`, made in the scope in which this is called; and a as a term.
fn base_and_equation<S: Sem>(
    s: &mut S,
    c: &AtTheForced<S::T>,
    (ty, level): (V<S>, Lv<S>),
    t: V<S>,
) -> Ask<(Vec<Bound<S::T>>, Option<Tm<S>>)> {
    let a = (c.sigma.as_ref()).map(|sigma| Bound::fresh(s, sigma.1, Hint::Nothing));
    let a_tm = a.map(|a| s.var(a.var));
    let base = c.con(s, a_tm.as_ref());
    let base = s.eval(&base)?;
    let e_ty = s.id_type(level, ty, base, t);
    let e = Bound::fresh(s, e_ty, Hint::Equation);
    Ok((a.into_iter().chain([e]).collect(), a_tm))
}

/// `Code_c ps : (ī) (t : Y ps ī) → (At_c ps ī t).0`. With L = ℓ_Y ⊔ (κ + 1):
/// `At_c ps ī t` is a type with an element of it: `(a : Σ) → Id T (c f̄ a) t → Type L` where ī is c's pattern at f̄, and `Unit` elsewhere. `Code_c` goes into that type; it is that element
/// at another constructor, and `Code_c ps ī (c f̄ b) a e` is `(P : Id T (c f̄ a) (c f̄ b) → Type κ) → ((q : Id Σ a b) → P (ap (c f̄) q)) → P e`. Beside it comes L.
fn code<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: &Invertible<S::T>,
    kappa: Lv<S>,
    at: At<S>,
) -> Ask<(Tm<S>, Lv<S>)> {
    let above_kappa = above(s, kappa)?;
    let big = s.lv_join(data.level, above_kappa);
    let bigger = above(s, big)?;
    let fields = c.fields;
    let at_c = |s: &mut S, ps: &[V<S>]| {
        over_the_parameters(s, data, (AtAFamily::At(c.con), kappa), ps, at, |s, y| {
            let universe = s.universe(bigger);
            let of_types = s.eval(&universe)?;
            let into = s.scope(|s| {
                let [ty, element] = [(); 2].map(|_| s.fresh(of_types, Hint::Nothing).0);
                let ty_tm = s.var(ty);
                s.sigma(vec![(ty, universe), (element, ty_tm)])
            });
            let elsewhere = vec![s.unit(bigger), s.tuple_tm(Vec::new())];
            let by = ByThePattern {
                y,
                pattern: &c.pattern,
                into,
                level: above(s, bigger)?,
                there: &|s: &mut S, forced, t: Bound<S::T>| {
                    let c = AtTheForced::new(s, data, &y.ps, c.con, forced)?;
                    let (bound, _) = base_and_equation(s, &c, (t.ty, data.level), t.value)?;
                    let (universe, unit) = (s.universe(big), s.unit(big));
                    let ty = pi_all(s, &bound, universe)?;
                    let element = lam_all(s, bound.iter().map(|x| x.var), unit);
                    Ok(s.tuple_tm(vec![ty, element]))
                },
                elsewhere: s.tuple_tm(elsewhere),
                at,
            };
            by.whole(s, fields)
        })
    };
    let at_c_of = |s: &mut S, ps: &[V<S>], of: Vec<V<S>>, part: usize| {
        let head = at_c(s, ps)?;
        let args = quote_all(s, of)?;
        let whole = apply(s, head, args);
        Ok(s.proj_nth(whole, part))
    };
    let ps: Vec<V<S>> = data.ps.iter().map(|p| p.value).collect();
    let code = over_the_parameters(s, data, (AtAFamily::Code(c.con), kappa), &ps, at, |s, y| {
        let of = y.indices_and_element(s)?;
        let into = at_c_of(s, &y.ps, of.iter().map(|x| x.value).collect(), 0)?;
        let motive = lam_all(s, of.iter().map(|x| x.var), into.clone());
        let body = y.elim(s, (motive, bigger), &of, &mut |s, d, fields, target| {
            let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
            let whole = s.con(d.con, &y.levels, &y.ps, &values);
            if d.con != c.con {
                return at_c_of(s, &y.ps, [target, &[whole]].concat(), 1);
            }
            let ty = s.data_type(y.sort, &y.levels, &y.ps, target);
            let c = AtTheForced::new(s, data, &y.ps, c.con, &forced_among(c, &values))?;
            let (bound, a) = base_and_equation(s, &c, (ty, data.level), whole)?;
            let e = *bound.last().expect("a and e");
            let universe = s.universe(kappa);
            let p_ty = pi_all(s, &[e], universe)?;
            let p_value = s.eval(&p_ty)?;
            let p = Bound::fresh(s, p_value, Hint::Nothing);
            let p_tm = s.var(p.var);
            let k_ty = match (a, c.free(s, &values)?, &c.sigma) {
                (Some(a), Some(b), Some(sigma)) => {
                    let q_ty = s.id(sigma.2, sigma.0.clone(), a.clone(), b.clone());
                    let q = s.fresh(sigma.1, Hint::Equation).0;
                    let (ty, q_tm) = (s.quote_type(ty)?, s.var(q));
                    let ap = c.ap(s, (&ty, data.level), [a, b, q_tm])?;
                    let at_ap = s.app(p_tm.clone(), vec![ap]);
                    s.pi(q, q_ty, at_ap)
                }
                _ => {
                    let refl = s.refl();
                    s.app(p_tm.clone(), vec![refl])
                }
            };
            let (k, e_tm) = (s.fresh(ty, Hint::Nothing).0, s.var(e.var));
            let at_e = s.app(p_tm, vec![e_tm]);
            let continued = s.pi(k, k_ty, at_e);
            let says = s.pi(p.var, p_ty, continued);
            Ok(lam_all(s, bound.iter().map(|x| x.var), says))
        })?;
        let term = lam_all(s, of.iter().map(|x| x.var), body);
        Ok((term, pi_all(s, &of, into)?))
    })?;
    Ok((code, big))
}

/// `J T v (λ y e. Code_c ps ī y a e) (λ P k. k refl) u q`, with a the free fields of `v = c f̄ a`: a function of P and of the continuation. Where no field is free the base is `λ P k. k`.
pub(super) fn inverted<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    c: &Invertible<S::T>,
    q: &crate::state::EquationAt<S::T>,
    target: &[V<S>],
    kappa: Lv<S>,
    at: At<S>,
) -> Ask<Tm<S>> {
    let (code, big) = code(s, data, c, kappa, at)?;
    let e = &q.equation;
    let free = c.free.iter().map(|k| target[*k]);
    let mut a = quote_all(s, free)?;
    if a.len() > 1 {
        a = vec![s.tuple_tm(a)];
    }
    let motive = s.scope(|s| {
        let y = Bound::fresh(s, e.ty, Hint::Nothing);
        let e_ty = s.id_type(e.level, e.ty, e.target.value, y.value);
        let along = Bound::fresh(s, e_ty, Hint::Equation);
        let mut args = quote_all(s, c.indices.iter().copied())?;
        args.push(s.var(y.var));
        args.extend(a);
        args.push(s.var(along.var));
        let body = apply(s, code, args);
        Ok(lam_all(s, [y.var, along.var].into_iter(), body))
    })?;
    let base = s.scope(|s| {
        let [p, k] = [(); 2].map(|_| s.fresh(e.ty, Hint::Nothing).0);
        let (k_tm, refl) = (s.var(k), s.refl());
        let body = match c.free.is_empty() {
            true => k_tm,
            false => s.app(k_tm, vec![refl]),
        };
        lam_all(s, [p, k].into_iter(), body)
    });
    let ty = s.quote_type(e.ty)?;
    let (v, u) = (s.quote(e.target.value)?, s.quote(e.scrutinee.value)?);
    let q = s.var(q.q.var);
    Ok(s.j(JForm::J, e.level, big, ty, v, motive, base, u, q))
}
