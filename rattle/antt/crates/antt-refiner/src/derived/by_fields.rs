// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plain data type is a set, and has decidable equality, if its fields do.

use super::Gen;
use super::text::*;
use crate::Res;
use antt_tree::rows::Derived;
use antt_values::globals::Field;
use antt_values::{ConId, DataId, Level, Node};
use std::rc::Rc;

/// The code of a constructor: its type, and that of its external fields with the family of the others over it.
#[derive(Clone, Copy)]
struct Leaf {
    code: V,
    pair: Option<(V, V, Level, V)>,
}

/// The codes of some constructors, as a balanced sum.
enum Sum {
    One(usize, Leaf),
    Two(V, Box<[Sum; 2]>),
}

impl Sum {
    fn code(&self) -> E {
        match self {
            Sum::One(_, Leaf { code, .. }) | Sum::Two(code, _) => var(*code),
        }
    }

    /// The first of its constructors, which stand in order.
    fn first(&self) -> usize {
        match self {
            Sum::One(it, _) => *it,
            Sum::Two(_, both) => both[0].first(),
        }
    }
}

struct Words {
    or: DataId,
    sets: bool,
    /// the premises, by constructor
    given: Vec<(usize, V, Level)>,
    lets: Vec<(V, E, E)>,
}

fn one_or(mut all: Vec<E>, many: impl FnOnce(Vec<E>) -> E) -> E {
    if all.len() == 1 {
        all.remove(0)
    } else {
        many(all)
    }
}

impl Gen<'_, '_, '_> {
    fn lemma(&mut self, w: &Words, [set, discrete]: [&str; 2], levels: &[Level]) -> E {
        let name = format!("Prim.{}", if w.sets { set } else { discrete });
        self.def(self.el.looks.built_in(&name).expect("a lemma"), levels)
    }

    fn places(&self, c: usize, external: bool) -> Vec<usize> {
        let all = self.data.cons[c].fields.iter().enumerate();
        all.filter(|it| matches!(it.1, Field::Ext(_)) == external)
            .map(|it| it.0)
            .collect()
    }

    /// The fields, where the external ones are parts of `e` and the others of `r`.
    fn taken_apart(&self, c: usize, e: &E, r: &E) -> Vec<E> {
        let (external, mut next) = (self.places(c, true).len(), [0, 0]);
        let each = |f: &Field| {
            let k = usize::from(matches!(f, Field::Rec { .. }));
            next[k] += 1;
            if k == 0 && external == 1 {
                e.clone()
            } else {
                proj([e, r][k], next[k] - 1)
            }
        };
        self.data.cons[c].fields.iter().map(each).collect()
    }

    fn external_type(&mut self, c: usize) -> E {
        let xs = self.field_vars(c);
        let all = self.field_tele(c, &xs);
        let mut tele = Tele::from_iter(self.places(c, true).into_iter().map(|k| all[k].clone()));
        if tele.len() == 1 {
            tele.remove(0).1
        } else {
            Rc::new(X::Times(tele))
        }
    }

    fn named(&mut self, w: &mut Words, ty: E, value: E) -> V {
        let x = self.v("x");
        w.lets.push((x, ty, value));
        x
    }

    fn sum(&mut self, w: &mut Words, cons: &[usize]) -> Sum {
        self.el.m.meter.probe();
        let (l, types) = (self.data.universe, self.universe(self.data.universe));
        let &[c] = cons else {
            let (left, right) = cons.split_at(cons.len() / 2);
            let (both, levels) = (
                [self.sum(w, left), self.sum(w, right)],
                self.el.m.levels(&[l]),
            );
            let or = closed(self.el.m.reference(Node::Data(w.or, 0, levels)));
            let code = self.named(w, types, app(&or, both.iter().map(Sum::code)));
            return Sum::Two(code, Box::new(both));
        };
        let e = self.v("e");
        let env = self.env(c, &self.taken_apart(c, &var(e), &var(e)));
        let rest = Tele::from_iter(
            self.places(c, false)
                .into_iter()
                .map(|k| (self.v("_"), self.field_type(c, k, &env))),
        );
        let rest = if rest.is_empty() {
            self.unit(l)
        } else {
            Rc::new(X::Times(rest))
        };
        let Some(&(_, premise, level)) = w.given.iter().find(|it| it.0 == c) else {
            return Sum::One(
                c,
                Leaf {
                    code: self.named(w, types, rest),
                    pair: None,
                },
            );
        };
        let (ty, value) = (self.universe(level), self.external_type(c));
        let first = self.named(w, ty, value);
        let family = self.named(w, pis(&[(e, var(first))], types.clone()), lams(&[e], rest));
        let (x, y) = (self.v("x"), self.v("_"));
        let both = Rc::new(X::Times(vec![
            (x, var(first)),
            (y, app(&var(family), [var(x)])),
        ]));
        Sum::One(
            c,
            Leaf {
                code: self.named(w, types, both),
                pair: Some((first, family, level, premise)),
            },
        )
    }

    /// The code of `c x̄`; with the hypotheses, also that it stands alone.
    fn coded(
        &mut self,
        w: &Words,
        sum: &Sum,
        c: usize,
        xs: &[V],
        hyps: &[Option<V>],
    ) -> (E, Option<E>) {
        self.el.m.meter.probe();
        let l = self.data.universe;
        let leaf = match sum {
            Sum::One(_, leaf) => *leaf,
            Sum::Two(_, both) => {
                let side = usize::from(c >= both[1].first());
                let (inner, proof) = self.coded(w, &both[side], c, xs, hyps);
                let names = [
                    ["Derive.alone_left", "Derive.decides_left"],
                    ["Derive.alone_right", "Derive.decides_right"],
                ];
                let lemma = self.lemma(w, names[side], &[l]);
                let proof =
                    proof.map(|p| app(&lemma, [both[0].code(), both[1].code(), inner.clone(), p]));
                let con = ConId(self.el.m.data(w.or).first_con.0 + side as u32);
                return (Rc::new(X::Con(con, vec![inner])), proof);
            }
        };
        let [external, rest] = [true, false]
            .map(|it| Vec::from_iter(self.places(c, it).into_iter().map(|k| var(xs[k]))));
        let (external, rest) = (one_or(external, tuple), tuple(rest));
        let of_rest = leaf
            .pair
            .map_or(var(leaf.code), |it| app(&var(it.1), [external.clone()]));
        let proof = (hyps.len() == xs.len())
            .then(|| self.rest_alone(w, c, xs, hyps, of_rest.clone(), rest.clone()));
        let Some((first, family, level, premise)) = leaf.pair else {
            return (rest, proof);
        };
        let lemma = self.lemma(w, ["Derive.alone_pair", "Derive.decides_pair"], &[level, l]);
        let family = if w.sets { var(family) } else { of_rest };
        let proof = proof.map(|p| {
            app(
                &lemma,
                [
                    var(first),
                    family,
                    var(premise),
                    external.clone(),
                    rest.clone(),
                    p,
                ],
            )
        });
        (tuple([external, rest]), proof)
    }

    /// The tuple of the recursive fields stands alone, since each does.
    fn rest_alone(
        &mut self,
        w: &Words,
        c: usize,
        xs: &[V],
        hyps: &[Option<V>],
        ty: E,
        rest: E,
    ) -> E {
        let (env, places, l) = (
            self.env(c, &vars(xs)),
            self.places(c, false),
            self.data.universe,
        );
        let ([z, p, q, goal], [i, j, k]) =
            (["x"; 4].map(|x| self.v(x)), ["i"; 3].map(|x| self.v(x)));
        let (on, cube) = (
            |p: E, i| Rc::new(X::On(p, vec![var(i)])),
            |is: &[V], e| Rc::new(X::Cube(is.to_vec(), e)),
        );
        if w.sets {
            let each = |(n, &f): (usize, &usize)| {
                let doms = self.data.info().cons[c].recs[f]
                    .as_ref()
                    .map_or(0, |it| it.doms);
                let ws = Vec::from_iter((0..doms).map(|_| self.v("w")));
                let part = |r: E| app(&proj(&r, n), vars(&ws));
                let args = [
                    part(var(z)),
                    cube(&[k], part(on(var(p), k))),
                    cube(&[k], part(on(var(q), k))),
                ];
                let square = app(
                    &var(hyps[f].expect("a hypothesis")),
                    vars(&ws).into_iter().chain(args),
                );
                lams(&ws, on(on(square, i), j))
            };
            let parts = Vec::from_iter(places.iter().enumerate().map(each));
            return lams(&[z, p, q], cube(&[i], cube(&[j], tuple(parts))));
        }
        let paths = Vec::from_iter(places.iter().map(|_| self.v("x")));
        let decided = self.lemma(w, ["", "Derive.decided"], &[l]);
        let mut proof = app(
            &decided,
            [
                var(goal),
                cube(&[i], tuple(paths.iter().map(|&p| on(var(p), i)))),
            ],
        );
        for (n, &f) in places.iter().enumerate().rev() {
            let (then, there) = (
                self.lemma(w, ["", "Derive.and_then"], &[l, l]),
                proj(&var(z), n),
            );
            let path = Rc::new(X::Path(
                self.field_type(c, f, &env),
                var(xs[f]),
                there.clone(),
            ));
            let (asked, back) = (
                app(&var(hyps[f].expect("a hypothesis")), [there]),
                cube(&[i], proj(&on(var(p), i), n)),
            );
            proof = app(
                &then,
                [
                    path,
                    var(goal),
                    asked,
                    lams(&[paths[n]], proof),
                    lams(&[p], back),
                ],
            );
        }
        let shared = (goal, self.universe(l), Rc::new(X::Path(ty, rest, var(z))));
        lams(&[z], lets(&[shared], proof))
    }

    fn decoded(&mut self, w: &Words, sum: &Sum, y: &E) -> E {
        self.el.m.meter.probe();
        let (l, a) = (self.data.universe, self.v("a"));
        match sum {
            Sum::One(c, leaf) => {
                let [e, r] = if leaf.pair.is_some() {
                    [0, 1].map(|k| proj(&var(a), k))
                } else {
                    [var(a), var(a)]
                };
                lams(&[a], self.con(*c, self.taken_apart(*c, &e, &r)))
            }
            Sum::Two(_, both) => {
                let levels = self.el.m.levels(&[l, l]);
                let (elim, motive) = (
                    closed(self.el.m.elim_node(w.or, 0, levels)),
                    lams(&[self.v("_")], y.clone()),
                );
                let cases = [self.decoded(w, &both[0], y), self.decoded(w, &both[1], y)];
                app(
                    &elim,
                    [both[0].code(), both[1].code(), motive]
                        .into_iter()
                        .chain(cases),
                )
            }
        }
    }

    fn by(&mut self, s: u32, reached: &[u32], mut w: Words) -> Res<u32> {
        let (l, mut tele, mut coded) = (self.data.universe, Tele::new(), Vec::new());
        for c in (0..self.data.cons.len()).filter(|&c| reached.contains(&self.data.cons[c].sort)) {
            let levels = Vec::from_iter(
                self.places(c, true)
                    .into_iter()
                    .map(|k| self.fields[c][k].level),
            );
            if let Some(level) = levels.into_iter().reduce(|a, b| self.el.m.level_max(a, b)) {
                let (x, of) = (self.v("s"), self.lemma(&w, ["IsSet", "Discrete"], &[level]));
                tele.push((self.v("_"), app(&of, [self.external_type(c)])));
                w.given.push((c, x, level));
            }
        }
        let alone = self.lemma(&w, ["Derive.Alone", "Derive.Decides"], &[l]);
        for &t in reached
            .iter()
            .filter(|&&t| self.data.cons.iter().any(|c| c.sort == t))
        {
            let (cons, y, [x, u, i]) = (
                self.cons_of(t),
                self.sort(t, &[]),
                ["x", "x", "i"].map(|x| self.v(x)),
            );
            let sum = self.sum(&mut w, &cons);
            let to = self.elim_alone(t, l, lams(&[u], sum.code()), |g, c| {
                let (all, xs, _) = g.method(c, "_");
                lams(&all, g.coded(&w, &sum, c, &xs, &[None; 0]).0)
            });
            let to = var(self.named(&mut w, pis(&[(u, y.clone())], sum.code()), to));
            let from = self.decoded(&w, &sum, &y);
            let from = var(self.named(&mut w, pis(&[(u, sum.code())], y.clone()), from));
            let there = app(&to, [var(x)]);
            let round = Rc::new(X::Path(y.clone(), app(&from, [there.clone()]), var(x)));
            let back = self.elim_alone(t, l, lams(&[x], round), |g, c| {
                let (all, xs, _) = g.method(c, "_");
                lams(&all, Rc::new(X::Cube(vec![i], g.con(c, vars(&xs)))))
            });
            let lemma = self.lemma(&w, ["Derive.alone_retract", "Derive.decides_retract"], &[l]);
            let ty = pis(
                &[(x, y.clone()), (u, app(&alone, [sum.code(), there]))],
                app(&alone, [y.clone(), var(x)]),
            );
            let retract = self.named(&mut w, ty, app(&lemma, [y, sum.code(), to, from, back]));
            coded.push((t, sum, retract));
        }
        let data = self.data;
        let motive = |t| match (reached.contains(&t), self.v("x")) {
            (true, x) => lams(&[x], app(&alone, [self.sort(t, &[]), var(x)])),
            (false, x) => lams(&[x], self.unit(l)),
        };
        let motives = (0..data.sorts.len() as u32).map(motive).collect();
        let method = |c: usize| {
            let (all, xs, hyps) = self.method(c, "h");
            let Some((_, sum, retract)) = coded.iter().find(|it| it.0 == self.data.cons[c].sort)
            else {
                return lams(&all, tuple([]));
            };
            let proof = self.coded(&w, sum, c, &xs, &hyps).1.expect("a proof");
            lams(&all, app(&var(*retract), [self.con(c, vars(&xs)), proof]))
        };
        let methods = (0..data.cons.len()).map(method).collect();
        let (body, of) = (
            self.elim(s, l, motives, methods),
            self.lemma(&w, ["IsSet", "Discrete"], &[l]),
        );
        let whole = format!(
            "{}.{}_by_fields",
            self.names.0[s as usize],
            if w.sets { "set" } else { "discrete" }
        );
        let (ty, given) = (
            pis(&tele, app(&of, [self.sort(s, &[])])),
            Vec::from_iter(w.given.iter().map(|it| it.1)),
        );
        self.put(&whole, false, &[], ty, lams(&given, lets(&w.lets, body)))
    }

    pub(super) fn by_fields(&mut self, s: u32, found: &mut Derived) -> Res {
        let Some(flip) = self
            .el
            .looks
            .built_in("Prim.Derive.×_discrete")
            .and(self.el.looks.built_in("Prim.Derive.other_way"))
        else {
            return Ok(());
        };
        let flip = self.el.m.def_id(flip);
        let ty = self.el.m.type_text(flip);
        let Node::Data(or, ..) = self
            .el
            .m
            .node(self.el.m.terms.head_of(self.el.beneath(ty, 3).1))
        else {
            unreachable!("a sum")
        };
        let (mut reached, mut next, mut functions) = (vec![s], 0, false);
        while let Some(&t) = reached.get(next) {
            for f in self
                .data
                .cons
                .iter()
                .filter(|c| c.sort == t)
                .flat_map(|c| &c.fields)
            {
                if let Field::Rec { doms, sort, .. } = f {
                    functions |= !doms.is_empty();
                    reached.extend((!reached.contains(sort)).then_some(*sort));
                }
            }
            next += 1;
        }
        reached.sort_unstable();
        let words = |sets| Words {
            or,
            sets,
            given: Vec::new(),
            lets: Vec::new(),
        };
        found.is_set = Some(self.by(s, &reached, words(true))?);
        if !functions {
            found.discrete = Some(self.by(s, &reached, words(false))?);
        }
        Ok(())
    }
}
