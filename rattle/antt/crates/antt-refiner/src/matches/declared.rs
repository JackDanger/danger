// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: what may be read of them (matches 2.8, 19.5), and their telescopes at values (matches 19.4).

use super::{Judge, K, SortId, T, V, vals};
use crate::El;
use antt_matches::sem::*;
use antt_tree::rows::Kernel;
use antt_values::cube::FIELDS;
use antt_values::data::ConInfo;
use antt_values::hash::Map;
use antt_values::kept::{SHARED, of_item};
use antt_values::read::Way;
use antt_values::term::DIM;
use antt_values::{
    ConId, DataId, DefId, Held, Kind, Lenv, Level, Levels, Machine, Node, RecId, Ren, Scope, Tag,
    Tm, Val, globals,
};
use std::rc::Rc;

/// From so many fields on a method's type is read binder by binder.
const MANY: usize = 64;
/// The work of reading one place of a target, which is a tree where the value is a graph.
const A_PLACE: usize = 64;

impl<'h> Judge<'_, '_, 'h> {
    pub fn con_decl(&mut self, c: ConId) -> &'h globals::Con {
        self.el.m.con_of(c).2
    }

    fn con_info(&mut self, c: ConId) -> &'h ConInfo {
        self.el.m.con_of(c).3
    }

    /// What a declaration's texts are read under.
    pub fn lenv(&mut self, lv: &[Level]) -> Lenv {
        Lenv::new(self.levels(lv), self.cx.k.held())
    }

    fn at(&mut self, lv: &[Level], values: &[Val], t: Tm) -> Val {
        let lv = self.lenv(lv);
        let v = self.el.m.eval_with(Scope::empty(lv), values, t);
        self.amb(v)
    }

    pub fn family(
        &mut self,
        (d, sort): SortId,
        lv: &[Level],
        args: impl IntoIterator<Item = Val>,
    ) -> Val {
        let (lv, args) = (self.lenv(lv), Vec::from_iter(args));
        self.el.m.data_value(d, sort, lv, &args)
    }

    pub fn con_value(&mut self, c: ConId, lv: &[Level], ps: &[Val], fields: &[Val]) -> Val {
        if self.con_decl(c).dims == 0 {
            return self.el.m.con_value(c, fields);
        }
        let lv = self.levels(lv);
        let head = self.el.m.reference(Node::PathCon(c, lv));
        let head = self.el.eval(self.cx, head);
        self.el.m.apps(head, ps.iter().chain(fields).copied())
    }

    pub fn entry_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
        self.going()?;
        let k = earlier.len();
        let (lv, ps, entry) = match &tele.of {
            TeleOf::Record(ty) => {
                let ty = self.head(ty.val)?;
                return Ok(self.field_after(ty, earlier));
            }
            TeleOf::Fields { con, levels, ps } => (levels, &ps[..], self.con_info(*con).fields[k]),
            TeleOf::Indices { sort, levels, ps } => (
                levels,
                &ps[..],
                self.el.m.data(sort.0).sorts[sort.1 as usize].indices[k],
            ),
            TeleOf::Parameters { sort, levels } => {
                (levels, &[][..], self.el.m.data(sort.0).params[k])
            }
            TeleOf::Eqs {
                con,
                levels,
                ps,
                target_fields,
                scrutinee_fields,
            } => {
                let ap = self.congruence(*con)?;
                let lv = self.lenv(levels);
                let ty = self.el.m.def_type(ap, lv);
                let sides = ps.iter().chain(target_fields).chain(scrutinee_fields);
                let args = Vec::from_iter(sides.map(|v| v.val).chain(earlier.iter().copied()));
                let args = self.el.m.run_of(&args);
                return Ok(self.el.m.along(ty, args, true));
            }
        };
        Ok(self.at(lv, &[&vals(ps), earlier].concat(), entry))
    }

    pub fn rest_of(&mut self, tele: &Tele<K>, earlier: &[Val]) -> Ask<Val> {
        let (k, TeleOf::Record(ty)) = (earlier.len(), &tele.of) else {
            unreachable!("asked of a record's fields")
        };
        if k + 1 == tele.len {
            return self.entry_of(tele, earlier);
        }
        let ty = self.head(ty.val)?;
        let (labels, fields) = (self.el.m.labels(ty), self.el.m.tele(ty, FIELDS));
        let labels = match self.kind(ty) == Some(Kind::RecTy) && labels == self.places(tele.len) {
            true => self.places(tele.len - k),
            false => {
                let rest = &self.el.m.terms.labels(labels)[k..];
                self.el.m.out().labels(rest)
            }
        };
        let rest = self.el.mk(Node::RecTy(labels, &fields[k..]));
        let at = self.el.m.record_fields(ty).expect("a record type").0;
        Ok(self.el.m.eval_with(at, earlier, rest))
    }

    pub fn target_of(&mut self, tele: &ConTele<K>, fields: &[Val]) -> Ask<Vec<Typed<V>>> {
        self.going()?;
        let TeleOf::Fields { con, levels, ps } = &tele.fields.of else {
            unreachable!("a constructor's fields")
        };
        let (ps, decl) = (vals(ps), self.con_decl(*con));
        let all = [&ps, fields].concat();
        let target = &self.con_info(*con).target;
        let each = |&e| {
            let (v, cube) = (
                self.at(levels, &all, e),
                self.el.m.terms.flags(e) & DIM != 0,
            );
            if cube {
                self.computed(v, &mut Map::default())
            } else {
                v
            }
        };
        let target = Vec::from_iter(target.iter().map(each));
        let indices =
            &self.el.m.data(self.el.m.con_ref(*con).data).sorts[decl.sort as usize].indices;
        let lv = self.lenv(levels);
        Ok(self.typed(lv, &ps, indices, &target))
    }

    /// With what the forms of the cube compute to, beneath constructors, records and calls.
    pub fn computed(&mut self, was: Val, done: &mut Map<Val, Val>) -> Val {
        if let Some(&known) = done.get(&was) {
            return known;
        }
        self.el.m.deeper();
        let v = self.el.m.to_call(was);
        let v = match self.kind(v) {
            Some(Kind::Con | Kind::Rec | Kind::Call | Kind::Rigid | Kind::Data) => {
                let parts = self.el.m.parts(v).iter().map(|it| self.computed(it, done));
                let parts = Vec::from_iter(parts);
                self.el.m.like(v, parts)
            }
            _ if let outer = self.el.m.outer(self.cx.k, self.base)
                && let named = self.el.m.as_its_let(outer, v)
                && named != v =>
            {
                named
            }
            // (a function or a path that a form computes to has no term without its type)
            _ if self.el.m.read(&Ren::own(self.cx.k), v).is_err() => was,
            _ => v,
        };
        done.insert(was, v);
        v
    }

    pub fn type_of_method(&mut self, c: ConId, head: &ElimHead<K>, earlier: &[T]) -> Ask<Val> {
        self.going()?;
        let (d, at) = (head.sort.0, self.el.m.con_ref(c).at as usize);
        let (data, motives) = (self.el.m.data(d), self.motives(head));
        self.evaluates |= self.facts(head.sort)?.paths_in_the_signature;
        let first = data.params.len() + data.sorts.len();
        let before = if data.cons[at].dims > 0 { at } else { 0 };
        let ty = self.el.shared_types(d)[first + at];
        let (mut values, free) = (vec![Val::STAR; first + before], self.el.free_in(ty));
        let all = values.len() as u32;
        let named = |k: usize| free.contains(&(all - 1 - k as u32));
        for (k, &t) in head.ps.iter().chain(&motives).enumerate() {
            if named(k) {
                values[k] = self.value_of(t);
            }
        }
        let mut earlier = earlier.iter();
        for k in 0..before {
            let method = match self.computes(head, data.cons[k].sort) {
                true => *earlier.next().expect("the earlier methods"),
                false => self.trivial_method(d, k),
            };
            if named(first + k) {
                values[first + k] = self.value_of(method);
            }
        }
        let levels = [&head.levels[..], &[head.motive_level]].concat();
        if data.cons[at].fields.len() <= MANY {
            return Ok(self.at(&levels, &values, ty));
        }
        let lv = self.lenv(&levels);
        let at = self.el.m.push_all(Scope::empty(lv), values);
        Ok(self.binder_by_binder(at, ty))
    }

    pub fn facts_by(&mut self, c: ConId) -> Ask<Rc<Declared<K>>> {
        let (d, _, con, _) = self.el.m.con_of(c);
        self.facts((d, con.sort))
    }

    fn congruence(&mut self, c: ConId) -> Ask<DefId> {
        let (con, sort) = (self.el.m.con_ref(c), self.con_decl(c).sort);
        let data = self.el.m.outer_id(con.data.0).1;
        let row = self.el.looks.derived(antt_tree::ids::Sort { data, sort });
        match row.and_then(|row| row.ap.iter().find(|it| it.0 == con.at)) {
            Some(it) => Ok(self.el.m.def_id(it.1)),
            None => self.stop(antt_matches::stop::Stopped::rests_on(
                (con.data, sort),
                Derived::Ap(c),
            )),
        }
    }

    pub fn facts(&mut self, s: SortId) -> Ask<Rc<Declared<K>>> {
        self.going()?;
        let key = (s, self.cx.k.held());
        if let Some(known) = self.el.matches.declared.get(&key) {
            return Ok(known.clone());
        }
        let (data, terms) = (self.el.m.data(s.0), self.el.m.terms);
        let wire = self.el.m.outer_id(s.0.0).1;
        let mut cons = Vec::new();
        for (decl, k) in data.cons.iter().zip(0..).filter(|it| it.0.sort == s.1) {
            let con = ConId(data.first_con.0 + k);
            let (info, mut nth) = (self.con_info(con), 0..);
            let row = self
                .el
                .looks
                .row_of(Kernel::Con(antt_tree::ids::Con { data: wire, con: k }));
            let row = row.map(|it| &self.el.looks.row(it).telescope);
            let each = |k: usize| FieldDecl {
                recursive: info.recs[k].as_ref().map(|it| Recursive {
                    nth: nth.next().expect("a number"),
                    binders: it.doms as usize,
                    member: it.sort as usize,
                }),
                implicit: row.is_some_and(|it| it.get(k).is_some_and(Option::is_some)),
                names: {
                    let free = self.el.free_in(info.fields[k]).into_iter();
                    FieldSet::of(free.filter_map(|x| k.checked_sub(1 + x as usize)))
                },
            };
            cons.push(ConDecl {
                con,
                fields: (0..decl.fields.len()).map(each).collect(),
                dims: decl.dims as usize,
                faces: self.face_kinds(con),
                target: self.places_of(con, false)?,
            });
        }
        let indices = &data.sorts[s.1 as usize].indices;
        let paths = data.cons.iter().any(|c| c.dims > 0);
        let closed = |by| Open::ClosedByShape(by);
        let (looks, sort) = (self.el.looks, s.1);
        let row = looks.derived(antt_tree::ids::Sort { data: wire, sort });
        let bare = row.is_some_and(|it| it.rec.is_none());
        let made = Rc::new(Declared {
            path_constructors: cons.iter().any(|c| c.dims > 0),
            cons,
            indices: indices.len(),
            rests_on: rests_on(indices.len(), |k, j| {
                terms.mentions(indices[k], (k - 1 - j) as u32, (k - j) as u32)
            }),
            paths_in_the_signature: paths,
            signature: (0..data.sorts.len() as u32).map(|k| (s.0, k)).collect(),
            in_type_zero: terms.level_scope(data.universe) == 0
                && terms.level_constant(data.universe) == 0,
            no_confusion: match () {
                _ if paths => closed(ClosedBy::PathConstructor),
                _ if data.sorts.iter().any(|s| !s.indices.is_empty()) => closed(ClosedBy::Index),
                _ if bare => closed(ClosedBy::Host),
                _ => Open::Open,
            },
            below: match () {
                _ if paths && data.sorts.len() > 1 => closed(ClosedBy::Mutual),
                _ if paths => closed(ClosedBy::PathConstructor),
                _ if bare => closed(ClosedBy::Host),
                _ => Open::Open,
            },
        });
        self.el.matches.declared.insert(key, made.clone());
        Ok(made)
    }

    /// What the target's places hold at generic parameters and fields (matches 3.6). `full`: also where no field is named.
    pub fn places_of(&mut self, c: ConId, full: bool) -> Ask<Vec<Place<K>>> {
        let (data, info) = (self.el.m.data(self.el.m.con_ref(c).data), self.con_info(c));
        if info.target.is_empty() {
            return Ok(Vec::new());
        }
        self.scope(|j| {
            let (at, mut all) = (
                Scope::empty(Lenv::new(Levels::NONE, j.cx.k.held())),
                Vec::new(),
            );
            for &ty in data.params.iter().chain(&info.fields) {
                let ty = j.el.m.eval_with(at, &all, ty);
                all.push(j.binder(ty, Hint::Nothing).1.val);
            }
            let (ps, fields) = all.split_at(data.params.len());
            let target = Vec::from_iter(info.target.iter().map(|&e| j.el.m.eval_with(at, &all, e)));
            let indices = &data.sorts[j.con_decl(c).sort as usize].indices;
            let target = j.typed(at.lv, ps, indices, &target);
            target
                .into_iter()
                .map(|e| j.target_place(e, fields, full))
                .collect()
        })
    }

    fn target_place(&mut self, e: Typed<V>, fields: &[Val], full: bool) -> Ask<Place<K>> {
        self.el.m.meter.probe();
        self.takes_steps(A_PLACE);
        self.holds(4 * size_of::<Place<K>>());
        let first = self.cx.depth() - fields.len() as u32;
        // (in the value with its definitions folded and all else computed)
        let names = |j: &mut Self, v: Val| {
            let (mut computed, n) = (Ren::own(j.cx.k), fields.len() as u32);
            (computed.way, computed.calls) = (Way::Normal, false);
            computed.stamp = j.el.m.stamp();
            let t = j.el.m.read(&computed, v).ok();
            let named = |&k: &u32| t.is_none_or(|t| j.el.m.terms.mentions(t, n - 1 - k, n - k));
            FieldSet::of((0..n).filter(named).map(|k| k as usize))
        };
        if !full && self.el.m.reach(e.value.val, &mut self.el.matches.reach) <= first {
            return Ok(Place::Other {
                names: FieldSet::none(),
            });
        }
        let ty = self.head(e.ty.val)?;
        let field = |j: &Self, x| j.bound(x).level.checked_sub(first).map(|k| k as usize);
        let one = matches!(
            self.kind(ty),
            Some(Kind::Pi | Kind::Record | Kind::RecTy | Kind::Ext | Kind::Sub)
        ) && self.one_element(ty)?;
        let head = if one && self.head(e.value.val)?.tag() != Tag::Var {
            ValueHead::Other
        } else {
            self.value_head(e)?
        };
        Ok(match head {
            ValueHead::Variable(x) if let Some(k) = field(self, x) => Place::Field(k, Vec::new()),
            ValueHead::Component { of, path } if let Some(k) = field(self, of) => {
                Place::Field(k, path)
            }
            ValueHead::Con { con, fields: parts } => {
                let parts = parts
                    .into_iter()
                    .map(|e| self.target_place(e, fields, full));
                Place::Con(con, parts.collect::<Ask<_>>()?)
            }
            _ => {
                let v = self.head(e.value.val)?;
                if v.tag() != Tag::Rec {
                    return Ok(Place::Other {
                        names: names(self, e.value.val),
                    });
                }
                let (labels, mut parts) =
                    (self.el.m.terms.labels(self.el.m.labels(ty)), Vec::new());
                for (k, &label) in labels.iter().enumerate() {
                    let (value, ty) = (
                        self.el.m.proj(e.value.val, label).into(),
                        self.el.m.field_type(ty, v, k).into(),
                    );
                    parts.push((label, self.target_place(Typed { value, ty }, fields, full)?));
                }
                Place::Record(parts.into())
            }
        })
    }

    pub fn may_be_written(&mut self, r: RecId, k: usize) -> MayWrite {
        let (looks, wire) = (self.el.looks, self.el.m.outer_id(r.0).1);
        let before = self.el.m.record(r).params.len() + 1;
        let implicit = |f| {
            looks
                .row(f)
                .telescope
                .iter()
                .skip(before)
                .any(Option::is_some)
        };
        match () {
            _ if looks.field_is_hidden(wire, k as u32) => MayWrite::Nothing,
            _ if looks.field(wire, k as u32).is_some_and(implicit) => MayWrite::ABlank,
            _ => MayWrite::APattern,
        }
    }
}

impl El<'_, '_> {
    /// The types of what all eliminators of the declaration take first.
    /// Only a path constructor's method stands under the methods before it.
    pub fn shared_types(&mut self, d: DataId) -> Rc<[Tm]> {
        if let Some(known) = self.matches.shared.get(&d) {
            return known.clone();
        }
        let find = |m: &mut Machine| {
            let (data, mut ty) = (m.data(d), m.elim_type(d, 0));
            let each = |_| match m.terms.node(ty) {
                Node::Pi(dom, cod) => (dom, ty = cod).0,
                _ => unreachable!("an eliminator's type"),
            };
            let first = data.params.len() + data.sorts.len();
            let mut all = Vec::from_iter((0..first + data.cons.len()).map(each));
            for ((method, con), k) in all[first..].iter_mut().zip(&data.cons).zip(0..) {
                if con.dims == 0 {
                    *method = m.substitute(*method, &|m, x| m.out().var(x - k));
                }
            }
            all
        };
        let keep = |m: &mut Machine, _| {
            let all = Vec::from_iter(find(m).into_iter().map(|t| u64::from(m.keep_term(t).0)));
            let from = m.of_items.words.len();
            m.of_items.words.extend(all);
            [from, m.of_items.words.len()].map(|n| n as u64)
        };
        let all: Rc<[Tm]> = match of_item(self.m, |m| m, (SHARED, DefId(d.0), Held::NONE), keep) {
            Some([from, to]) => (self.m.of_items.words[from as usize..to as usize].iter())
                .map(|&t| Tm(t as u32))
                .collect(),
            None => find(self.m).into(),
        };
        self.matches.shared.insert(d, all.clone());
        all
    }
}
