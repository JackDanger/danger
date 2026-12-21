// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The boundary of a path constructor, by the closed grammar of faces (s4 §4.9).

use crate::data::{At, Con, Field, Sig};
use crate::rules::of_a_term;
use crate::unify::Asked;
use crate::wait::{Ending, Ends, Role};
use crate::{Called, Cx, El, Goal, Named, Res};
use antt_tree::finding::{ConstructorArity, KernelKind, Kind, NotASignature, Thing, TypeMismatch};
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgKind, Coercion, Face, LamBinder, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Name, Node, Open, Scope, Subst, Tm, Val};

#[derive(Clone, Copy)]
pub enum Faces {
    Written(List<Face>),
    /// the two ends of a path type
    Ends(TmId, TmId),
}

/// The constructor whose faces are read.
struct Of<'s> {
    sig: &'s Sig,
    con: &'s Con,
    /// the parameters and the external fields
    outside: Scope,
}

/// Where a face term stands: a sort at these indices.
#[derive(Clone)]
struct Position {
    sort: u32,
    indices: Vec<Val>,
}

impl El<'_, '_> {
    /// `fields`: where the fields were read.
    pub fn boundary_of(
        &mut self,
        (sig, fields): (&Sig, Cx),
        con: &mut Con,
        dims: &[Called],
        faces: Faces,
    ) -> Res {
        let (params, again) = (
            &sig.sorts[con.sort as usize].params,
            self.ambient(fields).again,
        );
        let mut cx = self.with_ambient(params.cx, |it| it.again = again);
        let (mut outside, mut dead) = (params.cx.k.env, Vec::new());
        for (x, field) in &con.fields {
            let ty = match *field {
                Field::Ext((_, ty)) => self.m.eval_in(outside, ty),
                Field::Rec { .. } => Val::STAR,
            };
            let (inner, v) = self.bind(cx, x.map_or(Called::Hint(Name(0)), Called::Var), ty);
            match field {
                Field::Ext(_) => outside = self.m.push_on(outside, v),
                Field::Rec { .. } => dead.push(cx.depth()),
            }
            cx = inner;
        }
        let live = self.m.restate(cx.k, &dead);
        cx = self.with_values(cx, live);
        cx = dims
            .iter()
            .fold(cx, |cx, &i| self.bind(cx, i, Val::INTERVAL).0);
        let at = Position {
            sort: con.sort,
            indices: self.values_in(outside, &con.indices),
        };
        let (of, mut all) = (Of { sig, con, outside }, Vec::new());
        match faces {
            Faces::Written(faces) => {
                for face in &self.tree[faces] {
                    let phi = self.cof(cx, face.cof, face.at)?;
                    let inner = match self.branches(phi.val)[..] {
                        [s] => self.assume(cx, s, [0, 1, 0]),
                        _ => cx,
                    };
                    all.push([
                        (cx.k, phi.tm),
                        (inner.k, self.whole_face(&of, inner, face.body, &at)?),
                    ]);
                }
            }
            Faces::Ends(a, b) => {
                let first = self.whole_face(&of, cx, a, &at)?;
                let second = if a == b {
                    first
                } else {
                    self.whole_face(&of, cx, b, &at)?
                };
                for (end, t) in [(Node::Zero, first), (Node::One, second)] {
                    let (i, end) = (self.mk(Node::Var(0)), self.mk(end));
                    all.push([(cx.k, self.mk(Node::Eq(i, end))), (cx.k, t)]);
                }
            }
        }
        con.boundary = all;
        con.faces_at = match faces {
            Faces::Written(faces) => self.tree[faces]
                .iter()
                .map(|it| self.tree.at(it.body))
                .collect(),
            Faces::Ends(a, b) => vec![self.tree.at(a), self.tree.at(b)],
        };
        con.dims = dims.iter().map(|&i| self.binder_name(i)).collect();
        Ok(())
    }

    fn values_in(&mut self, at: Scope, all: &[At]) -> Vec<Val> {
        all.iter().map(|it| self.m.eval_in(at, it.1)).collect()
    }

    /// A check waits to the end of its face.
    fn whole_face(&mut self, of: &Of, cx: Cx, t: TmId, at: &Position) -> Res<Tm> {
        let mark = self.mark();
        let tm = self.face_term(of, cx, t, at, None)?;
        self.horizon(mark, Ends::ItsOwn)?;
        while self.a_last_word(mark, Ending::Text, false)? {
            self.horizon(mark, Ends::ItsOwn)?;
        }
        Ok(tm)
    }

    /// While they or a blank are open, the indices at which a term lands are those of its position. A variable stands
    /// for the sort.
    fn lands_at(&mut self, of: &Of, cx: Cx, found: &Position, wanted: &Position, at: Place) -> Res {
        if found.sort != wanted.sort || wanted.indices.is_empty() {
            return Ok(());
        }
        let sort = &of.sig.sorts[wanted.sort as usize];
        let zero = self.m.level_nat(0);
        let family = (sort.indices.iter().rev()).fold(self.mk(Node::Type(zero)), |cod, it| {
            self.m.out().pi(it.0, it.1.1, cod)
        });
        let list = self.m.cut(cx.k.env.list, sort.params.tele.len() as u32);
        let family = self.m.eval_in(Scope { list, ..cx.k.env }, family);
        let name = antt_tree::names::bare(self.tree.name(self.tree[sort.d].name.name));
        let name = self.m.name(name);
        let (cx, x) = self.bind(cx, Called::Hint(name), family);
        let both = [found, wanted].map(|it| self.m.apps(x, it.indices.iter().copied()));
        let mut blanks = (0..self.mark().blanks).map(BlankId);
        let left = |b| self.is_open(b) && self.role(b) != Role::Hole;
        if self.nothing_open()
            || !blanks.any(left) && both.iter().all(|&it| self.m.open_in(it) == Open::Nothing)
        {
            self.decls.landings.push((cx, both, at));
            return Ok(());
        }
        self.same_types(cx, at, both, false, of_a_term)
    }

    /// The kernel has refused the declaration. If the fault is in a face, the refusal stands there.
    pub fn look_for_the_fault_in_a_face(&mut self, sig: &Sig, kind: Kind, part: Vec<u8>) {
        let (params, wire) = (sig.sorts[0].params.cx, sig.wire);
        let faces = Vec::from_iter(sig.cons.iter().map(|it| it.faces_at.clone()));
        self.tell_later(move |el, made| {
            let at = el.fault_in_a_face((params, wire), &faces, kind, part);
            if let (Some(at), Some(no)) = (at, &mut made.stop) {
                *no = Finding::new(at, no.matter.clone());
            }
        });
    }

    fn fault_in_a_face(
        &mut self,
        (params, wire): (Cx, u32),
        faces: &[Vec<Place>],
        kind: Kind,
        mut part: Vec<u8>,
    ) -> Option<Place> {
        match kind {
            Kind::KernelRejected(KernelKind::IndexMismatch | KernelKind::TypeMismatch) => {
                let all = std::mem::take(&mut self.decls.landings);
                return all
                    .into_iter()
                    .find(|&(cx, [a, b], _)| self.ask(cx, None, a, b) == Asked::No)
                    .map(|it| it.2);
            }
            // (the refused declaration is loaded on trust, to find the face)
            Kind::KernelRejected(KernelKind::BoundaryMismatch) => part[0] |= 16,
            _ => return None,
        }
        #[expect(
            clippy::disallowed_methods,
            reason = "the group's own, for the words of its refusal"
        )]
        let loaded = self.m.install(&part);
        loaded.ok()?;
        let data = self.m.data_id(wire);
        let data = self.m.data(data);
        for ((con, info), faces) in data.cons.iter().zip(&data.info().cons).zip(faces) {
            let mut cx = params;
            for &field in &info.fields {
                let ty = self.eval(cx, field);
                cx = self.bind(cx, Called::Hint(Name(0)), ty).0;
            }
            cx = (0..con.dims).fold(cx, |cx, _| {
                self.bind(cx, Called::Hint(Name(0)), Val::INTERVAL).0
            });
            for (k, &[phi, u]) in con.boundary.iter().enumerate() {
                for (j, &[psi, v]) in con.boundary[..k].iter().enumerate() {
                    let [phi, psi] = [phi, psi].map(|t| self.eval(cx, t));
                    let both = self.m.cof_and(phi, psi);
                    for s in self.branches(both) {
                        let inner = self.face(cx, s);
                        let [ty, u, v] =
                            [info.path.as_ref()?.target, u, v].map(|t| self.eval(inner, t));
                        if !self.m.conv(inner.depth() as usize, ty, u, v) {
                            return Some(faces[j]);
                        }
                    }
                }
            }
        }
        None
    }

    fn own_params(&mut self, of: &Of, cx: Cx) -> Vec<Tm> {
        (0..of.sig.sorts[0].params.tele.len() as u32)
            .map(|l| self.mk(Node::Var(cx.index(l))))
            .collect()
    }

    fn sort_at(&mut self, of: &Of, cx: Cx, sort: u32, indices: &[Tm]) -> Tm {
        let levels = self.own_levels();
        let (head, params) = (
            self.mk(Node::Data(of.sig.own.0, sort, levels)),
            self.own_params(of, cx),
        );
        self.m.out().app(head, &[&params, indices].concat())
    }

    /// `short`: it stands at a field of an earlier constructor, of whose arguments the λs around have bound too few.
    fn face_term(
        &mut self,
        of: &Of,
        cx: Cx,
        t: TmId,
        at: &Position,
        short: Option<NotASignature>,
    ) -> Res<Tm> {
        let tm = self.face_form(of, cx, t, at, short)?;
        self.mark_read(t);
        self.stands_at(tm, self.tree.at(t));
        Ok(tm)
    }

    fn face_form(
        &mut self,
        of: &Of,
        cx: Cx,
        t: TmId,
        at: &Position,
        short: Option<NotASignature>,
    ) -> Res<Tm> {
        use NotASignature::*;
        self.m.deeper();
        let ((head, args), place) = (self.head_and_args(t), self.tree.at(t));
        let position = Thing::Decl(of.sig.sorts[at.sort as usize].d);
        let recursive = |x| {
            (of.con.fields.iter())
                .position(|it| it.0 == Some(x) && matches!(it.1, Field::Rec { .. }))
        };
        Err(match self.tree[head] {
            Text::Var(x) if recursive(x).is_some() && !self.built_as_a_dimension(head) => {
                let k = recursive(x).expect("a field");
                let Field::Rec {
                    doms,
                    sort,
                    indices,
                } = &of.con.fields[k].1
                else {
                    unreachable!()
                };
                let before = of.con.fields[k..]
                    .iter()
                    .filter(|it| matches!(it.1, Field::Ext(_)))
                    .count() as u32;
                let list = self
                    .m
                    .cut(of.outside.list, self.m.count(of.outside.list) - before);
                let (mut scope, mut all) = (Scope { list, ..of.outside }, Vec::new());
                for (k, arg) in self.tree[args].iter().enumerate() {
                    let ArgKind::Explicit(e) = arg.kind else {
                        return Err(TypeMismatch::RecursiveFieldInAFaceAppliedOtherwise {
                            field: Thing::Var(x),
                        }
                        .at(place));
                    };
                    let Some(dom) = doms.get(k) else {
                        all.push(self.synth(cx, e, false)?.0.tm);
                        continue;
                    };
                    let ty = self.m.eval_in(scope, dom.1.1);
                    let out = self.check(cx, e, Goal::wanted(ty))?;
                    scope = self.m.push_on(scope, out.val);
                    all.push(out.tm);
                }
                if all.len() == doms.len() {
                    let found = Position {
                        sort: *sort,
                        indices: self.values_in(scope, indices),
                    };
                    self.lands_at(of, cx, &found, at, place)?;
                }
                let Some(Named::Level(l)) = self.named(cx, x) else {
                    unreachable!("a field")
                };
                let x = self.mk(Node::Var(cx.index(l)));
                return Ok(self.m.out().app(x, &all));
            }
            Text::OwnCon(d, k) => {
                let sort = of.sig.sorts.iter().position(|s| s.d == d).expect("a sort") as u32;
                let c = of.sig.cons.iter().take_while(|c| c.sort < sort).count() + k as usize;
                if sort > of.con.sort || c >= of.sig.cons.len() {
                    return Err(NotInTheGrammarOfFaces.at(place));
                }
                return self.earlier_constructor(of, cx, t, (c, Thing::OwnCon(d, k)), at);
            }
            Text::Coe { .. } if at.indices.is_empty() && short.is_none() => {
                CoeWithoutIndices { position }
            }
            Text::Hcom { .. }
            | Text::Coe {
                kind: Coercion::Formal,
                ..
            } if !args.is_empty() => {
                let coercion = matches!(self.tree[head], Text::Coe { .. });
                CompositionAppliedInAFace {
                    coercion,
                    arguments: args.len() as u32,
                }
            }
            Text::Hcom { .. }
            | Text::Coe {
                kind: Coercion::Formal,
                ..
            } if short.is_some() => short.expect("short"),
            Text::Hcom { r, s, cap, tubes } => {
                let (r, s) = (self.dim(cx, r)?.tm, self.dim(cx, s)?.tm);
                let (cap, mut all, mut names) = (
                    self.face_term(of, cx, cap, at, None)?,
                    Vec::new(),
                    Vec::new(),
                );
                for tube in &self.tree[tubes] {
                    let phi = self.cof(cx, tube.cof, tube.at)?;
                    let branches = self.branches(phi.val);
                    let dead =
                        branches
                            .is_empty()
                            .then_some((cx, phi.val, tube.at, Dead::TubeInAFace));
                    self.visits(tube.body, dead);
                    if dead.is_some() {
                        self.holes_out_of_reach(cx, phi.val, tube.body);
                    }
                    let first = self.next_assumed();
                    for (k, &s) in branches.iter().enumerate() {
                        let clause = self.m.clause(s);
                        let phi = if branches.len() == 1 {
                            phi.tm
                        } else {
                            self.quote(cx, clause)
                        };
                        let (inner, there) = (
                            self.assume(cx, s, [k, branches.len(), first]),
                            self.position_under(at, s),
                        );
                        let inner = self.bind(inner, Called::Var(tube.dim), Val::INTERVAL).0;
                        let body = self.face_term(of, inner, tube.body, &there, None)?;
                        all.push([phi, body]);
                        names.push(self.binder_name(Called::Var(tube.dim)));
                    }
                }
                let read = |&v| {
                    let v = self.m.to_call(v);
                    self.quote(cx, v)
                };
                let indices = Vec::from_iter(at.indices.iter().map(read));
                let ty = self.sort_at(of, cx, at.sort, &indices);
                return Ok(self
                    .m
                    .out()
                    .named(Node::HCom([r, s, ty, cap], &all), &names));
            }
            Text::Coe {
                kind: Coercion::Formal,
                r,
                s,
                dim,
                line,
                body,
            } => {
                let (r, s, inner) = (
                    self.dim(cx, r)?,
                    self.dim(cx, s)?,
                    self.bind(cx, Called::Var(dim), Val::INTERVAL).0,
                );
                match self.own_sort(of.sig, self.head_and_args(line).0) {
                    Some(sort) if sort == at.sort => {}
                    Some(sort) => {
                        let line_in = Thing::Decl(of.sig.sorts[sort as usize].d);
                        return Err(CoeLeavesItsSort { position, line_in }.at(self.tree.at(line)));
                    }
                    None => return Err(CoeAlongAnotherType { position }.at(self.tree.at(line))),
                }
                let indices = Vec::from_iter(
                    self.target(of.sig, inner, (of.con.sort, at.sort), line)?
                        .iter()
                        .map(|it| it.tm),
                );
                let [from, to] = [r.val, s.val].map(|r| Position {
                    sort: at.sort,
                    indices: indices
                        .iter()
                        .map(|&e| self.m.eval_with(cx.k.env, &[r], e))
                        .collect(),
                });
                let body = self.face_term(of, cx, body, &from, None)?;
                self.lands_at(of, cx, &to, at, place)?;
                let line = self.sort_at(of, inner, at.sort, &indices);
                let z = self.binder_name(Called::Var(dim));
                return Ok(self
                    .m
                    .out()
                    .named(Node::FCoe([r.tm, s.tm, line, body]), &[z]));
            }
            Text::Coe {
                kind: Coercion::Coe,
                ..
            } => CoeInAFace,
            Text::Coe { .. } => TcoeInAFace,
            Text::Com { .. } => ComInAFace {
                position,
                indices: at.indices.len() as u32,
            },
            Text::Global(g, _) | Text::FromOutside(g) => DefinitionInAFace {
                definition: Thing::Item(g),
            },
            Text::Con(_) => ConstructorOfAnotherTypeInAFace {
                head: self.tree.at(head),
            },
            Text::Hole { .. } => HoleInAFace,
            Text::Lam(..) => LambdaInAFace,
            _ => NotInTheGrammarOfFaces,
        }
        .at(place))
    }

    fn position_under(&mut self, at: &Position, s: Subst) -> Position {
        Position {
            sort: at.sort,
            indices: at.indices.iter().map(|&v| self.m.subst(v, s)).collect(),
        }
    }

    fn earlier_constructor(
        &mut self,
        of: &Of,
        cx: Cx,
        t: TmId,
        (c, constructor): (usize, Thing),
        at: &Position,
    ) -> Res<Tm> {
        let (con, place, mut args) = (
            &of.sig.cons[c],
            self.tree.at(t),
            &self.tree[self.head_and_args(t).1],
        );
        let (fields, given) = (
            con.places.implicit.iter().filter(|p| p.is_none()).count() as u32,
            args.len() as u32,
        );
        let list = self
            .m
            .cut(cx.k.env.list, of.sig.sorts[0].params.tele.len() as u32);
        let (mut scope, mut all) = (Scope { list, ..cx.k.env }, Vec::new());
        let written = self.assigned(&con.places.implicit, &mut args);
        let short = written.len() < con.fields.len();
        if short && args.is_empty() || !short && args.len() != con.dims.len() {
            return Err(ConstructorArity::InAFace {
                constructor,
                fields,
                dimensions: con.dims.len() as u32,
                given,
            }
            .at(place));
        }
        if short {
            let named = match args.first().map(|a| a.kind) {
                Some(ArgKind::Named(it, _)) => Some(Thing::Label(it.label.name, it.instance)),
                _ => None,
            };
            let nth_field = written.len() as u32 + 1;
            return Err(TypeMismatch::NamedOrLevelArgumentInAFace {
                constructor,
                nth_field,
                named,
            }
            .at(place));
        }
        let each = con.fields.iter().zip(&con.places.implicit).zip(written);
        for ((((_, field), &hidden), written), nth_field) in each.zip(1..) {
            match field {
                &Field::Ext((_, ty)) => {
                    let ty = self.m.eval_in(scope, ty);
                    let out = match written {
                        Some(e) => self.check(cx, e, Goal::wanted(ty))?,
                        None => self.left_out_here(
                            cx,
                            ty,
                            place,
                            constructor,
                            hidden.expect("implicit"),
                        )?,
                    };
                    scope = self.m.push_on(scope, out.val);
                    all.push(out.tm);
                }
                Field::Rec {
                    doms,
                    sort,
                    indices,
                } => {
                    let (mut e, mut inner, mut scope, mut names) =
                        (written.expect("explicit"), cx, scope, Vec::new());
                    let arguments = doms.len() as u32;
                    while let Text::Lam(binders, body) = self.tree[e] {
                        self.mark_read(e);
                        for &b in &self.tree[binders] {
                            let bound = names.len() as u32 + 1;
                            let Some(dom) = doms.get(names.len()) else {
                                let found = ConstructorArity::InfinitaryFieldBindsTooMany {
                                    constructor,
                                    nth_field,
                                    arguments,
                                    bound,
                                };
                                return Err(found.at(self.tree.at(written.expect("explicit"))));
                            };
                            let LamBinder::Var(y) = b else {
                                return Err(TypeMismatch::BinderOfAnInfinitaryFieldIsNoName {
                                    nth_binder: bound,
                                }
                                .at(self.tree.at(e)));
                            };
                            let (ty, v);
                            ty = self.m.eval_in(scope, dom.1.1);
                            (inner, v) = self.bind(inner, Called::Var(y), ty);
                            scope = self.m.push_on(scope, v);
                            names.push(self.binder_name(Called::Var(y)));
                        }
                        e = body;
                    }
                    let bound = names.len() as u32;
                    let short = NotASignature::CompositionShortOfTheArgumentsOfAField {
                        constructor,
                        nth_field,
                        arguments,
                        bound,
                    };
                    let there = match bound == arguments {
                        true => Position {
                            sort: *sort,
                            indices: self.values_in(scope, indices),
                        },
                        false => Position {
                            sort: *sort,
                            indices: Vec::new(),
                        },
                    };
                    let body =
                        self.face_term(of, inner, e, &there, (bound < arguments).then_some(short))?;
                    all.push(names.iter().rev().fold(body, |t, &y| {
                        self.m.out().lam(y, antt_values::Binder::Term, t)
                    }));
                }
            }
        }
        for arg in args {
            let ArgKind::Explicit(e) = arg.kind else {
                return Err(
                    TypeMismatch::DimensionArgumentInAFaceNotPlain { constructor }.at(place),
                );
            };
            if let Text::Var(x) = self.tree[e]
                && (of.con.fields.iter())
                    .any(|it| it.0 == Some(x) && matches!(it.1, Field::Rec { .. }))
            {
                let field = Thing::Var(x);
                return Err(TypeMismatch::RecursiveFieldWhereADimensionIsExpected {
                    constructor,
                    field,
                }
                .at(self.tree.at(e)));
            }
            all.push(self.dim(cx, e)?.tm);
        }
        let found = Position {
            sort: con.sort,
            indices: self.values_in(scope, &con.indices),
        };
        self.lands_at(of, cx, &found, at, place)?;
        let id = ConId(of.sig.own.1.0 + c as u32);
        if con.dims.is_empty() {
            return Ok(self.mk(Node::Con(id, &all)));
        }
        let levels = self.own_levels();
        let (head, params) = (self.mk(Node::PathCon(id, levels)), self.own_params(of, cx));
        Ok(self.m.out().app(head, &[params, all].concat()))
    }
}
