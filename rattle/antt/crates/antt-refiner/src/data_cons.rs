// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of declared constructors: fields, targets, dimensions (s4 §4.9).

use crate::data::{At, Con, Field, Sig, Tele, not_explicit};
use crate::seal::First;
use crate::skeleton::Implicit;
use crate::unify::Compared;
use crate::wait::{Late, Role, Site};
use crate::{Called, Cx, El, Goal, Out, Res};
use antt_tree::finding::parts::{NeverInferred, NoPathType, TargetsFault};
use antt_tree::finding::{
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, ImplicitNotDetermined,
    NestedRecursion, NotASignature, NotStrictlyPositive, Thing, TypeMismatch,
};
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{Arg, ArgKind, Binder, BinderKind, Label, Marks, Tm as Text, TmId, Var};
use antt_tree::{Finding, Item, Place};
use antt_values::{DefId, Held, Lenv, Level, Scope, Val, View};

/// What a path type's definition has at its places.
struct Shape {
    family: usize,
    ends: [usize; 2],
    universe: Level,
}

impl El<'_, '_> {
    /// An argument that the text leaves out.
    pub fn left_out_here(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        head: Thing,
        place: crate::skeleton::Implicit,
    ) -> Res<Out> {
        let (binder, by_result) = (crate::call::binder(place.name, place.instance), false);
        let origin = BlankOrigin::Implicit {
            head,
            binder,
            by_result,
        };
        let out = match place.instance {
            true => self.look_up(cx, ty, at, (head, place.name), None)?,
            false => self.blank(cx, ty, at, origin, Role::Free).1,
        };
        let told = match head {
            Thing::OwnCon(..) => BlankOrigin::Field {
                con: head,
                field: binder,
            },
            _ => origin,
        };
        self.hover(cx, || crate::hover::Noted::LeftOut(at, told, out.tm));
        Ok(out)
    }

    /// The arguments, which are taken off `args`, for the places up to the first explicit one that has none. None: an implicit one is
    /// left out.
    pub fn assigned(
        &mut self,
        places: &[Option<Implicit>],
        args: &mut &[Arg],
    ) -> Vec<Option<TmId>> {
        let each = |&place: &Option<Implicit>| {
            let given = match (place, args.first().map(|a| a.kind)) {
                (Some(place), Some(ArgKind::Named(it, e))) => {
                    ((self.name(it.label.name), it.instance) == (place.name, place.instance))
                        .then_some(e)
                }
                (Some(_), _) => None,
                (None, Some(ArgKind::Explicit(e))) => Some(e),
                _ => return None,
            };
            *args = &args[usize::from(given.is_some())..];
            Some(given)
        };
        places.iter().map_while(each).collect()
    }

    /// `X p̄ ē`, where `X` is sort number `of` and the parameters are those of sort number `under` (s4 §4.9): the indices.
    pub fn target(&mut self, sig: &Sig, cx: Cx, (under, of): (u32, u32), t: TmId) -> Res<Vec<Out>> {
        let (mut args, at) = (&self.tree[self.head_and_args(t).1], self.tree.at(t));
        let (it, own) = (&sig.sorts[of as usize], &sig.sorts[under as usize].params);
        let (sort, indices) = (
            Thing::Decl(it.d),
            it.places.implicit.iter().filter(|p| p.is_none()).count() as u32,
        );
        let wrong = |fault| {
            NotASignature::TargetNotAsDeclared {
                sort,
                indices,
                fault,
            }
            .at(at)
        };
        if let Some(arg) = args.iter().find(|a| matches!(a.kind, ArgKind::Levels(_))) {
            return Err(NotASignature::TargetTakesNoLevels { sort }.at(arg.upto));
        }
        let shared = own.tele.len() - own.vars.len();
        let params = self.assigned(&own.places.implicit[shared..], &mut args);
        let (after, written) = (args, self.assigned(&it.places.implicit, &mut args));
        if let Some(&Arg {
            kind: ArgKind::Named(label, _),
            ..
        }) = args.first()
        {
            let (name, mut all) = (
                self.name(label.label.name),
                own.places
                    .implicit
                    .iter()
                    .chain(&it.places.implicit)
                    .flatten(),
            );
            if all.any(|p| p.name == name && p.instance != label.instance) {
                let binder = crate::call::binder(name, !label.instance);
                return Err(TypeMismatch::InOtherBrackets {
                    binder,
                    binds: false,
                }
                .at(label.label.at));
            }
        }
        if params.len() < own.vars.len() {
            return Err(wrong(TargetsFault::Parameter {
                nth: (shared + params.len()) as u32 + 1,
            }));
        }
        if written.len() < it.indices.len() || !args.is_empty() {
            let named = after.iter().any(|a| matches!(a.kind, ArgKind::Named(..)));
            return Err(wrong(TargetsFault::Indices {
                given: after.len() as u32,
                named,
            }));
        }
        for ((&x, e), nth) in own.vars.iter().zip(params).zip(shared as u32 + 1..) {
            let own = |e| matches!(self.tree[e], Text::Var(y) if y == x);
            if let Some(e) = e.filter(|&e| !own(e) || self.built_as_a_dimension(e)) {
                return Err(NotASignature::ParameterOfATargetNotUniform { nth }.at(self.tree.at(e)));
            }
            e.into_iter().for_each(|e| self.mark_read(e));
        }
        self.mark_read(t);
        let list = self.m.cut(cx.k.env.list, own.tele.len() as u32);
        let (mut scope, mut all) = (Scope { list, ..cx.k.env }, Vec::new());
        let mut late = Vec::new();
        for ((e, &(_, (_, ty))), &place) in written
            .into_iter()
            .zip(&it.indices)
            .zip(&it.places.implicit)
        {
            let ty = self.m.eval_in(scope, ty);
            let out = match (e, place) {
                (Some(e), _) => self.check(cx, e, Goal::wanted(ty))?,
                // (the later indices may tell its type)
                (_, Some(it)) if it.instance && self.first_open(ty).is_some() => {
                    let (b, out) = self.blank(cx, ty, at, BlankOrigin::StandIn, Role::Instance);
                    late.push((b, ty, it.name));
                    out
                }
                _ => self.left_out_here(cx, ty, at, sort, place.expect("implicit"))?,
            };
            scope = self.m.push_on(scope, out.val);
            all.push(out);
        }
        for (b, ty, name) in late {
            let found = self.look_up(cx, ty, at, (sort, name), self.m.solution(b))?;
            if self.is_open(b) {
                self.fill(b, found);
                self.settle()?;
            }
        }
        Ok(all)
    }

    pub fn own_sort(&self, sig: &Sig, head: TmId) -> Option<u32> {
        let found = |d| sig.sorts.iter().position(|s| s.d == d);
        match self.tree[head] {
            Text::Sibling(d) => found(d).map(|k| k as u32),
            _ => None,
        }
    }

    /// `(ȳ : B̄) → X p̄ ē`
    fn recursive_field(
        &mut self,
        sig: &mut Sig,
        mut cx: Cx,
        under: u32,
        mut t: TmId,
    ) -> Res<Field> {
        let mut doms = Tele::new();
        while let Text::Pi(binders, cod) = self.tree[t] {
            self.mark_read(t);
            for &b in &self.tree[binders] {
                let at = self.tree.at(b.ty);
                if b.kind != BinderKind::Explicit {
                    let (binder, written) = (
                        self.names_of_binder(b)[0].map(Thing::Var),
                        not_explicit(b.kind),
                    );
                    return Err(NotASignature::BinderOfARecursiveFieldNotExplicit {
                        binder,
                        written,
                    }
                    .at(at));
                }
                if self.names_a_member(b.ty) {
                    return Err(NotStrictlyPositive::LeftOfAnArrow.at(at));
                }
                let refuse = |argument, argument_is, ty| {
                    ExpectedType::ArgumentOfARecursiveFieldInNoUniverse {
                        argument,
                        argument_is,
                        ty,
                    }
                };
                doms.extend(self.kan_binder(&mut cx, b, sig, refuse)?);
            }
            t = cod;
        }
        let head = self.head_and_args(t).0;
        if let Some(sort) = self.own_sort(sig, head) {
            let indices = self
                .target(sig, cx, (under, sort), t)?
                .iter()
                .map(|it| (cx.k, it.tm))
                .collect();
            return Ok(Field::Rec {
                doms,
                sort,
                indices,
            });
        }
        let negative = |t| match self.tree[t] {
            Text::Pi(binders, _) => self.tree[binders]
                .iter()
                .find(|b| self.names_a_member(b.ty)),
            _ => None,
        };
        if let Some(b) = self
            .find_text(t, |t| negative(t).is_some())
            .and_then(negative)
        {
            return Err(NotStrictlyPositive::LeftOfAnArrow.at(self.tree.at(b.ty)));
        }
        let operator = self.tree.marks(t).has(Marks::OPERATOR);
        let named = if operator { t } else { head };
        let (written, at) = (self.tree.at(t), self.tree.at(named));
        let a_type = match self.tree[head] {
            Text::Global(g, _) | Text::FromOutside(g) => matches!(
                self.looks.row(g).kernel,
                Kernel::Sort(_) | Kernel::Record(_) | Kernel::Def(_) | Kernel::Sealed(_)
            ),
            it => matches!(
                it,
                Text::Var(_) | Text::Times(_) | Text::Ext(..) | Text::Sub(..)
            ),
        };
        Err(match a_type {
            true => (NestedRecursion::InsideAnotherType { written }.at(at)).in_text(Some(named)),
            false => NotASignature::NotAFieldsForm { written }.at(at),
        })
    }

    /// What is wrong with dimensions that stand in a telescope; `later`: the binders from the first dimension on.
    fn misplaced_dimension(&self, later: &[Binder], cod: TmId) -> Finding {
        use NotASignature::*;
        let (first, dim) = (later[0], |b: &Binder| matches!(self.tree[b.ty], Text::I));
        let names = |all: &[Var]| Vec::from_iter(all.iter().map(|&x| Thing::Var(x)));
        let named = Vec::from_iter(later.iter().flat_map(|b| names(&self.tree[b.vars])));
        let (dimension, dimension_at) = (
            names(&self.tree[first.vars]).first().copied(),
            (self.tree[first.vars].first()).map_or(self.tree.at(first.ty), |&i| self.tree[i].at),
        );
        if let Some(b) = later.iter().find(|b| b.kind != BinderKind::Explicit) {
            let (binder, written) = (
                names(&self.tree[b.vars]).first().copied(),
                not_explicit(b.kind),
            );
            return DimensionNotExplicit {
                binder,
                written,
                is_a_dimension: dim(b),
            }
            .at(self.tree.at(b.ty));
        }
        if let Some(b) = later.iter().find(|b| !dim(b)) {
            return FieldAfterADimension {
                dimension,
                dimension_at,
            }
            .at(self.tree.at(b.ty));
        }
        match self.tree[cod] {
            Text::Pi(..) => FieldAfterADimension {
                dimension,
                dimension_at,
            },
            _ if first.vars.is_empty() => DimensionNotNamed { dimension_at },
            Text::Ext(inner, ..) => DimensionsInSeveralTelescopes {
                outer: named,
                inner: names(&self.tree[inner]),
            },
            Text::Sub(..) => BoundaryInParentheses { dimensions: named },
            _ => DimensionsWithoutABoundary { dimensions: named },
        }
        .at(self.tree.at(cod))
    }

    pub fn constructor(
        &mut self,
        sig: &mut Sig,
        mut cx: Cx,
        sort: u32,
        name: Label,
        mut t: TmId,
    ) -> Res<Con> {
        let (places, fields, indices, dims, boundary, faces_at) = Default::default();
        let mut con = Con {
            name,
            sort,
            fields,
            places,
            indices,
            dims,
            boundary,
            faces_at,
        };
        let declared = Thing::Decl(sig.sorts[sort as usize].d);
        while let Text::Pi(binders, cod) = self.tree[t] {
            self.mark_read(t);
            for (k, &b) in self.tree[binders].iter().enumerate() {
                if let Text::I = self.tree[b.ty] {
                    return Err(self.misplaced_dimension(&self.tree[binders][k..], cod));
                }
                let (names, mut last) = (self.names_of_binder(b), None::<First>);
                if !self.names_a_member(b.ty) {
                    let refuse =
                        |field, field_is, ty| ExpectedType::FieldOfAConstructorInNoUniverse {
                            field,
                            field_is,
                            ty: Some(ty),
                        };
                    let all = self.kan_binder(&mut cx, b, sig, refuse)?;
                    con.fields.extend(
                        names
                            .into_iter()
                            .zip(all)
                            .map(|(x, it)| (x, Field::Ext(it.1))),
                    );
                    continue;
                }
                for x in names {
                    let field = match con
                        .fields
                        .last()
                        .filter(|_| last.is_some_and(|it| it.serves))
                    {
                        Some(it) => it.1.clone(),
                        None => {
                            let (reading, mark) = (self.once_more(cx, last)?, self.mark());
                            let field = self
                                .until_it_ends(|el| el.recursive_field(sig, reading, sort, b.ty))?;
                            self.type_ends(reading, mark)?;
                            last = Some(self.first_reading(b.ty, reading, &field.terms(), mark));
                            field
                        }
                    };
                    con.fields.push((x, field));
                    if let Some(x) = x.filter(|_| b.kind != BinderKind::Explicit) {
                        let (of, it_is) = (declared, NeverInferred::RecursiveField);
                        return Err(ImplicitNotDetermined::ArgumentThatIsNeverInferred {
                            of,
                            it_is,
                        }
                        .at(self.tree[x].at));
                    }
                }
                for &x in &self.tree[b.vars] {
                    self.hover(cx, || crate::hover::Noted::Bound(x));
                }
                cx = self.with_no_entry(cx, &self.tree[b.vars]);
            }
            self.add_places(binders, &mut con.places);
            t = cod;
        }
        let (target, path) = match self.tree[t] {
            Text::Ext(_, a, _) => (Some(a), true),
            _ => match self.tree[self.head_and_args(t).0] {
                Text::Global(g, _) | Text::FromOutside(g) => {
                    return self.spelled_path(sig, cx, con, t, g);
                }
                _ => (Some(t), false),
            },
        };
        if let (Text::Ext(dims, a, _), Some(Text::Pi(..))) =
            (self.tree[t], target.map(|a| self.tree[a]))
        {
            let first = self.tree[dims][0];
            let (dimension, dimension_at) = (Some(Thing::Var(first)), self.tree[first].at);
            return Err(NotASignature::FieldAfterADimension {
                dimension,
                dimension_at,
            }
            .at(self.tree.at(a)));
        }
        if let Text::Ext(dims, ..) = self.tree[t] {
            cx = self.with_no_entry(cx, &self.tree[dims]);
        }
        self.lands(sig, cx, &mut con, target, path)?;
        if let Text::Ext(dims, _, faces) = self.tree[t] {
            self.mark_read(t);
            let dims = Vec::from_iter(self.tree[dims].iter().map(|&i| Called::Var(i)));
            self.boundary_of(
                (sig, cx),
                &mut con,
                &dims,
                crate::data_faces::Faces::Written(faces),
            )?;
        }
        Ok(con)
    }

    /// The constructor's own target; none: the sort at its parameters.
    fn lands(&mut self, sig: &Sig, cx: Cx, con: &mut Con, target: Option<TmId>, path: bool) -> Res {
        use NotASignature::*;
        let Some(t) = target else {
            return Ok(());
        };
        let (head, at, declared) = (
            self.head_and_args(t).0,
            self.tree.at(t),
            Thing::Decl(sig.sorts[con.sort as usize].d),
        );
        let mentions_a_declared_type = self.names_a_member(t);
        Err(match (self.own_sort(sig, head), self.tree[head]) {
            (Some(of), _) if of == con.sort => {
                con.indices = self
                    .target(sig, cx, (of, of), t)?
                    .iter()
                    .map(|it| (cx.k, it.tm))
                    .collect::<Vec<At>>();
                return Ok(());
            }
            (Some(of), _) => EndsInASibling {
                declared_under: declared,
                ends_in: Thing::Decl(sig.sorts[of as usize].d),
            },
            (_, Text::Section(operator, _)) => EndsInASection {
                operator: Thing::Written(self.tree.at(operator)),
                declared,
            },
            _ if path => PathInAnotherType {
                declared,
                mentions_a_declared_type,
            },
            _ => DoesNotEndInItsType {
                declared,
                mentions_a_declared_type,
            },
        }
        .at(at))
    }

    /// Whether the definition's call at its own places comes to a path type over them. `given`: how many of its levels a use here does
    /// not write.
    fn path_shape(&mut self, d: DefId, places: usize, given: u32) -> Result<Shape, NoPathType> {
        use NoPathType::*;
        let levels = self.m.levels_of(d);
        let lv = Lenv::new(self.m.out().identity(levels), Held::NONE);
        let (mut ty, mut vars, mut doms) = (self.m.def_type(d, lv), Vec::new(), Vec::new());
        for l in 0..places as u32 {
            let dom = self.m.pi_dom(ty);
            if matches!(self.m.view(dom), View::ProofSort(_)) {
                return Err(FurtherArguments);
            }
            vars.push(self.m.variable(l, dom).1);
            doms.push(self.m.force(dom));
            ty = self.m.pi_cod(ty, vars[l as usize]);
            ty = self.m.force(ty);
        }
        let it = self.m.call_value(d, lv, &vars);
        let it = self.m.force(it);
        match self.m.view(it) {
            View::Ext(1, ..) => {}
            View::Ext(..) => return Err(SeveralDimensions),
            View::Rigid(d, ..) if self.m.is_sealed(d) => return Err(Sealed),
            View::Rigid(..) => return Err(NotRead),
            _ if it.stuck() && !vars.contains(&it) => return Err(StuckApplication),
            _ => return Err(NotAnExtensionType),
        }
        let dims = self.m.new_dims(places as u32, it);
        let (family, faces) = (self.m.family(it, dims), self.m.boundary(it, dims));
        let place = |el: &mut Self, v| {
            let v = el.m.force(v);
            vars.iter().position(|&x| x == v)
        };
        let (family, mut ends) = (place(self, family).ok_or(FamilyComputed)?, [0; 2]);
        for (end, r) in ends.iter_mut().zip([Val::ZERO, Val::ONE]) {
            let face = self.m.cof_eq(dims.get(0), r);
            let found = [0, 2]
                .into_iter()
                .find(|&k| faces.len() == 4 && faces.get(k) == face);
            let (k, s) = (found.ok_or(NotTheTwoEndpoints)?, self.branches(face)[0]);
            let u = self.on(faces.get(k + 1), s);
            *end = place(self, u).ok_or(EndpointComputed)?;
        }
        if (0..places).any(|k| k != family && !ends.contains(&k)) {
            return Err(FurtherArguments);
        }
        let universe = doms[family].as_universe().ok_or(FamilyNotAType)?;
        if ends.iter().any(|&k| doms[k] != vars[family]) {
            return Err(EndpointNotInTheFamily);
        }
        match levels == given
            || levels == given + 1 && self.m.terms.atom(universe) == Some((given, 0))
        {
            true => Ok(Shape {
                family,
                ends,
                universe,
            }),
            false => Err(OtherLevels),
        }
    }

    /// A constructor's type ends in `h ā` (s4 §4.9).
    fn spelled_path(&mut self, sig: &mut Sig, cx: Cx, mut con: Con, t: TmId, h: Item) -> Res<Con> {
        let (row, at, path_type) = (self.looks.row(h), self.tree.at(t), Thing::Item(h));
        let sort = &sig.sorts[con.sort as usize];
        let declared = Thing::Decl(sort.d);
        let (head, args) = self.head_and_args(t);
        let (mut args, mut written_at) = (&self.tree[args], None);
        let passes = match self.tree[head] {
            Text::Global(_, passes) => Some(passes),
            _ => None,
        };
        let shared = row
            .shared_with(&self.looks.around().blocks)
            .unwrap_or_default();
        let silent = self.passed_silently(cx, h, shared, passes, at)?;
        let mut levels = Vec::from_iter((0..silent.shared.0).map(|p| self.m.level_param(p)));
        levels.extend(&silent.levels);
        let shape = match row.kernel {
            Kernel::Unadmitted => {
                return Err(
                    DependsOnUnadmitted::TypeOfAConstructorEndsInIt { item: path_type }.at(at),
                );
            }
            Kernel::Def(id) | Kernel::Sealed(id) if row.kind == Kind::Def => {
                let d = self.m.def_id(id);
                self.path_shape(d, row.telescope.len(), levels.len() as u32)
            }
            _ => {
                return Err(NotASignature::EndsInAnotherItem {
                    head: path_type,
                    declared,
                }
                .at(at));
            }
        };
        let shape = shape.map_err(|why| {
            NotASignature::EndsInADefinition {
                definition: path_type,
                declared,
                why,
            }
            .at(at)
        })?;
        if silent.places > 0 {
            return Err(TypeMismatch::PathTypeOverTheParametersOfABlock { path_type }.at(at));
        }
        let (takes, mut level) = ((row.level_names.len() - levels.len()) as u32, sig.universe);
        if let Some(&Arg {
            kind: ArgKind::Levels(ls),
            upto,
        }) = args.first()
        {
            if takes != ls.len() as u32 {
                return Err(TypeMismatch::WrongNumberOfLevelArguments {
                    of: path_type,
                    takes,
                    given: ls.len() as u32,
                }
                .at(upto));
            }
            let mut blank = None;
            level = self.level_over(cx, self.tree[ls][0], upto, Some(&mut blank))?;
            if blank.is_some() {
                return Err(CannotInfer::LevelLeftBlank.at(upto));
            }
            (args, written_at) = (&args[1..], Some(upto));
        }
        if let Some(arg) = args.iter().find(|a| matches!(a.kind, ArgKind::Levels(_))) {
            return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(arg.upto));
        }
        let skeleton = self.skeleton_of_row(h, 0);
        let mut places = Vec::from_iter(self.places(skeleton));
        places.resize(row.telescope.len(), None);
        let written = self.assigned(&places, &mut args);
        if let Some(ArgKind::Named(it, _)) = args.first().map(|a| a.kind) {
            let (given, expected, applied) =
                (Thing::Label(it.label.name, it.instance), Vec::new(), None);
            return Err(TypeMismatch::NoImplicitArgumentOfThatName {
                given,
                expected,
                applied,
            }
            .at(it.label.at));
        }
        if written.len() < places.len() {
            return Err(TypeMismatch::PathTypeGivenTooFewArguments {
                path_type,
                nth: written.len() as u32 + 1,
            }
            .at(at));
        }
        if let Some(arg) = args.first() {
            let place = match arg.kind {
                ArgKind::Explicit(e) | ArgKind::Named(_, e) => self.tree.at(e),
                ArgKind::Levels(_) => arg.upto,
            };
            return Err(TypeMismatch::PathTypeGivenTooManyArguments { path_type }.at(place));
        }
        let [Some(a), Some(b)] = shape.ends.map(|k| written[k]) else {
            return Err(TypeMismatch::EndpointsOfAPathTypeLeftImplicit { path_type }.at(at));
        };
        if written[shape.family].is_none() && !sort.indices.is_empty() {
            return Err(NotASignature::FamilyLeftImplicit {
                declared,
                indices: sort.indices.len() as u32,
            }
            .at(at));
        }
        levels.push(level);
        let levels = self.m.levels(&levels);
        let level = self.m.inst_level(shape.universe, levels);
        sig.spelled.push((path_type, level, at, written_at));
        if !self.m.terms.has_blank(sig.universe) {
            self.families_lie_in(sig)?;
        }
        self.mark_read(t);
        self.lands(sig, cx, &mut con, written[shape.family], true)?;
        let i = Called::Hint(self.m.name("i"));
        self.boundary_of(
            (sig, cx),
            &mut con,
            &[i],
            crate::data_faces::Faces::Ends(a, b),
        )?;
        Ok(con)
    }

    /// Each path type so far takes its family in the universe of the declaration.
    pub fn families_lie_in(&mut self, sig: &mut Sig) -> Res {
        for (path_type, l, at, written_at) in std::mem::take(&mut sig.spelled) {
            let ([a, b], cx) = (
                [l, sig.universe].map(|l| self.m.universe_at(l)),
                sig.sorts[0].params.cx,
            );
            if let Compared::Differs(_) =
                self.compare(Site::new(cx, at, Late::Types), None, a, b, false)?
            {
                let (declared, is_in, l) = (
                    Thing::Decl(sig.sorts[0].d),
                    self.show_level(sig.universe),
                    self.show_level(l),
                );
                return Err(match written_at {
                    Some(at) => TypeMismatch::LevelArgumentOfAPathTypeIsAnother {
                        path_type,
                        declared,
                        is_in,
                        given: l,
                    }
                    .at(at),
                    None => TypeMismatch::FamilyOfAPathTypeInAnotherUniverse {
                        path_type,
                        takes_it_in: l,
                        declared,
                        is_in,
                    }
                    .at(at),
                });
            }
        }
        Ok(())
    }
}
