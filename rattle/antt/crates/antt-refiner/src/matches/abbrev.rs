// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns that a definition heads: written out as what its call computes to, and held to be that call (s4 §4.10).

use super::drive::{Left as Left_, Text};
use super::stated::{Left, Wanted};
use super::{Judge, K, V};
use crate::wait::{Ends, Late, Mark, Role, Site};
use crate::{Called, Cx, El, Out, Res};
use antt_matches::sem::*;
use antt_matches::text::{ClauseId, Labels, Named, Pat};
use antt_matches::why::Why;
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{BlankOrigin, DependsOnUnadmitted, LevelOrigin, Matter, Scope, Thing};
use antt_tree::rows::{Block, Kernel};
use antt_tree::syntax::{self, ArgPat, List, PatHead, PatId};
use antt_tree::{Finding, Item, Place as At};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, DefId, Lenv, Name, Node, Ren, Tm, Val, View};
use std::cmp::Reverse;
use std::rc::Rc;

/// A goal of more parts stays as it is.
const GOAL_PARTS: usize = 4096;

/// What the call comes to.
pub enum Shape {
    /// with its explicit fields, each by its position
    Con(ConId, Vec<(usize, Shape)>),
    Tuple(Vec<Shape>),
    /// the explicit argument of this number, and whether it has stood before
    Arg(usize, bool),
}

/// Frees by a loop, since a call may come to a value of any depth.
impl Drop for Shape {
    fn drop(&mut self) {
        let parts = |it: &mut Shape, todo: &mut Vec<Shape>| match it {
            Shape::Con(_, parts) => todo.extend(parts.drain(..).map(|it| it.1)),
            Shape::Tuple(parts) => todo.append(parts),
            Shape::Arg(..) => {}
        };
        let mut todo = Vec::new();
        parts(self, &mut todo);
        while let Some(mut it) = todo.pop() {
            parts(&mut it, &mut todo);
        }
    }
}

pub struct Spelled {
    pub shape: Shape,
    pub takes: usize,
    /// the places of these arguments among all
    places: Vec<usize>,
    pub numbered: super::stated::Numbered,
    ends_in: Val,
}

fn no(item: Item, why: NoPattern, at: At) -> Finding {
    none(Thing::Item(item), why, at)
}

fn none(definition: Thing, why: NoPattern, at: At) -> Finding {
    Scope::DefinitionIsNoPattern { definition, why }.at(at)
}

/// A definition at its levels, with the parameters of the blocks that it shares with the place.
struct Head {
    it: (Thing, At),
    d: (DefId, Lenv),
    shared: Vec<Val>,
    /// at these
    ty: Val,
    /// which places of its telescope a pattern writes
    written: Vec<bool>,
    /// the places that only the types may tell: a `use` line may give them
    of_the_line: usize,
}

impl Shape {
    /// An argument stands in it a second time.
    fn repeats(&self) -> bool {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Tuple(parts) => todo.extend(parts),
                Shape::Arg(_, true) => return true,
                Shape::Arg(..) => {}
            }
        }
        false
    }

    /// The first place of argument `k` is a component.
    fn has_in_a_tuple(&self, k: usize) -> bool {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Tuple(parts)
                    if parts
                        .iter()
                        .any(|it| matches!(*it, Shape::Arg(j, false) if j == k)) =>
                {
                    return true;
                }
                Shape::Tuple(parts) => todo.extend(parts),
                Shape::Arg(..) => {}
            }
        }
        false
    }

    pub fn pattern(&self, el: &mut El, args: &[Pat<K>], at: At) -> Pat<K> {
        el.m.deeper();
        el.m.holds_beside(2 * size_of::<Pat<K>>());
        match self {
            Shape::Con(c, parts) => {
                let names = &el.m.con_of(*c).2.names;
                let instances = Vec::from_iter(
                    (0..names.len()).filter(|&k| el.hidden_field(*c, k) == Some(true)),
                );
                let each = |k: usize| Named {
                    positions: vec![Some(k)],
                    name_at: at,
                    pat: Pat::Variable {
                        name: el.unwritten(names[k]),
                        at,
                    },
                    after: 0,
                    passed_over: true,
                };
                Pat::Con {
                    cons: vec![*c],
                    named: instances.into_iter().map(each).collect(),
                    explicit: parts.iter().map(|it| it.1.pattern(el, args, at)).collect(),
                    at,
                }
            }
            Shape::Tuple(parts) => {
                let parts = parts.iter().map(|it| it.pattern(el, args, at)).collect();
                Pat::Tuple {
                    parts,
                    labels: Labels::places(),
                    at,
                }
            }
            Shape::Arg(k, false) => args[*k].clone(),
            Shape::Arg(_, true) => Pat::Blank {
                at,
                determined: true,
            },
        }
    }
}

impl El<'_, '_> {
    fn defined(&mut self, item: Item, at: At) -> Res<DefId> {
        match self.looks.row(item).kernel {
            Kernel::Def(d) | Kernel::Sealed(d) if !self.looks.stands_by_its_signature(d) => {
                Ok(self.m.def_id(d))
            }
            _ => Err(DependsOnUnadmitted::NotAdmitted {
                item: Thing::Item(item),
            }
            .at(at)),
        }
    }

    /// What the definition's call at variables computes to under the group's line.
    pub fn spelled_out(&mut self, item: Item, at: At) -> Res<Rc<Spelled>> {
        if let Some(known) = self.matches.spelled.get(&item) {
            return Ok(known.clone());
        }
        let (cx, line) = (self.empty_cx(), self.decls.line.clone());
        let cx = self.unfolding(cx, &line);
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let written =
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
        let places = Vec::from_iter(row.telescope.iter().enumerate().map(written));
        let made = self
            .spelling(cx, d, &places)
            .map_err(|why| no(item, why, at))?;
        let made = Rc::new(made);
        self.matches.spelled.insert(item, made.clone());
        Ok(made)
    }

    /// `places`: which of them a pattern writes.
    pub fn spelling(&mut self, cx: Cx, d: DefId, places: &[bool]) -> Result<Spelled, NoPattern> {
        let (zero, levels) = (self.m.level_nat(0), self.m.levels_of(d));
        let lv = Lenv::new(self.m.levels(&vec![zero; levels as usize]), cx.k.held());
        let (mut ty, mut inner) = (self.m.def_type(d, lv), cx);
        let (mut args, mut explicit) = (Vec::new(), Vec::new());
        let mut body = self.m.body_text(d, cx.k.held());
        for &written in places {
            ty = self.m.former(ty);
            let dom = self.m.pi_dom(ty);
            if matches!(self.m.view(dom), View::ProofSort(_)) {
                break;
            }
            // (by the name that the clause gives it)
            let mut name = self.m.terms.binder(self.m.text_in(ty));
            if let Some((t, Node::Lam(_, rest))) = body.take().map(|t| (t, self.m.node(t))) {
                (name, body) = (self.m.terms.binder(t), Some(rest));
            }
            let x;
            (inner, x) = self.bind(inner, Called::Hint(name), dom);
            explicit.extend(written.then_some((x, false)));
            args.push(x);
            ty = self.m.pi_cod(ty, x);
        }
        let call = self.m.call_value(d, lv, &args);
        let shape = self.shape_of(inner, call, &mut explicit, true)?;
        if let Some(k) = explicit.iter().position(|it| !it.1) {
            return Err(NoPattern::Leaves {
                argument: k as u32 + 1,
            });
        }
        Ok(Spelled {
            shape,
            takes: explicit.len(),
            places: (0..args.len()).filter(|&k| places[k]).collect(),
            numbered: Default::default(),
            ends_in: ty,
        })
    }

    /// Where an argument stands again, what the pattern matches at the definition's own type is its call. Where an index equation is
    /// stuck here, that is left to each use.
    pub fn repeats_are_forced(
        &mut self,
        mut cx: Cx,
        it: (Thing, At),
        (d, spelled): (DefId, Spelled),
        (written, shared): (Vec<bool>, usize),
    ) -> Res {
        if !spelled.shape.repeats() {
            return Ok(());
        }
        let levels = (0..self.m.levels_of(d)).map(|k| self.m.level_param(k));
        let levels = Vec::from_iter(levels);
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let (mut ty, mut args, mark) = (self.m.def_type(d, lv), Vec::new(), self.mark());
        for _ in 0..shared {
            let (pi, x);
            pi = self.m.former(ty);
            let dom = self.m.pi_dom(pi);
            (cx, x) = self.bind(
                cx,
                Called::Hint(self.m.terms.binder(self.m.text_in(pi))),
                dom,
            );
            args.push(x);
            ty = self.m.pi_cod(pi, x);
        }
        let mut wanted = vec![Wanted::Nothing; written.len() - shared];
        wanted.push(Wanted::Marked(0));
        let spelled = Rc::new(spelled);
        self.matches.marked = Some(spelled.clone());
        let left = Left::new(cx, &Vec::new()).state(self, ty, &wanted, false);
        self.matches.marked = None;
        let Ok(left) = left else {
            return Ok(());
        };
        let (v, of) = *left.columns.last().expect("what is matched");
        let mut given = vec![[Val::NONE; 2]; spelled.takes];
        if !self.shows(&spelled.shape, v, of, &mut given) {
            return Ok(());
        }
        let head = Head {
            it,
            d: (d, lv),
            shared: args,
            ty,
            written,
            of_the_line: 0,
        };
        let held = self.call_is(left.cx, head, [v, of], &given, mark);
        held.map(drop).map_err(|no| match no.matter {
            Matter::Scope(Scope::DefinitionIsNoPattern {
                why: NoPattern::MatchesMore { matched },
                ..
            }) => none(it.0, NoPattern::Twice { matched }, it.1),
            _ => no,
        })
    }

    fn shape_of(
        &mut self,
        cx: Cx,
        v: Val,
        args: &mut [(Val, bool)],
        head: bool,
    ) -> Result<Shape, NoPattern> {
        self.m.deeper();
        // (a value that is shared is written out)
        self.m.meter.walk(4);
        self.m.holds_beside(size_of::<(usize, Shape)>());
        let v = self.m.force(v);
        match self.m.view(v) {
            _ if self.m.is_native(v) => Err(NoPattern::StopsAtALiteral {
                at: self.show(cx, v),
            }),
            View::Con(c, fields) => {
                let explicit = Vec::from_iter(
                    (0..fields.len()).filter(|&k| self.hidden_field(c, k).is_none()),
                );
                let mut parts = Vec::with_capacity(explicit.len());
                for k in explicit {
                    parts.push((k, self.shape_of(cx, fields.get(k), args, false)?));
                }
                Ok(Shape::Con(c, parts))
            }
            View::Rec(labels, fields)
                if fields.len() != 1 && labels == self.positions(fields.len()) =>
            {
                let each = |part| self.shape_of(cx, part, args, false);
                Ok(Shape::Tuple(
                    fields.iter().map(each).collect::<Result<_, _>>()?,
                ))
            }
            _ if let Some(k) = args.iter().position(|it| it.0 == v).filter(|_| !head) => {
                Ok(Shape::Arg(k, std::mem::replace(&mut args[k].1, true)))
            }
            _ => Err(NoPattern::Stops {
                at: self.show(cx, v),
            }),
        }
    }

    /// `spelled_out` of the definition that heads this pattern, which is to give it its explicit arguments.
    pub fn spelled_for(&mut self, p: PatId, item: Item, args: List<ArgPat>) -> Res<Rc<Spelled>> {
        let at = self.tree.pat_at(p);
        let (it, explicit) = (self.spelled_out(item, at)?, |it| {
            matches!(it, &ArgPat::Explicit(_))
        });
        let (arguments, tree) = (it.takes as u32, self.tree);
        let hypothesis = |(k, arg): (usize, &ArgPat)| matches!(*arg, ArgPat::Explicit(p) if matches!(tree[p], syntax::Pat::Hyp(..)) && it.shape.has_in_a_tuple(k));
        match args.len() == it.takes
            && tree[args].iter().all(explicit)
            && !tree[args].iter().enumerate().any(hypothesis)
        {
            true => Ok(it),
            false => Err(no(item, NoPattern::Takes { arguments }, at)),
        }
    }

    /// Before the group is read.
    pub fn write_out_the_patterns(&mut self) -> Res {
        let (tree, mut all) = (self.tree, Vec::new());
        for p in (0..tree.pats()).rev().map(PatId::new) {
            if let syntax::Pat::Con(PatHead::Def(g), args) = tree[p] {
                let it = self.spelled_for(p, g, args)?;
                let row = self.looks.row(g);
                let plain = row.level_names.is_empty()
                    && matches!(row.kernel, Kernel::Def(_))
                    && !row.telescope.iter().flatten().any(|it| it.instance)
                    && self.shows_its_parameters(g, tree.pat_at(p))?;
                all.extend(plain.then_some((g, tree.pat_at(p), it)));
            }
        }
        let size = |it: &Spelled| Reverse(super::stated::size(&it.shape));
        all.sort_by_key(|it| (size(&it.2), &self.looks.row(it.0).name));
        all.dedup_by_key(|it| it.0);
        self.matches.named = all.into();
        Ok(())
    }

    /// The type in which the definition ends, as it is written, names each parameter of its blocks.
    fn shows_its_parameters(&mut self, g: Item, at: At) -> Res<bool> {
        let (d, row, mut under) = (self.defined(g, at)?, self.looks.row(g), 0);
        let mut ty = self.m.type_text(d);
        while let (true, Node::Pi(_, rest)) = (under < row.telescope.len() as u32, self.m.node(ty))
        {
            (ty, under) = (rest, under + 1);
        }
        let named = |k| k < under && self.m.terms.mentions(ty, under - 1 - k, under - k);
        Ok((0..row.block_params()).all(named))
    }

    pub fn heads_no_case(&self, item: Item, at: At) -> Finding {
        no(item, NoPattern::NoConstructorForACase, at)
    }

    /// What was matched, with the arguments that were read off it, is the definition's call.
    fn is_the_call(
        &mut self,
        cx: Cx,
        it: (Item, At),
        matched: [Val; 2],
        given: &[[Val; 2]],
    ) -> Res<Val> {
        let mark = self.mark();
        let head = self.head_of_a_pattern(cx, it)?;
        self.call_is(cx, head, matched, given, mark)
    }

    fn head_of_a_pattern(&mut self, cx: Cx, (item, at): (Item, At)) -> Res<Head> {
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let head = Thing::Item(item);
        let origin = LevelOrigin::Argument {
            head,
            param: Thing::None,
        };
        let shared = row
            .shared_with(&self.looks.around().blocks)
            .unwrap_or_default();
        let mut levels = Vec::new();
        for k in 0..row.level_names.len() as u32 {
            let l = match k < shared.0 {
                true => self.m.level_param(k),
                false => self.level_blank(at, origin),
            };
            levels.push(self.joined(item, &levels, l, k >= shared.0));
        }
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let (mut ty, mut args) = (self.m.def_type(d, lv), Vec::new());
        for k in 0..shared.1 as usize {
            let pi = self.m.former(ty);
            let dom = self.m.pi_dom(pi);
            args.push(self.block_parameter_at(cx, k, dom, at)?);
            ty = self.m.pi_cod(pi, args[k]);
        }
        let written =
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
        Ok(Head {
            it: (head, at),
            d: (d, lv),
            shared: args,
            ty,
            written: row.telescope.iter().enumerate().map(written).collect(),
            of_the_line: Block::to_the_last_named(&row.blocks).1 as usize,
        })
    }

    fn call_is(
        &mut self,
        cx: Cx,
        it: Head,
        matched: [Val; 2],
        given: &[[Val; 2]],
        mark: Mark,
    ) -> Res<Val> {
        let ((head, at), (d, lv), mut args) = (it.it, it.d, it.shared);
        let (declared, shared, mut given) = (it.ty, args.len(), given.iter());
        let no = move |why| none(head, why, at);
        let site = || {
            let late = Late::Says(Rc::new(move |_, _| no(NoPattern::CannotBeHeld)));
            Site::new(cx, at, late)
        };
        // the value at the type that the definition has for it, or a stand-in while the types are compared
        let at_its = |el: &mut Self, [val, found]: [Val; 2], its| {
            let other = |el: &mut Self, _| {
                let (its, matched) = (el.show(cx, declared), el.show(cx, found));
                no(NoPattern::OfAnotherType { its, matched })
            };
            let out = el.guarded(cx, its, at, |el| {
                el.same(site(), None, [its, found], false, other)?;
                Ok(Out {
                    tm: el.quote(cx, val),
                    val,
                })
            });
            out.map(|it| it.val)
        };
        let (mut ty, mut apart) = (declared, false);
        for &written in &it.written[shared..] {
            ty = self.m.former(ty);
            let dom = self.m.pi_dom(ty);
            if matches!(self.m.view(dom), View::ProofSort(_)) {
                break;
            }
            let fits = written.then(|| at_its(self, *given.next().expect("an argument"), dom));
            let arg = match fits {
                Some(Ok(it)) => it,
                Some(Err(no)) if !self.wording || !matches!(no.matter, Matter::Scope(_)) => {
                    return Err(no);
                }
                _ if self.binder_sort(dom).is_some() => return Err(no(NoPattern::CannotBeHeld)),
                _ => {
                    // (an argument of another type is told after the type of the whole)
                    apart |= written;
                    let what = BlankOrigin::Implicit {
                        head,
                        binder: Thing::None,
                        by_result: false,
                    };
                    self.blank(cx, dom, at, what, Role::Free).1.val
                }
            };
            args.push(arg);
            ty = self.m.pi_cod(ty, arg);
        }
        let (found, call) = (at_its(self, matched, ty)?, self.m.call_value(d, lv, &args));
        let more = |el: &mut Self, _| {
            let matched = el.show(cx, matched[0]);
            no(NoPattern::MatchesMore { matched })
        };
        if apart {
            return Err(more(self, None));
        }
        // (a `use` line may give what the module takes, so that is not read off the value)
        let passed = args.get(shared..it.of_the_line).unwrap_or_default();
        let open = |el: &mut Self| passed.iter().any(|&it| el.first_open(it).is_some());
        let untold = open(self);
        self.same(site(), Some(ty), [call, found], false, more)?;
        self.settle()?;
        if untold {
            return Err(match open(self) {
                true => no(NoPattern::CannotBeHeld),
                false => more(self, None),
            });
        }
        // (an argument that the match does not tell is not told by its type)
        for b in (mark.blanks..self.mark().blanks).map(BlankId) {
            let (k, ty) = (self.m.row(b).cx, self.m.row(b).ty);
            if self.is_open(b)
                && self.role(b) == Role::Free
                && self.m.only_element(k.depth, ty).is_some()
            {
                return Err(no(NoPattern::CannotBeHeld));
            }
        }
        self.horizon(mark, Ends::ItsOwn)?;
        match self.unsolved(mark).is_empty() {
            true => Ok(call),
            false => Err(no(NoPattern::CannotBeHeld)),
        }
    }

    /// The type that a body is checked against, with calls for the constructors that the group's patterns name so.
    pub fn goal_by_the_names(&mut self, cx: Cx, goal: Val) -> Val {
        if self.matches.named.is_empty() {
            return goal;
        }
        let mut parts = Map::default();
        self.by_the_names(cx, [goal, Val::NONE], false, &mut parts);
        if parts.len() > GOAL_PARTS {
            return goal;
        }
        let found = self.by_the_names(cx, [goal, Val::NONE], true, &mut Map::default());
        found.map_or(goal, |t| self.eval(cx, t))
    }

    /// None: as it stands. `ty`: `NONE` if it is not known. Without `puts` the parts are only counted.
    fn by_the_names(
        &mut self,
        cx: Cx,
        [v, ty]: [Val; 2],
        puts: bool,
        done: &mut Map<(Val, Val, u32), Option<Tm>>,
    ) -> Option<Tm> {
        let v = self.m.open(v);
        let built = matches!(self.m.view(v), View::Con(..) | View::Rec(..));
        let ty = if built { self.m.force(ty) } else { Val::NONE };
        if !puts && (done.len() > GOAL_PARTS || done.insert((v, ty, cx.depth()), None).is_some()) {
            return None;
        }
        if let Some(&known) = done.get(&(v, ty, cx.depth())).filter(|_| puts) {
            return known;
        }
        self.m.deeper();
        let (mut whole, mut parts) = (v, Vec::new());
        if let (true, View::Con(..), View::Data(..)) = (puts, self.m.view(v), self.m.view(ty)) {
            whole = self.as_a_call(cx, v, ty).unwrap_or(v);
        }
        match (self.m.view(whole), self.m.view(ty)) {
            (View::Pi(..), _) if self.partial(v).is_none() => {
                let dom = self.m.pi_dom(v);
                let (inner, x) = self.bind(cx, Called::Hint(Name(0)), dom);
                parts = vec![
                    (cx, dom, Val::NONE),
                    (inner, self.m.pi_cod(v, x), Val::NONE),
                ];
            }
            (View::Proj(r, _), _) => parts.push((cx, r, Val::NONE)),
            (View::Con(_, all), View::Data(..)) | (View::Rec(_, all), View::RecTy(..)) => {
                let which = self
                    .m
                    .as_con(v)
                    .map_or(FIELDS, |it| self.m.con_ref(it.0).at);
                let each = |k| {
                    (
                        cx,
                        all.get(k),
                        self.m.entry_type(ty, which, k, |_, j| all.get(j)),
                    )
                };
                parts = (0..all.len()).map(each).collect();
            }
            (
                View::App(..)
                | View::Call(..)
                | View::Rigid(..)
                | View::Data(..)
                | View::Record(..),
                _,
            ) => {
                let (mut of, all) = self.m.function(whole);
                for arg in all.iter() {
                    of = self.m.force(of);
                    parts.push((cx, arg, self.m.pi_dom(of)));
                    of = self.m.pi_cod(of, arg);
                }
            }
            _ => {}
        }
        let new = parts
            .iter()
            .map(|&(cx, v, ty)| self.by_the_names(cx, [v, ty], puts, done));
        let new = Vec::from_iter(new);
        let found = (whole != v || new.iter().any(Option::is_some)).then(|| {
            let all = (parts.iter().zip(new))
                .map(|(it, new)| new.unwrap_or_else(|| self.quote(it.0, it.1)));
            let all = Vec::from_iter(all);
            let head = match self.m.view(whole) {
                View::Pi(..) => {
                    let name = self.m.terms.binder(self.m.text_in(whole));
                    return self.m.out().pi(name, all[0], all[1]);
                }
                View::Proj(_, label) => return self.mk(Node::Proj(all[0], label)),
                View::Con(c, _) => return self.mk(Node::Con(c, &all)),
                View::Rec(labels, _) => return self.mk(Node::Rec(labels, &all)),
                View::App(f, _) => self.quote(cx, f),
                _ => self.m.constant_node(whole),
            };
            self.m.out().app(head, &all)
        });
        done.insert((v, ty, cx.depth()), found);
        found
    }

    /// The call of the first such name that the value is.
    fn as_a_call(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
        for (g, at, it) in &*self.matches.named.clone() {
            let mut given = vec![[Val::NONE; 2]; it.takes];
            if self.shows(&it.shape, v, ty, &mut given) {
                let (trial, mark) = (self.begin_trial(), self.mark());
                // (a parameter that the types do not show stays out of the goal)
                let head = self.head_of_a_pattern(cx, (*g, *at)).map(|it| Head {
                    shared: Vec::new(),
                    ty: self.m.def_type(it.d.0, it.d.1),
                    of_the_line: self.looks.row(*g).block_params() as usize,
                    ..it
                });
                let call = head.and_then(|it| self.call_is(cx, it, [v, ty], &given, mark));
                let call = call.map(|call| self.quote(cx, call));
                let held = self.drop_trial(trial).is_nothing();
                if let (Ok(call), true) = (call.inspect_err(|no| self.passes_over(no)), held) {
                    let call = self.eval(cx, call);
                    return Some(self.m.open(call));
                }
            }
        }
        None
    }

    fn shows(&mut self, shape: &Shape, v: Val, ty: Val, given: &mut [[Val; 2]]) -> bool {
        self.m.meter.probe();
        let v = self.m.open(v);
        if let Shape::Arg(k, again) = *shape {
            given[k] = if again { given[k] } else { [v, ty] };
            return true;
        }
        let of = self.m.force(ty);
        let (all, which, parts) = match (shape, self.m.view(v), self.m.view(of)) {
            (Shape::Tuple(none), ..) if none.is_empty() => return true,
            (Shape::Con(c, parts), View::Con(d, all), View::Data(..)) if *c == d => (
                all,
                self.m.con_ref(d).at,
                Vec::from_iter(parts.iter().map(|it| (it.0, &it.1))),
            ),
            (Shape::Tuple(parts), View::Rec(_, all), View::RecTy(..) | View::Record(..))
                if parts.len() == all.len() =>
            {
                (all, FIELDS, Vec::from_iter(parts.iter().enumerate()))
            }
            _ => return false,
        };
        parts.into_iter().all(|(k, part)| {
            let ty = self.m.entry_type(of, which, k, |_, j| all.get(j));
            self.shows(part, all.get(k), ty, given)
        })
    }
}

/// The type over which a clause's left side is stated, and what it writes there.
fn left_of(el: &mut El, text: &Text, cases_of: Option<ConId>, clause: usize) -> (Val, Vec<Wanted>) {
    match text.clauses[clause].left {
        Left_::Clause(member, pats, columns) => {
            let (d, ty) = text.members[member as usize];
            (ty, Left::of_a_clause(el, d, pats, columns as usize))
        }
        Left_::Case(pat) => {
            let sort = cases_of.map_or(0, |c| el.m.con_of(c).2.sort as usize);
            let (ty, before) = text.over[sort.min(text.over.len() - 1)];
            (
                ty,
                [vec![Wanted::Nothing; before], vec![Wanted::Pat(pat)]].concat(),
            )
        }
    }
}

impl Judge<'_, '_, '_> {
    /// The text of the value; of a call of a `pattern abbrev`, what it stands for over the texts of its arguments.
    pub fn text_written_out(&mut self, v: V) -> Option<(Tm, antt_values::Cx)> {
        let (tm, cx) = self.text_of(v)?;
        let mut tm = self.el.m.zonk(cx, tm);
        while let Node::The(_, inner) | Node::InS(inner) = self.el.m.node(tm) {
            tm = inner;
        }
        let (head, args) = antt_values::data::spine(self.el.m.terms, tm);
        let call = |el: &mut El| {
            let d = el.m.terms.def(head)?.0;
            let all = Vec::from_iter(el.matches.spelled.sorted().into_iter().map(|it| *it.0));
            let (g, [left_out, kept]) = all
                .into_iter()
                .find_map(|g| Some((g, el.cited_by(g, d)?)))?;
            let it = el.matches.spelled[&g].clone();
            let args = (it.places.iter()).map(|&k| args.get(k - left_out + kept).copied());
            Some((args.collect::<Option<Vec<_>>>()?, it))
        };
        let Some((args, it)) = call(self.el) else {
            return Some((tm, cx));
        };
        let v = self.amb(v.val);
        Some((self.over_texts(cx, &it.shape, v, &args)?, cx))
    }

    fn over_texts(
        &mut self,
        cx: antt_values::Cx,
        shape: &Shape,
        v: Val,
        args: &[Tm],
    ) -> Option<Tm> {
        self.el.m.meter.probe();
        let v = self.el.m.force(v);
        Some(match (shape, self.el.m.view(v)) {
            (&Shape::Arg(k, _), _) => args[k],
            (Shape::Tuple(none), _) if none.is_empty() => self.el.m.read(&Ren::own(cx), v).ok()?,
            (Shape::Con(c, parts), _) => {
                let fields = self.el.m.as_con(v)?.1;
                let each = |(k, field)| match parts.iter().find(|it| it.0 == k) {
                    Some(it) => self.over_texts(cx, &it.1, field, args),
                    None => self.el.m.read(&Ren::own(cx), field).ok(),
                };
                let all = fields
                    .iter()
                    .enumerate()
                    .map(each)
                    .collect::<Option<Vec<_>>>()?;
                self.el.mk(Node::Con(*c, &all))
            }
            (Shape::Tuple(parts), View::Rec(labels, fields)) => {
                let each = |(part, field)| self.over_texts(cx, part, field, args);
                let all = parts
                    .iter()
                    .zip(fields.iter())
                    .map(each)
                    .collect::<Option<Vec<_>>>()?;
                self.el.mk(Node::Rec(labels, &all))
            }
            _ => return None,
        })
    }

    /// A definition's name stands at another data or record type than the definition ends in.
    pub fn misfit_of_a_definition(&mut self, why: &Why<K>) -> Option<Finding> {
        let at = match why {
            // (a clause that stands whole in an overlap and is not held would not pass without it)
            Why::Overlap {
                clauses,
                whole_from,
                ..
            } => {
                let (whole, none) = (&clauses[*whole_from..], Vec::new());
                return whole.iter().find_map(|it| self.held(it.id, &none).err());
            }
            Why::WrongConstructor { place: at, .. }
            | Why::NotData { pattern: at, .. }
            | Why::ExpectedRecord { pattern: at, .. }
            | Why::TupleArity { pattern: at, .. } => *at,
            _ => return None,
        };
        // (a host may give several one place)
        let here = |&k: &usize| self.text.uses[k].iter().any(|it| it.1 == at);
        let all = Vec::from_iter((0..self.text.uses.len()).filter(here));
        all.into_iter().find_map(|k| self.misfit_in(k, at))
    }

    fn misfit_in(&mut self, clause: usize, at: At) -> Option<Finding> {
        let (text, el, none) = (self.text, &mut *self.el, Vec::new());
        let (ty, wanted) = left_of(el, text, self.drive.cases_of, clause);
        let mut left = Left::new(text.outer, &none);
        left.state(el, ty, &wanted, text.under_a_motive.is_some())
            .ok();
        let head = |el: &mut El, ty| {
            let ty = el.m.former(ty);
            match el.m.view(ty) {
                View::Data(d, sort, ..) => Some((d.0, sort + 1)),
                View::Record(r, ..) => Some((r.0, 0)),
                View::RecTy(..) => Some((u32::MAX, 0)),
                _ => None,
            }
        };
        left.heads(el).into_iter().find_map(|(p, cx, matched)| {
            let syntax::Pat::Con(PatHead::Def(item), _) = el.tree[p] else {
                unreachable!("headed by a definition")
            };
            let ends_in = el.spelled_out(item, at).ok()?.ends_in;
            (el.tree.pat_at(p) == at && head(el, matched)? != head(el, ends_in)?).then_some(())?;
            let its = el.head_of_a_pattern(cx, (item, at)).ok()?.ty;
            let (its, matched) = (el.show(cx, its), el.show(cx, matched));
            Some(no(item, NoPattern::OfAnotherType { its, matched }, at))
        })
    }

    /// Each definition that heads a pattern of the clause is its call in this case.
    pub fn takes(&mut self, clause: ClauseId, covers: &Covers<K>) -> Ask<()> {
        self.going()?;
        if let Left_::Clause(member, ..) = self.text.clauses[clause.0 as usize].left {
            self.drive.member = member as usize;
        }
        if self.drive.dry {
            return Ok(());
        }
        let held = self.held(clause, covers);
        self.told.in_a_copy = held.is_err() && !covers.is_empty();
        self.outside(held)
    }

    fn held(&mut self, clause: ClauseId, covers: &Covers<K>) -> Res {
        let (text, el) = (self.text, &mut *self.el);
        el.pass_over_no_case(text.clauses[clause.0 as usize].body);
        let Some(&(item, at)) = text.uses[clause.0 as usize].first() else {
            return Ok(());
        };
        let (tree, cx, motive) = (el.tree, text.outer, text.under_a_motive.is_some());
        let (ty, wanted) = left_of(el, text, self.drive.cases_of, clause.0 as usize);
        match Left::new(cx, covers).state(el, ty, &wanted, motive) {
            Err(_) => Err(no(item, NoPattern::CannotBeHeld, at)),
            Ok(mut left) => {
                for &(x, v, _) in &left.names {
                    if let View::Var(level) = el.m.view(v) {
                        left.cx = el.rename(left.cx, x, crate::Named::Level(level));
                    }
                }
                let mut whole = left.spelled.iter().filter(|it| it.1.is_none());
                whole.try_for_each(|&(p, _, matched)| {
                    let syntax::Pat::Con(PatHead::Def(item), args) = tree[p] else {
                        unreachable!("headed by a definition")
                    };
                    let arg = |k| left.spelled.iter().find(|it| (it.0, it.1) == (p, Some(k)));
                    let given = (0..args.len()).map(|k| Some(arg(k)?.2));
                    let (given, at) = (given.collect::<Option<Vec<_>>>(), tree.pat_at(p));
                    // (what is matched has no place for one of them)
                    let Some(given) = given else {
                        let its = el.head_of_a_pattern(left.cx, (item, at))?.ty;
                        let (its, matched) = (el.show(left.cx, its), el.show(left.cx, matched[1]));
                        return Err(no(item, NoPattern::OfAnotherType { its, matched }, at));
                    };
                    el.is_the_call(left.cx, (item, at), matched, &given)
                        .map(drop)
                })
            }
        }
    }
}
