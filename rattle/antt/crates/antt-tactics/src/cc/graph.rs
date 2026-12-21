// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms in sight, each at its type, with their parts.
//!
//! All are terms of one context, well typed and with no names of binders, so that two which are written alike are one node of the store.

use super::Cc;
use super::shares::Bound;
use antt_values::{ConId, FIELDS, Labels, Lenv, Levels, Map, Name, Node, Set, Tag, Tm, Val, View};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Id(pub u32);

impl Id {
    /// in the place of a part that is still being read
    pub const NONE: Id = Id(u32::MAX);

    pub fn ix(self) -> usize {
        self.0 as usize
    }
}

/// The steps for a type while the cheap means last.
const AT_A_GLANCE: u64 = 2_000;

/// How a term is built of its parts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// a function and one argument
    App,
    Proj(Name),
    Con(ConId),
    Rec(Labels),
    /// An eliminator at its parameters, motives and methods. The λs that bind what it hands over belong to the shape, which has stars for the others.
    Cases(Tm),
    /// no parts
    Whole,
}

impl Shape {
    /// Two words that terms share if they have one shape.
    pub fn words(self, term: Tm) -> [u32; 2] {
        match self {
            Shape::App => [0, 0],
            Shape::Proj(label) => [1, label.0],
            Shape::Con(c) => [2, c.0],
            Shape::Rec(labels) => [3, labels.0],
            Shape::Cases(it) => [4, it.0],
            Shape::Whole => [5, term.0],
        }
    }
}

/// What is applied or projected, under all.
#[derive(Clone, Copy, PartialEq)]
pub enum Root {
    /// a definition that unfolds, or a native operation
    Call,
    Match,
    Rigid,
}

/// Where a term stands, which gives the type of one that does not tell it.
#[derive(Clone, Copy)]
pub enum Place {
    At(Val),
    /// the argument of this function
    ArgumentOf(Id),
    /// the part of this number
    PartOf(Id, u32),
    /// applied or projected
    Head,
}

#[derive(Clone)]
pub struct Term {
    pub term: Tm,
    pub shape: Shape,
    parts: [u32; 2],
    /// its type follows from the term
    pub tells: bool,
    place: Place,
    /// `NONE`: not asked yet; `DEAD`: not to be had
    ty: Val,
    val: Val,
    /// the type of one that does not tell it, as a term in sight, once it was wanted
    pub of: Option<Id>,
    /// it stands as a side, an argument or a field
    pub whole: bool,
    /// its normal form, once that was read
    pub normal: Option<Id>,
    /// it was met in a type alone, and is not computed
    aside: bool,
    /// a definition may unfold in it
    pub may_compute: bool,
    /// The variables, as a term's mask has them, that it names where congruence does not reach; `None` if it has no such place.
    pub hides: Option<u64>,
    pub root: Root,
}

#[derive(Clone, Default)]
pub struct Graph {
    terms: Vec<Term>,
    parts: Vec<Id>,
    /// the first term of each spelling, and the others by their types
    spelled: Map<Tm, Id>,
    at_types: Map<(Tm, Id), Id>,
    /// the types that were read, by their values
    types: Map<Val, Id>,
    /// of pairs of them, whether they convert
    compared: Map<[Id; 2], bool>,
    /// those whose normal forms are too long to read
    pub too_long: Set<Id>,
    /// pairs of terms that are built alike, at types that were not seen to be one
    pub at_two_types: Vec<[Id; 2]>,
    /// pairs of terms whose types took long to read, and these types
    long_types: Vec<[Id; 2]>,
    glanced_at: Set<[Id; 2]>,
    /// the terms that may be computed, each after its parts
    pub order: Vec<Id>,
}

impl std::ops::Index<Id> for Graph {
    type Output = Term;

    fn index(&self, n: Id) -> &Term {
        &self.terms[n.ix()]
    }
}

impl std::ops::IndexMut<Id> for Graph {
    fn index_mut(&mut self, n: Id) -> &mut Term {
        &mut self.terms[n.ix()]
    }
}

impl Graph {
    pub fn ids(&self) -> impl Iterator<Item = Id> + use<> {
        (0..self.terms.len() as u32).map(Id)
    }

    pub fn len(&self) -> usize {
        self.terms.len()
    }

    pub fn parts(&self, n: Id) -> &[Id] {
        let [from, to] = self[n].parts;
        &self.parts[from as usize..to as usize]
    }

    /// Whether a term of this spelling is in sight.
    pub fn has(&self, t: Tm) -> bool {
        self.spelled.contains_key(&t)
    }

    /// A constructor's application, a literal or a record value.
    pub fn is_built(&self, n: Id) -> bool {
        matches!(self[n].shape, Shape::Con(_) | Shape::Rec(_)) || self.is_literal(n)
    }

    pub fn is_literal(&self, n: Id) -> bool {
        self[n].shape == Shape::Whole && antt_values::Machine::is_literal(self[n].val)
    }
}

/// How a term is taken in.
#[derive(Clone, Copy, PartialEq)]
pub enum Met {
    /// as it is written, or as far as it has been computed
    Written,
    /// it is a normal form, and so are its parts
    Normal,
    /// in a type
    InAType,
}

impl Cc<'_, '_, '_> {
    /// The value, of this type, as it is written, with its calls folded.
    pub fn written(&mut self, v: Val, ty: Val) -> Tm {
        self.tc.normal(self.cx, v, ty, false).unwrap_or_else(|| {
            let t = self.tc.m.quote_at(self.cx, v, ty);
            self.tc.unnamed(t)
        })
    }

    /// The same, taken into sight.
    pub fn read(&mut self, v: Val, ty: Val) -> Id {
        let named = self.tc.evaluated(self.cx, v, ty);
        let named = named.unwrap_or_else(|| self.tc.m.quote_at(self.cx, v, ty));
        let t = self.tc.unnamed(named);
        self.named.extend((t != named).then_some([t, named]));
        self.take(t, Place::At(ty), Met::Written)
    }

    /// Takes a term into sight, with its parts. It has to be well typed, and to have no names of binders.
    pub fn take(&mut self, t: Tm, place: Place, met: Met) -> Id {
        self.tc.m.meter.probe();
        let mut open = match self.begin(t, place, met) {
            Ok(known) => return known,
            Err(new) => vec![(new, 0)],
        };
        loop {
            let &(n, k) = open.last().expect("a term");
            let done = if k < self.s.graph.parts(n).len() {
                let (part, place) = self.part(n, k);
                match self.begin(part, place, met) {
                    Ok(known) => known,
                    Err(new) => {
                        open.push((new, 0));
                        continue;
                    }
                }
            } else {
                self.end(n);
                open.pop();
                n
            };
            let Some((above, k)) = open.last_mut() else {
                return done;
            };
            let at = self.s.graph[*above].parts[0] as usize + *k;
            self.s.graph.parts[at] = done;
            *k += 1;
        }
    }

    fn shape_of(&mut self, t: Tm) -> (Shape, usize) {
        let m = &mut *self.tc.m;
        match m.node(t) {
            Node::App(f, args)
                if let Node::Elim(d, .., shared, _) = m.node(f)
                    && args.len() == shared as usize =>
            {
                let (terms, data) = (m.terms, m.data(d));
                let star = m.out().mk(Node::Star);
                let binds = (data.params.iter().map(|_| false))
                    .chain(data.sorts.iter().map(|_| true))
                    .chain(data.cons.iter().map(|it| !it.fields.is_empty()));
                let kept = |(&it, binds)| {
                    if binds && terms.lams(it).0 > 0 {
                        it
                    } else {
                        star
                    }
                };
                let args = Vec::from_iter(args.iter().zip(binds).map(kept));
                let parts = args.iter().filter(|&&it| it == star).count();
                (Shape::Cases(m.out().app(f, &args)), parts)
            }
            Node::App(..) => (Shape::App, 2),
            Node::Proj(_, label) => (Shape::Proj(label), 1),
            Node::Con(c, fields) => (Shape::Con(c), fields.len()),
            Node::Rec(labels, fields) => (Shape::Rec(labels), fields.len()),
            _ => (Shape::Whole, 0),
        }
    }

    /// Of an eliminator at its cases, the place of part `k` among the arguments.
    fn among_cases(&self, cases: Tm, k: usize) -> usize {
        let terms = self.tc.m.terms;
        let stars =
            (terms.children(cases)[1..].iter().zip(0..)).filter(|it| terms.lams(*it.0).0 == 0);
        stars.map(|it| it.1).nth(k).expect("a part")
    }

    fn part(&mut self, n: Id, k: usize) -> (Tm, Place) {
        let (t, within) = (self.s.graph[n].term, Place::PartOf(n, k as u32));
        let all = self.tc.m.terms.children(t);
        match self.s.graph[n].shape {
            Shape::App if k == 0 => (self.tc.app(all[0], &all[1..all.len() - 1]), Place::Head),
            Shape::App => (
                all[all.len() - 1],
                Place::ArgumentOf(self.s.graph.parts(n)[0]),
            ),
            Shape::Proj(_) => (all[0], Place::Head),
            Shape::Cases(cases) => (all[1 + self.among_cases(cases, k)], within),
            _ => (all[k], within),
        }
    }

    /// The term over other parts, all under `depth` more variables.
    pub fn remade(&mut self, shape: Shape, parts: &[Tm], depth: u32) -> Tm {
        match shape {
            Shape::App => self.tc.app(parts[0], &parts[1..]),
            Shape::Proj(label) => self.tc.mk(Node::Proj(parts[0], label)),
            Shape::Con(c) => self.tc.mk(Node::Con(c, parts)),
            Shape::Rec(labels) => self.tc.mk(Node::Rec(labels, parts)),
            Shape::Cases(cases) => {
                let (cases, mut parts) = (self.tc.m.shift(cases, depth), parts.iter());
                let (terms, all) = (self.tc.m.terms, self.tc.m.terms.children(cases));
                let put = |&it: &Tm| match terms.lams(it).0 {
                    0 => *parts.next().expect("a part"),
                    _ => it,
                };
                let args = Vec::from_iter(all[1..].iter().map(put));
                self.tc.app(all[0], &args)
            }
            Shape::Whole => unreachable!("no parts"),
        }
    }

    /// Whether the constructor builds one type alone.
    fn has_one_type(&mut self, c: ConId) -> bool {
        let (_, data, con, _) = self.tc.m.con_of(c);
        data.levels == 0
            && data.params.is_empty()
            && data.sorts[con.sort as usize].indices.is_empty()
    }

    /// `Ok`: it is in sight. `Err`: it is new, and its parts are to be read.
    fn begin(&mut self, t: Tm, place: Place, met: Met) -> Result<Id, Id> {
        let tells = match self.tc.m.node(t) {
            Node::Con(c, _) => self.has_one_type(c),
            _ => self.tc.m.infers(t),
        };
        let (whole, mut ty, mut of) = (!matches!(place, Place::Head), Val::NONE, None);
        let found = match self.s.graph.spelled.get(&t).copied() {
            Some(first) if !tells => {
                ty = self.type_at(place);
                (self.ty(first) == ty).then_some(first).or_else(|| {
                    of = self.type_in_sight(ty);
                    let first = (self.type_of(first) == Some(of?)).then_some(first);
                    first.or(self.s.graph.at_types.get(&(t, of?)).copied())
                })
            }
            found => found,
        };
        if let Some(n) = found {
            self.met_again(n, whole, met);
            return Ok(n);
        }
        self.tc.spend(1);
        let ((shape, parts), m) = (self.shape_of(t), &mut *self.tc.m);
        let val = match m.node(t) {
            Node::Nat(_) | Node::Big(_) | Node::Char(_) | Node::Str(_) => m.eval_in(self.cx.env, t),
            _ => Val::NONE,
        };
        let graph = &mut self.s.graph;
        let (n, from) = (Id(graph.len() as u32), graph.parts.len());
        graph.parts.resize(from + parts, Id::NONE);
        graph.terms.push(Term {
            term: t,
            shape,
            parts: [from as u32, (from + parts) as u32],
            tells,
            place,
            ty,
            val,
            of,
            whole,
            normal: (met == Met::Normal).then_some(n),
            aside: met == Met::InAType,
            may_compute: false,
            hides: None,
            root: Root::Rigid,
        });
        graph.spelled.entry(t).or_insert(n);
        graph.at_types.extend(of.map(|of| ((t, of), n)));
        self.s.classes.add(graph, n);
        if parts > 0 {
            return Err(n);
        }
        self.end(n);
        Ok(n)
    }

    fn end(&mut self, n: Id) {
        let (graph, m) = (&self.s.graph, &mut *self.tc.m);
        let itself = match (graph[n].shape, m.node(graph[n].term)) {
            (Shape::Whole, Node::Def(..)) => {
                let it = m.eval_in(self.cx.env, graph[n].term);
                it.waits() || m.is_operation(it)
            }
            (Shape::Whole, Node::Elim(..)) | (Shape::Cases(_), _) => true,
            (Shape::Whole, _) => !m.terms.children(graph[n].term).is_empty(),
            _ => false,
        };
        let may = itself || graph.parts(n).iter().any(|&it| graph[it].may_compute);
        let own = match graph[n].shape {
            Shape::Cases(it) => Some(m.terms.mask(it)),
            Shape::Whole if !m.terms.children(graph[n].term).is_empty() => {
                Some(m.terms.mask(graph[n].term))
            }
            _ => None,
        };
        let hidden = graph.parts(n).iter().filter_map(|&it| graph[it].hides);
        let hides = hidden.chain(own).reduce(|a, b| a | b);
        let root = match (graph[n].shape, m.node(graph[n].term)) {
            (Shape::App | Shape::Proj(_), _) => graph[graph.parts(n)[0]].root,
            (Shape::Cases(_), _) | (_, Node::Elim(..)) => Root::Match,
            (_, Node::Def(..)) if itself => Root::Call,
            _ => Root::Rigid,
        };
        let it = &mut self.s.graph[n];
        (it.may_compute, it.hides, it.root) = (may, hides, root);
        self.s.classes.sign(&self.s.graph, n);
        if !self.s.graph[n].aside {
            self.s.graph.order.push(n);
        }
        self.notes_its_short_form(n);
    }

    fn met_again(&mut self, n: Id, whole: bool, met: Met) {
        let graph = &mut self.s.graph;
        if whole && !std::mem::replace(&mut graph[n].whole, true) && !graph[n].aside {
            self.s.forms.stands_whole(n);
        }
        let mut todo = vec![(n, false)];
        while let Some((n, parts_done)) = todo.pop() {
            let it = &mut graph[n];
            if parts_done {
                graph.order.push(n);
            } else if met == Met::Normal && it.normal.is_none() || met != Met::InAType && it.aside {
                if met == Met::Normal {
                    it.normal.get_or_insert(n);
                }
                todo.extend(std::mem::take(&mut it.aside).then_some((n, true)));
                let parts = graph.parts(n).iter().rev().filter(|&&it| it != Id::NONE);
                todo.extend(parts.map(|&it| (it, false)));
            }
        }
    }

    /// Its value, with calls folded.
    pub fn val(&mut self, n: Id) -> Val {
        let mut todo = vec![n];
        while let Some(&n) = todo.last() {
            let graph = &self.s.graph;
            let by_parts = !matches!(graph[n].shape, Shape::Whole | Shape::Cases(_));
            let unread = graph.parts(n).contains(&Id::NONE);
            let waits = |it: &&Id| graph[**it].val == Val::NONE;
            let before = todo.len();
            if graph[n].val == Val::NONE && by_parts && !unread {
                todo.extend(graph.parts(n).iter().filter(waits));
            }
            if todo.len() > before {
                continue;
            }
            todo.pop();
            if graph[n].val != Val::NONE {
                continue;
            }
            let parts = || Vec::from_iter(graph.parts(n).iter().map(|&it| graph[it].val));
            let m = &mut *self.tc.m;
            let v = match graph[n].shape {
                _ if unread || !by_parts => m.eval_in(self.cx.env, graph[n].term),
                Shape::App => m.app(parts()[0], parts()[1]),
                Shape::Proj(label) => m.proj(parts()[0], label),
                Shape::Con(c) => m.con_value(c, &parts()),
                Shape::Rec(labels) => m.record_value(labels, &parts()),
                _ => unreachable!("by parts"),
            };
            self.s.graph[n].val = v;
        }
        self.s.graph[n].val
    }

    /// Its type; `DEAD` if there is none to be had.
    pub fn ty(&mut self, n: Id) -> Val {
        self.tc.m.meter.probe();
        let mut todo = vec![n];
        while let Some(&n) = todo.last() {
            let it = &self.s.graph[n];
            let on = match (it.tells, it.shape, it.place) {
                (true, Shape::App | Shape::Proj(_), _) => Some(self.s.graph.parts(n)[0]),
                (false, _, Place::ArgumentOf(it) | Place::PartOf(it, _)) => Some(it),
                _ => None,
            };
            let waits = |on: &Id| *on != Id::NONE && self.s.graph[*on].ty == Val::NONE;
            if it.ty != Val::NONE {
                todo.pop();
            } else if let Some(on) = on.filter(waits) {
                todo.push(on);
            } else {
                let ty = if it.tells {
                    self.told(n)
                } else {
                    self.type_at(it.place)
                };
                self.s.graph[n].ty = ty.some().unwrap_or(Val::DEAD);
            }
        }
        self.s.graph[n].ty
    }

    /// The type in head form, if it has this tag.
    fn forced(&mut self, ty: Val) -> Val {
        if ty == Val::DEAD {
            ty
        } else {
            self.tc.m.force(ty)
        }
    }

    fn of_a_reference(&mut self, t: Tm) -> Option<Val> {
        let m = &mut *self.tc.m;
        let (ty, levels) = (m.type_of_reference(t)?, m.terms.levels_at(t)?);
        Some(m.closed(Lenv::new(levels, self.cx.held()), ty))
    }

    /// The type of a term that tells it.
    fn told(&mut self, n: Id) -> Val {
        let (t, cx) = (self.s.graph[n].term, self.cx);
        let parts = self.s.graph.parts(n).to_vec();
        match self.s.graph[n].shape {
            Shape::App if !parts.contains(&Id::NONE) => {
                let pi = self.ty(parts[0]);
                let pi = self.forced(pi);
                if pi.tag() != Tag::Pi {
                    return Val::DEAD;
                }
                let x = self.val(parts[1]);
                self.tc.m.pi_cod(pi, x)
            }
            Shape::Proj(label) if !parts.contains(&Id::NONE) => {
                let ty = self.ty(parts[0]);
                let (ty, record) = (self.forced(ty), self.val(parts[0]));
                self.tc
                    .m
                    .field_by_name(ty, record, label)
                    .unwrap_or(Val::DEAD)
            }
            Shape::Con(c) => {
                let (d, _, con, _) = self.tc.m.con_of(c);
                let ty = self.tc.m.reference(Node::Data(d, con.sort, Levels::NONE));
                self.tc.m.eval_in(cx.env, ty)
            }
            Shape::Cases(_) => self.along_the_cases(t, None),
            _ if let Some(x) = self.tc.m.terms.var(t) => self.tc.m.type_at(cx, cx.depth - 1 - x),
            _ => {
                (self.of_a_reference(t).or_else(|| self.tc.infer(cx, t).ok())).unwrap_or(Val::DEAD)
            }
        }
    }

    /// The type of an eliminator at its cases, or of the argument of this number.
    fn along_the_cases(&mut self, t: Tm, upto: Option<usize>) -> Val {
        let all = self.tc.m.terms.children(t);
        let (ty, m) = (
            self.of_a_reference(all[0]).expect("an eliminator"),
            &mut *self.tc.m,
        );
        let args = &all[1..1 + upto.unwrap_or(all.len() - 1)];
        let args = Vec::from_iter(args.iter().map(|&it| m.later_in(self.cx.env, it)));
        let args = m.run_of(&args);
        m.along(ty, args, upto.is_some())
    }

    fn type_at(&mut self, place: Place) -> Val {
        let ty = match place {
            Place::At(ty) => ty,
            Place::Head => Val::DEAD,
            Place::ArgumentOf(f) => {
                let pi = self.ty(f);
                let pi = self.forced(pi);
                if pi.tag() == Tag::Pi {
                    self.tc.m.pi_dom(pi)
                } else {
                    Val::DEAD
                }
            }
            Place::PartOf(n, k) => self.type_of_part(n, k as usize),
        };
        ty.some().unwrap_or(Val::DEAD)
    }

    /// The type that a constructor's application, a record value or an eliminator asks of its part.
    pub fn type_of_part(&mut self, n: Id, k: usize) -> Val {
        let t = self.s.graph[n].term;
        if let Shape::Cases(cases) = self.s.graph[n].shape {
            return self.along_the_cases(t, Some(self.among_cases(cases, k)));
        }
        let ty = self.ty(n);
        let ty = self.forced(ty);
        let which = match (self.s.graph[n].shape, self.tc.m.view(ty)) {
            (Shape::Con(c), View::Data(..)) if self.tc.builds(c, ty) => self.tc.m.con_ref(c).at,
            (Shape::Rec(labels), View::Record(..) | View::RecTy(..))
                if self.tc.m.labels(ty) == labels =>
            {
                FIELDS
            }
            _ => return Val::DEAD,
        };
        let (env, fields) = (self.cx.env, self.tc.m.terms.children(t));
        self.tc
            .m
            .entry_type(ty, which, k, |m, j| m.later_in(env, fields[j]))
    }

    /// The projection of a record value, taken into sight so that it joins others of its class. It is written as the field.
    pub fn projected(&mut self, record: Id, k: usize) {
        let Shape::Rec(labels) = self.s.graph[record].shape else {
            unreachable!("a record value")
        };
        let label = self.tc.m.terms.labels(labels)[k];
        self.comes_to(self.s.graph.parts(record)[k], Shape::Proj(label), &[record]);
    }

    /// A term that takes a λ or a record value apart, and computes to `form`. It is written as that, since the kernel infers no type at such a head.
    pub fn comes_to(&mut self, form: Id, shape: Shape, parts: &[Id]) {
        self.ty(form);
        self.val(form);
        let graph = &mut self.s.graph;
        let (n, from) = (Id(graph.len() as u32), graph.parts.len() as u32);
        graph.parts.extend(parts);
        graph.terms.push(Term {
            shape,
            parts: [from, from + parts.len() as u32],
            tells: true,
            of: None,
            normal: Some(n),
            may_compute: false,
            root: Root::Rigid,
            ..graph[form].clone()
        });
        self.s.classes.add(graph, n);
        self.s.classes.sign(graph, n);
        self.computes(n, form);
    }

    /// A type as it is written, taken into sight.
    fn type_in_sight(&mut self, ty: Val) -> Option<Id> {
        (ty != Val::DEAD).then_some(())?;
        if let Some(&known) = self.s.graph.types.get(&ty) {
            return Some(known);
        }
        let t = self.written(ty, Val::NONE);
        let n = self.take(t, Place::At(Val::NONE), Met::InAType);
        self.s.graph.types.insert(ty, n);
        Some(n)
    }

    /// The type of a term that does not tell it, as a term in sight.
    pub fn type_of(&mut self, n: Id) -> Option<Id> {
        if self.s.graph[n].of.is_none() {
            let ty = self.ty(n);
            self.s.graph[n].of = Some(self.type_in_sight(ty)?);
            self.s.classes.typed(&self.s.graph, n);
        }
        self.s.graph[n].of
    }

    /// The bound on the next type, and its steps.
    fn for_a_type(&self, early: bool) -> (Bound, u64) {
        let bound = self.shares.for_a_type();
        let steps = match (early, self.for_search) {
            (true, _) => AT_A_GLANCE,
            (_, true) => Bound::ALaterType.most(),
            _ => bound.most(),
        };
        (bound, steps)
    }

    fn is_unread(&self, ty: Id) -> bool {
        let graph = &self.s.graph;
        graph[ty].may_compute && graph[ty].normal.is_none() && !graph.too_long.contains(&ty)
    }

    /// It counts as it is written.
    fn stays_unread(&mut self, ty: Id) {
        self.shares.a_type_in_vain(self.shares.for_a_type());
        self.s.graph.too_long.insert(ty);
    }

    /// Takes what a type computes to into sight. None: `early`, and it is long.
    fn computes_the_type(&mut self, ty: Id, early: bool) -> Option<()> {
        if self.is_unread(ty) {
            let (steps, v) = (self.for_a_type(early).1, self.val(ty));
            match (self.tc).normal_within(steps, self.cx, (v, Val::NONE), true) {
                Some(t) => {
                    let n = self.take(t, Place::At(Val::NONE), Met::InAType);
                    self.s.graph[ty].normal = Some(n);
                    self.computes(ty, n);
                }
                None if early => return None,
                None => self.stays_unread(ty),
            }
        }
        Some(())
    }

    /// Whether two types in sight are seen to convert. None: `early`, and it takes long to see.
    fn one_type(&mut self, both: [Id; 2], early: bool) -> Option<bool> {
        if let Some(&known) = self.s.graph.compared.get(&both) {
            return Some(known);
        }
        let unread = Vec::from_iter(both.into_iter().filter(|&it| self.is_unread(it)));
        let one = if unread.is_empty() {
            let [a, b] = both.map(|it| self.s.graph[it].normal.unwrap_or(it));
            a == b
        } else {
            let ([a, b], depth) = (both.map(|it| self.val(it)), self.cx.depth as usize);
            let steps = self.for_a_type(early).1;
            let seen = self.tc.a_look(steps, |tc| tc.m.conv_ty(depth, a, b));
            if seen.is_none() {
                (!early).then_some(())?;
                unread.into_iter().for_each(|it| self.stays_unread(it));
            }
            seen == Some(true)
        };
        if one {
            self.computes(both[0], both[1]);
        }
        self.s.graph.compared.insert(both, one);
        Some(one)
    }

    /// Reads the types of the terms that would be one if these were. Of two that do not convert, what they compute to comes into sight, for the
    /// equations to join. What takes long waits until the cheap means are over. Whether there was any to read.
    pub fn reads_types(&mut self) -> bool {
        let early = !self.shares.reads_long_types;
        let mut all = std::mem::take(&mut self.s.classes.untyped);
        if !early {
            all.append(&mut self.s.graph.long_types);
        }
        for &pair in &all {
            if let [Some(a), Some(b)] = pair.map(|it| self.type_of(it))
                && !self.s.classes.same(a, b)
                && !(early && self.s.graph.glanced_at.contains(&[a, b]))
            {
                let read = |cc: &mut Self| match cc.one_type([a, b], early)? {
                    true => Some(true),
                    false => (cc.computes_the_type(a, early))
                        .and(cc.computes_the_type(b, early))
                        .map(|()| false),
                };
                match read(self) {
                    Some(true) => {}
                    Some(false) => {
                        // (the equations may make them one once they are computed as other terms are)
                        self.met_again(a, true, Met::Written);
                        self.met_again(b, true, Met::Written);
                        self.s.graph.at_two_types.push(pair);
                    }
                    None => {
                        self.s.graph.glanced_at.insert([a, b]);
                        self.s.graph.long_types.push(pair);
                    }
                }
            }
        }
        !all.is_empty()
    }

    /// Whether the two stand at one type, whatever the equations say.
    pub fn at_one_type(&mut self, a: Id, b: Id) -> bool {
        let [a, b] = [a, b].map(|it| {
            let ty = self.ty(it);
            self.type_in_sight(ty)
        });
        a.zip(b)
            .is_some_and(|(a, b)| a == b || self.one_type([a, b], false) == Some(true))
    }
}
