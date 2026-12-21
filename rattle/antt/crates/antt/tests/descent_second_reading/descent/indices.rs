// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a match on an indexed data type makes equal: the index equations of a point, as the text gives
//! them ([`read`]), and what follows from them for the sizes at its places ([`solve`]). The header of
//! main.rs states the equations, what is derived from them and why that is sound.
//!
//! Nothing here is evaluated, but in a type: a definition of one clause whose patterns are all variables is
//! replaced by its body (up to eight, one inside another), as `coverage_second_reading` does. A written term is read as far as
//! it is visibly a variable, a constructor that is no path constructor on all its explicit fields, or a
//! tuple. Anything else is a value of which nothing is known, each occurrence its own.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use antt_elab::ast::{Arg, ArgPat, Binder, BinderId, GlobalId, Head, Pat, Tm, TmRef};
use antt_elab::scope::GlobalKind;

use super::{Arc, Fields, PlaceId, Point, Shape, Slot, binder, fields_of};
use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;

// ------------------------------------------------------------------------------ the equations

/// A side of an index equation, or a part of one.
#[derive(Clone, Debug)]
pub enum Ix {
    /// the value at a place of the point
    Place(PlaceId),
    /// A value that the patterns do not show, by its number: an argument or a field for which no pattern
    /// is written, a variable bound outside the function, a term that is not read.
    Hidden(usize),
    /// a constructor that is no path constructor, on all its explicit fields
    Con {
        con: GlobalId,
        fields: Rc<Fields>,
        args: BTreeMap<Slot, Ix>,
    },
    Tuple(Vec<Ix>),
}

/// The index equations of one point.
#[derive(Clone, Default)]
pub struct Equations {
    pub equations: Vec<(Ix, Ix)>,
    /// how many hidden values they speak of
    pub hidden: usize,
    /// Which constructor the pattern at a place means, where its declared type says so or the name
    /// stands for one only.
    pub chosen: BTreeMap<PlaceId, GlobalId>,
    /// Some equation of the point is not read, or not whole: antt, which evaluates, may know of more
    /// that the match makes equal.
    pub not_whole: bool,
}

/// What the variables of one declaration's written types stand for.
#[derive(Clone)]
struct Scope {
    home: Rc<Home>,
    env: BTreeMap<BinderId, Ix>,
    /// It is the signature of the function being read, where a variable that is bound outside stands
    /// for one value. In a data declaration such a variable is a parameter of a `mod _` block, which
    /// each use from outside gives anew.
    of_the_function: bool,
}

impl Scope {
    fn bind(&mut self, name: Option<antt_elab::token::TokIx>, value: Ix) {
        if let Some(name) = name {
            self.env.insert(binder(&self.home, name), value);
        }
    }
}

/// A written type, as far as it is read.
enum Ty {
    /// a data type applied: a value for each of its own parameters and for each index
    Data {
        sort: GlobalId,
        params: Vec<Ix>,
        indices: Vec<Ix>,
        /// How many explicit arguments stand before those: the parameters of a `mod _` block that
        /// the data type is declared in, seen from outside the block.
        before: usize,
    },
    /// a `×` type; each component's type is read when a tuple pattern takes it apart
    Product(Scope, Vec<Binder>),
    Unknown,
}

/// The places of a written telescope, each with the slot that a pattern written for it stands at; `None`
/// for a proof, and for an implicit place that has no name or is not among `apart` ([`super::told_apart`]).
pub(super) fn slotted<'p>(
    places: &'p [Written],
    apart: &BTreeSet<Slot>,
) -> Vec<(Option<Slot>, &'p Written)> {
    let mut explicit = 0;
    let slot = |place: &'p Written| {
        let slot = match (place.takes, &place.spelled) {
            (Takes::Positional, _) => {
                explicit += 1;
                Some(Slot::Explicit(explicit - 1))
            }
            (Takes::ByName, Some(name)) => {
                Some(Slot::Named(explicit, name.clone())).filter(|slot| apart.contains(slot))
            }
            (Takes::ByName, None) | (Takes::Nothing, _) => None,
        };
        (slot, place)
    };
    places.iter().map(slot).collect()
}

/// The head of an application and what it is applied to: an operator's holes, then the arguments.
struct Applied<'a> {
    head: &'a Head,
    holes: &'a [Option<TmRef>],
    args: Vec<&'a Arg>,
}

fn applied(home: &Home, t: TmRef) -> Option<Applied<'_>> {
    let (mut at, mut args) = (t, Vec::new());
    while let Tm::App(f, a) = home.ast.get(at) {
        args.push(a);
        at = *f;
    }
    args.reverse();
    let none: &[Option<TmRef>] = &[];
    let (head, holes) = match home.ast.get(at) {
        Tm::Head(head) => (head, none),
        Tm::OpApp { op, args, .. } => (op, args.as_slice()),
        _ => return None,
    };
    Some(Applied { head, holes, args })
}

impl Applied<'_> {
    /// The explicit arguments in order; `None` for a section.
    fn explicit(&self) -> Option<Vec<TmRef>> {
        let holes = self.holes.iter().copied().collect::<Option<Vec<TmRef>>>()?;
        let after = self.args.iter().filter_map(|a| match a {
            Arg::Explicit(e) => Some(*e),
            Arg::Named(..) | Arg::Levels(_) => None,
        });
        Some(holes.into_iter().chain(after).collect())
    }
}

/// The reading of one point's equations.
struct Reading<'a> {
    prog: &'a Program,
    point: &'a Point,
    /// the parameters of the `mod _` blocks that the function stands in
    module_parameters: BTreeSet<BinderId>,
    /// the variables bound outside the function that its signature mentions
    outer: BTreeMap<BinderId, usize>,
    /// the hidden values of which antt may know more than that they are some value
    unread: BTreeSet<usize>,
    /// the places whose pattern has been met
    met: BTreeSet<PlaceId>,
    out: Equations,
}

impl Reading<'_> {
    /// A value of which the text says nothing and antt knows nothing either: it is what the
    /// equations make it.
    fn free(&mut self) -> Ix {
        self.out.hidden += 1;
        Ix::Hidden(self.out.hidden - 1)
    }

    /// A value that the text gives and this reading does not read.
    fn unread(&mut self) -> Ix {
        self.unread.insert(self.out.hidden);
        self.free()
    }

    fn kind(&self, g: GlobalId) -> GlobalKind {
        self.prog.table.get(g).kind
    }

    /// The global that `head` names, if it names one.
    fn global(&self, home: &Home, head: &Head) -> Option<GlobalId> {
        match head {
            Head::Global(g, _) => Some(*g),
            Head::Sibling(tok) => home.text.declared.get(tok).copied(),
            _ => None,
        }
    }

    /// The data type at the head of the written type `t`.
    fn sort_at_the_head(&self, home: &Home, t: TmRef) -> Option<GlobalId> {
        let g = self.global(home, applied(home, t)?.head)?;
        (self.kind(g) == GlobalKind::Sort).then_some(g)
    }

    /// Which of the constructors `named` is meant at a type whose data type is `want`; where that is not
    /// read, the only one there is.
    fn choose(&self, named: &[GlobalId], want: Option<GlobalId>) -> Option<GlobalId> {
        let of = |c: &&GlobalId| self.prog.cons.get(c).map(|k| k.sort) == want;
        match (want, named) {
            (Some(_), _) => named.iter().find(of).copied(),
            (None, [one]) => Some(*one),
            (None, _) => None,
        }
    }

    /// The written term `t`, which stands at a type whose data type is `want`, if that is read.
    fn term(&mut self, scope: &Scope, t: TmRef, want: Option<GlobalId>) -> Ix {
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        if let Tm::Tuple(parts) = home.ast.get(t) {
            let parts = parts.iter().map(|p| self.term(scope, *p, None));
            return Ix::Tuple(parts.collect());
        }
        let Some(spine) = applied(&home, t) else {
            return self.unread();
        };
        let named = match spine.head {
            Head::Local(x) if spine.holes.is_empty() && spine.args.is_empty() => {
                return self.variable(scope, *x);
            }
            Head::Con(named) => named.clone(),
            head => match self.global(&home, head) {
                Some(g) if matches!(self.kind(g), GlobalKind::Con { .. }) => vec![g],
                _ => return self.unread(),
            },
        };
        let read = self.choose(&named, want).and_then(|con| {
            let fields = fields_of(prog, &[con]).filter(|f| !f.path)?;
            let explicit = spine.explicit().filter(|e| e.len() == fields.explicit)?;
            Some((con, prog.cons.get(&con)?, fields, explicit))
        });
        let Some((con, decl, fields, explicit)) = read else {
            return self.unread();
        };
        // the implicit fields that are written, each by the slot at which it is written
        let (mut by_name, mut before) = (BTreeMap::new(), spine.holes.len());
        for arg in &spine.args {
            match arg {
                Arg::Explicit(_) => before += 1,
                Arg::Named(n, e) => {
                    let slot = Slot::Named(before, home.text.spelled(n.tok).to_string());
                    if !fields.named.contains(&slot) {
                        return self.unread();
                    }
                    by_name.insert(slot, *e);
                }
                Arg::Levels(_) => {}
            }
        }
        let sort_home = Rc::clone(&prog.sorts[&decl.sort].home);
        let mut args = BTreeMap::new();
        for (slot, field) in slotted(&decl.fields, &fields.named) {
            let Some(slot) = slot else { continue };
            let want = field
                .ty
                .and_then(|ty| self.sort_at_the_head(&sort_home, ty));
            let written = match &slot {
                Slot::Explicit(k) => Some(explicit[*k]),
                Slot::Named(..) => by_name.get(&slot).copied(),
            };
            // (an implicit field left out of a TERM is something that antt has filled in)
            let value = match written {
                Some(e) => self.term(scope, e, want),
                None => self.unread(),
            };
            args.insert(slot, value);
        }
        Ix::Con { con, fields, args }
    }

    fn variable(&mut self, scope: &Scope, x: BinderId) -> Ix {
        if let Some(value) = scope.env.get(&x) {
            return value.clone();
        }
        if !scope.of_the_function {
            return self.unread();
        }
        if let Some(known) = self.outer.get(&x) {
            return Ix::Hidden(*known);
        }
        // (a variable of the clause around a `where` block: that clause's matches may have determined it)
        let value = match self.module_parameters.contains(&x) {
            true => self.free(),
            false => self.unread(),
        };
        if let Ix::Hidden(k) = value {
            self.outer.insert(x, k);
        }
        value
    }

    /// The written type `t`.
    fn ty(&mut self, scope: &Scope, t: TmRef) -> Ty {
        self.ty_within(scope, t, 8)
    }

    /// … through at most `unfoldings` definitions, one inside another.
    fn ty_within(&mut self, scope: &Scope, t: TmRef, unfoldings: u8) -> Ty {
        let (prog, home) = (self.prog, Rc::clone(&scope.home));
        if let Tm::Times(binders) = home.ast.get(t) {
            return Ty::Product(scope.clone(), binders.clone());
        }
        let named = applied(&home, t).and_then(|spine| {
            let explicit = spine.explicit()?;
            Some((self.global(&home, spine.head)?, spine, explicit))
        });
        let Some((sort, spine, explicit)) = named else {
            return Ty::Unknown;
        };
        // A definition of one clause whose patterns are all variables, applied to exactly what the clause
        // takes, is its body. (An implicit argument of it is not looked for.)
        if let (Some(def), Some(left)) = (prog.defs.get(&sort), unfoldings.checked_sub(1)) {
            let mut body = Scope {
                home: Rc::clone(&def.home),
                env: BTreeMap::new(),
                of_the_function: false,
            };
            let mut given = explicit.iter();
            for pat in &def.pats {
                let (value, pat) = match pat {
                    ArgPat::Explicit(pat) => match given.next() {
                        Some(e) => (self.term(scope, *e, None), pat),
                        None => return Ty::Unknown,
                    },
                    ArgPat::Named(_, pat) => (self.unread(), pat),
                };
                match pat {
                    Pat::Var(x) => body.bind(Some(*x), value),
                    Pat::Anon(_) => {}
                    Pat::Hyp(..) | Pat::Tuple(_) | Pat::Record(..) | Pat::Con { .. } => {
                        return Ty::Unknown;
                    }
                }
            }
            return match given.next() {
                Some(_) => Ty::Unknown,
                None => self.ty_within(&body, def.body, left),
            };
        }
        let Some(decl) = prog.sorts.get(&sort) else {
            return Ty::Unknown;
        };
        let positional = |p: &&Written| p.takes == Takes::Positional;
        let own = decl.params.iter().filter(positional).count();
        let Some(before) = explicit.len().checked_sub(own + decl.indices.len()) else {
            return Ty::Unknown;
        };
        if decl.indices.iter().filter(positional).count() != decl.indices.len() {
            return Ty::Unknown;
        }
        let mut written = explicit[before..].iter();
        let mut values = Vec::new();
        for place in decl.params.iter().chain(&decl.indices) {
            let want = place
                .ty
                .and_then(|ty| self.sort_at_the_head(&decl.home, ty));
            let given = match (place.takes, &place.spelled) {
                (Takes::Positional, _) => written.next().copied(),
                (Takes::ByName, Some(name)) => spine.args.iter().find_map(|a| match a {
                    Arg::Named(n, e) if home.text.spelled(n.tok) == name => Some(*e),
                    _ => None,
                }),
                _ => None,
            };
            values.push(match given {
                Some(e) => self.term(scope, e, want),
                None => self.unread(),
            });
        }
        let indices = values.split_off(decl.params.len());
        Ty::Data {
            sort,
            params: values,
            indices,
            before,
        }
    }

    /// The equations of the pattern at `place`, whose declared type is `ty`, and of the patterns beneath it.
    fn pattern(&mut self, place: PlaceId, ty: Ty) {
        let (prog, point) = (self.prog, self.point);
        self.met.insert(place);
        let (named, fields, written) = match &point[place].shape {
            Shape::Any => return,
            Shape::Tuple(parts) => {
                match ty {
                    Ty::Product(mut scope, binders) if binders.len() == parts.len() => {
                        for (part, b) in parts.iter().zip(&binders) {
                            let of_the_part = self.ty(&scope, b.ty);
                            self.pattern(*part, of_the_part);
                            scope.bind(b.name, Ix::Place(*part));
                        }
                    }
                    _ => parts.iter().for_each(|p| self.pattern(*p, Ty::Unknown)),
                }
                return;
            }
            Shape::Con {
                named,
                fields,
                written,
            } => (named, fields, written),
        };
        let (want, wanted) = match ty {
            Ty::Data {
                sort,
                params,
                indices,
                ..
            } => (Some(sort), Some((params, indices))),
            Ty::Product(..) | Ty::Unknown => (None, None),
        };
        let read = self.choose(named, want).and_then(|con| {
            let own = fields_of(prog, &[con]).filter(|f| !f.path)?;
            Some((con, prog.cons.get(&con)?, own))
        });
        let Some((con, decl, own)) = read else {
            // (which constructor it is, or what a path constructor's indices say, is not read)
            self.out.not_whole |= fields.as_ref().is_none_or(|f| f.indexed);
            (written.values()).for_each(|p| self.pattern(*p, Ty::Unknown));
            return;
        };
        self.out.chosen.insert(place, con);
        let sort = &prog.sorts[&decl.sort];
        let mut scope = Scope {
            home: Rc::clone(&sort.home),
            env: BTreeMap::new(),
            of_the_function: false,
        };
        let (params, wanted) = match wanted {
            Some((params, indices)) => (params, Some(indices)),
            None => (sort.params.iter().map(|_| self.unread()).collect(), None),
        };
        for (param, value) in sort.params.iter().zip(params) {
            scope.bind(param.name, value);
        }
        let mut beneath = Vec::new();
        for (slot, field) in slotted(&decl.fields, &own.named) {
            let at = slot.and_then(|slot| written.get(&slot)).copied();
            if let Some(at) = at {
                let plain = matches!(point[at].shape, Shape::Any);
                let of_the_field = match field.ty.filter(|_| !plain) {
                    Some(ty) => self.ty(&scope, ty),
                    None => Ty::Unknown,
                };
                beneath.push((at, of_the_field));
            }
            let value = at.map_or_else(|| self.free(), Ix::Place);
            scope.bind(field.name, value);
        }
        if !sort.indices.is_empty() {
            match (self.ty(&scope, decl.target), wanted) {
                (
                    Ty::Data {
                        sort: same,
                        indices: declared,
                        before: 0,
                        ..
                    },
                    Some(wanted),
                ) if same == decl.sort && declared.len() == wanted.len() => {
                    self.out.equations.extend(declared.into_iter().zip(wanted));
                }
                _ => self.out.not_whole = true,
            }
        }
        for (at, of_the_field) in beneath {
            self.pattern(at, of_the_field);
        }
        // (a field written by a name that another constructor of the same spelling has)
        for at in written
            .values()
            .filter(|at| !self.met.contains(at))
            .collect::<Vec<_>>()
        {
            self.pattern(*at, Ty::Unknown);
        }
    }
}

/// Whether `ix` holds one of the hidden values `among`.
fn holds(ix: &Ix, among: &BTreeSet<usize>) -> bool {
    match ix {
        Ix::Place(_) => false,
        Ix::Hidden(k) => among.contains(k),
        Ix::Con { args, .. } => args.values().any(|a| holds(a, among)),
        Ix::Tuple(parts) => parts.iter().any(|p| holds(p, among)),
    }
}

/// The index equations of `point`, a point of `f`, whose written patterns are sure to stand at the places
/// `apart` of its signature ([`super::told_apart`]).
pub fn read(prog: &Program, f: &Function, apart: &BTreeSet<Slot>, point: &Point) -> Equations {
    // (only a constructor of an indexed data type has any)
    let may_have = |shape: &Shape| match shape {
        Shape::Con { fields, .. } => fields.as_ref().is_none_or(|f| f.indexed),
        Shape::Any | Shape::Tuple(_) => false,
    };
    if !point.places.iter().any(|p| may_have(&p.shape)) {
        return Equations::default();
    }
    let mut reading = Reading {
        prog,
        point,
        module_parameters: (f.module_parameters.iter())
            .map(|name| binder(&f.home, *name))
            .collect(),
        outer: BTreeMap::new(),
        unread: BTreeSet::new(),
        met: BTreeSet::new(),
        out: Equations::default(),
    };
    let mut scope = Scope {
        home: Rc::clone(&f.home),
        env: BTreeMap::new(),
        of_the_function: true,
    };
    let signature = telescope(&f.home, f.ty).0;
    for (slot, written) in slotted(&signature, apart) {
        let at = slot.and_then(|slot| point.args.get(&slot)).copied();
        let value = match (written.ty, at) {
            // (of a dimension or a proof nothing is said)
            (None, _) => reading.unread(),
            (Some(_), None) => reading.free(),
            (Some(ty), Some(at)) => {
                let of_the_argument = match point[at].shape {
                    Shape::Any => Ty::Unknown,
                    _ => reading.ty(&scope, ty),
                };
                reading.pattern(at, of_the_argument);
                Ix::Place(at)
            }
        };
        scope.bind(written.name, value);
    }
    // the patterns beyond the written signature, and those that stand at no argument that is told apart
    for at in point.place_ids() {
        if point[at].parent.is_none() && !reading.met.contains(&at) {
            reading.pattern(at, Ty::Unknown);
        }
    }
    let Reading {
        unread, mut out, ..
    } = reading;
    let whole = |(a, b): &(Ix, Ix)| !holds(a, &unread) && !holds(b, &unread);
    out.not_whole |= !out.equations.iter().all(whole);
    out
}

// ------------------------------------------------------------------------------ what follows from them

/// Values of a point that are one value: an index into the lists of [`Refined`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Class(usize);

/// The constructor that the values of a class are headed by, with the class of each field that is known.
#[derive(Clone)]
pub struct Form {
    /// the constructors that the written name may stand for, sorted
    named: Vec<GlobalId>,
    /// which of them it is, where that is read
    con: Option<GlobalId>,
    fields: Rc<Fields>,
    args: BTreeMap<Slot, Class>,
}

impl Form {
    /// Whether a term headed by a name that may stand for `named` is taken for the same constructor. It may
    /// in truth be another of that name. [`fields_of`] reads such a name only if the same fields count in all
    /// that it stands for, so the two sizes compare alike whichever is meant.
    pub fn is(&self, named: &[GlobalId]) -> bool {
        self.named == named || self.con.is_some_and(|c| named.contains(&c))
    }

    pub fn field(&self, slot: &Slot) -> Option<Class> {
        self.args.get(slot).copied()
    }
}

/// A point's patterns as its index equations refine them.
#[derive(Clone, Default)]
pub struct Refined {
    /// the class of each place
    class: Vec<Class>,
    /// per class: its places (none, if the patterns do not show the value)
    members: Vec<Vec<PlaceId>>,
    forms: Vec<Option<Form>>,
    /// per class: the classes whose value bounds its value's size, itself among them
    above: Vec<Vec<(Class, Arc)>>,
    /// per class: it is a field that counts of some class's constructor
    counts: Vec<bool>,
}

impl Refined {
    pub fn class(&self, place: PlaceId) -> Class {
        self.class[place.0]
    }

    pub fn members(&self, class: Class) -> &[PlaceId] {
        &self.members[class.0]
    }

    pub fn above(&self, class: Class) -> &[(Class, Arc)] {
        &self.above[class.0]
    }

    pub fn counts(&self, place: PlaceId) -> bool {
        self.counts[self.class(place).0]
    }

    /// The classes whose values are headed by a constructor.
    pub fn forms(&self) -> impl Iterator<Item = (Class, &Form)> {
        let headed = self.forms.iter().enumerate();
        headed.filter_map(|(k, form)| Some((Class(k), form.as_ref()?)))
    }
}

/// A value while the equations are being solved: an index into [`Solving::nodes`].
type Node = usize;

enum Headed {
    Con {
        named: Vec<GlobalId>,
        con: Option<GlobalId>,
        fields: Rc<Fields>,
        args: BTreeMap<Slot, Node>,
    },
    Tuple(Vec<Node>),
}

struct Solving {
    /// per node: the node that it has been found equal to, or itself
    same_as: Vec<Node>,
    /// per node that stands for itself: what its value is headed by, if that is known
    headed: Vec<Option<Headed>>,
    /// an equation was passed over
    passed_over: bool,
}

/// No value satisfies the equations.
struct Unsatisfiable;

impl Solving {
    fn new_node(&mut self, headed: Option<Headed>) -> Node {
        self.same_as.push(self.same_as.len());
        self.headed.push(headed);
        self.same_as.len() - 1
    }

    fn find(&self, mut node: Node) -> Node {
        while self.same_as[node] != node {
            node = self.same_as[node];
        }
        node
    }

    /// The node of `ix`; the places come first and the hidden values after them, from `hidden` on.
    fn node(&mut self, ix: &Ix, hidden: usize) -> Node {
        match ix {
            Ix::Place(place) => place.0,
            Ix::Hidden(k) => hidden + k,
            Ix::Con { con, fields, args } => {
                let args = (args.iter())
                    .map(|(slot, arg)| (slot.clone(), self.node(arg, hidden)))
                    .collect();
                self.new_node(Some(Headed::Con {
                    named: vec![*con],
                    con: Some(*con),
                    fields: Rc::clone(fields),
                    args,
                }))
            }
            Ix::Tuple(parts) => {
                let parts = parts.iter().map(|p| self.node(p, hidden)).collect();
                self.new_node(Some(Headed::Tuple(parts)))
            }
        }
    }

    /// Make `a` and `b` one, and with them whatever that forces to be one: the fields of one constructor
    /// that is no path constructor, the components of tuples.
    fn unify(&mut self, a: Node, b: Node) -> Result<(), Unsatisfiable> {
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            let (a, b) = (self.find(a), self.find(b));
            if a == b {
                continue;
            }
            match (self.headed[a].take(), self.headed[b].take()) {
                (None, headed) => {
                    self.same_as[a] = b;
                    self.headed[b] = headed;
                }
                (headed, None) => {
                    self.same_as[b] = a;
                    self.headed[a] = headed;
                }
                (
                    Some(Headed::Con {
                        named,
                        con: Some(c),
                        fields,
                        mut args,
                    }),
                    Some(Headed::Con {
                        con: Some(d),
                        fields: others,
                        args: more,
                        ..
                    }),
                ) if !fields.path && !others.path => {
                    if c != d {
                        return Err(Unsatisfiable);
                    }
                    for (slot, y) in more {
                        match args.get(&slot) {
                            Some(x) => work.push((*x, y)),
                            None => {
                                args.insert(slot, y);
                            }
                        }
                    }
                    self.same_as[b] = a;
                    self.headed[a] = Some(Headed::Con {
                        named,
                        con: Some(c),
                        fields,
                        args,
                    });
                }
                (Some(Headed::Tuple(xs)), Some(Headed::Tuple(ys))) if xs.len() == ys.len() => {
                    work.extend(xs.iter().copied().zip(ys));
                    self.same_as[b] = a;
                    self.headed[a] = Some(Headed::Tuple(xs));
                }
                // Which constructors they are is not read, one may compute, a tuple stands against a
                // constructor or against a tuple of another length: nothing is made of it.
                (x, y) => {
                    (self.headed[a], self.headed[b]) = (x, y);
                    self.passed_over = true;
                }
            }
        }
        Ok(())
    }

    /// The nodes directly beneath `node`, which stands for itself.
    fn beneath(&self, node: Node) -> Vec<Node> {
        match &self.headed[node] {
            Some(Headed::Con { args, .. }) => args.values().map(|n| self.find(*n)).collect(),
            Some(Headed::Tuple(parts)) => parts.iter().map(|n| self.find(*n)).collect(),
            None => Vec::new(),
        }
    }

    /// Whether some value would have to hold itself.
    fn has_a_cycle(&self) -> bool {
        // 0: not met, 1: on the way down, 2: done
        fn visit(s: &Solving, node: Node, state: &mut [u8]) -> bool {
            match state[node] {
                1 => return true,
                2 => return false,
                _ => state[node] = 1,
            }
            let found = s.beneath(node).into_iter().any(|n| visit(s, n, state));
            state[node] = 2;
            found
        }
        let mut state = vec![0; self.same_as.len()];
        (0..self.same_as.len()).any(|n| self.find(n) == n && visit(self, n, &mut state))
    }
}

/// What the patterns at the places of `point` are headed by, `chosen` saying which constructor is meant where
/// that is read.
fn as_written(point: &Point, chosen: &BTreeMap<PlaceId, GlobalId>) -> Vec<Option<Headed>> {
    let headed = |(k, place): (usize, &super::Place)| match &place.shape {
        Shape::Con {
            named,
            fields: Some(fields),
            written,
        } => Some(Headed::Con {
            named: named.clone(),
            con: chosen.get(&PlaceId(k)).copied(),
            fields: Rc::clone(fields),
            args: (written.iter())
                .map(|(slot, field)| (slot.clone(), field.0))
                .collect(),
        }),
        Shape::Tuple(parts) => Some(Headed::Tuple(parts.iter().map(|p| p.0).collect())),
        Shape::Any | Shape::Con { fields: None, .. } => None,
    };
    point.places.iter().enumerate().map(headed).collect()
}

/// What came of solving a point's equations.
pub enum Solved {
    /// the patterns as refined; `true` if an equation was passed over
    Refined(Refined, bool),
    /// no value satisfies them
    Unsatisfiable,
    /// they leave more than [`MANY`] classes
    TooMany,
}

/// The most classes (those of hidden values and of the forms in the sides among them) that the sizes are worked
/// out for: a pass takes the cube of their number, and passes are made until nothing grows.
const MANY: usize = 128;

/// The patterns of `point` refined by `equations`.
pub fn solve(point: &Point, equations: &Equations) -> Solved {
    let places = point.places.len();
    let mut s = Solving {
        same_as: (0..places + equations.hidden).collect(),
        headed: as_written(point, &equations.chosen),
        passed_over: false,
    };
    s.headed.extend((0..equations.hidden).map(|_| None));
    for (a, b) in &equations.equations {
        let (a, b) = (s.node(a, places), s.node(b, places));
        if s.unify(a, b).is_err() {
            return Solved::Unsatisfiable;
        }
    }
    if s.has_a_cycle() {
        return Solved::Unsatisfiable;
    }
    // a class for each node that stands for itself
    let mut class_of: BTreeMap<Node, Class> = BTreeMap::new();
    for node in (0..s.same_as.len()).filter(|n| s.find(*n) == *n) {
        class_of.insert(node, Class(class_of.len()));
    }
    let class = |node: Node| class_of[&s.find(node)];
    let n = class_of.len();
    if n > MANY {
        return Solved::TooMany;
    }
    let mut members = vec![Vec::new(); n];
    for place in point.place_ids() {
        members[class(place.0).0].push(place);
    }
    let mut forms: Vec<Option<Form>> = vec![None; n];
    for (node, k) in &class_of {
        if let Some(Headed::Con {
            named,
            con,
            fields,
            args,
        }) = &s.headed[*node]
        {
            forms[k.0] = Some(Form {
                named: named.clone(),
                con: *con,
                fields: Rc::clone(fields),
                args: (args.iter())
                    .map(|(slot, arg)| (slot.clone(), class(*arg)))
                    .collect(),
            });
        }
    }
    // How the sizes stand, a row per class: the least relation such that a class is at most itself; a
    // field that counts is below its constructor's class; one constructor with at most the other's at
    // every field that counts is at most the other; and what is at most, or below, something that is at
    // most, or below, a third is so of the third.
    let mut sizes = vec![Arc::Nothing; n * n];
    let mut counts = vec![false; n];
    for x in 0..n {
        sizes[x * n + x] = Arc::AtMost;
    }
    for (y, form) in forms.iter().enumerate() {
        let Some(form) = form else { continue };
        for x in form
            .fields
            .recursive
            .iter()
            .filter_map(|slot| form.field(slot))
        {
            sizes[x.0 * n + y] = Arc::Below;
            counts[x.0] = true;
        }
    }
    let alike = |x: &Form, y: &Form| match (x.con, y.con) {
        (Some(c), Some(d)) => c == d,
        _ => x.named == y.named,
    };
    loop {
        let mut grown = false;
        for x in 0..n {
            for y in 0..n {
                let (Some(a), Some(b)) = (&forms[x], &forms[y]) else {
                    continue;
                };
                let at_most = sizes[x * n + y] == Arc::Nothing
                    && !a.fields.path
                    && !b.fields.path
                    && alike(a, b)
                    && a.fields.recursive.iter().all(|slot| {
                        let (Some(p), Some(q)) = (a.field(slot), b.field(slot)) else {
                            return false;
                        };
                        sizes[p.0 * n + q.0] != Arc::Nothing
                    });
                if at_most {
                    sizes[x * n + y] = Arc::AtMost;
                    grown = true;
                }
            }
        }
        for via in 0..n {
            for x in 0..n {
                let first = sizes[x * n + via];
                if first == Arc::Nothing {
                    continue;
                }
                for y in 0..n {
                    let second = sizes[via * n + y];
                    if second != Arc::Nothing && first.max(second) > sizes[x * n + y] {
                        sizes[x * n + y] = first.max(second);
                        grown = true;
                    }
                }
            }
        }
        if !grown {
            break;
        }
    }
    // (something smaller than itself: no value satisfies the equations, though no cycle showed it)
    if (0..n).any(|x| sizes[x * n + x] == Arc::Below) {
        return Solved::Unsatisfiable;
    }
    let above = |x: usize| {
        let row = (0..n).map(|y| (Class(y), sizes[x * n + y]));
        row.filter(|(_, arc)| *arc != Arc::Nothing).collect()
    };
    let refined = Refined {
        class: point.place_ids().map(|p| class(p.0)).collect(),
        members,
        forms,
        above: (0..n).map(above).collect(),
        counts,
    };
    Solved::Refined(refined, s.passed_over)
}

/// The patterns of `point` as they are written: every place a class of its own, below the places that it
/// counts toward.
pub fn as_they_are(point: &Point) -> Refined {
    let upward = |place: PlaceId| {
        let chain = std::iter::successors(Some(place), |at| match point[*at].parent {
            Some((above, true)) => Some(above),
            _ => None,
        });
        let strength = |k: usize| if k == 0 { Arc::AtMost } else { Arc::Below };
        (chain.enumerate())
            .map(|(k, above)| (Class(above.0), strength(k)))
            .collect()
    };
    let form = |headed: Option<Headed>| match headed? {
        Headed::Con {
            named,
            con,
            fields,
            args,
        } => Some(Form {
            named,
            con,
            fields,
            args: args.into_iter().map(|(s, n)| (s, Class(n))).collect(),
        }),
        Headed::Tuple(_) => None,
    };
    Refined {
        class: point.place_ids().map(|p| Class(p.0)).collect(),
        members: point.place_ids().map(|p| vec![p]).collect(),
        forms: (as_written(point, &BTreeMap::new()).into_iter())
            .map(form)
            .collect(),
        above: point.place_ids().map(upward).collect(),
        counts: (point.places.iter())
            .map(|p| matches!(p.parent, Some((_, true))))
            .collect(),
    }
}
