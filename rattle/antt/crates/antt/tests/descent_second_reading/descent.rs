// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The deciding part: whether the recursive calls of a group of functions descend, from their
//! clauses as written and the data declarations alone. The header of main.rs states the property,
//! the reading and why it is sound; the words used here are defined there.
//!
//! The order of the file: what a constructor's fields are ([`Fields`]); a clause's patterns as
//! numbered places ([`Point`]); a call's arguments as far as they can be seen ([`Sym`], [`Walk`]);
//! one call against one clause as a size-change graph ([`Group::graph`]); the closure and the
//! test of its idempotent graphs ([`close`]); the verdicts ([`Group::decide`]); mutants of a group's
//! calls ([`Group::mutants`]).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use antt_elab::ast::{
    Arg, ArgPat, BinderId, Dim, GlobalId, Head, LamBinder, LetPat, Pat, PatHead, Tm, TmRef,
    TuplePat,
};
use antt_elab::scope::{ClauseLhs, GlobalKind};
use antt_elab::span::Span;
use antt_elab::token::TokIx;

use crate::decide::{Home, Place as Written, Program, Takes, telescope};
use crate::read::Function;

pub mod indices;
pub mod search;

// ------------------------------------------------------------------------------ constructors

/// Which argument of a function or constructor: the k-th one written without braces, or the
/// implicit one of that name that stands after k of those. antt takes `{x = …}` only where the
/// implicit stands among the explicit arguments in the signature, in patterns and in calls alike.
/// ([`told_apart`] has what that leaves open.)
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Slot {
    Explicit(usize),
    Named(usize, String),
}

/// The places of a written telescope that what is written is sure to stand at.
/// - An implicit place, unless another of its name stands with no explicit place between them. antt
///   looks for the name forward from where it stands, as far as the next explicit place, so which of
///   two is meant hangs on what is written before it. Nothing is laid against either, nor against an
///   implicit that the written telescope does not show.
/// - An explicit place, unless a `[φ]` stands just before it. ([`Walk::slots`] has what that is for.)
fn told_apart(places: &[Written]) -> BTreeSet<Slot> {
    let (mut explicit, mut after_a_proof, mut met) = (0, false, BTreeMap::new());
    for place in places {
        match (place.takes, &place.spelled) {
            (Takes::Positional, _) => {
                met.insert(Slot::Explicit(explicit), if after_a_proof { 2 } else { 1 });
                (explicit, after_a_proof) = (explicit + 1, false);
            }
            (Takes::ByName, Some(name)) => {
                *met.entry(Slot::Named(explicit, name.clone())).or_insert(0) += 1;
            }
            (Takes::ByName, None) => {}
            (Takes::Nothing, _) => after_a_proof = true,
        }
    }
    let once = met.into_iter().filter(|(_, times)| *times == 1);
    once.map(|(slot, _)| slot).collect()
}

/// What the reading knows of a constructor's fields.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fields {
    /// The fields that count toward a value's size: those whose type is, or is a function type
    /// that ends in, a data type of the constructor's own declaration.
    recursive: BTreeSet<Slot>,
    /// how many fields are written without braces
    explicit: usize,
    /// the fields that what is written is sure to stand at ([`told_apart`])
    named: BTreeSet<Slot>,
    /// It takes a dimension, or its type ends in something other than its data type (a path type by
    /// a library's name): applied, it may compute to something else at an end of the dimension.
    path: bool,
    /// its data type has indices (or, of several that share the name, one of them has)
    indexed: bool,
}

/// The fields of the constructor that `named` stands for. One written name may stand for constructors
/// of several data types; which one is meant takes a type to say, so the answer is given only
/// where it is the same for all of them.
fn fields_of(prog: &Program, named: &[GlobalId]) -> Option<Rc<Fields>> {
    let mut all = named.iter().map(|c| fields_of_one(prog, *c));
    let mut merged = all.next()??;
    for other in all {
        let other = other?;
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        let same = merged.explicit == other.explicit
            && merged.path == other.path
            && merged
                .recursive
                .iter()
                .filter(explicit)
                .eq(other.recursive.iter().filter(explicit));
        // (an implicit field that only one of them has can be written only where that one is meant;
        // one that both have must count alike)
        let (a, b) = (&merged.implicit, &other.implicit);
        if !same
            || a.iter()
                .any(|(slot, counts)| b.get(slot).is_some_and(|c| c != counts))
        {
            return None;
        }
        merged.recursive.extend(other.recursive);
        merged.implicit.extend(other.implicit);
        merged.doubtful.extend(other.doubtful);
        merged.indexed |= other.indexed;
    }
    // (told apart in one and not in another: the field would count here and not there)
    if (merged.implicit.keys()).any(|slot| merged.doubtful.contains(slot)) {
        return None;
    }
    Some(Rc::new(Fields {
        recursive: merged.recursive,
        explicit: merged.explicit,
        named: (merged.implicit.into_keys())
            .chain((0..merged.explicit).map(Slot::Explicit))
            .collect(),
        path: merged.path,
        indexed: merged.indexed,
    }))
}

/// [`Fields`] of one constructor, of each implicit field that is told apart whether it counts, and
/// the implicit fields that are not.
struct OneConstructor {
    recursive: BTreeSet<Slot>,
    implicit: BTreeMap<Slot, bool>,
    doubtful: BTreeSet<Slot>,
    explicit: usize,
    path: bool,
    indexed: bool,
}

fn fields_of_one(prog: &Program, c: GlobalId) -> Option<OneConstructor> {
    let con = prog.cons.get(&c)?;
    let sort = prog.sorts.get(&con.sort)?;
    let home = &sort.home;
    // Inside a data declaration the scope checker marks the data types being declared apart from
    // those admitted before: they are the "siblings".
    let own_sort = |mut t: TmRef| loop {
        match home.ast.get(t) {
            Tm::App(f, _) => t = *f,
            Tm::Sub(inner, _) => t = *inner,
            Tm::Head(Head::Sibling(tok))
            | Tm::OpApp {
                op: Head::Sibling(tok),
                ..
            } => {
                let declared = home.text.declared.get(tok);
                return declared.is_some_and(|g| prog.table.get(*g).kind == GlobalKind::Sort);
            }
            _ => return false,
        }
    };
    let mut one = OneConstructor {
        recursive: BTreeSet::new(),
        implicit: BTreeMap::new(),
        doubtful: BTreeSet::new(),
        explicit: 0,
        path: !own_sort(con.target),
        indexed: !sort.indices.is_empty(),
    };
    let apart = told_apart(&con.fields);
    for field in &con.fields {
        let counts = field.ty.is_some_and(|ty| own_sort(telescope(home, ty).1));
        let slot = match (field.takes, &field.spelled) {
            (Takes::Positional, _) => {
                one.path |= field.ty.is_none();
                one.explicit += 1;
                Slot::Explicit(one.explicit - 1)
            }
            (Takes::ByName, Some(name)) => {
                let slot = Slot::Named(one.explicit, name.clone());
                if !apart.contains(&slot) {
                    one.doubtful.insert(slot);
                    continue;
                }
                one.implicit.insert(slot.clone(), counts);
                slot
            }
            (Takes::ByName, None) => continue,
            // (a proof among the fields: it is not read as a constructor in a call, like one that computes)
            (Takes::Nothing, _) => {
                one.path = true;
                continue;
            }
        };
        if counts {
            one.recursive.insert(slot);
        }
    }
    Some(one)
}

// ------------------------------------------------------------------------------ why not

/// Why the reading cannot decide. Each is counted on its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Why {
    NamesAHypothesis,
    HypothesisAtAnIndexedType,
    Conversion,
    Numeral,
    Blank,
    ImplicitLeftOut,
    PathConstructor,
    OtherTerm,
    ConstructorNotRead,
    ImplicitNotToldApart,
    FieldsLeftOut,
    IndicesNotRead,
    TooManyGraphs,
}

impl Why {
    pub fn words(self) -> &'static str {
        match self {
            Why::NamesAHypothesis => "a clause's pattern names an induction hypothesis, (x → h)",
            Why::HypothesisAtAnIndexedType => {
                "a case of a body elim [ … ] names a hypothesis at an indexed data type: at which earlier arguments it stands is not read"
            }
            Why::Conversion => {
                "an argument of a call is a definition applied: what it is takes conversion to say"
            }
            Why::Numeral => "an argument of a call holds a numeral",
            Why::Blank => "an argument of a call holds a blank or a hole",
            Why::ImplicitLeftOut => {
                "a call leaves out an implicit argument that the called clause matches on; antt works it out by type checking the call, which this check does not do"
            }
            Why::PathConstructor => {
                "an argument of a call holds a path constructor applied, which may compute at an end of its dimension"
            }
            Why::OtherTerm => {
                "an argument of a call holds some other term (λ, projection, section, update of a record, composition)"
            }
            Why::ConstructorNotRead => {
                "a constructor's name stands for several whose fields differ, or its declaration was not found"
            }
            Why::ImplicitNotToldApart => {
                "{x = …} is written where the signature, or the constructor's declaration, has two implicits of that name with no explicit argument between them, or shows none"
            }
            Why::FieldsLeftOut => {
                "a record's pattern ends in .., and this reading does not look up the fields that it leaves out"
            }
            Why::IndicesNotRead => {
                "a clause matches on an indexed data type, and this reading does not read all that the match makes equal (for instance a type or term that it would have to evaluate, a variable of the clause around a where block, a path constructor, a constructor's name that stands for several, or more than 128 values): antt may know more"
            }
            Why::TooManyGraphs => "the closure gave up after 100,000 graphs",
        }
    }
}

// ------------------------------------------------------------------------------ points and places

/// A function of the text being read: an index into its list of functions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct FunctionId(pub usize);

/// A point of a group: an index into [`Group::points`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct PointId(usize);

/// A call of a group: an index into [`Group::calls`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct CallId(usize);

/// A position in the patterns of one point: an index into [`Point::places`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct PlaceId(usize);

#[derive(Clone)]
pub struct Place {
    /// the place it stands directly beneath, and whether as a field that counts toward its size
    parent: Option<(PlaceId, bool)>,
    shape: Shape,
}

/// What the pattern at a place asks of the value there.
#[derive(Clone)]
pub enum Shape {
    /// a variable or `_`
    Any,
    Con {
        /// the constructors that the written name may stand for, sorted
        named: Vec<GlobalId>,
        fields: Option<Rc<Fields>>,
        /// the places of the fields that the pattern writes
        written: BTreeMap<Slot, PlaceId>,
    },
    Tuple(Vec<PlaceId>),
}

/// A case `c (x → h) ↦ e` of an `elim [ … ]` taken apart has in `h` what the function gives at `x`.
#[derive(Clone)]
struct Unwritten {
    /// the argument that the `elim` matches, and the place of `x`
    slot: Slot,
    field: PlaceId,
    /// The arguments before that one, which the hypothesis keeps; `None` at an indexed data type,
    /// where one of them may be an index, at which the hypothesis has `x`'s own.
    kept: Option<BTreeMap<Slot, PlaceId>>,
}

/// A program point: a clause, or one case of a clause whose whole body is `elim [ … ]` (which
/// matches the function's next argument, so that each case is a clause with one more pattern).
#[derive(Clone)]
pub struct Point {
    /// which function of the group's text
    pub function: FunctionId,
    /// which of its clauses, from 1
    pub clause: usize,
    args: BTreeMap<Slot, PlaceId>,
    /// how many of `args` are explicit
    explicit: usize,
    places: Vec<Place>,
    /// what the pattern variables stand for
    env: BTreeMap<BinderId, Sym>,
    /// the terms in which its calls stand: its body, and the motives of the `elim`s taken apart
    roots: Vec<TmRef>,
    /// the calls it makes without writing them
    unwritten: Vec<Unwritten>,
    /// a pattern names a hypothesis that is not followed: in the clause's own patterns, or deeper in a
    /// case than the case's own fields
    names_a_hypothesis: bool,
    /// why some of its patterns are not read: a constructor's fields are not known, or a name is not
    /// told apart
    not_read: Option<Why>,
    /// What its matches on indexed data types make equal, as the text gives it; none where nothing is made
    /// of them ([`Point::refine`]).
    equations: indices::Equations,
    /// its patterns as those equations refine them
    refined: indices::Refined,
}

impl std::ops::Index<PlaceId> for Point {
    type Output = Place;
    fn index(&self, place: PlaceId) -> &Place {
        &self.places[place.0]
    }
}

impl FunctionId {
    pub fn of(self, functions: &[Function]) -> &Function {
        &functions[self.0]
    }
}

impl Point {
    fn place_ids(&self) -> impl Iterator<Item = PlaceId> + use<> {
        (0..self.places.len()).map(PlaceId)
    }

    /// A new place, of which nothing is asked yet.
    fn new_place(&mut self, parent: Option<(PlaceId, bool)>) -> PlaceId {
        self.places.push(Place {
            parent,
            shape: Shape::Any,
        });
        PlaceId(self.places.len() - 1)
    }

    /// Number the places of `pat`, which stands beneath `parent`; the fields whose hypothesis it names
    /// are added to `hypotheses`.
    fn lay(
        &mut self,
        prog: &Program,
        home: &Home,
        pat: &Pat,
        parent: Option<(PlaceId, bool)>,
        hypotheses: &mut Vec<PlaceId>,
    ) -> PlaceId {
        let here = self.new_place(parent);
        let is_here = Sym::Var {
            place: here,
            rel: Rel::Is,
        };
        match pat {
            Pat::Anon(_) => {}
            Pat::Var(x) => {
                self.env.insert(binder(home, *x), is_here);
            }
            // (the hypothesis's own name is bound to nothing: a value of which nothing is known)
            Pat::Hyp(x, _) => {
                self.env.insert(binder(home, *x), is_here);
                hypotheses.push(here);
            }
            Pat::Tuple(parts) => {
                let parts = (parts.iter())
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .collect();
                self.places[here.0].shape = Shape::Tuple(parts);
            }
            Pat::Record(_, labels, parts) => {
                if labels.rest {
                    self.not_read = Some(Why::FieldsLeftOut);
                }
                let parts = (by_label(home, labels.iter().copied().zip(parts)).into_iter())
                    .map(|p| self.lay(prog, home, p, Some((here, false)), hypotheses))
                    .collect();
                self.places[here.0].shape = Shape::Tuple(parts);
            }
            Pat::Con { con, pats, .. } => {
                let named = constructors(home, con);
                let fields = fields_of(prog, &named);
                if fields.is_none() {
                    self.not_read = Some(Why::ConstructorNotRead);
                }
                let (mut written, none) = (BTreeMap::new(), BTreeSet::new());
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                for (slot, p) in by_slot(home, pats, apart) {
                    let counts =
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                    let counts = fields.as_ref().is_some_and(counts);
                    let place = self.lay(prog, home, p, Some((here, counts)), hypotheses);
                    if slot.is_none() && fields.is_some() {
                        self.not_read = Some(Why::ImplicitNotToldApart);
                    }
                    written.extend(slot.map(|slot| (slot, place)));
                }
                self.places[here.0].shape = Shape::Con {
                    named,
                    fields,
                    written,
                };
            }
        }
        here
    }

    /// The pattern at `place` as the term of the same spelling.
    fn as_term(&self, place: PlaceId) -> Sym {
        match &self[place].shape {
            Shape::Con {
                named,
                fields: Some(fields),
                written,
            } if !fields.path => Sym::Con {
                named: named.clone(),
                fields: Rc::clone(fields),
                args: (written.iter())
                    .map(|(slot, field)| (slot.clone(), self.as_term(*field)))
                    .collect(),
            },
            Shape::Tuple(parts) => Sym::Tuple(parts.iter().map(|p| self.as_term(*p)).collect()),
            _ => Sym::Var {
                place,
                rel: Rel::Is,
            },
        }
    }

    /// Read its index equations and refine its patterns by them; `f` and `apart` as for [`points`].
    fn refine(&mut self, prog: &Program, f: &Function, apart: &BTreeSet<Slot>) {
        self.equations = indices::read(prog, f, apart, self);
        if self.equations.equations.is_empty() {
            self.refined = indices::as_they_are(self);
            return;
        }
        match indices::solve(self, &self.equations) {
            indices::Solved::Refined(refined, passed_over) => {
                self.refined = refined;
                self.equations.not_whole |= passed_over;
            }
            // no value satisfies them, or there are too many values: nothing is made of them
            given_up => {
                self.equations.not_whole |= matches!(given_up, indices::Solved::TooMany);
                self.equations.equations.clear();
                self.refined = indices::as_they_are(self);
            }
        }
    }

    /// Why antt may know of more that its matches make equal than this reading does, if it may.
    fn indices_not_read(&self) -> Option<Why> {
        self.equations.not_whole.then_some(Why::IndicesNotRead)
    }
}

/// The patterns `pats`, each with the argument that it stands at; `None` for a name that is not among
/// `apart`, the places that what is written is sure to stand at ([`told_apart`]).
fn by_slot<'p>(
    home: &Home,
    pats: &'p [ArgPat],
    apart: &BTreeSet<Slot>,
) -> Vec<(Option<Slot>, &'p Pat)> {
    let mut explicit = 0;
    let slot = |p: &'p ArgPat| match p {
        ArgPat::Explicit(p) => {
            explicit += 1;
            (Slot::Explicit(explicit - 1), p)
        }
        ArgPat::Named(n, p) => (
            Slot::Named(explicit, home.text.spelled(n.tok).to_string()),
            p,
        ),
    };
    let known = |slot: &Slot| matches!(slot, Slot::Explicit(_)) || apart.contains(slot);
    (pats.iter().map(slot))
        .map(|(slot, p)| (Some(slot).filter(known), p))
        .collect()
}

/// A record's parts as a tuple: numerals first, by their value, then the other labels by their spelling. All patterns and values of one type have the same labels.
fn by_label<X>(home: &Home, parts: impl Iterator<Item = (TokIx, X)>) -> Vec<X> {
    let mut parts: Vec<(TokIx, X)> = parts.collect();
    parts.sort_by_key(|(label, _)| {
        let spelled = home.text.spelled(*label);
        (antt_text::atoms::as_a_place(spelled).ok_or(()), spelled)
    });
    parts.into_iter().map(|(_, part)| part).collect()
}

fn binder(home: &Home, name: TokIx) -> BinderId {
    BinderId::at(home.text.toks.span(name))
}

/// The constructors that a pattern's head may stand for, sorted.
fn constructors(home: &Home, head: &PatHead) -> Vec<GlobalId> {
    let mut named = match head {
        PatHead::Con(named) => named.clone(),
        PatHead::Def(_) | PatHead::As(..) | PatHead::Rest => {
            unreachable!("the reader has written it out")
        }
        PatHead::Sibling(tok) => home.text.declared.get(tok).copied().into_iter().collect(),
    };
    named.sort();
    named
}

/// The points of function number `function`, whose written patterns are sure to stand at the places
/// `apart` ([`told_apart`]); `refined`: by their index equations.
fn points(
    prog: &Program,
    function: FunctionId,
    f: &Function,
    apart: &BTreeSet<Slot>,
    refined: bool,
    out: &mut Vec<Point>,
) {
    for (k, clause) in f.clauses.iter().enumerate() {
        let mut point = Point {
            function,
            clause: k + 1,
            args: BTreeMap::new(),
            explicit: 0,
            places: Vec::new(),
            env: BTreeMap::new(),
            roots: Vec::new(),
            unwritten: Vec::new(),
            names_a_hypothesis: false,
            not_read: None,
            equations: indices::Equations::default(),
            refined: indices::Refined::default(),
        };
        let pats = match &clause.lhs {
            ClauseLhs::Patterns { pats, .. } => pats.as_slice(),
            ClauseLhs::Alias => &[],
        };
        let mut hypotheses = Vec::new();
        for (slot, p) in by_slot(&f.home, pats, apart) {
            point.explicit += usize::from(matches!(slot, Some(Slot::Explicit(_))));
            let place = point.lay(prog, &f.home, p, None, &mut hypotheses);
            if slot.is_none() {
                point.not_read = Some(Why::ImplicitNotToldApart);
            }
            point.args.extend(slot.map(|slot| (slot, place)));
        }
        point.names_a_hypothesis = !hypotheses.is_empty();
        let first = out.len();
        unfold(prog, f, apart, point, clause.body, out);
        for point in &mut out[first..] {
            match refined {
                true => point.refine(prog, f, apart),
                false => point.refined = indices::as_they_are(point),
            }
        }
    }
}

/// `point` with the body `body`: itself, or a point for each case if the body is `elim [ … ]`. A
/// `λ {x}.` at the head of a body answers an implicit argument of the signature, as a pattern `{x}`
/// would: unless the λ has a binder of another kind, or a name that is answered already. A name
/// that is not told apart gets a place that stands at no argument, as in [`by_slot`].
fn unfold(
    prog: &Program,
    f: &Function,
    apart: &BTreeSet<Slot>,
    mut point: Point,
    body: TmRef,
    out: &mut Vec<Point>,
) {
    if let Tm::Lam(binders, inner) = f.home.ast.get(body) {
        let named = |b: &LamBinder| match b {
            LamBinder::Implicit { field, name } => {
                let slot = Slot::Named(point.explicit, f.home.text.spelled(field.tok).to_string());
                (!point.args.contains_key(&slot)).then_some((slot, *name))
            }
            _ => None,
        };
        let answered = binders.iter().map(named).collect::<Option<Vec<_>>>();
        // (a name that is told apart, twice in one λ: like one already answered, it ends the rule)
        let once = |all: &Vec<(Slot, TokIx)>| {
            let told = all.iter().filter(|(slot, _)| apart.contains(slot));
            told.clone()
                .all(|(slot, _)| told.clone().filter(|(s, _)| s == slot).count() == 1)
        };
        if let Some(answered) = answered.filter(once) {
            for (slot, name) in answered {
                let place = point.new_place(None);
                if apart.contains(&slot) {
                    point.args.insert(slot, place);
                } else {
                    point.not_read = Some(Why::ImplicitNotToldApart);
                }
                let is_here = Sym::Var {
                    place,
                    rel: Rel::Is,
                };
                point.env.insert(binder(&f.home, name), is_here);
            }
            return unfold(prog, f, apart, point, *inner, out);
        }
    }
    let Tm::Elim {
        scrut: None,
        motives,
        cases,
    } = f.home.ast.get(body)
    else {
        point.roots.push(body);
        out.push(point);
        return;
    };
    point.roots.extend(motives);
    if cases.is_empty() {
        out.push(point);
        return;
    }
    for case in cases {
        let (mut point, mut hypotheses) = (point.clone(), Vec::new());
        let pat = case.pattern();
        let slot = Slot::Explicit(point.explicit);
        let before = point.args.clone();
        let place = point.lay(prog, &f.home, &pat, None, &mut hypotheses);
        point.args.insert(slot.clone(), place);
        point.explicit += 1;
        // (what a hypothesis named deeper than the case's own fields would stand for is not read)
        let direct = |field: &PlaceId| point[*field].parent.map(|(above, _)| above) == Some(place);
        point.names_a_hypothesis |= !hypotheses.iter().all(direct);
        let plain = matches!(&point[place].shape, Shape::Con { fields: Some(f), .. } if !f.indexed);
        let at_this_argument = hypotheses.into_iter().map(|field| Unwritten {
            slot: slot.clone(),
            field,
            kept: plain.then(|| before.clone()),
        });
        point.unwritten.extend(at_this_argument);
        unfold(prog, f, apart, point, case.body, out);
    }
}

// ------------------------------------------------------------------------------ calls

/// How a value stands to the value at a place of the calling point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    /// it is that value
    Is,
    /// its size is at most that value's
    AtMost,
    /// its size is strictly smaller
    Below,
}

/// A written term, as far as it can be seen without evaluating anything.
#[derive(Clone, PartialEq, Debug)]
pub enum Sym {
    Var {
        place: PlaceId,
        rel: Rel,
    },
    /// a constructor that is no path constructor, on all its explicit fields
    Con {
        named: Vec<GlobalId>,
        fields: Rc<Fields>,
        args: BTreeMap<Slot, Sym>,
    },
    Tuple(Vec<Sym>),
    /// Read, and any value at all for what the text says: a variable bound by a λ, an argument
    /// left out, a field that does not count of something taken apart by an `elim`, a variable of
    /// the clause around a `where` block.
    Arbitrary,
    /// not read: antt, which evaluates, may know more of it than this reading does
    Unread(Why),
}

impl Sym {
    /// The first part of it that was not read.
    fn unread(&self) -> Option<Why> {
        match self {
            Sym::Unread(why) => Some(*why),
            Sym::Con { args, .. } => args.values().find_map(Sym::unread),
            Sym::Tuple(parts) => parts.iter().find_map(Sym::unread),
            Sym::Var { .. } | Sym::Arbitrary => None,
        }
    }
}

/// A call of a function of the group, from a point.
#[derive(Clone)]
pub struct Call {
    /// the calling point, as an index into [`Group::points`]
    pub from: PointId,
    /// the function called
    pub to: FunctionId,
    /// the arguments written, and what the written types show for one left out or written `_` ([`Walk::left_out`]); any other one left
    /// out is [`Sym::Arbitrary`]
    pub args: BTreeMap<Slot, Sym>,
    /// why some argument was not read, if one was not
    pub unread: Option<Why>,
    /// where it is written; `None` for a hypothesis of an `elim [ … ]` taken apart
    pub written: Option<Span>,
    /// It is a call of a function of a `where` block, from the block's clause or from a later function
    /// of the block. Such a function sees neither the function that its block belongs to nor those
    /// declared with it, so this is no recursion; it is followed all the same.
    pub of_a_helper: bool,
}

/// The data type that the written type `t` of `home` is visibly an application of, with its explicit arguments. Nothing is unfolded.
fn applied_data_type(prog: &Program, home: &Home, t: TmRef) -> Option<(GlobalId, Vec<TmRef>)> {
    let (mut at, mut after) = (t, Vec::new());
    while let Tm::App(f, a) = home.ast.get(at) {
        if let Arg::Explicit(e) = a {
            after.push(*e);
        }
        at = *f;
    }
    after.reverse();
    let (head, holes) = match home.ast.get(at) {
        Tm::Head(head) => (head, Vec::new()),
        Tm::OpApp { op, args, .. } => (op, args.iter().copied().collect::<Option<Vec<_>>>()?),
        _ => return None,
    };
    let sort = match head {
        Head::Global(g, _) => *g,
        Head::Sibling(tok) => *home.text.declared.get(tok)?,
        _ => return None,
    };
    let is_one = prog.table.get(sort).kind == GlobalKind::Sort;
    is_one.then(|| (sort, holes.into_iter().chain(after).collect()))
}

/// The walk over one point's terms that finds its calls.
struct Walk<'a> {
    prog: &'a Program,
    home: &'a Home,
    /// the functions that a call may be of, by the token that declares each
    functions: &'a BTreeMap<TokIx, FunctionId>,
    /// the text's functions, and which of them a global name is
    list: &'a [Function],
    by_global: &'a BTreeMap<GlobalId, FunctionId>,
    /// per function, the places that what is written is sure to stand at ([`told_apart`])
    apart: &'a [BTreeSet<Slot>],
    point: &'a Point,
    from: PointId,
    /// What the variables in scope stand for; one that is not here is `free`. No two
    /// binders of a declaration share an id, so nothing is ever taken out again.
    env: BTreeMap<BinderId, Sym>,
    /// What a variable that is not in `env` stands for: [`Sym::Arbitrary`] in the point's own text, where a λ or the like binds it;
    /// [`Sym::Unread`] in a declaration's text that is read by [`Walk::read_in`].
    free: Sym,
    calls: Vec<Call>,
    /// the nodes at the heads of `calls`
    heads: BTreeSet<u32>,
}

/// The head of an application and what it is applied to.
struct Spine<'a> {
    head: &'a Tm,
    head_node: TmRef,
    /// an operator's holes, `None` where a section leaves one open
    holes: &'a [Option<TmRef>],
    /// the arguments applied after those, in order
    args: Vec<&'a Arg>,
}

impl<'a> Walk<'a> {
    fn spine(&self, t: TmRef) -> Spine<'a> {
        let (mut at, mut args) = (t, Vec::new());
        while let Tm::App(f, a) = self.home.ast.get(at) {
            args.push(a);
            at = *f;
        }
        args.reverse();
        let head = self.home.ast.get(at);
        let holes = match head {
            Tm::OpApp { args, .. } => args.as_slice(),
            _ => &[],
        };
        Spine {
            head,
            head_node: at,
            holes,
            args,
        }
    }

    /// The arguments of `spine` by slot, each with its node, and why some were not read: it is a section
    /// that is applied further, so that it is not read which hole an argument fills (none is given
    /// then); or a name is not among `apart`, as in [`by_slot`] (that one is left out); or an argument is
    /// `_` where `apart` has no explicit place: after a `[φ]`, or past the written telescope. It and the
    /// rest are left out, so that the reading holds however antt counts a `_` there.
    fn slots(
        &self,
        spine: &Spine<'a>,
        apart: &BTreeSet<Slot>,
    ) -> (BTreeMap<Slot, TmRef>, Option<Why>) {
        let (mut out, mut explicit, mut why) = (BTreeMap::new(), 0, None);
        let doubtful = |e: TmRef, k: usize| {
            matches!(self.home.ast.get(e), Tm::Head(Head::Placeholder))
                && !apart.contains(&Slot::Explicit(k))
        };
        for hole in spine.holes {
            match hole {
                Some(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Some(e) => {
                    out.insert(Slot::Explicit(explicit), *e);
                }
                None => {}
            }
            explicit += 1;
        }
        let section = spine.holes.iter().any(Option::is_none);
        for arg in &spine.args {
            match arg {
                Arg::Explicit(_) if section => return (BTreeMap::new(), Some(Why::OtherTerm)),
                Arg::Explicit(e) if doubtful(*e, explicit) => return (out, Some(Why::Blank)),
                Arg::Explicit(e) => {
                    out.insert(Slot::Explicit(explicit), *e);
                    explicit += 1;
                }
                Arg::Named(n, e) => {
                    let slot = Slot::Named(explicit, self.home.text.spelled(n.tok).to_string());
                    if apart.contains(&slot) {
                        out.insert(slot, *e);
                    } else {
                        why = Some(Why::ImplicitNotToldApart);
                    }
                }
                Arg::Levels(_) => {}
            }
        }
        (out, why)
    }

    /// The written term `t`.
    fn read(&mut self, t: TmRef) -> Sym {
        match self.home.ast.get(t) {
            Tm::Head(_) | Tm::App(..) | Tm::OpApp { .. } => {}
            Tm::Tuple(parts) => return Sym::Tuple(parts.iter().map(|p| self.read(*p)).collect()),
            Tm::RecordLit(fields) => {
                let parts = by_label(self.home, fields.iter().copied());
                return Sym::Tuple(parts.into_iter().map(|p| self.read(p)).collect());
            }
            Tm::Let { pat, val, body, .. } => {
                self.bind_let(pat, *val);
                return self.read(*body);
            }
            Tm::Dim(Dim::Var(i)) => return self.env.get(i).cloned().unwrap_or(self.free.clone()),
            Tm::Dim(_) | Tm::Numeral(_) => return Sym::Unread(Why::Numeral),
            _ => return Sym::Unread(Why::OtherTerm),
        }
        let spine = self.spine(t);
        let head = match spine.head {
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h,
            _ => return Sym::Unread(Why::OtherTerm),
        };
        let applied = !spine.args.is_empty() || !spine.holes.is_empty();
        let kind = |g: &GlobalId| self.prog.table.get(*g).kind;
        match head {
            Head::Local(x) => match (self.env.get(x), applied) {
                (None, _) => self.free.clone(),
                (Some(value), false) => value.clone(),
                // A field that counts, or what the index equations make equal to one, and is a
                // function: its size is the least bound of its values' sizes.
                (Some(Sym::Var { place, rel }), true) => {
                    let counts = self.point.refined.counts(*place);
                    match rel {
                        Rel::Is if !counts => Sym::Arbitrary,
                        Rel::Is | Rel::AtMost => Sym::Var {
                            place: *place,
                            rel: Rel::AtMost,
                        },
                        Rel::Below => Sym::Var {
                            place: *place,
                            rel: Rel::Below,
                        },
                    }
                }
                (Some(Sym::Arbitrary), true) => Sym::Arbitrary,
                (Some(Sym::Unread(why)), true) => Sym::Unread(*why),
                (Some(_), true) => Sym::Unread(Why::OtherTerm),
            },
            Head::Con(named) => self.constructor(named.clone(), &spine),
            Head::Global(g, _) if matches!(kind(g), GlobalKind::Con { .. }) => {
                self.constructor(vec![*g], &spine)
            }
            // a `pattern abbrev`, applied to all its arguments, is what its clause writes
            Head::Global(g, _)
                if self.prog.table.patterns.contains(g)
                    && let Some(def) = self.prog.defs.get(g)
                    && let Some((names, body)) = def.under_its_binders()
                    && let (given, None) = self.slots(&spine, &BTreeSet::new())
                    && given.len() == names.len() =>
            {
                let names = names.into_iter().map(|x| binder(&def.home, x));
                let env = names
                    .zip(given.into_values().map(|e| self.read(e)))
                    .collect();
                self.read_in(&def.home, env, body)
            }
            Head::Sibling(tok) => match self.home.text.declared.get(tok) {
                Some(g) if matches!(kind(g), GlobalKind::Con { .. }) => {
                    self.constructor(vec![*g], &spine)
                }
                _ => Sym::Unread(Why::Conversion),
            },
            Head::Hole { .. } | Head::Placeholder => Sym::Unread(Why::Blank),
            Head::Global(..) | Head::FromOutside(_) | Head::Where(_) | Head::Derived(_) => {
                Sym::Unread(Why::Conversion)
            }
            Head::Opened { .. } | Head::ProjOf { .. } => Sym::Unread(Why::OtherTerm),
        }
    }

    fn constructor(&mut self, mut named: Vec<GlobalId>, spine: &Spine<'a>) -> Sym {
        named.sort();
        let Some(fields) = fields_of(self.prog, &named) else {
            return Sym::Unread(Why::ConstructorNotRead);
        };
        if fields.path {
            return Sym::Unread(Why::PathConstructor);
        }
        let (slots, why) = self.slots(spine, &fields.named);
        if let Some(why) = why {
            return Sym::Unread(why);
        }
        // (applied to fewer it is a function, and to more it is ill-typed)
        let explicit = |s: &&Slot| matches!(s, Slot::Explicit(_));
        if slots.keys().filter(explicit).count() != fields.explicit {
            return Sym::Unread(Why::OtherTerm);
        }
        let args = (slots.into_iter())
            .map(|(slot, e)| (slot, self.read(e)))
            .collect();
        Sym::Con {
            named,
            fields,
            args,
        }
    }

    fn bind_let(&mut self, pat: &LetPat, val: TmRef) {
        let value = self.read(val);
        match pat {
            LetPat::Name(x) | LetPat::Instance(x) | LetPat::Arguments(x) => {
                self.env.insert(binder(self.home, *x), value);
            }
            LetPat::Tuple(parts) => self.bind_tuple(parts, value),
            // (a projection by a label, which is not read)
            LetPat::Record(_, parts) => self.bind_tuple(parts, Sym::Unread(Why::OtherTerm)),
        }
    }

    fn bind_tuple(&mut self, parts: &[TuplePat], value: Sym) {
        // (a component of something that is no written tuple: a projection, which is not read)
        let component = |k: usize| match &value {
            Sym::Tuple(values) if values.len() == parts.len() => values[k].clone(),
            Sym::Unread(why) => Sym::Unread(*why),
            _ => Sym::Unread(Why::OtherTerm),
        };
        for (k, part) in parts.iter().enumerate() {
            match part {
                TuplePat::Name(x) => {
                    self.env.insert(binder(self.home, *x), component(k));
                }
                TuplePat::Anon(_) => {}
                TuplePat::Tuple(inner) => self.bind_tuple(inner, component(k)),
                TuplePat::Record(_, inner) => {
                    self.bind_tuple(inner, Sym::Unread(Why::OtherTerm));
                }
            }
        }
    }

    /// Bind the variables of a pattern of a case of an `elim` expression. `whole` is what is known of the
    /// value that the pattern matches. An `elim` whose cases name hypotheses runs its cases on every
    /// value reached from the scrutinee through fields that count, so what is said here holds of all
    /// of those: such a field is below whatever the scrutinee is bounded by, and of any other field
    /// nothing is known.
    fn bind_case(&mut self, pat: &Pat, whole: Sym) {
        match pat {
            Pat::Anon(_) => {}
            Pat::Var(x) | Pat::Hyp(x, _) => {
                self.env.insert(binder(self.home, *x), whole);
            }
            Pat::Tuple(parts) | Pat::Record(.., parts) => {
                parts.iter().for_each(|p| self.bind_case(p, Sym::Arbitrary));
            }
            Pat::Con { con, pats, .. } => {
                let fields = fields_of(self.prog, &constructors(self.home, con));
                let none = BTreeSet::new();
                let apart = fields.as_ref().map_or(&none, |f| &f.named);
                for (slot, p) in by_slot(self.home, pats, apart) {
                    let counts =
                        |f: &Rc<Fields>| slot.as_ref().is_some_and(|s| f.recursive.contains(s));
                    let counts = fields.as_ref().is_some_and(counts);
                    let field = match &whole {
                        Sym::Var { place, .. } if counts => Sym::Var {
                            place: *place,
                            rel: Rel::Below,
                        },
                        _ => Sym::Arbitrary,
                    };
                    self.bind_case(p, field);
                }
            }
        }
    }

    /// The written term `t` of another text, `home`, whose variables stand for `env`.
    fn read_in(&self, home: &Home, env: BTreeMap<BinderId, Sym>, t: TmRef) -> Sym {
        let mut there = Walk {
            home,
            env,
            free: Sym::Unread(Why::ImplicitLeftOut),
            calls: Vec::new(),
            heads: BTreeSet::new(),
            ..*self
        };
        there.read(t)
    }

    /// The written type `ty` of `home`, whose variables stand for `env`, if it is visibly a data type applied: the data type, and its
    /// explicit arguments.
    fn data_type_in(
        &self,
        home: &Home,
        env: &BTreeMap<BinderId, Sym>,
        ty: TmRef,
    ) -> Option<(GlobalId, Vec<Sym>)> {
        let (sort, written) = applied_data_type(self.prog, home, ty)?;
        let values = written
            .into_iter()
            .map(|t| self.read_in(home, env.clone(), t));
        Some((sort, values.collect()))
    }

    /// What the places of the telescope `places` of `home` stand for, where `given` are the terms of this walk's text that are written at
    /// its slots. A place at which nothing is written is not bound: antt has filled it in, and it is not read.
    fn bound_to(
        &mut self,
        home: &Home,
        places: &[Written],
        apart: &BTreeSet<Slot>,
        given: &BTreeMap<Slot, TmRef>,
    ) -> BTreeMap<BinderId, Sym> {
        let mut env = BTreeMap::new();
        for (slot, place) in indices::slotted(places, apart) {
            let written = slot.and_then(|slot| given.get(&slot)).copied();
            if let (Some(name), Some(e)) = (place.name, written) {
                env.insert(binder(home, name), self.read(e));
            }
        }
        env
    }

    /// The type that the written term `e` visibly has, if that is a data type applied; `want` says which of several constructors of one
    /// name is meant. It is read off a declaration, at what is written:
    /// - of a constructor that is no path constructor, on all its explicit fields: its declared result;
    /// - of a function of this text, on all its explicit arguments: the result type of its written signature;
    /// - of a variable that a pattern of the point binds: the type of its argument in the function's signature, or of its field in
    ///   the constructor's declaration.
    fn visible_type(&mut self, e: TmRef, want: GlobalId) -> Option<(GlobalId, Vec<Sym>)> {
        let (prog, spine) = (self.prog, self.spine(e));
        let head = match spine.head {
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h,
            _ => return None,
        };
        let explicit = |slots: &BTreeMap<Slot, TmRef>| {
            let written = slots.keys().filter(|s| matches!(s, Slot::Explicit(_)));
            written.count()
        };
        let global = match head {
            Head::Global(g, _) => Some(*g),
            Head::Sibling(tok) | Head::Where(tok) => self.home.text.declared.get(tok).copied(),
            _ => None,
        };
        let is_a_constructor =
            |g: &GlobalId| matches!(prog.table.get(*g).kind, GlobalKind::Con { .. });
        let named = match (head, global) {
            (Head::Con(named), _) => named.clone(),
            (_, Some(g)) if is_a_constructor(&g) => vec![g],
            _ => Vec::new(),
        };
        if let Some(con) = (named.iter()).find(|c| prog.cons.get(c).is_some_and(|k| k.sort == want))
        {
            let (decl, fields) = (
                &prog.cons[con],
                fields_of(prog, &[*con]).filter(|f| !f.path)?,
            );
            let (slots, None) = self.slots(&spine, &fields.named) else {
                return None;
            };
            if explicit(&slots) != fields.explicit {
                return None;
            }
            let home = Rc::clone(&prog.sorts[&decl.sort].home);
            let env = self.bound_to(&home, &decl.fields, &fields.named, &slots);
            return self.data_type_in(&home, &env, decl.target);
        }
        let function = match head {
            Head::Sibling(tok) | Head::Where(tok) => self.functions.get(tok).copied(),
            _ => global.and_then(|g| self.by_global.get(&g).copied()),
        };
        if let Some(f) = function {
            let (apart, f) = (&self.apart[f.0], f.of(self.list));
            let (places, result) = telescope(&f.home, f.ty);
            let (slots, None) = self.slots(&spine, apart) else {
                return None;
            };
            let takes = places.iter().filter(|p| p.takes == Takes::Positional);
            if explicit(&slots) != takes.count() {
                return None;
            }
            let env = self.bound_to(&f.home, &places, apart, &slots);
            return self.data_type_in(&f.home, &env, result);
        }
        let (Head::Local(x), true) = (head, spine.args.is_empty() && spine.holes.is_empty()) else {
            return None;
        };
        let Some(Sym::Var {
            place,
            rel: Rel::Is,
        }) = self.env.get(x)
        else {
            return None;
        };
        self.declared_type(*place)
    }

    /// The declared type of the place `at` of the point, if it is visibly a data type applied. Its variables stand for the patterns at the
    /// earlier places. (A data type's parameters, and a place for which no pattern is written, are not read.)
    fn declared_type(&self, at: PlaceId) -> Option<(GlobalId, Vec<Sym>)> {
        let point = self.point;
        let typed = |home: &Home,
                     places: &[Written],
                     apart: &BTreeSet<Slot>,
                     written: &BTreeMap<Slot, PlaceId>| {
            let (mut env, mut found) = (BTreeMap::new(), None);
            for (slot, place) in indices::slotted(places, apart) {
                let Some(pattern) = slot.and_then(|slot| written.get(&slot)).copied() else {
                    continue;
                };
                if pattern == at {
                    found = place.ty;
                    break;
                }
                if let Some(name) = place.name {
                    env.insert(binder(home, name), point.as_term(pattern));
                }
            }
            self.data_type_in(home, &env, found?)
        };
        let Some((parent, _)) = point[at].parent else {
            let f = point.function.of(self.list);
            let places = telescope(&f.home, f.ty).0;
            return typed(&f.home, &places, &self.apart[point.function.0], &point.args);
        };
        let Shape::Con { named, written, .. } = &point[parent].shape else {
            return None;
        };
        let con = match (point.equations.chosen.get(&parent), &named[..]) {
            (Some(con), _) => con,
            (None, [one]) => one,
            (None, _) => return None,
        };
        let (decl, fields) = (self.prog.cons.get(con)?, fields_of(self.prog, &[*con])?);
        let home = &self.prog.sorts[&decl.sort].home;
        typed(home, &decl.fields, &fields.named, written)
    }

    /// The arguments of the function `to` that a call with the arguments `given` leaves out (implicit ones) or writes as `_`, as far as the written types show them
    /// (the header of main.rs, "An implicit argument that a call leaves out", says why that is sound). The declared type of an argument that
    /// is written is a data type applied, with the blank argument's bare name as one of its explicit arguments; and the term written
    /// there visibly has that data type, applied ([`Walk::visible_type`]): the blank argument is what stands there.
    fn left_out(&mut self, to: FunctionId, given: &BTreeMap<Slot, TmRef>) -> BTreeMap<Slot, Sym> {
        let (g, apart) = (to.of(self.list), &self.apart[to.0]);
        let places = telescope(&g.home, g.ty).0;
        let slotted = indices::slotted(&places, apart);
        let mut found = BTreeMap::new();
        for (slot, place) in &slotted {
            let (Some(slot), Some(name)) = (slot, place.name) else {
                continue;
            };
            // (left out, or written `_`; an explicit argument that is not there is not left out: the call is of fewer arguments)
            let blank = |e: &TmRef| matches!(self.home.ast.get(*e), Tm::Head(Head::Placeholder));
            match (given.get(slot), slot) {
                (None, Slot::Named(..)) => {}
                (Some(e), _) if blank(e) => {}
                _ => continue,
            }
            let its = binder(&g.home, name);
            let is_it =
                |t: &TmRef| matches!(g.home.ast.get(*t), Tm::Head(Head::Local(x)) if *x == its);
            let shown = slotted.iter().find_map(|(other, declared)| {
                let e = *given.get(other.as_ref()?)?;
                let (sort, wanted) = applied_data_type(self.prog, &g.home, declared.ty?)?;
                let k = wanted.iter().position(is_it)?;
                let (same, has) = self.visible_type(e, sort)?;
                let value = has
                    .get(k)
                    .filter(|_| same == sort && has.len() == wanted.len())?;
                value.unread().is_none().then(|| value.clone())
            });
            found.extend(shown.map(|value| (slot.clone(), value)));
        }
        found
    }

    /// Find the calls in `t`.
    fn visit(&mut self, t: TmRef) {
        let ast = &self.home.ast;
        let faces = |fs: &[antt_elab::ast::Face]| fs.iter().map(|f| f.body).collect::<Vec<_>>();
        let tubes = |ts: &[antt_elab::ast::Tube]| ts.iter().map(|t| t.body).collect::<Vec<_>>();
        let inside: Vec<TmRef> = match ast.get(t) {
            Tm::Head(_) | Tm::App(..) | Tm::OpApp { .. } => return self.visit_spine(t),
            Tm::Let { pat, ty, val, body } => {
                self.bind_let(pat, *val);
                ty.iter().chain([val, body]).copied().collect()
            }
            Tm::Unfold(_, body) => vec![*body],
            Tm::Elim {
                scrut,
                motives,
                cases,
            } => {
                let whole = scrut.map_or(Sym::Arbitrary, |s| self.read(s));
                for case in cases {
                    self.bind_case(&case.pattern(), whole.clone());
                }
                (scrut.iter().chain(motives).copied())
                    .chain(cases.iter().map(|c| c.body))
                    .collect()
            }
            Tm::Type(_)
            | Tm::I
            | Tm::F
            | Tm::Prf(_)
            | Tm::Dim(_)
            | Tm::Numeral(_)
            | Tm::Text(_)
            | Tm::Cof(_)
            | Tm::Refused(_) => Vec::new(),
            // (left in the arena by the scope checker's reading of left-hand sides; in no body)
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
                Vec::new()
            }
            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => vec![*a],
            Tm::Lam(binders, body) => {
                let typed = binders.iter().filter_map(|b| match b {
                    LamBinder::Typed { ty, .. } | LamBinder::Annotated { ty, .. } => Some(*ty),
                    _ => None,
                });
                typed.chain([*body]).collect()
            }
            Tm::Pi(binders, after) => binders.iter().map(|b| b.ty).chain([*after]).collect(),
            Tm::Ext(_, a, fs) | Tm::Sub(a, fs) => [vec![*a], faces(fs)].concat(),
            Tm::Times(binders) | Tm::RecTy(binders, _) => binders.iter().map(|b| b.ty).collect(),
            Tm::Tuple(parts) => parts.clone(),
            Tm::RecordLit(fields) => fields.iter().map(|(_, e)| *e).collect(),
            Tm::RecordUpdate(of, fields) => [*of]
                .into_iter()
                .chain(fields.iter().map(|(_, e)| *e))
                .collect(),
            Tm::Sys(fs) => faces(fs),
            Tm::Coe {
                r, s, line, body, ..
            } => vec![*r, *s, *line, *body],
            Tm::Hcom {
                r,
                s,
                cap,
                tubes: ts,
            } => [vec![*r, *s, *cap], tubes(ts)].concat(),
            Tm::Com {
                r,
                s,
                line,
                cap,
                tubes: ts,
                ..
            } => [vec![*r, *s, *line, *cap], tubes(ts)].concat(),
            Tm::V(a) => a.to_vec(),
            Tm::Vin(a) | Tm::Vproj(a) => a.to_vec(),
            Tm::Tactic { args, .. } => args.clone(),
            Tm::Back(a) => vec![*a],
            Tm::Brought { by, members } => std::iter::once(*by)
                .chain(members.iter().copied())
                .collect(),
        };
        inside.into_iter().for_each(|t| self.visit(t));
    }

    /// An application, or a head alone: a call if its head is a function of the group; and the
    /// calls in its arguments.
    fn visit_spine(&mut self, t: TmRef) {
        let spine = self.spine(t);
        let head = match spine.head {
            Tm::Head(h) | Tm::OpApp { op: h, .. } => Some(h),
            _ => None,
        };
        if let Some(Head::Sibling(tok) | Head::Where(tok)) = head
            && let Some(&to) = self.functions.get(tok)
        {
            self.heads.insert(spine.head_node.0);
            let (slots, why) = self.slots(&spine, &self.apart[to.0]);
            let left_out = self.left_out(to, &slots);
            let mut args: BTreeMap<Slot, Sym> = (slots.into_iter())
                .map(|(slot, e)| (slot, self.read(e)))
                .collect();
            args.extend(left_out);
            self.calls.push(Call {
                from: self.from,
                to,
                unread: why.or_else(|| args.values().find_map(Sym::unread)),
                args,
                written: Some(self.home.ast.span(t)),
                of_a_helper: matches!(head, Some(Head::Where(_))),
            });
        }
        match head {
            None => self.visit(spine.head_node),
            Some(Head::Hole {
                contents: Some(e), ..
            }) => self.visit(*e),
            Some(Head::ProjOf { of, .. }) => self.visit(*of),
            Some(_) => {}
        }
        for e in spine.holes.iter().flatten() {
            self.visit(*e);
        }
        for arg in &spine.args {
            match arg {
                Arg::Explicit(e) | Arg::Named(_, e) => self.visit(*e),
                Arg::Levels(_) => {}
            }
        }
    }
}

// ------------------------------------------------------------------------------ graphs

/// What a size-change graph says of a place of the calling point and a place of the point called.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Arc {
    Nothing,
    /// the value at the second is at most as large as the value at the first
    AtMost,
    /// … is strictly smaller
    Below,
}

/// A size-change graph from one point to another: what holds of the sizes at their places whenever
/// the first, entered with some arguments, comes to enter the second.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Graph {
    from: PointId,
    to: PointId,
    /// a row per place of `from`, a column per place of `to`
    arcs: Vec<Arc>,
    rows: usize,
    columns: usize,
}

impl Graph {
    /// `self` and then `next`: an arc wherever two arcs meet, strict if either is.
    fn then(&self, next: &Graph) -> Graph {
        debug_assert_eq!(self.to, next.from);
        let mut arcs = vec![Arc::Nothing; self.rows * next.columns];
        for a in 0..self.rows {
            for b in 0..self.columns {
                let first = self.arcs[a * self.columns + b];
                if first == Arc::Nothing {
                    continue;
                }
                for c in 0..next.columns {
                    let second = next.arcs[b * next.columns + c];
                    if second != Arc::Nothing {
                        let arc = &mut arcs[a * next.columns + c];
                        *arc = (*arc).max(first.max(second));
                    }
                }
            }
        }
        Graph {
            from: self.from,
            to: next.to,
            arcs,
            rows: self.rows,
            columns: next.columns,
        }
    }

    /// It goes round (from a point to the same point), going round twice says no more than going
    /// round once, and no place is strictly smaller than itself: the sign of a possible loop.
    fn is_a_loop_without_descent(&self) -> bool {
        self.from == self.to
            && !(0..self.columns).any(|a| self.arcs[a * self.columns + a] == Arc::Below)
            && self.then(self) == *self
    }
}

/// What stands at a place of the point called.
#[derive(Clone, Copy)]
enum At<'s> {
    /// this term of the call
    Term(&'s Sym),
    /// Some part of this term's value, which the text of the call does not show; `true` if it is
    /// reached through fields that count only, and so is strictly smaller than the whole.
    Within(&'s Sym, bool),
}

/// The values of `caller`'s refined patterns that bound the size of `term`'s value, each with
/// [`Arc::AtMost`] or [`Arc::Below`].
fn bounds(caller: &Point, term: &Sym) -> BTreeMap<indices::Class, Arc> {
    let refined = &caller.refined;
    // what is at most a value is at most, or below, whatever that value is
    let from = |class: indices::Class, first: Arc| {
        let above = refined.above(class).iter();
        above.map(move |(class, arc)| (*class, first.max(*arc)))
    };
    let strongest = |all: &mut dyn Iterator<Item = (indices::Class, Arc)>| {
        let mut bounds = BTreeMap::new();
        for (class, arc) in all {
            let so_far = bounds.entry(class).or_insert(arc);
            *so_far = arc.max(*so_far);
        }
        bounds
    };
    match term {
        Sym::Var { place, rel } => {
            let first = if *rel == Rel::Below {
                Arc::Below
            } else {
                Arc::AtMost
            };
            strongest(&mut from(refined.class(*place), first))
        }
        // the same constructor as a refined pattern's, with at most the pattern's own at every field
        // that counts; the other fields do not bear on the size
        Sym::Con {
            named,
            fields,
            args,
        } => {
            // (each field's bounds are worked out once, not once for each pattern: under a tower of
            // constructors that would be as many times as the patterns to the power of its height)
            let counting = fields.recursive.iter();
            let of_fields: Vec<_> = counting
                .map(|slot| (slot, args.get(slot).map(|arg| bounds(caller, arg))))
                .collect();
            let at_most = |form: &indices::Form| {
                form.is(named)
                    && of_fields.iter().all(|(slot, bounds)| {
                        let (Some(bounds), Some(field)) = (bounds, form.field(slot)) else {
                            return false;
                        };
                        bounds.contains_key(&field)
                    })
            };
            strongest(
                &mut (refined.forms())
                    .filter(|(_, form)| at_most(form))
                    .flat_map(|(class, _)| from(class, Arc::AtMost)),
            )
        }
        Sym::Tuple(_) | Sym::Arbitrary | Sym::Unread(_) => BTreeMap::new(),
    }
}

/// Lay what stands at `place` of `callee` against the pattern there, entering the arcs. `false` if the
/// two cannot match: a constructor stands against another.
fn lay(caller: &Point, callee: &Point, at: At<'_>, place: PlaceId, graph: &mut Graph) -> bool {
    let bounded = match at {
        At::Term(term) => bounds(caller, term),
        At::Within(term, true) => (bounds(caller, term).into_keys())
            .map(|class| (class, Arc::Below))
            .collect(),
        At::Within(_, false) => BTreeMap::new(),
    };
    for (class, strength) in bounded {
        for above in caller.refined.members(class) {
            let arc = &mut graph.arcs[above.0 * graph.columns + place.0];
            *arc = (*arc).max(strength);
        }
    }
    match (&callee[place].shape, at) {
        (Shape::Any, _) => true,
        (
            Shape::Con { named, written, .. },
            At::Term(Sym::Con {
                named: other, args, ..
            }),
        ) => {
            named.iter().any(|c| other.contains(c))
                && written.iter().all(|(slot, field)| {
                    let arg = args.get(slot).unwrap_or(&Sym::Arbitrary);
                    lay(caller, callee, At::Term(arg), *field, graph)
                })
        }
        (Shape::Tuple(parts), At::Term(Sym::Tuple(terms))) if parts.len() == terms.len() => {
            (parts.iter().zip(terms))
                .all(|(part, term)| lay(caller, callee, At::Term(term), *part, graph))
        }
        (
            Shape::Con {
                fields, written, ..
            },
            At::Term(whole) | At::Within(whole, _),
        ) => {
            let so_far = !matches!(at, At::Within(_, false));
            written.iter().all(|(slot, field)| {
                let counts = fields.as_ref().is_some_and(|f| f.recursive.contains(slot));
                lay(
                    caller,
                    callee,
                    At::Within(whole, so_far && counts),
                    *field,
                    graph,
                )
            })
        }
        (Shape::Tuple(parts), At::Term(whole) | At::Within(whole, _)) => {
            (parts.iter()).all(|part| lay(caller, callee, At::Within(whole, false), *part, graph))
        }
    }
}

/// Whether antt may decide the implicit argument of `f` at `slot`, which `call` leaves out, by typing the call: the written type of an
/// argument that the call writes names it, or the type of the call itself does. That is the written result type, and before it the type of
/// each explicit argument that the call does not write.
fn typing_may_decide(f: &Function, slot: &Slot, call: &Call) -> bool {
    let Slot::Named(before, spelled) = slot else {
        return false;
    };
    let (places, result) = telescope(&f.home, f.ty);
    let mut passed = 0;
    let its = places.iter().find_map(|p| match (p.takes, &p.spelled) {
        (Takes::Positional, _) => {
            passed += 1;
            None
        }
        (Takes::ByName, Some(x)) if x == spelled && passed == *before => p.name,
        _ => None,
    });
    let Some(its) = its else {
        return false;
    };
    let its = binder(&f.home, its);
    // (as [`overlooked`] looks: through the declaration's whole arena, for a node inside the type's text)
    let ast = &f.home.ast;
    let names_it = |ty: TmRef| {
        let within = ast.span(ty);
        (0..ast.len() as u32).map(TmRef).any(|node| {
            let at = ast.span(node);
            within.start <= at.start
                && at.end <= within.end
                && matches!(ast.get(node), Tm::Head(Head::Local(id)) | Tm::OpApp { op: Head::Local(id), .. } if *id == its)
        })
    };
    let mut explicit = 0;
    let written = places.iter().filter(|p| match (p.takes, &p.spelled) {
        (Takes::Positional, _) => {
            explicit += 1;
            true
        }
        (Takes::ByName, Some(x)) => call.args.contains_key(&Slot::Named(explicit, x.clone())),
        _ => false,
    });
    written.filter_map(|p| p.ty).any(names_it) || names_it(result)
}

/// What came of closing a set of graphs under composition.
enum Closed {
    /// every loop in it has a place that gets strictly smaller
    Descends,
    /// this one has none: the graphs composed, as indices into the set
    Loops(Vec<usize>),
    TooMany,
}

/// Lee, Jones and Ben-Amram's test on the closure of the graphs `given` under composition.
fn close(given: &[Graph]) -> Closed {
    let mut leaving: BTreeMap<PointId, Vec<usize>> = BTreeMap::new();
    for (k, g) in given.iter().enumerate() {
        leaving.entry(g.from).or_default().push(k);
    }
    // every composite met, with one way of composing it
    let mut met: BTreeMap<Graph, Vec<usize>> = BTreeMap::new();
    let mut work: Vec<Graph> = Vec::new();
    for (k, g) in given.iter().enumerate() {
        if met.insert(g.clone(), vec![k]).is_none() {
            work.push(g.clone());
        }
    }
    while let Some(g) = work.pop() {
        if g.is_a_loop_without_descent() {
            return Closed::Loops(met.remove(&g).expect("entered when it was put to work"));
        }
        for &k in leaving.get(&g.to).into_iter().flatten() {
            let longer = g.then(&given[k]);
            if !met.contains_key(&longer) {
                let mut path = met[&g].clone();
                path.push(k);
                met.insert(longer.clone(), path);
                work.push(longer);
            }
        }
        if met.len() > 100_000 {
            return Closed::TooMany;
        }
    }
    Closed::Descends
}

// ------------------------------------------------------------------------------ verdicts

/// What the reading says of one function.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    /// it calls neither itself nor a function declared together with it
    NoCalls,
    /// every way round through its clauses makes something strictly smaller
    Descends,
    /// This way round, in words, makes nothing smaller, and every call on it was read whole.
    Loops(String),
    Undecided(Why),
}

/// Functions of one text that call one another, with nothing outside that calls in or is called.
pub struct Group {
    /// the functions, as indices into the text's list
    pub functions: Vec<FunctionId>,
    pub points: Vec<Point>,
    pub calls: Vec<Call>,
    /// A fault of this reading, if there is one: the functions in whose bodies a call stands that
    /// the walk did not come by ([`overlooked`]).
    pub overlooked: Vec<FunctionId>,
}

/// Whether the walk over the bodies of `f`, which came by the calls headed at `heads`, passed one
/// over. This looks from another side: not down from the bodies but through the whole arena of the
/// declaration, for any node inside a body's text that names a function of the text.
fn overlooked(f: &Function, by_name: &BTreeMap<TokIx, FunctionId>, heads: &BTreeSet<u32>) -> bool {
    let ast = &f.home.ast;
    let in_a_body = |at: Span| {
        let bodies = f.clauses.iter().map(|c| ast.span(c.body));
        bodies
            .into_iter()
            .any(|b| b.start <= at.start && at.end <= b.end)
    };
    (0..ast.len() as u32).any(|n| {
        let (Tm::Head(head) | Tm::OpApp { op: head, .. }) = ast.get(TmRef(n)) else {
            return false;
        };
        let (Head::Sibling(tok) | Head::Where(tok)) = head else {
            return false;
        };
        by_name.contains_key(tok) && in_a_body(ast.span(TmRef(n))) && !heads.contains(&n)
    })
}

/// The functions of one text in groups.
pub fn groups(prog: &Program, functions: &[Function]) -> Vec<Group> {
    groups_read(prog, functions, true)
}

/// The same with nothing made of the index equations, to see what rests on them.
pub fn groups_as_written(prog: &Program, functions: &[Function]) -> Vec<Group> {
    groups_read(prog, functions, false)
}

fn groups_read(prog: &Program, functions: &[Function], refined: bool) -> Vec<Group> {
    let by_name: BTreeMap<TokIx, FunctionId> = (functions.iter().enumerate())
        .map(|(k, f)| (f.name, FunctionId(k)))
        .collect();
    let by_global: BTreeMap<GlobalId, FunctionId> = (functions.iter().enumerate())
        .filter_map(|(k, f)| Some((*f.home.text.declared.get(&f.name)?, FunctionId(k))))
        .collect();
    // (until the groups are made, a call's `from` is an index into all the text's points)
    let (mut all_points, mut all_calls) = (Vec::new(), Vec::new());
    let signature = |f: &Function| told_apart(&telescope(&f.home, f.ty).0);
    let apart: Vec<BTreeSet<Slot>> = functions.iter().map(signature).collect();
    for (k, f) in functions.iter().enumerate() {
        points(prog, FunctionId(k), f, &apart[k], refined, &mut all_points);
    }
    let mut heads: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); functions.len()];
    for (from, point) in all_points.iter().enumerate() {
        let from = PointId(from);
        let mut walk = Walk {
            prog,
            home: &point.function.of(functions).home,
            functions: &by_name,
            list: functions,
            by_global: &by_global,
            apart: &apart,
            point,
            from,
            env: point.env.clone(),
            free: Sym::Arbitrary,
            calls: Vec::new(),
            heads: BTreeSet::new(),
        };
        point.roots.iter().for_each(|t| walk.visit(*t));
        all_calls.extend(walk.calls);
        heads[point.function.0].extend(walk.heads);
        // (of the arguments after the one matched, an unwritten call says nothing)
        all_calls.extend(point.unwritten.iter().map(|h| {
            let at_the_field = Sym::Var {
                place: h.field,
                rel: Rel::Is,
            };
            let kept = h.kept.iter().flatten();
            let mut args: BTreeMap<Slot, Sym> = kept
                .map(|(slot, place)| (slot.clone(), point.as_term(*place)))
                .collect();
            args.insert(h.slot.clone(), at_the_field);
            Call {
                from,
                to: point.function,
                args,
                unread: h.kept.is_none().then_some(Why::HypothesisAtAnIndexedType),
                written: None,
                of_a_helper: false,
            }
        }));
    }
    // which group each function is in: the least function it is joined to by calls
    let mut leader: Vec<FunctionId> = (0..functions.len()).map(FunctionId).collect();
    fn find(leader: &mut [FunctionId], f: FunctionId) -> FunctionId {
        if leader[f.0] != f {
            leader[f.0] = find(leader, leader[f.0]);
        }
        leader[f.0]
    }
    for call in &all_calls {
        let a = find(&mut leader, all_points[call.from.0].function);
        let b = find(&mut leader, call.to);
        leader[a.max(b).0] = a.min(b);
    }
    let mut groups: BTreeMap<FunctionId, Group> = BTreeMap::new();
    for f in (0..functions.len()).map(FunctionId) {
        let group = groups.entry(find(&mut leader, f)).or_insert_with(|| Group {
            functions: Vec::new(),
            points: Vec::new(),
            calls: Vec::new(),
            overlooked: Vec::new(),
        });
        group.functions.push(f);
        if overlooked(f.of(functions), &by_name, &heads[f.0]) {
            group.overlooked.push(f);
        }
    }
    // where each point has gone: the group's leader, and the point's number there
    let mut moved = Vec::with_capacity(all_points.len());
    for point in all_points {
        let leader = find(&mut leader, point.function);
        let group = groups.get_mut(&leader).expect("entered above");
        moved.push((leader, PointId(group.points.len())));
        group.points.push(point);
    }
    for mut call in all_calls {
        let (leader, from) = moved[call.from.0];
        call.from = from;
        groups
            .get_mut(&leader)
            .expect("entered above")
            .calls
            .push(call);
    }
    groups.into_values().collect()
}

/// The strongly connected components of the graph on `0..nodes` with these edges (Tarjan): for each
/// node the number of its component.
fn components(nodes: usize, edges: &BTreeSet<(usize, usize)>) -> Vec<usize> {
    struct State<'e> {
        edges: &'e BTreeSet<(usize, usize)>,
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        component: Vec<usize>,
        next: usize,
        found: usize,
    }
    fn visit(s: &mut State<'_>, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        let edges = s.edges;
        for &(_, w) in edges.range((v, 0)..=(v, usize::MAX)) {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(index) if s.on_stack[w] => s.low[v] = s.low[v].min(index),
                Some(_) => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            while let Some(w) = s.stack.pop() {
                s.on_stack[w] = false;
                s.component[w] = s.found;
                if w == v {
                    break;
                }
            }
            s.found += 1;
        }
    }
    let mut s = State {
        edges,
        index: vec![None; nodes],
        low: vec![0; nodes],
        stack: Vec::new(),
        on_stack: vec![false; nodes],
        component: vec![0; nodes],
        next: 0,
        found: 0,
    };
    for v in 0..nodes {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.component
}

impl std::ops::Index<PointId> for Group {
    type Output = Point;
    fn index(&self, point: PointId) -> &Point {
        &self.points[point.0]
    }
}

/// A strongly connected component of a group's points.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Component(usize);

impl Group {
    /// The points of function `f`.
    fn points_of(&self, f: FunctionId) -> impl Iterator<Item = PointId> + '_ {
        let all = (0..self.points.len()).map(PointId);
        all.filter(move |p| self[*p].function == f)
    }

    /// The graph of `call` entering the point `to`; `None` if its arguments cannot match that point's
    /// patterns.
    fn graph(&self, call: &Call, to: PointId) -> Option<Graph> {
        let (caller, callee) = (&self[call.from], &self[to]);
        let (rows, columns) = (caller.places.len(), callee.places.len());
        let mut graph = Graph {
            from: call.from,
            to,
            arcs: vec![Arc::Nothing; rows * columns],
            rows,
            columns,
        };
        let matches = callee.args.iter().all(|(slot, place)| {
            let arg = call.args.get(slot).unwrap_or(&Sym::Arbitrary);
            lay(caller, callee, At::Term(arg), *place, &mut graph)
        });
        matches.then_some(graph)
    }

    /// The verdict on each function of the group, were its calls `calls` ([`Group::calls`], or those
    /// with one of them altered). `functions` is the text's list, for the words of a loop.
    pub fn decide(&self, functions: &[Function], calls: &[Call]) -> BTreeMap<FunctionId, Verdict> {
        // one graph per call and point that the call may enter
        let mut graphs: Vec<(&Call, Graph)> = Vec::new();
        for call in calls {
            let entered = self.points_of(call.to);
            graphs.extend(entered.filter_map(|q| Some((call, self.graph(call, q)?))));
        }
        let edges = graphs.iter().map(|(_, g)| (g.from.0, g.to.0)).collect();
        let numbered = components(self.points.len(), &edges);
        let component = |p: PointId| Component(numbered[p.0]);
        // a way round stays inside one component, so each is closed on its own
        let mut inside: BTreeMap<Component, Vec<&(&Call, Graph)>> = BTreeMap::new();
        for graph in &graphs {
            let (from, to) = (component(graph.1.from), component(graph.1.to));
            if from == to {
                inside.entry(from).or_default().push(graph);
            }
        }
        let mut found: BTreeMap<Component, Verdict> = BTreeMap::new();
        for (c, members) in inside {
            let pick =
                |of: &[&(&Call, Graph)]| of.iter().map(|(_, g)| g.clone()).collect::<Vec<_>>();
            // (An argument left out stands for any value at all. But antt decides an implicit one by typing the call as an ordinary
            // application, matches §11.2, §11.8. So where the point entered matches on it, and typing can decide it,
            // antt knows more.)
            let left_out = |call: &Call, entered: &Point| {
                let matched = |(slot, place): (&Slot, &PlaceId)| {
                    !call.args.contains_key(slot)
                        && !matches!(entered[*place].shape, Shape::Any)
                        && typing_may_decide(call.to.of(functions), slot, call)
                };
                (call.written.is_some() && entered.args.iter().any(matched))
                    .then_some(Why::ImplicitLeftOut)
            };
            let not_read = |(call, g): &&(&Call, Graph)| {
                (call.unread)
                    .or(left_out(call, &self[g.to]))
                    .or(self[g.from].not_read)
                    .or(self[g.to].not_read)
                    .or(self[g.from].indices_not_read())
            };
            let verdict = match close(&pick(&members)) {
                Closed::Descends => Verdict::Descends,
                Closed::TooMany => Verdict::Undecided(Why::TooManyGraphs),
                // Is it for want of reading? The same without the calls not read whole.
                Closed::Loops(_) => {
                    let read: Vec<&(&Call, Graph)> = (members.iter().copied())
                        .filter(|m| not_read(m).is_none())
                        .collect();
                    match close(&pick(&read)) {
                        Closed::Loops(way) => {
                            let way: Vec<&(&Call, Graph)> =
                                way.into_iter().map(|k| read[k]).collect();
                            Verdict::Loops(self.in_words(functions, &way))
                        }
                        Closed::TooMany => Verdict::Undecided(Why::TooManyGraphs),
                        Closed::Descends => {
                            let why = members.iter().filter_map(not_read).min();
                            Verdict::Undecided(why.expect("some graph was left out"))
                        }
                    }
                }
            };
            found.insert(c, verdict);
        }
        // a function's verdict is the worst of its points'
        let rank = |v: &Verdict| match v {
            Verdict::Loops(_) => 0,
            Verdict::Undecided(_) => 1,
            Verdict::Descends => 2,
            Verdict::NoCalls => 3,
        };
        // A hypothesis named in a clause stands for a call that this reading does not follow, and a way
        // round may lead through it: then nothing in the group is said to descend.
        let unfollowed = self.points.iter().any(|p| p.names_a_hypothesis);
        let mut verdicts = BTreeMap::new();
        for &f in &self.functions {
            let makes = |c: &Call| self[c.from].function == f && !c.of_a_helper;
            let calls_none = !calls.iter().any(makes);
            let mut all = vec![if calls_none {
                Verdict::NoCalls
            } else {
                Verdict::Descends
            }];
            for p in self.points_of(f) {
                all.extend(found.get(&component(p)).cloned());
                if self[p].names_a_hypothesis || (unfollowed && !calls_none) {
                    all.push(Verdict::Undecided(Why::NamesAHypothesis));
                }
            }
            verdicts.insert(f, all.into_iter().min_by_key(rank).expect("it has one"));
        }
        verdicts
    }

    /// A way round, for a person to follow in the text.
    fn in_words(&self, functions: &[Function], way: &[&(&Call, Graph)]) -> String {
        let clause = |p: PointId| {
            let point = &self[p];
            format!(
                "clause {} of {}",
                point.clause,
                point.function.of(functions).spelled()
            )
        };
        let mut words = clause(way[0].1.from);
        for (call, g) in way {
            let text = &self[g.from].function.of(functions).home.text;
            let how = match &call.written {
                Some(at) => {
                    let line = text.src[..at.start as usize].lines().count().max(1);
                    format!("by the call in line {line}")
                }
                None => "by a hypothesis of its elim [ … ]".to_string(),
            };
            words.push_str(&format!(" enters {} {how};", clause(g.to)));
        }
        words.push_str(" and no place of the patterns is strictly smaller all the way round");
        words
    }
}

// ------------------------------------------------------------------------------ mutants

/// A call of a group with its arguments altered, to see whether the reading notices.
pub struct Mutant {
    pub call: CallId,
    pub kind: MutantKind,
    pub args: BTreeMap<Slot, Sym>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum MutantKind {
    /// an argument in which something gets smaller is replaced by the calling clause's own pattern
    OwnPattern,
    /// every such argument is
    OwnPatterns,
    /// two explicit arguments change places, in one of which something gets smaller
    Exchanged,
}

impl MutantKind {
    pub fn words(self) -> &'static str {
        match self {
            MutantKind::OwnPattern => {
                "one argument in which something gets smaller replaced by the clause's own pattern"
            }
            MutantKind::OwnPatterns => "every such argument replaced",
            MutantKind::Exchanged => "such an argument exchanged with another",
        }
    }
}

impl Group {
    /// Whether `call`, of the calling function itself, makes something at or beneath argument `slot`
    /// strictly smaller than something at or beneath the caller's same argument.
    fn gets_smaller_at(&self, call: &Call, slot: &Slot) -> bool {
        let top = |point: &Point, place: PlaceId| {
            std::iter::successors(Some(place), |p| point[*p].parent.map(|(above, _)| above)).last()
        };
        let caller = &self[call.from];
        self.points_of(call.to).any(|q| {
            let (Some(graph), callee) = (self.graph(call, q), &self[q]) else {
                return false;
            };
            let under = |point: &Point, place: &PlaceId| {
                top(point, *place) == point.args.get(slot).copied()
            };
            caller.place_ids().filter(|a| under(caller, a)).any(|a| {
                (callee.place_ids().filter(|b| under(callee, b)))
                    .any(|b| graph.arcs[a.0 * graph.columns + b.0] == Arc::Below)
            })
        })
    }

    /// The mutants of the group's written calls.
    pub fn mutants(&self) -> Vec<Mutant> {
        let mut all = Vec::new();
        for (k, call) in self.calls.iter().enumerate() {
            if call.written.is_none() || call.of_a_helper {
                continue;
            }
            let (k, caller) = (CallId(k), &self[call.from]);
            let own = (caller.args.iter()).filter(|_| call.to == caller.function);
            let mut every = call.args.clone();
            for (slot, place) in own.filter(|(slot, _)| self.gets_smaller_at(call, slot)) {
                let mut args = call.args.clone();
                let whole = caller.as_term(*place);
                args.insert(slot.clone(), whole.clone());
                every.insert(slot.clone(), whole);
                all.push(Mutant {
                    call: k,
                    kind: MutantKind::OwnPattern,
                    args,
                });
            }
            if every != call.args {
                all.push(Mutant {
                    call: k,
                    kind: MutantKind::OwnPatterns,
                    args: every,
                });
            }
            let explicit: Vec<&Slot> = call
                .args
                .keys()
                .filter(|s| matches!(s, Slot::Explicit(_)))
                .collect();
            for (i, a) in explicit.iter().enumerate() {
                for b in &explicit[i + 1..] {
                    // (exchanging two arguments in which nothing gets smaller changes nothing)
                    let bears = self.gets_smaller_at(call, a) || self.gets_smaller_at(call, b);
                    if !bears || call.args[*a] == call.args[*b] {
                        continue;
                    }
                    let mut args = call.args.clone();
                    args.insert((*a).clone(), call.args[*b].clone());
                    args.insert((*b).clone(), call.args[*a].clone());
                    all.push(Mutant {
                        call: k,
                        kind: MutantKind::Exchanged,
                        args,
                    });
                }
            }
        }
        all
    }

    /// [`Group::calls`] with `mutant` in the place of its call.
    pub fn calls_with(&self, mutant: &Mutant) -> Vec<Call> {
        let mut calls = self.calls.clone();
        calls[mutant.call.0].unread = mutant.args.values().find_map(Sym::unread);
        calls[mutant.call.0].args = mutant.args.clone();
        calls
    }

    /// The function that makes `call`.
    pub fn caller_of(&self, call: CallId) -> FunctionId {
        self[self.calls[call.0].from].function
    }

    /// The line in which `call` is written.
    pub fn line_of(&self, functions: &[Function], call: CallId) -> usize {
        let text = &self.caller_of(call).of(functions).home.text;
        let at = self.calls[call.0].written.map_or(0, |at| at.start as usize);
        text.src[..at].lines().count().max(1)
    }
}
