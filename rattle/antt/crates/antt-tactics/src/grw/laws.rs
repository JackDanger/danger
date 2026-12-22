// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The list of `grw`: what each entry states, and what it is by the shape of that.

use crate::added::*;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Is};
use crate::matcher::{Frame, Key, Spine, Var, Vars};
use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::finding::Kind as Refusal;
use antt_tree::syntax::TmId;
use antt_values::{Cx, DefId, Name, Val, View};

/// What tells one relation from another.
#[derive(Clone, Copy, PartialEq)]
pub enum Former {
    Declared([u32; 3]),
    Defined(DefId),
    Bound(u32),
    /// a field, of whatever record
    Field(Name),
}

/// A type that applies a relation to two sides.
#[derive(Clone)]
pub struct Stated {
    pub whole: Val,
    pub former: Former,
    /// of a field, what the record comes from, if that has a name
    pub head: Option<Former>,
    /// what carries the relation's levels, if it has any
    carrier: Option<Val>,
    /// what stands before the sides: the arguments, or the field itself
    before: Vec<Val>,
    pub sides: [Val; 2],
    /// the variable of a pattern whose field the relation is
    field_of: Option<Key>,
}

impl Stated {
    pub fn is_like(&self, other: &Stated) -> bool {
        (self.former, self.before.len()) == (other.former, other.before.len())
    }

    /// The relation as a function of its sides.
    pub fn relation(&self, tc: &mut Tc, cx: Cx) -> Option<Val> {
        let Former::Declared(_) = self.former else {
            let spine = tc.spine(self.whole)?;
            return Some(tc.cut(&spine, spine.frames.len() - 2));
        };
        let former = tc.m.constant_node(self.whole);
        let former = tc.m.eval_in(cx.env, former);
        Some(tc.m.apps(former, self.before.iter().copied()))
    }

    /// What stands before the sides of the two, pair by pair; levels as their universes.
    pub fn beside(&self, tc: &mut Tc, other: &Stated) -> Vec<(Val, Val)> {
        let levels = [self, other].map(|it| it.carrier.map(|it| tc.m.levels_at(it)));
        let [mine, its] = levels.map(|it| it.map_or(&[][..], |it| tc.m.terms.levels(it)));
        let universes = |(&p, &l)| (tc.m.universe_at(p), tc.m.universe_at(l));
        let args = self
            .before
            .iter()
            .copied()
            .zip(other.before.iter().copied());
        mine.iter().zip(its).map(universes).chain(args).collect()
    }
}

/// The relations in which a listed transitivity ends.
#[derive(Default)]
pub struct Relations(Vec<Former>);

fn is_a_where_call(tc: &mut Tc, v: Val) -> bool {
    let called = (v.waits() && !tc.locals.is_empty()).then(|| tc.called(v));
    let at = called
        .flatten()
        .and_then(|d| tc.locals.iter().position(|&it| it == d));
    at.is_some_and(|k| tc.local_rows[k].of.is_some())
}

/// The statement that a folded type is, as it stands.
fn stated(tc: &mut Tc, whole: Val) -> Option<Stated> {
    if let Some((carrier, args, [kind, item, sort])) = tc.constant(whole) {
        // (a data type or a record type)
        let n = args
            .len()
            .checked_sub(2)
            .filter(|_| kind == 0 || kind == 2)?;
        return Some(Stated {
            whole,
            former: Former::Declared([kind, item, sort]),
            head: None,
            carrier: Some(carrier),
            before: args.to(n).to_vec(),
            sides: [args.get(n), args.get(n + 1)],
            field_of: None,
        });
    }
    let spine = tc.spine(whole)?;
    let &[ref front @ .., Frame::App(left), Frame::App(right)] = &spine.frames[..] else {
        return None;
    };
    let own = tc.key_of(spine.head);
    let (named, carrier) = match tc.m.view(spine.head) {
        View::Call(d, ..) | View::Rigid(d, ..) => (Some(Former::Defined(d)), Some(spine.head)),
        View::Var(l) if own.is_none() => (Some(Former::Bound(l)), None),
        _ => (None, None),
    };
    let (former, head, carrier, before) =
        match front.iter().rfind(|it| !matches!(it, Frame::App(_))) {
            None => (
                named?,
                None,
                carrier,
                spine.arguments().take(front.len()).collect(),
            ),
            Some(&Frame::Proj(label)) => {
                let field = tc.cut(&spine, front.len());
                (Former::Field(label), named, None, vec![field])
            }
            Some(_) => return None,
        };
    Some(Stated {
        whole,
        former,
        head,
        carrier,
        before,
        sides: [left, right],
        field_of: own.filter(|_| matches!(front[..], [Frame::Proj(_), ..])),
    })
}

/// Folded, with the calls of `where` functions at its head opened.
fn as_written(tc: &mut Tc, ty: Val) -> Val {
    let mut v = tc.fold(ty);
    while is_a_where_call(tc, v) {
        v = tc.unfolding(v);
    }
    v
}

/// Goes through the unfoldings of a type until `each` has an answer.
fn unfoldings<T>(
    tc: &mut Tc,
    ty: Val,
    mut each: impl FnMut(Option<Stated>) -> Option<T>,
) -> Option<T> {
    let mut v = as_written(tc, ty);
    loop {
        if let found @ Some(_) = each(stated(tc, v)) {
            return found;
        }
        v.waits().then_some(())?;
        let next = tc.unfolding(v);
        v = as_written(tc, next);
    }
}

/// The name, the domain and the head form of a function type.
pub fn binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
    let (dom, pi) = tc.term_pi(ty)?;
    Some((tc.m.terms.binder(tc.m.text_in(pi)), dom, pi))
}

/// The same of a type that is written as one.
pub fn written_binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
    let ty = as_written(tc, ty);
    binder(tc, Some(ty).filter(|it| !it.waits())?)
}

/// The statements among the unfoldings of a type.
pub fn stages(tc: &mut Tc, ty: Val) -> Vec<Stated> {
    let mut all = Vec::new();
    unfoldings(tc, ty, |it| {
        all.extend(it);
        None::<()>
    });
    all
}

impl Relations {
    /// The type at the first unfolding that shows a listed relation; else as it is written.
    pub fn read(&self, tc: &mut Tc, ty: Val) -> Option<Stated> {
        let mut written = None;
        let listed = unfoldings(tc, ty, |it| match it {
            Some(it) if self.0.contains(&it.former) => Some(Some(it)),
            it if self.0.is_empty() => Some(it),
            it => {
                written.get_or_insert(it);
                None
            }
        });
        listed.or(written).flatten()
    }

    fn shows_in(&self, tc: &mut Tc, ty: Val) -> bool {
        let listed = |it: Option<Stated>| it.filter(|it| self.0.contains(&it.former));
        !self.0.is_empty() && unfoldings(tc, ty, listed).is_some()
    }
}

/// A premise whose sides are two arguments of its entry, under so many binders of its own.
#[derive(Clone, Copy)]
pub struct Link {
    pub premise: usize,
    pub ends: [usize; 2],
    pub under: u32,
}

impl Link {
    /// The end on this side, then the other.
    pub fn ends_from(&self, right: bool) -> [usize; 2] {
        [right, !right].map(|it| self.ends[usize::from(it)])
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Reflexivity,
    /// the arguments that are its sides, the one between them, and the premises on the left and on the right
    Transitivity {
        sides: [usize; 2],
        middle: usize,
        premises: [usize; 2],
    },
    Congruence,
    Rule,
}

/// An entry's type, with a variable for each argument.
pub struct Telescope {
    pub lemma: Lemma,
    pub function: Function,
    pub vars: Vec<Var>,
    pub names: Vec<Name>,
    /// of each argument, whether the text after it names it
    named: Vec<bool>,
    /// what is left of the type before each argument, and after the last
    rests: Vec<Val>,
    /// of each argument, whether nothing after it depends on it
    premise: Vec<bool>,
}

/// An entry and its statement; `vars` ends where the statement begins.
pub struct Law {
    /// with its mark
    pub text: TmId,
    pub at: Place,
    pub back: bool,
    of: Telescope,
    /// the text names a premise, in a place that computes away
    pub names_a_premise: bool,
    pub end: Stated,
    pub links: Vec<Link>,
    pub kind: Kind,
}

impl std::ops::Deref for Law {
    type Target = Telescope;
    fn deref(&self) -> &Telescope {
        &self.of
    }
}

impl Law {
    /// Its relation is a field of an argument in `⦃ ⦄`.
    pub fn is_of_its_instance(&self) -> bool {
        let of = (self.vars.iter()).position(|it| self.end.field_of == Some(it.key));
        of.is_some_and(|k| self.is_an_instance(k))
    }
}

fn variable(tc: &mut Tc, ty: Val) -> (Var, Val) {
    let (level, x) = tc.rigid(ty);
    let key = Key::Rigid(level);
    (Var { key, own: 0, ty }, x)
}

/// The argument at the head of the value, and what is done to it.
fn headed_by(tc: &mut Tc, vars: &[Var], v: Val) -> Option<(usize, Spine)> {
    let v = tc.fold(v);
    let spine = tc.spine(v).filter(|_| !v.waits())?;
    let key = tc.key_of(spine.head)?;
    Some((vars.iter().position(|it| it.key == key)?, spine))
}

/// The number of the argument `x`, if the value is `x` at `bound` and no more.
fn argument(tc: &mut Tc, vars: &[Var], v: Val, bound: &[Val]) -> Option<usize> {
    let (k, spine) = headed_by(tc, vars, v)?;
    let mut pairs = spine.frames.iter().zip(bound);
    let applied =
        |(frame, &x): (&Frame, &Val)| matches!(*frame, Frame::App(it) if tc.fold(it) == x);
    (spine.frames.len() == bound.len() && pairs.all(applied)).then_some(k)
}

impl Telescope {
    pub fn pattern(&self) -> Vars<'_> {
        Vars::new(&self.vars, &self.function.levels, true)
    }

    pub fn is_an_instance(&self, k: usize) -> bool {
        self.function.in_brackets.get(k) == Some(&true)
    }

    /// It is a premise that no look-up fills.
    pub fn is_proved(&self, k: usize) -> bool {
        self.premise[k] && !self.is_an_instance(k)
    }

    /// It has no argument and no level.
    pub fn is_closed(&self) -> bool {
        self.vars.is_empty() && self.function.levels.is_empty()
    }

    fn of(tc: &mut Tc, lemma: Lemma, function: Function) -> Telescope {
        let (mut vars, mut names, mut named) = (Vec::new(), Vec::new(), Vec::new());
        let mut rests = vec![function.ty];
        while let Some((name, dom, pi)) = binder(tc, rests[vars.len()]) {
            let (var, x) = variable(tc, dom);
            names.push(name);
            named.push(tc.mentions_its_variable(pi));
            rests.push(tc.m.pi_cod(pi, x));
            vars.push(var);
        }
        let premise = match vars.is_empty() {
            true => Vec::new(),
            false => tc.premises_of(&lemma, function.ty, &[]),
        };
        Telescope {
            lemma,
            function,
            vars,
            names,
            named,
            rests,
            premise,
        }
    }

    fn links(&self, tc: &mut Tc, relations: &Relations, n: usize) -> Vec<Link> {
        let link = |premise: usize| {
            let (mut ty, mut bound) = (self.vars[premise].ty, Vec::new());
            while let Some((_, dom, pi)) = written_binder(tc, ty) {
                bound.push(variable(tc, dom).1);
                ty = tc.m.pi_cod(pi, bound[bound.len() - 1]);
            }
            let [a, b] = relations.read(tc, ty)?.sides;
            let vars = &self.vars[..premise];
            let ends = [
                argument(tc, vars, a, &bound)?,
                argument(tc, vars, b, &bound)?,
            ];
            let under = bound.len() as u32;
            (ends[0] != ends[1]).then_some(Link {
                premise,
                ends,
                under,
            })
        };
        let proved = (0..n).filter(|&k| self.is_proved(k));
        proved.filter_map(link).collect()
    }

    /// Of an entry that ends after `n` arguments and has these two for its sides.
    fn chain(
        &self,
        tc: &mut Tc,
        relations: &Relations,
        n: usize,
        sides: [usize; 2],
    ) -> Option<Kind> {
        let links = self.links(tc, relations, n);
        let mut from_the_left = links.iter().filter(|it| it.ends[0] == sides[0]);
        from_the_left.find_map(|first| {
            let middle = first.ends[1];
            let second = links.iter().find(|it| it.ends == [middle, sides[1]])?;
            Some(Kind::Transitivity {
                sides,
                middle,
                premises: [first.premise, second.premise],
            })
        })
    }

    /// What it is if it ends so after `n` arguments. `Err`: why it is nothing.
    fn kind(
        &self,
        tc: &mut Tc,
        relations: &Relations,
        (n, end): (usize, &Stated),
    ) -> Result<(Kind, Vec<Link>), &'static str> {
        let vars = &self.vars[..n];
        let kind = match end.sides.map(|it| argument(tc, vars, it, &[])) {
            [Some(a), Some(b)] if a == b => Kind::Reflexivity,
            [Some(a), Some(b)] => (self.chain(tc, relations, n, [a, b])).ok_or("FitsEverything")?,
            [None, None] => Kind::Congruence,
            _ => Kind::Rule,
        };
        let links = match kind {
            Kind::Congruence => self.links(tc, relations, n),
            _ => return Ok((kind, Vec::new())),
        };
        let applied = |&side: &Val| {
            let spine = headed_by(tc, vars, side);
            spine.is_some_and(|it| !matches!(it.1.frames[0], Frame::Proj(_)))
        };
        match links.is_empty() {
            true => Ok((Kind::Rule, links)),
            false if end.sides.iter().any(applied) => Err("CarriesAProofUnderItsOwnArgument"),
            false => Ok((kind, links)),
        }
    }

    /// If it is a transitivity as it is written: the relations in which it ends, and whether it ends before binders that these unfold to.
    fn ends_a_chain(&self, tc: &mut Tc) -> Option<(Vec<Former>, bool)> {
        let (none, all) = (Relations::default(), self.vars.len());
        [all].into_iter().chain(0..all).find_map(|n| {
            let rest = self.rests[n];
            let [a, b] = none.read(tc, rest)?.sides;
            let [a, b] = [a, b].map(|it| argument(tc, &self.vars[..n], it, &[]));
            self.chain(tc, &none, n, [a?, b?]).filter(|_| a != b)?;
            Some((
                stages(tc, rest).iter().map(|it| it.former).collect(),
                n < all,
            ))
        })
    }
}

fn unusable(code: &'static str, entry: &Entry) -> Box<No> {
    No::new(Refusal::TacticRefused, Class::EntryUnusable, code, entry.at)
        .with("entry", quoted(entry.whole))
}

fn function(tc: &mut Tc, entry: &Entry) -> Res<(Lemma, Function)> {
    let read = match &entry.is {
        Is::Name(heads) => {
            let named = heads.first().and_then(|head| {
                let d = tc.definition(head)?.0;
                Some((Lemma::Def(head.clone(), d), tc.named_function(head)?))
            });
            let kind = Refusal::DependsOnUnadmitted;
            return named.ok_or_else(|| No::new(kind, Class::EntryUnusable, "", entry.at));
        }
        Is::Where(read, _) | Is::Term(read) => read,
    };
    let function = tc.function(read);
    if !tc.is_a_rule(read, &function) || read.blanks.is_empty() && !tc.m.infers(read.term) {
        return Err(unusable("grw-entry-has-no-inferred-type", entry));
    }
    tc.goes_to_the_kernel(entry.text, &function);
    Ok((Lemma::Term(function.term), function))
}

/// The entries in the list's order, and the relations by which they were read.
pub fn read(tc: &mut Tc, list: &[Entry]) -> Res<(Vec<Law>, Relations)> {
    let functions = Res::<Vec<_>>::from_iter(list.iter().map(|it| function(tc, it)))?;
    let open = |(lemma, function)| Telescope::of(tc, lemma, function);
    let opened = Vec::from_iter(functions.into_iter().map(open));
    let (mut relations, mut unfold_to_functions) = (Relations::default(), Relations::default());
    for (formers, short) in opened.iter().filter_map(|it| it.ends_a_chain(tc)) {
        (unfold_to_functions.0).extend(formers.iter().filter(|_| short));
        relations.0.extend(formers);
    }
    let law = |(entry, mut of): (&Entry, Telescope)| {
        let goes_on = |&n: &usize| !unfold_to_functions.shows_in(tc, of.rests[n]);
        let n = (0..of.vars.len()).take_while(goes_on).count();
        let no_kind = |why| unusable("grw-entry-is-of-no-kind", entry).with("why", Part::Word(why));
        let end = relations.read(tc, of.rests[n]);
        let end = end.ok_or_else(|| no_kind("EndsInNoRelation"))?;
        let (kind, links) = of.kind(tc, &relations, (n, &end)).map_err(no_kind)?;
        let marked = |is| Err(unusable("grw-mark-on-no-rule", entry).with("is", Part::Word(is)));
        match kind {
            Kind::Reflexivity if entry.back => return marked("Reflexivity"),
            Kind::Transitivity { .. } if entry.back => return marked("Transitivity"),
            Kind::Congruence if entry.back => return marked("Congruence"),
            _ => of.vars.truncate(n),
        }
        Ok(Law {
            text: entry.whole,
            at: entry.at,
            back: entry.back,
            names_a_premise: (0..n).any(|k| of.premise[k] && of.named[k]),
            of,
            end,
            links,
            kind,
        })
    };
    let laws = Res::from_iter(list.iter().zip(opened).map(law))?;
    Ok((laws, relations))
}
