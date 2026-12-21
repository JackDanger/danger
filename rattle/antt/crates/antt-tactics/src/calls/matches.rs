// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function's own match waits. The function is run on variables, and again at each constructor that its match meets.
//! What that leaves is kept, and serves all calls of the function with as many arguments.

use super::{Made, Reading};
use crate::Tc;
use crate::matcher::Frame;
use antt_values::{ConId, DefId, Kind, Lenv, Map, Name, Tag, Val, View};
use std::ops::Range;

/// What is left of a function that is run on variables, with constructors put for those that its match has taken apart so far.
struct Left {
    /// the levels of the variables that are new here: arguments, or fields
    new: Range<u32>,
    /// what is taken apart next: a variable's level, and a path of fields in it; none, if what is left is no match of the function's own
    on: Option<(u32, Vec<Name>)>,
    /// the eliminator, and the frames over it; empty, if a projection or a path application is what waits
    frames: Vec<Val>,
    met: Met,
    /// what is left at each constructor, by its index in [`Matches::all`]
    next: Map<ConId, usize>,
    /// compiled code was run on the way
    compiled: bool,
}

/// The eliminators of the function's match that were met so far.
#[derive(Clone, Default)]
struct Met {
    /// their cases, as [`Tc::text_of_cases`] gives them
    cases: Vec<Val>,
    /// one of them takes a field apart
    a_field: bool,
    /// what they took apart, each with the constructor that was put for it
    patterns: Vec<(Val, Val)>,
    /// the function recurses through a memo
    memo: bool,
}

#[derive(Default)]
pub(super) struct Matches {
    /// by definition, levels and number of arguments: the index in `all` of what is left at variables
    first: Map<(DefId, Lenv, usize), usize>,
    all: Vec<Left>,
    /// a blank stands in something that is left
    open: bool,
}

impl Matches {
    /// A blank has been solved.
    pub fn forgets(&mut self) {
        if std::mem::take(&mut self.open) {
            self.first.clear();
        }
    }
}

impl Tc<'_, '_> {
    /// The call's entry in [`Matches::first`].
    fn left_of(&mut self, call: Val) -> usize {
        let parts = self.m.parts(call);
        let key = (
            self.def_called(call),
            Lenv::of(parts.get(0)),
            parts.len() - 1,
        );
        let first = self.ways.matches.first.get(&key).copied();
        first.unwrap_or_else(|| self.at_variables(key))
    }

    /// If the call's own match waits on an argument, on a part or a field of one, or lacks it: the number of calls on the way of what it waits on.
    pub(super) fn waits(&mut self, call: Val, how: Reading) -> Option<u64> {
        self.m.meter.probe();
        let (first, on) = (self.left_of(call), self.waited_on(call)?);
        if self.ways.matches.all[first].compiled {
            // (the compiled code is run, so that its cases get their names)
            let computed = false;
            self.calls_on_the_way(call, Reading { computed, ..how });
        }
        Some(self.calls_on_the_way(on, how))
    }

    /// The cases of the function's first match, as [`Tc::text_of_cases`] gives them. None: it has none at variables, or recurses through a memo.
    pub(crate) fn first_match(&mut self, call: Val) -> Option<Val> {
        let at = self.left_of(call);
        let left = &self.ways.matches.all[at];
        (left.met.cases.first().copied()).filter(|_| !left.met.memo && left.on.is_some())
    }

    /// A key for the cases of an eliminator, the same for all closures of one text.
    pub(crate) fn text_of_cases(&mut self, cases: Val) -> Val {
        let cases = self.m.open(cases);
        let cases = self.m.cases_as_written(cases);
        match self.m.kind(cases) {
            Kind::Cases => Val::nat(self.m.text_in(cases).0.into()),
            _ => cases,
        }
    }

    /// What the call's own match waits on, if it waits; `Val::NONE` if the call lacks that argument.
    fn waited_on(&mut self, call: Val) -> Option<Val> {
        let (mut at, args) = (self.left_of(call), self.m.parts(call).from(1));
        let mut given = Vec::from_iter(self.ways.matches.all[at].new.clone().zip(args.iter()));
        loop {
            let left = &self.ways.matches.all[at];
            let (x, mut fields) = left.on.clone()?;
            // (a projection waits on the record itself)
            fields.retain(|_| !left.frames.is_empty());
            let Some(&(_, mut on)) = given.iter().find(|it| it.0 == x) else {
                return Some(Val::NONE);
            };
            for label in fields {
                let record = self.m.force(on);
                on = self.m.proj(record, label);
            }
            let form = self.m.force(on);
            let Some((c, parts)) = self.m.as_con(form) else {
                return form.neutral().then_some(on);
            };
            let next = self.ways.matches.all[at].next.get(&c).copied();
            at = next.unwrap_or_else(|| self.at_a_constructor(at, c, parts.len()));
            given.extend(self.ways.matches.all[at].new.clone().zip(parts.iter()));
        }
    }

    /// A variable of this type; none, if it is a sort of proofs.
    fn any_of(&mut self, ty: Val) -> Option<Val> {
        let ty = self.m.open(ty);
        let (level, x) = self.rigid(ty);
        match self.m.view(ty) {
            View::ProofSort(_) => None,
            View::Interval | View::CofSort => Some(self.m.variable(level, ty).1),
            _ => Some(x),
        }
    }

    /// The same for the domain of `ty`, which becomes the codomain there. If `ty` is no Π, the variable has no type.
    fn any_argument(&mut self, ty: &mut Val) -> Option<Val> {
        let pi = Some(self.m.force(*ty)).filter(|it| it.tag() == Tag::Pi);
        let dom = pi.map_or(Val::NONE, |pi| self.m.pi_dom(pi));
        let x = self.any_of(dom)?;
        *ty = pi.map_or(Val::NONE, |pi| self.m.pi_cod(pi, x));
        Some(x)
    }

    /// A function that takes a proof of a face, given or still to come, is not run, and has no match of its own.
    fn at_variables(&mut self, key: (DefId, Lenv, usize)) -> usize {
        let (from, mut ty) = (self.next_rigid(), self.m.def_type(key.0, key.1));
        let args = (0..key.2).map(|_| self.any_argument(&mut ty));
        let mut args = args.collect::<Option<Vec<Val>>>();
        let (new, mut rest) = (from..self.next_rigid(), ty);
        while args.is_some() && self.m.force(rest).tag() == Tag::Pi {
            args = args.filter(|_| self.any_argument(&mut rest).is_some());
        }
        let left = args.map(|args| self.m.call_value(key.0, key.1, &args));
        let left = left.filter(|it| it.waits()).map(|it| self.unfolding(it));
        let at = self.what_is_left(left, ty, new, Met::default());
        self.ways.matches.first.insert(key, at);
        at
    }

    /// What is left when `c`, at `n` new variables, is put for what entry `at` takes apart.
    fn at_a_constructor(&mut self, at: usize, c: ConId, n: usize) -> usize {
        let left = &self.ways.matches.all[at];
        let (frames, mut met) = (left.frames.clone(), left.met.clone());
        let on = self.m.part(frames[0], 0);
        let of = self.m.type_of(on);
        let (of, from) = (self.m.force(of), self.next_rigid());
        let (typed, mut fields) = (self.builds(c, of), Vec::new());
        for k in 0..n {
            let ty = match typed {
                true => (self.m).entry_type(of, self.m.con_ref(c).at, k, |_, j| fields[j]),
                false => Val::NONE,
            };
            fields.push(self.rigid(ty).1);
        }
        let new = from..self.next_rigid();
        // (a match on an indexed family goes on by equations of indices, which variables do not decide: it is followed no further)
        let indexed = self.m.parts(frames[0]).len() > 2;
        let ty = self.m.type_of(frames[frames.len() - 1]);
        let left = (!indexed).then(|| {
            let pattern = self.m.con_value(c, &fields);
            met.patterns.push((on, pattern));
            frames.iter().fold(pattern, |v, &it| self.m.replay(it, v))
        });
        let next = self.what_is_left(left, ty, new, met);
        self.ways.matches.all[at].next.insert(c, next);
        next
    }

    fn what_is_left(&mut self, left: Option<Val>, ty: Val, new: Range<u32>, mut met: Met) -> usize {
        let mut ran = [false; 2];
        let left = left.and_then(|it| self.run_on_variables(it, ty, &mut ran));
        met.memo |= ran[1];
        self.ways.matches.open |= left.is_some_and(Val::meta);
        let stuck = left.filter(|it| it.stuck());
        let found = stuck.and_then(|it| self.taken_apart(it, &mut met));
        let (on, frames) = found.map_or((None, Vec::new()), |it| (Some(it.0), it.1));
        let next = Map::default();
        self.ways.matches.all.push(Left {
            new,
            on,
            frames,
            met,
            next,
            compiled: ran[0],
        });
        self.ways.matches.all.len() - 1
    }

    /// Computes through compiled code, and under the binders of arguments that are lacking, up to a head form or a call of the text.
    /// `ran`: [`Left::compiled`] and [`Met::memo`].
    fn run_on_variables(&mut self, mut v: Val, mut ty: Val, ran: &mut [bool; 2]) -> Option<Val> {
        loop {
            v = self.fold(v);
            if v.tag() == Tag::Lam {
                let x = self.any_argument(&mut ty)?;
                v = self.m.app(v, x);
            } else if let Some(d) = self.called(v)
                && !matches!(self.made(d), Made::Text | Made::Where)
            {
                *ran = [true, ran[1] || self.is_derived(d, |it| it.rec)];
                v = self.m.step(v);
            } else {
                return Some(v);
            }
        }
    }

    /// [`Left::on`] and [`Left::frames`], if `v` is the function's own match: an eliminator on a variable or on a field of one, or, before
    /// any eliminator, one projection or path application of a variable. It may be applied to what adds nothing to the variables.
    fn taken_apart(&mut self, v: Val, met: &mut Met) -> Option<((u32, Vec<Name>), Vec<Val>)> {
        let s = self.spine(v)?;
        let View::Var(x) = self.m.view(s.head) else {
            return None;
        };
        let label = |it: &Frame| {
            if let Frame::Proj(it) = *it {
                Some(it)
            } else {
                None
            }
        };
        let fields = Vec::from_iter(s.frames.iter().map_while(label));
        let (first, rest) = s.frames[fields.len().saturating_sub(1)..].split_first()?;
        let (first, rest) = match (first, rest) {
            (Frame::Proj(_), [elim @ Frame::Elim(_), rest @ ..]) => (elim, rest),
            other => other,
        };
        let matches = matches!(first, Frame::Elim(_));
        met.a_field |= matches && !fields.is_empty();
        (matches || fields.len() < 2).then_some(())?;
        let indexed = matches!(*first, Frame::Elim(it) if self.m.parts(it).len() > 2);
        let refl = |it: &Frame| matches!(*it, Frame::App(a) if { let a = self.m.open(a); self.is_refl(a) });
        // (the arguments up to the last `refl` are indices and their equations)
        let equations = rest.iter().rposition(refl).filter(|_| indexed);
        for &frame in &rest[equations.map_or(0, |k| k + 1)..] {
            let fits = match frame {
                Frame::App(a) => met.memo || self.is_no_more_than_a_variable(a, met),
                Frame::Proj(_) => matches,
                Frame::Elim(_) | Frame::ExtApp(_) => false,
            };
            fits.then_some(())?;
        }
        let elim = match *first {
            Frame::Elim(it) => it,
            Frame::App(_) => return None,
            _ => return met.cases.is_empty().then_some(((x, fields), Vec::new())),
        };
        let cases = self.text_of_cases(self.m.part(elim, 1));
        // (cases that were met before: a clause has fired, and this is the recursion that it left)
        (!met.cases.contains(&cases)).then_some(())?;
        met.cases.push(cases);
        let (mut frames, mut outer) = (Vec::new(), v);
        while outer != elim {
            frames.push(outer);
            outer = self.m.below(outer);
        }
        frames.push(elim);
        frames.reverse();
        Some(((x, fields), frames))
    }

    /// A variable, a field of one once a field has been taken apart, what the patterns so far make of a variable, or `refl`.
    fn is_no_more_than_a_variable(&mut self, whole: Val, met: &Met) -> bool {
        let whole = self.m.open(whole);
        let mut a = whole;
        while self.m.kind_of(a) == Some(Kind::Proj) {
            a = self.m.below(a);
        }
        match self.m.view(a) {
            View::Var(_) | View::Dim(_) | View::CofVar(_) => met.a_field || a == whole,
            _ => self.is_refl(a) || met.patterns.iter().any(|it| self.is_put_for(a, it.0, met)),
        }
    }

    /// `v` is what the patterns so far make of `x`.
    fn is_put_for(&mut self, v: Val, x: Val, met: &Met) -> bool {
        self.m.meter.probe();
        let v = self.m.open(v);
        let Some(&(_, pattern)) = met.patterns.iter().find(|it| it.0 == x) else {
            return v == x;
        };
        let both = self.m.as_con(v).zip(self.m.as_con(pattern));
        v == x
            || both.is_some_and(|((c, parts), (d, its))| {
                c == d && (parts.iter().zip(its.iter())).all(|(a, y)| self.is_put_for(a, y, met))
            })
    }
}
