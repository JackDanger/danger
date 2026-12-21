// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `let`s of a context that a reading writes by their variables.

use super::calls::Asked;
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding};
use super::simplified::{STATEMENT_STEPS, words};
use crate::hash::Map;
use antt_terms::syntax::{Ix, Name, Tm, TmId};
use antt_text::readback::Stands;
use antt_values::{Kind, Scope, Tag, Val, View};
use std::cell::RefCell;

/// About a line.
const LONG_VALUE: usize = 32;
const FIELDS_DEEP: usize = 3;
const MOST_PARTS: usize = 4096;

/// The level of a `let`, and the fields that lead to a part of its value.
type PartOfALet = (u32, Vec<Name>);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Listed {
    Value(Val),
    /// a digest of the spine that a `let`'s value is: what begins with it is written from the variable, `p.n` for `(f x).n`
    Spine(u64),
}

/// A mention of a `let` is the cell that it put into the environment, or what that came to. A value that is listed stands only where the variable could, at its type.
#[derive(Default)]
pub(crate) struct Lets {
    listed: Map<Listed, Vec<PartOfALet>>,
    by_level: Vec<Vec<Listed>>,
    spines: usize,
    fields_met: Vec<usize>,
    /// the cells that are named under no binder of the form, if at all
    at_the_root: Map<Val, bool>,
    /// of a value that can stand at several types, that of its variable
    types: Map<Val, Val>,
}

impl Lets {
    fn add(&mut self, key: Listed, part: PartOfALet) {
        let level = part.0 as usize;
        if self.by_level.len() <= level {
            self.by_level.resize_with(level + 1, Vec::new);
        }
        self.spines += usize::from(matches!(key, Listed::Spine(_)));
        self.by_level[level].push(key);
        self.listed.entry(key).or_default().push(part);
    }

    fn list(&mut self, v: Val, part: PartOfALet) {
        if v.tag() > Tag::Lit {
            self.add(Listed::Value(v), part);
        }
    }

    pub(super) fn list_at(&mut self, v: Val, ty: Option<Val>, part: PartOfALet) {
        ty.inspect(|&ty| _ = self.types.entry(v).or_insert(ty));
        self.list(v, part);
    }

    /// Drops the `let`s at this level and above.
    pub(crate) fn leave_from(&mut self, level: u32) {
        let from = self.by_level.len().min(level as usize);
        self.fields_met.truncate(level as usize);
        for key in self.by_level.drain(from..).flatten() {
            self.spines -= usize::from(matches!(key, Listed::Spine(_)));
            if let Some(parts) = self.listed.get_mut(&key) {
                parts.retain(|part| part.0 < level);
                if parts.is_empty() {
                    self.listed.remove(&key);
                }
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.listed.is_empty()
    }
}

/// The `let`s that one reading names: those of whose levels `fit` says yes.
#[derive(Clone, Copy)]
pub(crate) struct LetsHere<'a> {
    pub(crate) lets: &'a Lets,
    pub(crate) fit: &'a dyn Fn(u32) -> bool,
}

impl<'a> LetsHere<'a> {
    fn all(lets: &'a Lets) -> Self {
        LetsHere {
            lets,
            fit: &|_| true,
        }
    }

    /// A name goes before a projection, and an outer `let` before an inner one.
    fn under(&self, key: Listed) -> Option<&'a PartOfALet> {
        let fitting = (self.lets.listed.get(&key)?.iter()).filter(|part| (self.fit)(part.0));
        fitting.min_by_key(|(x, fields)| (fields.len(), *x))
    }
}

/// The variables whose mentions a reading leaves to its caller.
pub(crate) struct ByPlaces<'a> {
    pub(crate) levels: std::ops::Range<u32>,
    /// whether two types are one, each a graph over the given number of variables
    pub(crate) alike: &'a dyn Fn([TmId; 2], u32) -> bool,
    /// What is written for a mention, given the variable's level, the number of variables around the mention, and whether its place asks for the variable's own type. That is not found
    /// where the place tells no type, or the variable is applied, projected from or matched on.
    pub(crate) written: &'a dyn Fn(u32, u32, bool) -> TmId,
}

/// What a reading knows of its context's variables beyond their levels.
#[derive(Clone, Copy)]
pub(crate) enum Variables<'a> {
    OfLets(LetsHere<'a>),
    ByPlaces(&'a ByPlaces<'a>),
}

/// The written `let`s that a computed form may show by name.
pub(crate) struct LetsShown<'a> {
    lets: &'a Lets,
    /// for a line or a field, in which a `let` that computes to more than [`LONG_VALUE`] words keeps its name
    in_a_list: bool,
    /// Whether the name is shown. `None` while that value is read.
    named: RefCell<Map<PartOfALet, Option<bool>>>,
}

impl<'a> LetsShown<'a> {
    pub(crate) fn new(lets: &'a Lets, in_a_list: bool) -> Self {
        let named = Default::default();
        LetsShown {
            lets,
            in_a_list,
            named,
        }
    }
}

type Reads<'a, 'r, 'h> = dyn Fn(&mut Reader<'r, 'h>, Q, How<'_>) -> TmId + 'a;

impl<'r, 'h> Reader<'r, 'h> {
    /// One digest for each beginning of a spine. Values with one digest are taken for one.
    fn digests(&self, s: &Spine) -> Vec<u64> {
        use std::hash::{Hash, Hasher};
        let mut so_far = antt_terms::store::FixedHasher::default();
        match self.reference(s.head) {
            Some((d, lv)) => (d, lv.levels()).hash(&mut so_far),
            None => s.head.hash(&mut so_far),
        }
        let with = |frame: &Frame| {
            match *frame {
                Frame::App(x) => x.hash(&mut so_far),
                Frame::Proj(f) => (1u8, f).hash(&mut so_far),
                Frame::ExtApp(it) | Frame::Elim(it) => {
                    (2u8, self.m.aux(it), self.m.parts(it).from(1).to_vec()).hash(&mut so_far);
                }
            }
            so_far.finish()
        };
        s.frames.iter().map(with).collect()
    }

    /// The `let`s at these levels, each brought to a head form, with their parts.
    pub(crate) fn lets_at(&mut self, env: Scope, levels: &[u32]) -> Option<Lets> {
        let mut lets = Lets::default();
        for &level in levels {
            let v = self.m.at_level(env, level);
            let early = self.as_computed(v, drop) == v;
            self.list_a_let(&mut lets, (level, v), [true; 3]);
            // (what can stand for something else is named only where it was read before it was computed)
            let head_form = Listed::Value(self.force(v).v);
            if !lets.listed.contains_key(&head_form) && self.m.kind_of(v) == Some(Kind::Thunk) {
                lets.at_the_root.insert(v, early);
            }
        }
        (!lets.is_empty()).then_some(lets)
    }

    /// Lists the entry `v` of the `let` at `level` as far as it has been computed; with `computes`, up to its head form. With `parts`, the fields of its record and what begins with its
    /// value are written from the variable too; with `data`, the constructor that it comes to.
    pub(crate) fn list_a_let(
        &mut self,
        lets: &mut Lets,
        (level, v): (u32, Val),
        [computes, parts, data]: [bool; 3],
    ) {
        let mut todo = std::collections::VecDeque::from([(v, Vec::new())]);
        lets.fields_met.resize(
            level as usize + 1,
            lets.fields_met.last().copied().unwrap_or(0),
        );
        while let Some((v, fields)) = todo.pop_front() {
            self.step();
            let head_form = (computes && fields.is_empty()).then(|| self.force(v).v);
            let so_far = self.as_computed(v, |it| lets.list(it, (level, fields.clone())));
            let v = head_form.unwrap_or(so_far);
            let spine = (v.neutral() && v.tag() != Tag::Cell).then(|| self.spine(v));
            // (not what can stand for something else, or at another type)
            let its_own = match (self.m.view(v), &spine) {
                (_, Some(s)) => {
                    let a_path = s.frames.iter().all(|it| matches!(it, Frame::Proj(_)));
                    !(s.frames.is_empty() || a_path && s.head.tag() == Tag::Var)
                }
                (View::Data(.., args) | View::Record(.., args), _) => !args.is_empty(),
                (View::Con(c, args), _) => {
                    data && self.m.con_of(c).1.params.is_empty()
                        && (args.iter()).any(|x| x.tag() > Tag::Con && x.tag() != Tag::Rec)
                }
                _ => !matches!(v.tag(), Tag::Rec | Tag::Lam),
            };
            if its_own {
                lets.list(v, (level, fields.clone()));
            }
            let met = &mut lets.fields_met[level as usize];
            match (self.m.view(v), spine) {
                _ if !parts => {}
                (View::Rec(labels, all), _) if fields.len() < FIELDS_DEEP && *met < MOST_PARTS => {
                    *met += all.len();
                    for (&label, x) in self.m.terms.labels(labels).iter().zip(all.iter()) {
                        todo.push_back((x, [&fields[..], &[self.name(label)]].concat()));
                    }
                }
                (_, Some(s)) if fields.is_empty() => {
                    let digest = self.digests(&s).pop();
                    digest.inspect(|&it| lets.add(Listed::Spine(it), (level, Vec::new())));
                }
                _ => {}
            }
        }
    }

    /// What is listed for `v`, or for what the cell `v` has come to.
    fn listed<'l>(&self, lets: LetsHere<'l>, v: Val) -> Option<&'l PartOfALet> {
        let mut found = None;
        let last = self.as_computed(v, |it| found = found.or(lets.under(Listed::Value(it))));
        found.or_else(|| lets.under(Listed::Value(last)))
    }

    /// What `by` writes for the variable `x`; `at`: where it stands, if it stands alone.
    #[inline(never)]
    #[expect(clippy::disallowed_methods, reason = "the type holds them")]
    pub(super) fn written_by_its_caller(
        &mut self,
        q: Q,
        at: &At<'_>,
        x: Val,
        by: &ByPlaces<'_>,
    ) -> TmId {
        let (ts, g) = (self.ts, self.g);
        let states_a_type = |d| {
            let mut ty = g.def(d).map(|def| ts.get(def.ty));
            while let Some(Tm::Pi(_, _, then)) = ty {
                ty = Some(ts.get(then));
            }
            matches!(ty, Some(Tm::Type(_)))
        };
        let types = (self.m.part(x, 0).some()).and_then(|own| Some([own, self.type_at(at)?]));
        // (first as they are stated, then with the definitions of types unfolded)
        let unfolded: [Option<&dyn Fn(_) -> bool>; 2] = [None, Some(&states_a_type)];
        let fits = types.is_some_and(|both| {
            unfolded.into_iter().any(|through| {
                let read = both.map(|ty| {
                    let ty = self.head_form(ty);
                    self.quote_to_the_letter(q, ty, &[], (through, None))
                });
                (by.alike)(read, q.lvl)
            })
        });
        (by.written)(self.m.aux(x), q.lvl, fits)
    }

    fn path_from(&self, q: Q, (x, fields): &PartOfALet) -> TmId {
        let variable = self.ts.add(Tm::Var(Ix(q.lvl - 1 - x)));
        (fields.iter()).fold(variable, |of, field| self.ts.add(Tm::Proj(of, *field)))
    }

    /// The answer is known, or `v` is one of the call's own arguments.
    pub(super) fn tells_nothing(&mut self, v: Val, asked: &Asked<'_>) -> bool {
        asked.fired.get() || asked.own.contains(&v) || asked.own.contains(&self.force(v).v)
    }

    pub(super) fn variable_of_a_let(
        &mut self,
        q: Q,
        at: &At<'_>,
        v: Val,
        how: How<'_>,
    ) -> Option<TmId> {
        let names = match how.variables {
            Some(Variables::OfLets(lets)) => lets,
            _ => LetsHere::all(how.written_calls?.names?),
        };
        let part = self.listed(names, v)?;
        let own = names.lets.types.get(&self.as_computed(v, drop));
        let both = own.and_then(|&own| Some((own, self.type_at(at)?)));
        both.is_none_or(|(own, here)| self.m.conv_ty(q.lvl as usize, own, here))
            .then(|| self.path_from(q, part))
    }

    /// If `v` is the value of a `let` that may be shown, or a field of it: the variable with the fields that lead to `v`, or else what `v` computes to, if that has been read to decide.
    /// Only [`Stands::Inside`], since elsewhere the type tells how a proof begins.
    #[inline(never)]
    pub(super) fn a_let(&mut self, q: Q, at: &At<'_>, v: Val, &how: &How<'_>) -> Option<TmId> {
        let (shown, depth) = (
            how.written_calls?.lets.as_ref()?,
            how.written_calls?.spec.depth,
        );
        if how.calls.is_some_and(|stands| stands != Stands::Inside)
            || (shown.lets.at_the_root.get(&v)).is_some_and(|early| !early || q.lvl > depth)
        {
            return None;
        }
        let (now, lets) = (self.force(v).v, LetsHere::all(shown.lets));
        let part = self.listed(lets, v).or_else(|| self.listed(lets, now))?;
        let read = |r: &mut Self, q: Q, how: How<'_>| r.quote_at_how(q, at, v, how);
        match self.keeps_its_name(q, part, how, (&read, true)) {
            Ok(()) => Some(self.path_from(q, part)),
            Err(computed) => computed,
        }
    }

    /// Whether a part of a `let` is shown by its name; `read` reads its value. Yes where the value would be read as written. Where it would be computed: yes if nothing computes in it,
    /// if computing takes more than [`STATEMENT_STEPS`], or if the result is long. `Err`: the computed form, if one was read and the caller `takes` it.
    fn keeps_its_name(
        &mut self,
        q: Q,
        part: &PartOfALet,
        how: How<'_>,
        (read, takes): (&Reads<'_, 'r, 'h>, bool),
    ) -> Result<(), Option<TmId>> {
        let calls = how.written_calls.ok_or(None)?;
        let shown = calls.lets.as_ref().ok_or(None)?;
        let known = |k: usize| {
            shown
                .named
                .borrow()
                .get(&(part.0, part.1[..k].to_vec()))
                .copied()
        };
        // (a record is not written from its own fields while it is read)
        if (0..part.1.len()).any(|k| known(k) == Some(None)) {
            return Err(None);
        }
        match (known(part.1.len()), how.calls) {
            (Some(None), _) | (Some(Some(false)), Some(_)) => return Err(None),
            (_, None) | (Some(Some(true)), _) => return Ok(()),
            (None, Some(_)) => {}
        }
        let note = |named| shown.named.borrow_mut().insert(part.clone(), named);
        note(None);
        let before = (calls.kept.borrow().len(), calls.patterns.get());
        let drop_what_was_kept = || {
            calls.kept.borrow_mut().truncate(before.0);
            calls.patterns.set(before.1);
        };
        let as_written = How {
            eliminators_as_written: how.eliminators_as_written,
            written_calls: how.written_calls,
            ..Unfolding::Nothing.into()
        };
        let written = read(self, q, as_written);
        drop_what_was_kept();
        let within = q.within(self.steps() + STATEMENT_STEPS);
        let computed = read(self, within, How { asked: None, ..how });
        let uncounted = &mut crate::elab::termmap::Uncounted::in_a_task(calls.seen.stack());
        let named = self.steps() > within.until
            || crate::elab::termmap::alike_where_read(self.ts, uncounted, computed, written)
            || shown.in_a_list && words((computed, q.lvl), calls, false).0 > LONG_VALUE;
        note(Some(named));
        if !named && takes && how.asked.is_none() {
            return Err(Some(computed));
        }
        drop_what_was_kept();
        named.then_some(()).ok_or(None)
    }

    /// A spine written from the variable of a `let` whose value it begins with, the longest that keeps its name. `how`: for the whole, and for its parts.
    #[inline(never)]
    pub(super) fn begun_by_a_let(
        &mut self,
        q: Q,
        s: &Spine,
        (this, parts): (&How<'_>, &How<'_>),
    ) -> Option<TmId> {
        let shown = this.written_calls.and_then(|calls| calls.lets.as_ref());
        let lets = match this.variables {
            Some(Variables::OfLets(lets)) => lets,
            _ => LetsHere::all(shown?.lets),
        };
        let begins_a_proof = this.calls.is_some_and(|it| it != Stands::Inside);
        let digests = (lets.lets.spines > 0).then(|| self.digests(s))?;
        let (from, part) = (digests.iter().enumerate().rev()).find_map(|(k, &digest)| {
            let (from, part) = (k + 1, lets.under(Listed::Spine(digest))?);
            let read = |r: &mut Self, q: Q, how: How<'_>| r.quote_spine(q, s, from, how);
            (shown.is_none()
                || !(begins_a_proof && from == s.frames.len())
                    && self.keeps_its_name(q, part, *parts, (&read, false)).is_ok())
            .then_some((from, part))
        })?;
        let variable = self.path_from(q, part);
        Some(self.quote_frames(q, variable, 0, s, from..usize::MAX, *parts))
    }
}
