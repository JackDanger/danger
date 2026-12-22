// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Faces and dimensions (matches §14, §16.6).

use super::{Judge, K, T, V, X};
use crate::unify::{self, Compared, Pair, Problem};
use crate::wait::{Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{El, Res};
use antt_matches::sem::*;
use antt_matches::state::{Label, Trail};
use antt_matches::text::Form;
use antt_matches::why::{Failed, Why};
use antt_tree::{Finding, Place as At};
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, Name, Node, Run, Subst, Tm, Val, View};

/// Where a comparison is asked, its type and its sides.
type Owed = (Site, [Val; 3]);

#[derive(Default)]
pub struct State {
    /// in which the checks that are owed at the node in hand wait
    pub owed: Option<crate::wait::Run>,
    /// at which a local form began: its faces solve nothing older, unless a case was left open
    pub began: Option<Mark>,
    /// its cases have left none of the blanks below this number open
    closed: u32,
    /// those of the checks that wait for something older
    pub waits: Vec<(Why<K>, Owed)>,
    /// the values in hand are a call's arguments
    pub of_a_call: bool,
    /// of their texts, under these faces
    pub components: Map<(u32, Name, Subst), V>,
}

/// The stand-ins that have been seen through since a blank last moved or a face failed: the term of each, and of each of their nodes.
#[derive(Default)]
pub struct Seen {
    since: (u32, usize),
    own: Map<BlankId, antt_values::At>,
    placed: Map<Tm, Tm>,
}

impl El<'_, '_> {
    fn still_stands(&self, b: BlankId) -> bool {
        self.is_open(b) && self.waits_for(b).is_none_or(|it| !it.is_empty())
    }

    /// At a case's end: a face in it waits for a blank of the case, which only a call around may still decide.
    pub fn no_face_waits(&mut self, mark: Mark) -> Res {
        let own =
            |it: &&(On, BlankId, Finding)| !self.born_before(mark, it.0) && self.still_stands(it.1);
        let all = &self.matches.faces_wait;
        let found = all[all.partition_point(|it| it.1.0 < mark.blanks)..]
            .iter()
            .find(own);
        let Some(no) = found
            .filter(|_| !self.matches.case_left_open)
            .map(|it| it.2.clone())
        else {
            return Ok(());
        };
        let mut waits = self.still_waiting(mark).into_iter().flat_map(|it| it.3);
        match self.now.around > 0 && waits.any(|on| self.born_before(mark, on)) {
            true => Ok(()),
            false => Err(no),
        }
    }

    /// The term with what stands behind each stand-in for a subtree whose faces are still owed.
    pub(crate) fn seen_through(&mut self, t: Tm) -> Tm {
        self.m.deeper();
        let failed = self.matches.owed.iter().filter(|&&b| self.has_failed(b));
        let since = (self.m.moves(), failed.count());
        if self.matches.seen.since != since {
            self.matches.seen = Seen::default();
            self.matches.seen.since = since;
        }
        let (mut open, mut any) = (Vec::new(), false);
        self.all_open(t, &mut open);
        for on in open {
            if let On::Blank(b) = on
                && self.matches.owed.contains(&b)
                && !self.has_failed(b)
                && let Some(tm) = self.behind(b)
            {
                any = true;
                if !self.matches.seen.own.contains_key(&b) {
                    let cx = self.origin(b).cx.k;
                    let tm = self.m.zonk(cx, tm);
                    let tm = self.seen_through(tm);
                    (self.matches.seen.own).insert(b, antt_values::At { tm, cx });
                }
            }
        }
        if !any {
            return t;
        }
        let seen = &mut self.matches.seen;
        self.m.rewrite(t, &mut |m, t, _| match m.node(t) {
            Node::Blank(id) => {
                let own = *seen.own.get(&id)?;
                Some(*(seen.placed.entry(t)).or_insert_with(|| m.in_place_of(t, own)))
            }
            _ => (!m.terms.hole(t)).then_some(t),
        })
    }
}

impl<'h> Judge<'_, '_, 'h> {
    fn dims(&mut self, dims: &[V]) -> Run<'h> {
        let dims = Vec::from_iter(dims.iter().map(|r| self.amb(r.val)));
        let dims = self.el.m.mk_tuple(dims);
        self.el.m.parts(dims)
    }

    pub fn at_dims(&mut self, e: V, dims: &[V]) -> Ask<V> {
        self.going()?;
        let (e, dims) = (self.amb(e.val), self.dims(dims));
        Ok(self.el.m.ext_app(e, dims, Val::NONE).into())
    }

    /// A row for each disjunct of each face.
    pub fn ext_at(&mut self, ty: V, dims: &[V]) -> Ask<ExtAt<K>> {
        self.going()?;
        let (ty, dims) = (self.amb(ty.val), self.dims(dims));
        let m = &mut *self.el.m;
        let ty = m.force(ty);
        let (family, boundary) = (m.family(ty, dims).into(), m.boundary(ty, dims));
        let mut faces = Vec::new();
        for k in (0..boundary.len()).step_by(2) {
            let clauses = m.clauses(boundary.get(k));
            let alone = clauses.len() == 1;
            for s in clauses {
                let face = if alone { boundary.get(k) } else { m.clause(s) };
                let value = m.subst(boundary.get(k + 1), s);
                faces.push((face, m.app(value, Val::STAR).into()));
            }
        }
        Ok(ExtAt { family, faces })
    }

    /// The kinds of a constructor's declared faces.
    pub fn face_kinds(&mut self, c: ConId) -> Vec<FaceKind<K>> {
        let terms = self.el.m.terms;
        let kind = |&[_, mut end]: &[antt_values::Tm; 2]| loop {
            match terms.node(end) {
                Node::App(f, _) => end = f,
                Node::Con(c, _) | Node::PathCon(c, _) => break FaceKind::Neighbor(c),
                Node::HCom(..) => break FaceKind::Composite,
                Node::FCoe(_) => break FaceKind::Coercion,
                _ => break FaceKind::Hypothesis,
            }
        };
        self.con_decl(c).boundary.iter().map(kind).collect()
    }

    /// In a local form, beside a hole, or after a clause that was left open, the comparison goes to the unifier.
    pub fn face_check_waits(&mut self, on: Val, found: V, demanded: V, goal: V, at: At) -> Waited {
        let Some(meta) = self.drive.waited.filter(|_| self.goes_on_as_a_sketch()) else {
            return Waited::Stands;
        };
        let (value, ty) = (demanded, goal);
        let [found, demanded, goal] = [found, demanded, goal].map(|v| self.amb(v.val));
        let (el, now) = (&mut *self.el, self.faces.began);
        let (closed, made) = (self.faces.closed, el.mark().blanks);
        let free = |&b: &BlankId| el.is_open(b) && el.role(b) == Role::Free;
        let since = |it: Mark| (it.blanks.max(closed)..made).map(BlankId).filter(free);
        let left_open = |it| since(it).any(|b| !el.born_before(it, On::Blank(b)));
        let open = now.is_some_and(left_open) || el.matches.case_left_open;
        if !open {
            self.faces.closed = made;
        }
        // (what may go into no term decides nothing outside)
        el.matches.case_left_open |= open && !el.in_a_row(self.cx);
        let whole = !el.sketch && el.matches.left_open.is_none() && !open;
        let began = now.filter(|_| whole);
        let older = |&on: &On| began.is_some_and(|it| el.born_before(it, on));
        let outside = [meta].into_iter().chain(self.drive.behind).find(older);
        let case = (self.text.clauses.iter()).find(|it| outside.is_some() && it.at == at);
        let at = case.map_or(at, |it| el.tree.at(it.body));
        let pair = (
            Site::new(self.cx, at, Late::Boundary),
            [goal, found, demanded],
        );
        let compare =
            |el: &mut El, (site, [ty, a, b]): Owed| el.compare(site, Some(ty), a, b, false);
        let compared = match began {
            Some(it) => el.solving_since(it, |el| compare(el, pair.clone())),
            None => compare(el, pair.clone()),
        };
        if let Some(meta) = outside {
            let why = Why::WaitsOn {
                meta,
                asked: Asked::new(Rule::Face, Premise::Conversion),
                values: vec![Typed { value, ty }],
                under: Some(on),
            };
            self.faces.waits.push((why, pair));
        }
        self.go_on();
        match compared {
            Ok(Compared::Differs(_)) => Waited::Differs,
            Ok(Compared::Waits)
                if self.el.sketch && self.differ_behind([found, demanded], goal) =>
            {
                Waited::Differs
            }
            Ok(_) => Waited::Owed,
            Err(no) => {
                _ = self.outside::<()>(Err(no));
                Waited::Stands
            }
        }
    }

    /// A second look, with each stand-in at its own term: a clash there stands under every filling.
    fn differ_behind(&mut self, sides: [Val; 2], goal: Val) -> bool {
        let [a, b] = sides.map(|v| {
            let t = self.el.quote(self.cx, v);
            let t = self.el.seen_through(t);
            let t = self.el.m.shared_again(t, self.cx.depth());
            self.el.eval(self.cx, t)
        });
        unify::ask(self.el, Pair::at(self.cx, Some(goal), a, b)) == unify::Asked::No
    }

    /// A stand-in over Γ and the binders above, which `whole` solves once the owed checks have held.
    pub fn stands_for(&mut self, whole: T, ty: T, above: (&[X], &Trail<K>), at: At) -> Ask<T> {
        self.going()?;
        // (it is applied, so it states its type)
        let whole = self.node(super::tm::E::The(ty, whole));
        let (cx, ty) = (self.among(above.0), self.value_of(ty));
        let whole = crate::Out::term(self.emit(whole, cx.depth()));
        let out = self.el.stood_for(cx, ty, at, whole, self.faces.owed.take());
        if let Node::Blank(id) = self.el.m.node(out.tm) {
            self.el.matches.owed.push(id);
            let (why, all): (Vec<_>, Vec<_>) = self.faces.waits.drain(..).unzip();
            if let Some(why @ Why::WaitsOn { meta, .. }) = why.into_iter().next() {
                let failed = Failed::new(why, Label::empty(Form::LocalElim), at, self.cx);
                let (no, until) = (
                    Finding::from(self.short(failed)),
                    Until::Solved(On::Blank(id)),
                );
                self.el.matches.faces_wait.push((meta, id, no.clone()));
                let go = move |el: &mut El, when| {
                    if when == When::Last && !el.matches.case_left_open && el.still_stands(id) {
                        return Err(no);
                    }
                    for (site, [ty, a, b]) in all.into_iter().filter(|_| when == When::Last) {
                        let pair = Pair::at(site.cx, Some(ty), a, b);
                        if let Compared::Differs(why) =
                            el.compare(site.clone(), Some(ty), a, b, false)?
                        {
                            return Err(el.late_at(site, Ok(Problem::Pair(pair)), why));
                        }
                    }
                    Ok(out)
                };
                let last = self.el.wait(cx, ty, at, until, Speaks::Refuses, go);
                self.outside(last)?;
            }
        }
        Ok(self.here_tm(out.tm, out.val))
    }

    /// A constructor as a call writes it, with the text of its fields: on a face the value does not show a path constructor (matches
    /// 11.8, 2).
    pub fn as_written(&mut self, v: V, head: Val, ty: Val) -> Option<ValueHead<K>> {
        self.faces.of_a_call.then_some(())?;
        let (tm, depth) = self.text_written_out(v)?;
        let View::Data(d, ..) = self.el.m.view(ty) else {
            return None;
        };
        let (f, applied) = antt_values::data::spine(self.el.m.terms, tm);
        let (con, args, path) = match self.el.m.node(f) {
            Node::Con(c, fields) if f == tm && matches!(self.el.m.view(head), View::Con(..)) => {
                (c, fields, false)
            }
            Node::PathCon(c, _) if f != tm => (c, applied.get(self.el.m.params(ty).len()..)?, true),
            _ => return None,
        };
        let its = self.el.m.con_ref(con);
        (its.data == d && its.fields as usize <= args.len()).then_some(())?;
        let all = Vec::from_iter(args.iter().map(|&t| self.written_at(t, depth)));
        let typed = self.fields_at(con, ty, &super::vals(&all[..its.fields as usize]));
        let types = typed
            .iter()
            .map(|it| it.ty)
            .chain(std::iter::repeat(Val::INTERVAL.into()));
        let fields = all
            .iter()
            .zip(types)
            .map(|(&value, ty)| Typed { value, ty })
            .collect();
        Some(match path {
            true => ValueHead::PathCon { con, fields },
            false => ValueHead::Con { con, fields },
        })
    }
}
