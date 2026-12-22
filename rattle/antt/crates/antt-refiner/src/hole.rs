// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holes and written blanks (s4 §4.7).

use crate::face::Carried;
use crate::text::Rule;
use crate::wait::Role;
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
use antt_tree::finding::parts::BinderSort;
use antt_tree::finding::{BlankOrigin, CannotInfer, ExpectedType, Thing};
use antt_tree::made::{Hole, HoleIs};
use antt_tree::syntax::{Arg, ArgKind, Marks, Tm as Text, TmId};
use antt_values::{BlankId, Entry, Kind, Name, Val, View};

impl El<'_, '_> {
    /// 𝕀, 𝔽 or `[φ]`, as it stands.
    pub fn binder_sort(&mut self, ty: Val) -> Option<BinderSort> {
        match self.m.open(ty) {
            Val::INTERVAL => Some(BinderSort::Interval),
            Val::COF_SORT => Some(BinderSort::Cofibrations),
            ty if self.m.kind_of(ty) == Some(Kind::ProofSort) => Some(BinderSort::Proofs),
            _ => None,
        }
    }

    /// The type, as it stands, is stuck on a hole.
    pub fn is_a_holes(&mut self, ty: Val) -> bool {
        self.sketch && (self.m.blocker(ty)).is_some_and(|b| self.role(b) == Role::Hole)
    }

    /// Records the goal of the hole `e`. `stated`: its contents gave the type.
    fn goal_of(&mut self, cx: Cx, e: TmId, b: BlankId, [faces, ahead]: [u32; 2], stated: bool) {
        let binder = |it: crate::skeleton::Implicit| match it.instance {
            true => Thing::Instance(told::sym(it.name)),
            false => Thing::Implicit(told::sym(it.name)),
        };
        let ahead = self.places(ahead).flatten().map(binder).collect();
        let Text::Hole { name, contents } = self.tree[e] else {
            unreachable!()
        };
        let (blank, probe, boundary) = (told::blank(b), contents.map(|_| stated), Vec::new());
        let (place, is) = (
            self.tree.at(e),
            HoleIs::Goal {
                blank,
                boundary,
                probe,
                ahead,
            },
        );
        self.a_hole(e, Hole { place, name, is });
        self.tell_later(move |el, made| {
            let (mut ty, mut faces) = (el.m.open(el.m.row(b).ty), faces);
            let found = el.unless_it_stops(|el| el.found_again(cx, ty)).flatten();
            made.found_again.extend(found.map(|it| (blank, it)));
            // (the faces of the goal's own type are read off that type)
            let whole = ty;
            while let View::Sub(base, phi, u) = el.m.view(ty) {
                faces = el.carry(faces, Carried::Out);
                if ty != whole {
                    faces = el.carry(faces, Carried::Face(phi, u));
                }
                ty = el.m.open(base);
            }
            let each = el.carried(faces).into_iter().map(|[phi, v, call]| {
                let s = el.branches(phi)[0];
                let ty = el.m.subst(ty, s);
                let call = call.some().map(|it| el.show(cx, it));
                (el.show(cx, phi), el.show_at(cx, v, ty), call)
            });
            let carried = Vec::from_iter(each);
            el.goals_boundary(b).map(|it| it.splice(..0, carried));
        });
    }

    /// Holes beneath stand at none of these levels.
    pub fn holes_leave_out(&mut self, cx: Cx, mut levels: Vec<u32>) -> Cx {
        let all = &self.told.unnamed;
        levels.extend(
            (self.ambient(cx).unnamed.checked_sub(1).iter()).flat_map(|&k| &all[k as usize]),
        );
        levels.sort_unstable();
        levels.dedup();
        self.told.unnamed.push(levels);
        let unnamed = self.told.unnamed.len() as u32;
        self.with_ambient(cx, |it| it.unnamed = unnamed)
    }

    fn hole(&mut self, cx: Cx, e: TmId, ty: Val) -> (BlankId, Out) {
        let (b, mut out) = self.blank(cx, ty, self.tree.at(e), BlankOrigin::Hole, Role::Hole);
        if let Some(k) = self.ambient(cx).unnamed.checked_sub(1) {
            let (mut apart, mut bare) = (self.told.unnamed[k as usize].clone(), cx.k);
            bare.lets = Val::NONE;
            // (what a let's value names, the text names by the let)
            let mut named = vec![false; cx.depth() as usize];
            for l in apart.first().map_or(cx.depth(), |it| it + 1)..cx.depth() {
                if self.m.entry_at(cx.k, l) == Entry::Let {
                    let value = self.m.value_at(cx.k, l);
                    let value = self.m.quote(bare, value);
                    self.name_levels(value, cx.depth(), &mut named);
                }
            }
            apart.retain(|&l| named.get(l as usize) == Some(&false));
            if crate::unify::prune(self, b, apart) {
                out.val = self.m.blank(b, cx.k.env);
            }
        }
        (b, out)
    }

    /// `?` against a type (s4 §4.7).
    pub fn check_hole(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (b, out) = self.hole(cx, e, goal.ty);
        self.goal_of(cx, e, b, [goal.faces, goal.ahead], false);
        Ok(out)
    }

    /// A hole where a type is written.
    pub fn type_hole(&mut self, cx: Cx, e: TmId) -> (Out, Sort) {
        let (b, out, l) = self.type_blank(cx, self.tree.at(e), BlankOrigin::Hole, Role::Hole);
        self.goal_of(cx, e, b, [0; 2], false);
        (out, Sort::Kan(l))
    }

    /// `{! e !}` with no type to go by (s4 §4.7).
    pub fn synth_hole(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let Text::Hole {
            contents: Some(contents),
            ..
        } = self.tree[e]
        else {
            return Err(CannotInfer::BareHoleWhereNoTypeIsKnown.at(self.tree.at(e)));
        };
        let (_, ty) = self.synth(cx, contents, false)?;
        let (b, out) = self.hole(cx, e, ty);
        self.goal_of(cx, e, b, [0; 2], true);
        Ok((out, ty))
    }

    /// The text is passed over, since φ cannot hold. Its holes are told so.
    pub fn holes_out_of_reach(&mut self, cx: Cx, phi: Val, e: TmId) {
        let tree = self.tree;
        self.pass_over(e, Rule::DeadFace);
        if !self.sketch {
            return;
        }
        tree.walk(e, |t| {
            if let Text::Hole { name, .. } = tree[t] {
                let (place, is) = (tree.at(t), HoleIs::Unreachable(self.show(cx, phi)));
                self.a_hole(t, Hole { place, name, is });
            }
            true
        });
    }

    /// `_` against a type (s4 §4.7).
    pub fn check_blank(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let at = self.tree.at(e);
        match self.binder_sort(goal.ty) {
            Some(wanted) => Err(CannotInfer::BlankForABinderSort { wanted }.at(at)),
            None => {
                let (_, out) = self.blank(cx, goal.ty, at, BlankOrigin::Written, Role::Free);
                self.hover(cx, || crate::hover::Noted::Written(at, out.tm));
                Ok(out)
            }
        }
    }

    /// A blank as antt prints one, applied or projected.
    pub fn is_printed_blank(&self, mut e: TmId) -> bool {
        let explicit = |arg: &Arg| matches!(arg.kind, ArgKind::Explicit(_));
        loop {
            e = match self.tree[e] {
                Text::App(_, args) if !self.tree[args].iter().all(explicit) => return false,
                Text::App(f, _) | Text::Proj(f, _) | Text::ProjN(f, ..) => f,
                Text::Blank => return self.tree.marks(e).has(Marks::PRINTED),
                _ => return false,
            }
        }
    }

    /// A printed blank is the blank alone; its arguments that are no variables or literals are typed and kept (s4 §4.7).
    pub fn check_printed_blank(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (mut head, mut kept) = (e, Vec::new());
        while let Text::App(f, _) | Text::Proj(f, _) | Text::ProjN(f, ..) = self.tree[head] {
            self.mark_read(head);
            if let Text::App(_, args) = self.tree[head] {
                let texts = self.tree[args]
                    .iter()
                    .rev()
                    .filter_map(|arg| match arg.kind {
                        ArgKind::Explicit(a) => Some(a),
                        _ => None,
                    });
                for a in texts {
                    use Text::{End, Numeral, Var};
                    match self.tree[a] {
                        Var(_) | End(_) | Numeral(_) | Text::Text(_) => {
                            self.pass_over(a, Rule::PrintedBlank)
                        }
                        _ => kept.push(a),
                    }
                }
            }
            head = f;
        }
        let (mut inner, mut lets) = (cx, Vec::new());
        for a in kept.into_iter().rev() {
            let (out, ty) = self.synth(inner, a, true)?;
            if let Some(argument_is) = self.binder_sort(ty) {
                let (blank, at) = (self.tree.at(head), self.tree.at(a));
                return Err(ExpectedType::ArgumentOfAPrintedBlank { blank, argument_is }.at(at));
            }
            lets.push((self.quote(inner, ty), out.tm));
            inner = self.define(inner, Called::Hint(Name(0)), ty, out.val);
        }
        let blank = self.check_blank(inner, head, goal)?;
        let wrap = |body, (a, t)| self.m.out().let_in(Name(0), a, t, body);
        let tm = lets.into_iter().rev().fold(blank.tm, wrap);
        Ok(Out { tm, ..blank })
    }
}
