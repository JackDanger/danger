// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections: an operator with places left open (s4 §4.5).

use crate::call::{Applied, End, Give, Gives, Head, Prefix};
use crate::lam::binder_at;
use crate::wait::{Because, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res};
use antt_tree::Place;
use antt_tree::finding::{ExpectedFunctionType, Meets, Thing};
use antt_tree::syntax::{List, Tm as Text, TmId};
use antt_values::{Lenv, Name, Node, Val, View};

impl El<'_, '_> {
    fn section(&self, e: TmId) -> (TmId, &[Option<TmId>]) {
        let Text::Section(h, places) = self.tree[e] else {
            unreachable!()
        };
        (h, &self.tree[places])
    }

    /// A section against a type (s4 §4.5).
    pub fn check_section(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (h, places) = self.section(e);
        let open = places.iter().filter(|it| it.is_none()).count() as u32;
        match self.tree[h] {
            Text::Con(_) | Text::OwnCon(..) if goal.ahead == 0 => {
                self.check_con_section(cx, e, h, goal)
            }
            _ if self.a_hole_binds_the_rest(cx, goal.ty, open) => self.switch_modes(cx, e, goal),
            _ if self.stuck_on(goal.ty).is_some() => {
                let at = self.tree.at(e);
                let (one, terms) = self.its_operator_takes(cx, e)?;
                // (over a dimension it states what no blank can be, so what is owed goes first)
                if one && (terms || !self.a_term_waits_by_choice()) {
                    return self.switch_modes(cx, e, goal);
                }
                let open = if terms { open } else { 0 };
                self.is_a_function(cx, goal.ty, open, at)?;
                let go = move |el: &mut El<'_, '_>, _| {
                    if one && el.stuck_on(goal.ty).is_some() {
                        return el.switch_modes(cx, e, goal);
                    }
                    el.is_a_function(cx, goal.ty, open, at)?;
                    el.enter_places(cx, e, &[], goal)
                };
                self.wait(cx, goal.ty, at, Until::Head(goal.ty), Speaks::Refuses, go)
            }
            _ => self.enter_places(cx, e, &[], goal),
        }
    }

    fn its_operator_takes(&mut self, cx: Cx, e: TmId) -> Res<(bool, bool)> {
        let (trial, open) = (self.begin_trial(), self.m.open_blanks());
        let takes = self.operator(cx, e).map(|it| self.what_it_takes(cx, e, it));
        // (to read it may leave something out too)
        let whole = self.m.open_blanks() == open;
        self.drop_trial(trial).does_not_count(Because::AskedAgain);
        takes.map(|(one, terms)| (one && whole, terms))
    }

    /// By the operator's type, at any arguments: whether it leaves nothing out, so that the section has one type, and whether each open
    /// place takes an element of a type.
    fn what_it_takes(&mut self, cx: Cx, e: TmId, it: Prefix) -> (bool, bool) {
        let Text::Section(_, places) = self.tree[e] else {
            unreachable!("a section")
        };
        let (mut ty, mut silent, levels) = match it.head {
            Head::Const(_, ty, levels, leading) => {
                let ty = self.m.closed(Lenv::new(levels.all, cx.k.held()), ty);
                (ty, self.how_many(Some(leading)), levels.left_out)
            }
            Head::Term(_, ty) => (ty, 0, 0),
        };
        let one = levels == 0 && !self.may_leave_out(it.skeleton);
        let (mut places, mut skeleton) = (self.tree[places].iter().peekable(), it.skeleton);
        while let Some(place) = places.peek()
            && let pi = self.m.former(ty)
            && let View::Pi(dom, _) = self.m.view(pi)
            && !matches!(self.m.node(dom), Node::PrfSort(_))
        {
            ty = self.m.pi_dom(pi);
            ty = self.m.fresh_variable(cx.depth(), ty).1;
            ty = self.m.pi_cod(pi, ty);
            if let Some(less) = silent.checked_sub(1) {
                silent = less;
                continue;
            }
            let implicit;
            (implicit, skeleton) = self.place(skeleton);
            if implicit.is_none() && place.is_none() && !self.is_plain(dom) {
                return (one, false);
            }
            places.next_if(|_| implicit.is_none());
        }
        (one, places.all(Option::is_some))
    }

    /// The goal is entered as a λ enters it. `bound`: the levels of the variables for the places so far.
    fn enter_places(&mut self, cx: Cx, e: TmId, bound: &[u32], goal: Goal) -> Res<Out> {
        self.m.deeper();
        let at = self.tree.at(e);
        if let Some(it) = self.place(goal.ahead).0 {
            return self.insert(cx, e, it, goal, &mut |el, cx, g| {
                el.enter_places(cx, e, bound, g)
            });
        }
        if let Some(out) = self.enter_by(cx, e, goal, &mut |el, cx, g| {
            el.enter_places(cx, e, bound, g)
        })? {
            return Ok(out);
        }
        let open = self.section(e).1.iter().filter(|it| it.is_none()).count() as u32;
        let (left, depth) = (open - bound.len() as u32, cx.depth());
        if left == 0 {
            return self.places_filled(cx, e, bound, goal);
        }
        let head = self.m.former(goal.ty);
        match self.m.view(head) {
            View::Pi(..) => {
                let (dom, x) = (
                    self.m.pi_dom(head),
                    self.m.terms.binder(self.m.text_in(head)),
                );
                let (inner, v) = self.bind(cx, Called::Hint(x), dom);
                let inner = self.has_open_places(inner, 1);
                let goal = self.past_binder(head, v, goal);
                let body = self.enter_places(inner, e, &[bound, &[depth]].concat(), goal)?;
                Ok(Out::term(self.m.out().lam(x, binder_at(dom), body.tm)))
            }
            View::Ext(n, ..) if n <= left => {
                let own = self.m.terms.dimensions(self.m.text_in(head));
                let name = |k| Called::Hint(own.get(k).copied().unwrap_or(Name(0)));
                let names = Vec::from_iter((0..n as usize).map(name));
                let bound = Vec::from_iter(bound.iter().copied().chain(depth..depth + n));
                let goal = Goal { ty: head, ..goal };
                self.of_cube(
                    cx,
                    goal,
                    &names,
                    (Meets::Section, at, bound[0]),
                    &mut |el, cx, g| {
                        let cx = el.has_open_places(cx, n);
                        el.enter_places(cx, e, &bound, g)
                    },
                )
            }
            _ if self.its_operator_takes(cx, e)?.1 && self.is_a_function(cx, head, left, at)? => {
                self.enter_places(cx, e, bound, goal)
            }
            View::Ext(arity, ..) => {
                let (open, expected) = (left, self.show(cx, goal.ty));
                let it = ExpectedFunctionType::SectionAtACubeOfMoreDimensions {
                    open,
                    arity,
                    expected,
                };
                Err(it.at(at))
            }
            _ => {
                let (one, terms) = self.its_operator_takes(cx, e)?;
                // (an operand sees no later place)
                let one = one && self.section(e).1[..bound.len()].iter().all(Option::is_none);
                let (waits, bound) = (terms && self.stuck_on(head).is_some(), bound.to_vec());
                let go = move |el: &mut El<'_, '_>, when| {
                    if when == When::Ready {
                        return el.enter_places(cx, e, &bound, goal);
                    }
                    if waits && one {
                        let (out, ty) = el.section_past(cx, e, &bound)?;
                        return el.meet(cx, e, out, ty, goal);
                    }
                    let it = ExpectedFunctionType::SectionOfMorePlacesThanAreBound {
                        open,
                        bound: bound.len() as u32,
                        expected: el.show(cx, goal.ty),
                    };
                    Err(it.at(at))
                };
                let speaks = match one {
                    true => Speaks::AsThingsStand,
                    false => Speaks::Refuses,
                };
                match waits {
                    true => self.wait(cx, goal.ty, at, Until::Head(head), speaks, go),
                    false => go(self, When::Last),
                }
            }
        }
    }

    fn operator(&mut self, cx: Cx, e: TmId) -> Res<Prefix> {
        let (h, mut none) = (self.section(e).0, List::EMPTY);
        match self.tree[h] {
            Text::Con(_) | Text::OwnCon(..) => self.con_function(cx, e, h),
            Text::Sibling(d) if let Some(it) = self.compiled_head(cx, h, d, &mut none) => Ok(it),
            _ => self.head(cx, h, &mut none, false),
        }
    }

    /// The application is a recursive call, which the match serves.
    pub fn served(&mut self, cx: Cx, e: TmId, it: Applied, checked: bool) -> Res<Out> {
        let head = match self.tree[e] {
            Text::App(h, _) | Text::Section(h, _) => h,
            _ => e,
        };
        match self.tree[head] {
            Text::Sibling(_) if self.ambient(cx).second => {
                self.serve_again(cx, e, it.out.tm, it.ty, checked)
            }
            Text::Sibling(_) => self.serve(cx, e, it.out.tm, it.ty, checked),
            _ => Ok(it.out),
        }
    }

    fn places_filled(&mut self, cx: Cx, e: TmId, bound: &[u32], goal: Goal) -> Res<Out> {
        let (tree, at, mut bound) = (self.tree, self.tree.at(e), bound.iter());
        let Text::Section(h, places) = tree[e] else {
            unreachable!()
        };
        let each = |place: &Option<TmId>| match *place {
            Some(text) => (Give::Text(text), at),
            None => {
                let (out, ty) = self.at_level(cx, *bound.next().expect("a binder"));
                (Give::Have(out, ty), at)
            }
        };
        let more = Vec::from_iter(tree[places].iter().map(each));
        let gives = Gives {
            text: List::EMPTY,
            more: &more,
        };
        if let Text::Con(_) | Text::OwnCon(..) = tree[h] {
            return self.check_con(cx, e, h, gives, goal);
        }
        let prefix = self.operator(cx, e)?;
        self.hover_head(cx, e, prefix);
        let it = self.apply(cx, e, prefix, gives, End::Check(goal), false)?;
        self.served(cx, e, it, true)
    }

    /// A section and its type (s4 §4.5).
    pub fn synth_section(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let (out, ty) = self.section_past(cx, e, &[])?;
        self.hover_name(cx, antt_tree::made::Hovered::Node(e), ty);
        Ok((out, ty))
    }

    /// `bound`: the levels of the variables for its first open places.
    fn section_past(&mut self, outer: Cx, e: TmId, bound: &[u32]) -> Res<(Out, Val)> {
        let (tree, at, mut cx) = (self.tree, self.tree.at(e), outer);
        let mut bound = bound.iter().copied();
        let Text::Section(_, places) = tree[e] else {
            unreachable!()
        };
        let (mut prefix, mut places) = (self.operator(cx, e)?, &tree[places]);
        self.hover_head(cx, e, prefix);
        let (mut more, mut binders) = (Vec::<(Give, Place)>::new(), Vec::<(Name, Val)>::new());
        let (of, mut doms) = (
            Some(prefix.thing).filter(|&it| it != Thing::None),
            Vec::new(),
        );
        while !places.is_empty() {
            let gives = Gives {
                text: List::EMPTY,
                more: &more,
            };
            let mut it = self.apply(cx, e, prefix, gives, End::More, false)?;
            let head = self.m.former(it.ty);
            let (n, dom, name) = match self.m.view(head) {
                View::Ext(n, ..) if n as usize <= places.len() => {
                    (n, Val::INTERVAL, self.m.name("i"))
                }
                View::Ext(arity, ..) => {
                    let (left, actual) = (places.len() as u32, self.show(cx, it.ty));
                    let it = ExpectedFunctionType::OperandsOfASectionShortOfACube {
                        of,
                        left,
                        arity,
                        actual,
                    };
                    return Err(it.at(at));
                }
                View::Pi(..) => (
                    1,
                    self.m.pi_dom(head),
                    self.m.terms.binder(self.m.text_in(head)),
                ),
                _ if places[0].is_some() => (1, Val::NONE, Name(0)),
                _ => {
                    let here = self.show(cx, it.ty);
                    let it =
                        ExpectedFunctionType::OpenPlaceOfASectionTakesNoArgument { of, at: here };
                    return Err(it.at(at));
                }
            };
            let (now, before) = (places.split_off(..n as usize), cx);
            let now = now.expect("so many places");
            let open = now.iter().filter(|it| it.is_none()).count();
            let given = Vec::from_iter(bound.by_ref().take(open));
            for _ in given.len()..open {
                doms.push(self.quote(cx, dom));
                binders.push((name, dom));
                cx = self.bind(cx, Called::Hint(name), dom).0;
                cx = self.has_open_places(cx, 1);
            }
            let mut level = given.into_iter().chain(before.depth()..);
            more.clear();
            more.extend(now.iter().map(|place| match *place {
                Some(text) => (Give::Text(text), at),
                None => {
                    let (out, ty) = self.at_level(cx, level.next().expect("a level"));
                    (Give::Have(out, ty), at)
                }
            }));
            it.out.tm = self.weaken(it.out.tm, before, cx);
            prefix = Prefix {
                head: Head::Term(it.out, it.ty),
                skeleton: it.skeleton,
                ..prefix
            };
        }
        let gives = Gives {
            text: List::EMPTY,
            more: &more,
        };
        let it = self.apply(cx, e, prefix, gives, End::Synth, false)?;
        let (body, cod) = (self.served(cx, e, it, false)?, self.quote(cx, it.ty));
        let pi = |b, (&(x, _), &a): (&(Name, Val), _)| self.m.out().pi(x, a, b);
        let ty = binders.iter().zip(&doms).rev().fold(cod, pi);
        let tm = self.lams(&binders, body.tm);
        Ok((Out::term(self.mk(Node::The(ty, tm))), self.eval(outer, ty)))
    }
}
