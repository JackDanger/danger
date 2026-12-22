// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check that each written clause holds by computation (s6 §6.8). The left side is stated from the text; the right side is the term
//! that was read at the leaf, with each call as it is written; the kernel judges the equation of the function that it has admitted.

use super::drive::Text;
use super::stated::{Left, Stated, Wanted, Writes, fits, flat_names};
use super::witness::{Barred, Walk};
use super::{Judge, K, T, X, pats};
use crate::text::UNFOLD;
use crate::unify::Compared;
use crate::wait::{Because, Ends, Late, On, Role::StandIn, Site};
use crate::{Called, Cx, El, Goal, Named, Res};
use antt_matches::sem::{Ask, Covers, Hint, Leaf};
use antt_matches::state::{Label, Nodes, Part, Parts};
use antt_matches::text::{Body, Clause, ClauseId, Form as Of, Function, Pat};
use antt_matches::why::{ClauseAt, Failed, Why};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{About, Ask as Asked, NoteKind, Role};
use antt_tree::syntax::{self, DeclId, DeclKind, LamBinder, Origin, Tm as Written, TmId, Var};
use antt_tree::{Finding, Place as At};
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::{Map, Set};
use antt_values::value::ATOMS;
use antt_values::{
    Binder, BitSet, ConId, Entry, Kind, Lenv, Machine, Name, Node, Puts, Scope, Tag, Tm, Val, View,
};
use std::rc::Rc;

/// How many forms of a nest, from the innermost, are asked of the kernel.
const NEST: u32 = 8;

/// Behind so many `let`s a form is first asked without their values.
const LETS: usize = 8;

/// Whose clause it is.
#[derive(Clone, Copy, PartialEq)]
pub enum Whose {
    /// a function's, by its number among them
    Function(DeclId, u32),
    /// of the local form of this number, a case by its number; under a written motive, in the method of this constructor
    Form(u32, u32, Option<ConId>),
}

/// A clause at one of its leaves.
struct Noted {
    number: usize,
    whose: Whose,
    at: At,
    covers: Covers<K>,
    /// in which the body was read
    cx: Cx,
    base: u32,
    own: Vec<Option<X>>,
    /// Γ, and the levels of the functions' variables
    outer: Cx,
    functions: Rc<[(DeclId, u32)]>,
    /// the reading of the `where` function in which Γ stands
    around: u32,
    named_hypotheses: Vec<Var>,
    /// an instance field stands behind a definition's name
    unnamed: bool,
    /// the name that the case may not use
    subject: Option<Var>,
    /// levels
    live: Vec<u32>,
    hypotheses: Vec<u32>,
    nodes: Nodes<K>,
    body: Tm,
    against: Val,
}

/// A local form, at this goal.
#[derive(Clone, Copy)]
struct Form {
    e: TmId,
    goal: Val,
    /// how many implicit binders it opens
    opens: usize,
    flat: bool,
    /// one more than the form in whose case it stands
    around: u32,
    tm: Tm,
}

#[derive(Default)]
pub struct State {
    noted: Vec<Rc<Noted>>,
    there: Vec<There>,
    pub carried: (u32, u32),
    made: usize,
    forms: Vec<Form>,
    /// the kernel has refused the last definition
    pub refused: bool,
    /// the forms with no subject that are a clause's whole body, or a case's of such a form
    whole_bodies: Option<Set<TmId>>,
}

impl State {
    pub fn mark(&self) -> usize {
        self.made
    }

    pub fn back_to(&mut self, mark: usize) {
        while self.noted.pop_if(|it| it.number >= mark).is_some() {}
    }
}

/// The indices of these levels, as a mask of a term at this depth: a filter, which may say too much.
pub fn bits(levels: &[u32], depth: u32) -> u64 {
    levels
        .iter()
        .fold(0, |all, l| all | 1 << (depth - 1 - l).min(63))
}

impl El<'_, '_> {
    /// The term with one side of each call: as it is served, or as it is written.
    pub fn one_side(&mut self, t: Tm, depth: u32, functions: &[u32], written: bool) -> Tm {
        fn side(
            m: &mut Machine,
            t: Tm,
            at: (u32, &[u32], bool),
            done: &mut Map<(Tm, u32), Tm>,
        ) -> Tm {
            let (depth, functions, written) = at;
            if m.terms.mask(t) & bits(functions, depth) == 0 {
                return t;
            }
            if let Some(&known) = done.get(&(t, depth)) {
                return known;
            }
            m.deeper();
            let names = |all: BitSet| functions.iter().any(|l| all.has((depth - 1 - l) as usize));
            let new = match m.node(t) {
                Node::Both(..) if !names(m.variables_in(t)) => t,
                Node::Both(served, call) => side(m, if written { call } else { served }, at, done),
                Node::Var(_) => t,
                _ => {
                    let kids = m
                        .terms
                        .kids(t)
                        .map(|(c, k)| side(m, c, (depth + k, functions, written), done));
                    let kids = Vec::from_iter(kids);
                    m.out().remake(t, &kids)
                }
            };
            done.insert((t, depth), new);
            new
        }
        side(self.m, t, (depth, functions, written), &mut Map::default())
    }

    /// `f : ty` at these values, the dimensions of a cube together; and the type that is left.
    pub fn applied(&mut self, cx: Cx, mut f: Tm, mut ty: Val, mut args: &[Val]) -> (Tm, Val) {
        let mut run = Vec::new();
        while !args.is_empty() {
            let former = self.m.force(ty);
            let now;
            (now, args) = args.split_at(self.m.binds(former));
            let from = run.len();
            run.extend(now.iter().map(|&v| self.quote(cx, v)));
            ty = match self.m.view(former) {
                View::Ext(..) => {
                    f = self.m.out().app(f, &run[..from]);
                    f = self.mk(Node::ExtApp(f, &run[from..]));
                    run.clear();
                    let dims = self.m.run_of(now);
                    self.m.family(former, dims)
                }
                _ => self.m.pi_cod(former, now[0]),
            };
        }
        (self.m.out().app(f, &run), ty)
    }

    /// `λ w̄. elim cases ī (field w̄)`
    fn hypothesis(&mut self, cx: Cx, cases: Val, field: Val, ty: Val) -> Val {
        self.m.meter.probe();
        let ty = self.m.force(ty);
        if self.m.kind(ty) == Kind::Data {
            let sort = self.m.part(ty, 1).as_nat().expect("a sort") as u32;
            return self.m.elim(sort, cases, self.m.indices(ty), field);
        }
        let dom = self.m.pi_dom(ty);
        let (inner, x) = self.bind(cx, Called::Hint(Name(0)), dom);
        let (field, ty) = (self.m.app(field, x), self.m.pi_cod(ty, x));
        let body = self.hypothesis(inner, cases, field, ty);
        let body = self.quote(inner, body);
        let whole = self.mk(Node::Lam(Binder::Term, body));
        self.eval(cx, whole)
    }

    /// What a form's eliminator is applied to, at these columns but the matched one.
    fn cases_of(&mut self, noted: &Noted, cx: Cx, head: u32, columns: &[(Val, Val)]) -> Val {
        let Whose::Form(form, _, None) = noted.whose else {
            let cases = self.m.value_at(cx.k, head);
            return self.m.force(cases);
        };
        let levels = Vec::from_iter(noted.functions.iter().map(|it| it.1));
        let (f, (matched, before)) = (
            self.function_of_a_form(form, None, noted.outer, &levels).0,
            columns.split_last().expect("one"),
        );
        let x = self.m.assume(cx.k, matched.1).1;
        let mut stuck = self.m.apps(f, before.iter().map(|it| it.0).chain([x]));
        while let now = self.m.force(stuck)
            && self.m.kind(now) != Kind::Elim
        {
            assert!(self.m.is_frame(now), "a form is stuck on what it matches");
            stuck = self.m.part(now, 0);
        }
        let stuck = self.m.force(stuck);
        self.m.part(stuck, 1)
    }

    /// No clause that has a term for its body is left out.
    fn each_is_there(&self, bodies: impl Iterator<Item = TmId>, all: &[Rc<Noted>]) -> Res {
        let there = |k| {
            all.iter().any(
                |it| matches!(it.whose, Whose::Function(_, j) | Whose::Form(_, j, _) if j == k),
            )
        };
        let absurd = |t| matches!(self.tree[t], Written::Elim { subject: Some(_), cases, .. } if cases.is_empty());
        match bodies
            .zip(0..)
            .find(|&(t, k)| !self.sketch && !absurd(t) && !there(k))
        {
            Some((t, _)) => Err(Finding::internal(
                self.tree.at(t),
                "the compiled match uses the body of this clause nowhere",
            )),
            None => Ok(()),
        }
    }

    /// The clauses of these functions, each of which stands as that term, of that type, in `outer`.
    pub fn check_clauses(&mut self, outer: Cx, stands_for: &[(DeclId, [Tm; 2])]) -> Res {
        for &(d, [f, ty]) in stands_for {
            self.note_the_lift(outer, d, [f, ty]);
            let reading = self.ambient(outer).reading;
            let mine = |it: &mut Rc<Noted>| {
                matches!(it.whose, Whose::Function(f, _) if f == d)
                    && it.outer.k.env == outer.k.env
                    && it.around == reading
            };
            let all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            let direct = all.is_empty() && self.is_direct(d);
            if let (DeclKind::Function { clauses, .. }, false) = (self.tree[d].kind, direct) {
                self.each_is_there(self.tree[clauses].iter().map(|c| c.body), &all)?;
            }
            if let Some(first) = all.first() {
                let cx = self.with_values(outer, self.m.outer(first.cx.k, first.base));
                let given = first.functions.iter().map(|&(g, level)| {
                    let it = stands_for.iter().find(|it| it.0 == g).expect("each member");
                    (level, self.m.shift(it.1[0], level - outer.depth()))
                });
                let given = Vec::from_iter(given);
                let head = first
                    .functions
                    .iter()
                    .find(|it| it.0 == d)
                    .expect("a member")
                    .1;
                self.hold(&all, cx, &given, head, (0, false))?;
            }
            // A form that is all its body, under its binders, stands for its clauses.
            let (e, forms) = (
                direct
                    .then(|| self.bare_elim(self.text_of(Whose::Function(d, 0)).0))
                    .flatten(),
                &self.matches.clauses.forms,
            );
            let mine = |it: &mut Rc<Noted>| {
                matches!(it.whose, Whose::Form(k, ..) if Some(forms[k as usize].e) == e)
                    && it.around == reading
            };
            let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            while let Some((Whose::Form(form, ..), cx)) = all.first().map(|it| (it.whose, it.outer))
            {
                let visit = Vec::from_iter(all.extract_if(.., |it| it.outer.k == cx.k));
                let Form { goal, opens, .. } = self.matches.clauses.forms[form as usize];
                let (ty, face) = (self.eval(outer, ty), self.faces_since(outer, cx));
                let (ty, args) = (
                    self.m.subst(ty, face),
                    self.m.entries_from(cx.k.env.list, outer.depth()),
                );
                // (behind a subtype it is held as any form is)
                if !self.takes(cx, ty, &args, goal) {
                    let noted = &mut self.matches.clauses.noted;
                    noted.extend(visit);
                    noted.sort_by_key(|it| it.number);
                    continue;
                }
                let f = self.weaken(f, outer, cx);
                let (f, ty) = self.applied(cx, f, ty, &args);
                let inner = self.bind(cx, Called::Hint(Name(0)), ty).0;
                self.each_case_is_there(form, &visit)?;
                self.hold(
                    &visit,
                    inner,
                    &[(cx.depth(), f)],
                    cx.depth(),
                    (opens, false),
                )?;
            }
        }
        Ok(())
    }

    /// A function of type `ty` takes these arguments, and is then of type `rest`.
    fn takes(&mut self, cx: Cx, mut ty: Val, mut args: &[Val], rest: Val) -> bool {
        while !args.is_empty() {
            let former = self.m.force(ty);
            let Some(now) = args.split_off(..self.m.binds(former)) else {
                return false;
            };
            ty = match self.m.view(former) {
                View::Pi(..) => self.m.pi_cod(former, now[0]),
                View::Ext(..) => {
                    let dims = self.m.run_of(now);
                    self.m.family(former, dims)
                }
                _ => return false,
            };
        }
        self.m.conv_ty(cx.depth() as usize, ty, rest)
    }

    fn each_case_is_there(&self, form: u32, all: &[Rc<Noted>]) -> Res {
        let Written::Elim { cases, .. } = self.tree[self.matches.clauses.forms[form as usize].e]
        else {
            unreachable!("an elim")
        };
        self.each_is_there(self.tree[cases].iter().map(|c| c.body), all)
    }

    /// The body, and whether it has a `where` block.
    pub fn text_of(&self, whose: Whose) -> (TmId, bool) {
        let tree = self.tree;
        match whose {
            Whose::Function(d, k) => match tree[d].kind {
                DeclKind::Function { clauses, .. } => {
                    let it = tree[clauses][k as usize];
                    (it.body, !it.wheres.is_empty())
                }
                _ => unreachable!("a function"),
            },
            Whose::Form(form, k, _) => match tree[self.text_of_a_form(form)] {
                Written::Elim { cases, .. } => (tree[cases][k as usize].body, false),
                _ => unreachable!("an elim"),
            },
        }
    }

    /// The form with no subject that is all of this body.
    fn bare_elim(&self, mut body: TmId) -> Option<TmId> {
        let tree = self.tree;
        while let Written::Lam(xs, inner) = tree[body]
            && tree[xs]
                .iter()
                .all(|x| matches!(x, LamBinder::Implicit(..)))
        {
            body = inner;
        }
        matches!(tree[body], Written::Elim { subject: None, .. }).then_some(body)
    }

    pub fn no_clause_is_noted(&self) -> bool {
        self.matches.clauses.noted.is_empty()
    }

    /// Nothing of the group is admitted, so no clause is checked.
    pub fn forget_the_clauses(&mut self) {
        self.matches.clauses.noted.clear();
    }

    pub fn nothing_is_read_again(&self) -> bool {
        self.matches.again.is_empty()
    }

    /// The cases of the local forms that have been read, and then each body once more.
    pub fn check_forms(&mut self) -> Res {
        let mine = |it: &mut Rc<Noted>| matches!(it.whose, Whose::Form(..));
        let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
        self.but_the_tall(&mut all);
        self.hold_forms(all, false)?;
        let first = self.first_readings(&|_, _| true);
        self.read_again(first)
    }

    fn hold_forms(&mut self, mut all: Vec<Rc<Noted>>, owed: bool) -> Res {
        let function = |it: &Rc<Noted>| match it.whose {
            Whose::Form(form, _, c) => (
                form,
                c.map(|c| {
                    self.m.data(self.m.con_ref(c).data).cons[self.m.con_ref(c).at as usize].sort
                }),
            ),
            Whose::Function(..) => unreachable!("a form"),
        };
        all.sort_by_key(function);
        for cases in all.chunk_by(|a, b| function(a).0 == function(b).0) {
            self.each_case_is_there(function(&cases[0]).0, cases)?;
        }
        for cases in Vec::from_iter(all.chunk_by(|a, b| function(a) == function(b))) {
            let (Whose::Form(form, _, cases_of), cx) = (cases[0].whose, cases[0].outer) else {
                unreachable!("a form")
            };
            let levels = Vec::from_iter(cases[0].functions.iter().map(|it| it.1));
            let (value, ty, opens) = self.function_of_a_form(form, cases_of, cx, &levels);
            let inner = self.define(cx, Called::Hint(Name(0)), ty, value);
            self.hold(cases, inner, &[], cx.depth(), (opens, owed))?;
        }
        Ok(())
    }

    pub fn all_clauses_are_checked(&self) -> Res {
        match self.matches.clauses.noted.first() {
            Some(it) if self.mode.ask == Asked::Whole && !self.guessing => {
                Err(Finding::internal(it.at, "a clause was not checked"))
            }
            _ => Ok(()),
        }
    }

    /// The kernel's refusal of a definition, told of the first clause whose body it refuses in the same way.
    pub fn at_its_clause(&mut self, no: Finding) -> Finding {
        if !self.matches.clauses.refused || crate::drive::at_a_limit(&no) {
            return no;
        }
        let all = std::mem::take(&mut self.matches.clauses.noted);
        let found = all.iter().find_map(|it| {
            let levels = Vec::from_iter(it.functions.iter().map(|f| f.1));
            let (ty, body) = (self.quote(it.cx, it.against), self.m.zonk(it.cx.k, it.body));
            let body = self.one_side(body, it.cx.depth(), &levels, false);
            let refused = self
                .ask_kernel(it.cx, About::Clause, &[ty, body], (&[], &[]), it.at)
                .err();
            refused.filter(|its| its.kind() == no.kind())
        });
        found.unwrap_or(no)
    }

    fn is_a_whole_body(&mut self, e: TmId) -> bool {
        let tree = self.tree;
        let all = self.matches.clauses.whole_bodies.get_or_insert_with(|| {
            let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
                DeclKind::Function { clauses, .. } => &tree[clauses],
                _ => &[],
            });
            let (mut work, mut all) = (Vec::from_iter(clauses.map(|c| c.body)), Set::default());
            while let Some(t) = work.pop() {
                match tree[t] {
                    Written::Lam(xs, body)
                        if tree[xs]
                            .iter()
                            .all(|x| matches!(x, LamBinder::Implicit(..))) =>
                    {
                        work.push(body)
                    }
                    Written::Elim {
                        subject: None,
                        cases,
                        ..
                    } if all.insert(t) => work.extend(tree[cases].iter().map(|c| c.body)),
                    _ => {}
                }
            }
            all
        });
        all.contains(&e)
    }

    /// A number for a local form, whose cases are to be checked.
    pub fn form_to_check(
        &mut self,
        e: TmId,
        text: &mut Text,
        cases: &Function<K>,
        subject: Option<Val>,
        goal: Val,
        opens: usize,
    ) -> u32 {
        let form = self.matches.clauses.forms.len() as u32;
        for (clause, it) in text.clauses.iter_mut().zip(&cases.clauses) {
            clause.whose = (it.body == Body::Term).then_some(Whose::Form(form, it.id.0, None));
        }
        let flat = self.is_flat(e, text, cases, subject, goal, opens).is_some();
        let around = self.ambient(text.outer).form;
        self.matches.clauses.forms.push(Form {
            e,
            goal,
            opens,
            flat,
            around,
            tm: Tm(0),
        });
        form
    }

    /// Whether the form is the kernel's own rule, and stands for no clauses.
    fn is_flat(
        &mut self,
        e: TmId,
        text: &Text,
        cases: &Function<K>,
        subject: Option<Val>,
        goal: Val,
        opens: usize,
    ) -> Option<()> {
        let flat = |c: &Clause<K>| match &c.explicit[0] {
            Pat::Con {
                explicit, named, ..
            } => explicit
                .iter()
                .chain(named.iter().map(|it| &it.pat))
                .all(Pat::is_solved),
            _ => false,
        };
        (cases.clauses.iter().all(flat) && !self.is_a_whole_body(e)).then_some(())?;
        let (mut cx, mut matched) = (text.outer.k, subject.unwrap_or(goal));
        for k in (0..=opens).rev().filter(|_| subject.is_none()) {
            let pi =
                Some(self.m.force(matched)).filter(|&pi| self.m.kind_of(pi) == Some(Kind::Pi))?;
            let (dom, x);
            dom = self.m.pi_dom(pi);
            (cx, x) = self.m.assume(cx, dom);
            matched = if k == 0 { dom } else { self.m.pi_cod(pi, x) };
        }
        let matched = self.m.force(matched);
        let indexed =
            self.m.kind_of(matched) == Some(Kind::Data) && !self.m.indices(matched).is_empty();
        (!indexed || text.under_a_motive.is_some()).then_some(())
    }

    /// It is compiled, and not the kernel's own rule.
    pub fn is_compiled(&self, whose: Option<Whose>) -> bool {
        match whose {
            Some(Whose::Form(form, ..)) => !self.matches.clauses.forms[form as usize].flat,
            whose => whose.is_some(),
        }
    }

    fn text_of_a_form(&self, form: u32) -> TmId {
        self.matches.clauses.forms[form as usize].e
    }

    /// The text stands in a case of a form that is written in `e`.
    pub fn in_a_case_within(&self, cx: Cx, e: TmId) -> bool {
        let form = self.ambient(cx).form.checked_sub(1);
        form.is_some_and(|it| {
            self.find_text(e, |t| t == self.text_of_a_form(it))
                .is_some()
        })
    }

    pub fn compiled_form(&mut self, form: u32, tm: Tm) {
        self.matches.clauses.forms[form as usize].tm = tm;
    }

    /// The text beneath is a case of this form.
    pub fn beneath_a_form(&mut self, cx: Cx, whose: Option<Whose>) -> Cx {
        let form = match whose {
            Some(Whose::Form(form, ..)) => form + 1,
            _ => 0,
        };
        self.with_ambient(cx, |it| it.form = form)
    }

    /// Of a nest the inner forms are asked of the kernel, so that a text is not asked more often than that; a note tells of the others.
    fn but_the_tall(&mut self, all: &mut Vec<Rc<Noted>>) {
        let forms = &self.matches.clauses.forms;
        let form = |it: &Noted| match it.whose {
            Whose::Form(form, ..) => form as usize,
            Whose::Function(..) => unreachable!("a form"),
        };
        let (mut asked, mut height) = (vec![false; forms.len()], vec![0; forms.len()]);
        all.iter()
            .for_each(|it| asked[form(it)] = !forms[form(it)].flat);
        for (k, it) in forms.iter().enumerate().rev() {
            height[k] += u32::from(asked[k]);
            if let Some(around) = it.around.checked_sub(1) {
                height[around as usize] = height[around as usize].max(height[k]);
            }
        }
        let tall = |k: usize| asked[k] && height[k] > NEST;
        all.retain(|it| !tall(form(it)));
        let (mut beneath, mut told) = (vec![false; forms.len()], Vec::new());
        for (k, it) in forms.iter().enumerate() {
            let around = it.around.checked_sub(1).map(|it| it as usize);
            beneath[k] = around.is_some_and(|it| beneath[it] || tall(it));
            told.extend((tall(k) && !beneath[k]).then_some(it.e));
        }
        told.sort_unstable();
        told.dedup();
        (told.into_iter())
            .for_each(|e| self.note(self.tree.at(e), NoteKind::NestNotChecked, Vec::new()));
    }

    /// The forms in a call's entries are held before the entries' blanks go; their equations are owed, as text that is dropped is.
    pub fn owe_forms(&mut self, here: &dyn Fn(&Self, Cx) -> bool) -> Res {
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let waits = |el: &Self, on| matches!(on, On::Blank(b) if el.role(b) == StandIn);
        let built =
            |it: &Rc<Noted>| here(self, it.outer) && self.form_names(it, &waits) == Some(false);
        let (these, others) = all.partition(built);
        self.matches.clauses.noted = others;
        self.hold_forms(these, true)?;
        let first = self.first_readings(here);
        self.read_again(first)
    }

    /// A form in which a check waits for what goes with a call has no term to state.
    pub fn forms_go_with(&mut self, gone: &[On], here: &dyn Fn(&Self, Cx) -> bool) {
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let mut goes = |it: &Rc<Noted>| {
            here(self, it.outer) && self.form_names(it, &|_, on| gone.contains(&on)) == Some(true)
        };
        self.matches.clauses.noted = all.filter(|it| !goes(it)).collect();
    }

    /// Whether such a blank or level is open in the form of which this is a case. None: it is no form that has been compiled.
    fn form_names(&mut self, it: &Noted, such: &dyn Fn(&Self, On) -> bool) -> Option<bool> {
        let Whose::Form(form, ..) = it.whose else {
            return None;
        };
        let tm = Some(self.matches.clauses.forms[form as usize].tm).filter(|&it| it != Tm(0))?;
        let (tm, mut open) = (self.m.zonk(it.outer.k, tm), Vec::new());
        self.all_open(tm, &mut open);
        Some(open.into_iter().any(|on| such(self, on)))
    }

    /// The function that a form defines in `cx`, its type, and how many columns stand before the matched one.
    fn function_of_a_form(
        &mut self,
        form: u32,
        cases_of: Option<ConId>,
        cx: Cx,
        functions: &[u32],
    ) -> (Val, Val, usize) {
        let Form {
            e, goal, opens, tm, ..
        } = self.matches.clauses.forms[form as usize];
        let tm = match self.m.node(tm) {
            Node::Moved(closed, []) if cx.depth() == 0 => closed,
            Node::Moved(..) => self.m.zonk(cx.k, tm),
            _ => tm,
        };
        if let (
            Node::Let(dom, _, body),
            Written::Elim {
                subject: Some(_), ..
            },
            None,
        ) = (self.m.node(tm), self.tree[e], cases_of)
        {
            // (the body is finished under a variable, so that no solution is written as the `let`'s name)
            let bound = self.eval(cx, dom);
            let inner = self.m.assume(cx.k, bound).0;
            let (dom, body, cod) = (
                self.m.zonk(cx.k, dom),
                self.m.zonk(inner, body),
                self.m.quote(inner, goal),
            );
            let body = self.one_side(body, inner.depth, functions, false);
            let both = [
                self.mk(Node::Lam(Binder::Term, body)),
                self.mk(Node::Pi(dom, cod)),
            ];
            let [f, ty] = both.map(|t| self.eval(cx, t));
            return (f, ty, 0);
        }
        let tm = self.m.zonk(cx.k, tm);
        let tm = self.one_side(tm, cx.depth(), functions, false);
        match cases_of {
            None => (self.eval(cx, tm), goal, opens),
            Some(c) => {
                let (_, data, con, _) = self.m.con_of(c);
                let (head, steps) = self.spine(tm);
                let cases = self.stepped(
                    head,
                    &steps[..data.params.len() + data.sorts.len() + data.cons.len()],
                );
                let cases = self.eval(cx, cases);
                let f = self.m.elim_part(cases, Some(con.sort));
                let (ty, args) = self.m.function(f);
                (
                    f,
                    self.m.along(ty, args, false),
                    data.sorts[con.sort as usize].indices.len(),
                )
            }
        }
    }

    /// The clauses of the function that is the entry `head` of `cx`, with the `given` terms for the functions. They are asked together;
    /// if the answer is no yes, one by one, since a refusal and a limit are a clause's. Those of a flat form are compared here.
    fn hold(
        &mut self,
        all: &[Rc<Noted>],
        cx: Cx,
        given: &[(u32, Tm)],
        head: u32,
        (opens, owed): (usize, bool),
    ) -> Res {
        let (rows, mut equations) = (self.rows(&all[0], opens), Vec::new());
        let copied = all.iter().any(|it| !it.covers.is_empty());
        let writes = Writes::of(self, if copied { &rows } else { &[] });
        for noted in all {
            let equation = self.equation(noted, (&rows, &writes), cx, head);
            equations.push(equation.map_err(|what| Finding::internal(noted.at, what))?);
        }
        let differs = |el: &mut Self, noted: &Noted, it: &Equation| {
            let (Whose::Function(_, k) | Whose::Form(_, k, _), at) = (noted.whose, noted.at);
            let [left, right] = [it.left, it.right].map(|t| el.later(it.cx, t).into());
            let (clause, over, ty) = (
                ClauseAt {
                    id: ClauseId(k),
                    at,
                },
                Vec::new(),
                it.ty.into(),
            );
            let why = Why::ClauseNotConfirmed {
                clause,
                over,
                left,
                right,
                ty,
            };
            let failed = Failed::new(why, Label::empty(Of::Clauses), at, it.cx);
            let mut text = Text::aside(at, noted.outer);
            match noted.whose {
                Whose::Function(d, _) => text.members = vec![(d, el.m.type_at(cx.k, head))],
                Whose::Form(form, ..) => {
                    (text.local, text.at) = (true, el.tree.at(el.text_of_a_form(form)))
                }
            }
            Err(Judge::new(el, it.cx, &text).short(failed).into())
        };
        if !self.is_compiled(Some(all[0].whose)) {
            return all.iter().zip(&equations).try_for_each(|(noted, it)| {
                let [left, right] = [it.left, it.right].map(|t| self.later(it.cx, t));
                match self.m.conv(it.cx.depth() as usize, it.ty, left, right) {
                    true => Ok(()),
                    false => differs(self, noted, it),
                }
            });
        }
        let kept = match !given.is_empty()
            && (self
                .looks
                .for_a_test(antt_tree::looks::ForATest::NoClausesKept))
            .is_none()
            && !self.looks.around().prefix.starts_with("Prim.")
        {
            true => self.keep(all, &equations, given, head)?,
            false => vec![false; all.len()],
        };
        let rest = || {
            equations
                .iter()
                .zip(&kept)
                .filter(|it| !it.1)
                .map(|it| it.0)
        };
        let from = self.in_common(rest());
        let together = equations.iter().zip(&kept).map(|it| {
            if *it.1 {
                None
            } else {
                self.by_refl(from, it.0)
            }
        });
        let together = Vec::from_iter(together);
        let first = self.matches.below.first.clone();
        let shared = self.with_values(
            cx,
            self.m.outer(rest().next().map_or(cx, |it| it.cx).k, from),
        );
        let asked = match Vec::from_iter(together.iter().flatten().copied())[..] {
            [] => None,
            [one] => Some(one),
            ref several => {
                let [low, high] = [0, 1]
                    .map(|l| self.m.level_nat(l))
                    .map(|l| self.mk(Node::Type(l)));
                let both = self.m.out().pis(&[high, high], high);
                let one = self.m.out().lams(2, low);
                let both = self.mk(Node::The(both, one));
                Some([high, self.each_holds(several, low, both)])
            }
        };
        if owed {
            let all_of_them = asked.filter(|_| together.iter().all(Option::is_some));
            let Some([ty, tm]) = all_of_them else {
                return Err(Finding::internal(
                    all[0].at,
                    "the equations of these clauses need the prelude, which is not checked yet",
                ));
            };
            self.owe_term(shared, [tm, ty], all[0].at, false);
            return Ok(());
        }
        // (behind many `let`s, the cases of a form often hold whatever their values are)
        let lets = (0..head)
            .rev()
            .filter(|&l| self.m.entry_at(cx.k, l) == Entry::Let);
        let (lets, put) = (lets.take(LETS).count(), self.looks.mark());
        if let Some(it) = asked.filter(|_| given.is_empty() && lets == LETS) {
            let (past, first) = ((head, all[0].at), (&[][..], &first[..]));
            if together.iter().all(Option::is_some)
                && self.ask_kernel_past_lets(shared, About::Clause, &it, first, past) == Ok(true)
            {
                return Ok(());
            }
            self.looks.back_to(put);
        }
        // (the limit is each clause's own)
        let alone = together.iter().flatten().count() == 1;
        let at = all[together.iter().position(Option::is_some).unwrap_or(0)].at;
        let held = match asked
            .filter(|_| alone || !self.wording)
            .map(|it| self.ask_kernel(shared, About::Clause, &it, (given, &first), at))
        {
            Some(Err(no)) if alone && (crate::drive::at_a_limit(&no) || no.is_declined()) => {
                return Err(no);
            }
            answer => answer == Some(Ok(true)),
        };
        if !held {
            self.looks.back_to(put);
        }
        for (((noted, it), asked), kept) in all.iter().zip(&equations).zip(together).zip(kept) {
            if kept || held && asked.is_some() {
                continue;
            }
            let ty = self.quote(it.cx, it.ty);
            if !self.ask_kernel(
                it.cx,
                About::Clause,
                &[ty, it.left, it.right],
                (given, &first),
                noted.at,
            )? {
                return differs(self, noted, it);
            }
        }
        Ok(())
    }

    /// How many entries their contexts have in common.
    fn in_common<'e>(&self, all: impl Iterator<Item = &'e Equation>) -> u32 {
        let common = all
            .map(|it| it.cx.k.env.list)
            .reduce(|a, b| self.m.common(a, b));
        common.map_or(0, |it| self.m.count(it))
    }

    /// The equations of recursive clauses are put as one definition (s6 §6.8). Returns which of them it holds.
    fn keep(
        &mut self,
        all: &[Rc<Noted>],
        equations: &[Equation],
        given: &[(u32, Tm)],
        head: u32,
    ) -> Res<Vec<bool>> {
        let functions = Vec::from_iter(given.iter().map(|it| it.0));
        let keeps = |it: &Equation| {
            let (ty, cube) = (self.m.force(it.ty), |l| {
                matches!(
                    self.m.entry_at(it.cx.k, l),
                    Entry::Dim | Entry::Cof | Entry::Fixed
                )
            });
            (functions.iter()).any(|l| {
                self.m
                    .terms
                    .mentions(it.right, it.cx.index(*l), it.cx.index(*l) + 1)
            }) && self.m.kind_of(ty) != Some(Kind::Ext)
                && !(0..it.cx.depth()).any(cube)
                && self.m.sort_of(it.cx.depth(), ty).level().is_ok()
        };
        let mut kept = Vec::from_iter(equations.iter().map(keeps));
        for (kept, noted) in kept.iter_mut().zip(all) {
            let (tree, (body, helpers)) = (self.tree, self.text_of(noted.whose));
            let lifts = |t| {
                matches!(tree[t], Written::Unfold(..))
                    || given.len() > 1 && matches!(tree[t], Written::Where(_))
            };
            let lifts =
                (helpers || self.group_holds(UNFOLD)) && self.find_text(body, lifts).is_some();
            *kept &= !lifts && self.bare_elim(body).is_none();
        }
        let these = || {
            equations
                .iter()
                .zip(&kept)
                .filter(|it| *it.1)
                .map(|it| it.0)
        };
        let h = given.iter().find(|it| it.0 == head).expect("given").1;
        let (Some(first), Some((h, _))) =
            (these().next(), self.m.terms.def(self.m.terms.head_of(h)))
        else {
            return Ok(vec![false; all.len()]);
        };
        let common = self.in_common(these());
        let from = (head..common)
            .find(|&l| self.m.entry_at(first.cx.k, l) == Entry::Let)
            .unwrap_or(common);
        let (mut types, mut proofs, mut labels) = (Vec::new(), Vec::new(), Vec::new());
        for (k, it) in these().enumerate() {
            let [ty, proof] = self.by_refl(from, it).expect("a Kan type");
            types.push(self.m.shift(ty, k as u32));
            proofs.push(proof);
            labels.push(self.m.out().position(k));
        }
        let labels = self.m.out().labels(&labels);
        let ty = self.mk(Node::RecTy(labels, &types));
        // (no `let` stands before the record)
        let (mut given, whole) = (given.to_vec(), first.cx.k);
        for l in self.free_in(ty).into_iter().map(|x| from - 1 - x) {
            if self.m.entry_at(first.cx.k, l) == Entry::Let {
                let (mut at, value) = (self.m.outer(whole, l), self.m.value_at(whole, l));
                at.lets = Val::NONE;
                let [ty, value] = [self.m.type_at(whole, l), value].map(|v| self.m.quote(at, v));
                given.push((l, self.mk(Node::The(ty, value))));
            }
        }
        let put = |m: &mut Machine, l| match given.iter().find(|it| it.0 == l) {
            Some(it) => Some(m.shift(it.1, from - l)),
            None => Some(m.out().var(from - 1 - l)),
        };
        let ty = self
            .m
            .moved_by(ty, [from, from, 0], &put)
            .expect("a variable of the term was given no value");
        let (cx, both) = (
            self.with_values(first.cx, self.m.outer(first.cx.k, from)),
            [ty, self.mk(Node::Rec(labels, &proofs))],
        );
        let at = all[kept.iter().position(|it| *it).expect("one")].at;
        let symbols = self.symbols(cx);
        let c = self.closing(cx, &symbols, &both, false);
        let c = c.map_err(|_| {
            Finding::internal(
                at,
                "the equations of these clauses name something that is not solved",
            )
        })?;
        let name = antt_tree::names::Made::Clauses
            .below(self.looks.name_of(Ref(Table::Def, self.m.outer_id(h.0).1)));
        let put = self.put_closed(&c, Role::Clauses, &name, at);
        self.matches.clauses.refused = false;
        match put {
            Err(no) if crate::drive::at_a_limit(&no) => Err(no),
            put => Ok(kept.into_iter().map(|it| it && put.is_ok()).collect()),
        }
    }

    /// What each clause or case writes at the columns.
    fn rows(&mut self, of: &Noted, opens: usize) -> Vec<Vec<Wanted>> {
        let tree = self.tree;
        match of.whose {
            Whose::Function(d, _) => {
                let DeclKind::Function { clauses, .. } = tree[d].kind else {
                    unreachable!("a function")
                };
                let columns = of.nodes.label.columns.len();
                let row = |c: &syntax::Clause| {
                    Left::of_a_clause(self, d, c.pats.unwrap_or_default(), columns)
                };
                tree[clauses].iter().map(row).collect()
            }
            Whose::Form(form, ..) => {
                let Written::Elim { cases, .. } = tree[self.matches.clauses.forms[form as usize].e]
                else {
                    unreachable!("an elim")
                };
                let row = |c: &syntax::Case| {
                    [vec![Wanted::Nothing; opens], vec![Wanted::Pat(c.pat)]].concat()
                };
                tree[cases].iter().map(row).collect()
            }
        }
    }

    /// `Π Δ. Id T left right` and `λ Δ. refl`, Δ being the entries from that level on; at a pretype, `left` in `T [ ⊤ ↦ right ]`.
    fn by_refl(&mut self, from: u32, it: &Equation) -> Option<[Tm; 2]> {
        let (prim, ty) = (self.looks.prim()?, self.quote(it.cx, it.ty));
        let mut both = match self.m.sort_of(it.cx.depth(), it.ty).level() {
            Ok(level) => {
                let (id, level) = (self.m.data_id(prim.id.data), self.m.levels(&[level]));
                let id = self.m.reference(Node::Data(id, 0, level));
                let refl = self.m.con_id(prim.refl.data, prim.refl.con);
                [
                    Node::App(id, &[ty, it.left, it.right]),
                    Node::Con(refl, &[]),
                ]
                .map(|it| self.mk(it))
            }
            Err(_) => {
                let top = self.mk(Node::Top);
                [Node::Sub(ty, top, it.right), Node::InS(it.left)].map(|it| self.mk(it))
            }
        };
        for l in (from..it.cx.depth()).rev() {
            let at = self.m.outer(it.cx.k, l);
            let ty = self.m.quote(at, self.m.type_at(it.cx.k, l));
            both = match self.m.entry_at(it.cx.k, l) {
                Entry::Let => {
                    let value = self.m.value_at(it.cx.k, l);
                    let value = self.m.quote(at, value);
                    both.map(|t| self.mk(Node::Let(ty, value, t)))
                }
                _ => {
                    let binder = self.binder_for(ty);
                    [
                        self.mk(Node::Pi(ty, both[0])),
                        self.mk(Node::Lam(binder, both[1])),
                    ]
                }
            };
        }
        Some(both)
    }

    /// A type that is well typed if each term has its type. `both` takes two types.
    fn each_holds(&mut self, all: &[[Tm; 2]], low: Tm, both: Tm) -> Tm {
        self.m.meter.probe();
        if let &[[ty, tm]] = all {
            return self.mk(Node::Let(ty, tm, low));
        }
        let (left, right) = all.split_at(all.len() / 2);
        let halves = [left, right].map(|it| self.each_holds(it, low, both));
        self.mk(Node::App(both, &halves))
    }

    fn equation(
        &mut self,
        noted: &Rc<Noted>,
        (rows, writes): (&[Vec<Wanted>], &Writes),
        cx: Cx,
        head: u32,
    ) -> Result<Equation, &'static str> {
        let (Whose::Function(_, k) | Whose::Form(_, k, _), ty) =
            (noted.whose, self.m.type_at(cx.k, head));
        let (wanted, matched) = (
            &rows[k as usize],
            matches!(noted.whose, Whose::Form(_, _, Some(_))),
        );
        let from_the_text = Left::new(cx, &noted.covers)
            .state(self, ty, wanted, matched)
            .ok();
        let apart = from_the_text.is_some() && !noted.unnamed;
        let mut stated = match from_the_text {
            Some(it) => it,
            None => {
                let leaf = self.read_the_leaf(noted, cx, head)?;
                over_the_leaf(self, noted, cx, &leaf, wanted)
                    .ok_or("a clause could not be stated")?
            }
        };
        if !noted.covers.is_empty() {
            let has_it = |el: &mut Self, row: &Vec<_>| {
                (row.iter().zip(&stated.columns)).all(|(&p, &it)| fits(el, p, it, &[]))
            };
            let may = writes.before(self, k as usize, &stated.columns);
            if may.into_iter().any(|j| has_it(self, &rows[j])) {
                return Err("an earlier clause has the case of a catch-all");
            }
        }
        let (tree, mut used) = (self.tree, Set::default());
        tree.walk(self.text_of(noted.whose).0, |t| {
            used.extend(if let Written::Var(x) = tree[t] {
                Some(x)
            } else {
                None
            });
            true
        });
        stated.names.sort_by_key(|it| tree[it.0].slot);
        for &(x, value, ty) in &stated.names {
            let value = self.m.open(value);
            stated.cx = match self.m.view(value) {
                View::Var(l) | View::Dim(l) | View::CofVar(l) if l >= cx.depth() => {
                    let named = self.rename(stated.cx, x, Named::Level(l));
                    if tree[x].instance {
                        self.a_candidate(named, l)
                    } else {
                        named
                    }
                }
                _ if ty == Val::INTERVAL || ty == Val::COF_SORT => {
                    let ([tm, ty], depth) = (
                        [value, ty].map(|v| self.quote(stated.cx, v)),
                        stated.cx.depth(),
                    );
                    self.rename(stated.cx, x, Named::Term { tm, ty, depth })
                }
                _ if used.contains(&x) || tree[x].instance => {
                    self.define(stated.cx, Called::Var(x), ty, value)
                }
                _ => stated.cx,
            };
        }
        let (cx, args) = (
            stated.cx,
            Vec::from_iter(stated.columns.iter().map(|it| it.0)),
        );
        let f = self.mk(Node::Var(cx.index(head)));
        let (left, ty) = self.applied(cx, f, ty, &args);
        let hypotheses = Vec::from_iter(
            stated
                .hypotheses
                .iter()
                .map(|it| it.1)
                .filter(|h| used.contains(h)),
        );
        let (noted, leaf, images) = (noted.clone(), None, Map::default());
        self.matches.clauses.there.push(There {
            noted: noted.clone(),
            head,
            stated,
            leaf,
            images,
        });
        let there = self.matches.clauses.there.len() as u32;
        let again = apart
            .then(|| self.read_there(there, cx, ty, &hypotheses))
            .flatten();
        let count = &mut self.matches.clauses.carried;
        (count.0, count.1) = (
            count.0 + u32::from(!apart),
            count.1 + u32::from(apart && again.is_none()),
        );
        let right = again.map_or_else(|| self.carried_over(there, noted.body, noted.cx), Ok);
        self.matches.clauses.there.pop();
        Ok(Equation {
            cx,
            ty,
            left,
            right: right?,
        })
    }

    /// The body as it is read in the statement's context, with the functions as variables. None: it cannot be read so.
    fn read_there(&mut self, there: u32, mut cx: Cx, ty: Val, hypotheses: &[Var]) -> Option<Tm> {
        let noted = self.matches.clauses.there[there as usize - 1].noted.clone();
        let (inner, first) = self.where_it_was_read(noted.cx)?;
        for &h in hypotheses {
            let (out, ty) = self.variable(inner, h, noted.at).ok()?;
            let mut bare = inner.k;
            bare.lets = Val::NONE;
            let [tm, ty] = [out.val, ty]
                .map(|v| self.m.quote(bare, v))
                .map(|t| self.carried_over(there, t, inner));
            let (ty, depth) = (ty.ok()?, cx.depth());
            let tm = self.mk(Node::The(ty, tm.ok()?));
            cx = self.rename(cx, h, Named::Term { tm, ty, depth });
        }
        if let Some(Named::Level(l)) = noted.subject.and_then(|x| self.named(cx, x)) {
            cx = self.no_candidate(cx, l);
        }
        let was = self.ambient(noted.cx);
        let cx = self.with_ambient(cx, |it| {
            (it.serving, it.leaf, it.second, it.there) = (was.serving, was.leaf, true, there);
        });
        let (trial, text, at) = (
            self.begin_second_reading(),
            self.text_of(noted.whose).0,
            noted.at,
        );
        let lifted = self.lifted_so_far();
        let read = self.unread(|el| {
            let (mark, ty) = (el.mark(), el.goal_by_the_names(cx, ty));
            let again = el
                .check(
                    cx,
                    text,
                    Goal {
                        ty,
                        want: false,
                        faces: 0,
                        ..first
                    },
                )?
                .tm;
            el.horizon(mark, Ends::ItsOwn)?;
            while crate::unify::give_laws(el, mark, true)? {}
            let own = |el: &mut Self| {
                let (again, mut open) = (el.m.zonk(cx.k, again), Vec::new());
                el.all_open(again, &mut open);
                open.iter()
                    .all(|&on| el.born_before(mark, on))
                    .then_some(again)
            };
            // (what a tactic's call or the text around a case has decided is found at the first reading)
            if own(el).is_none()
                && let Ok(first) = el.carried_over(there, noted.body, noted.cx)
            {
                let now = el.m.zonk(cx.k, again);
                let meet = |el: &mut Self| {
                    let seen = &mut Map::default();
                    el.as_it_was_filled([now, first], (cx, &mut Vec::new()), at, seen)?;
                    let [a, b] = [again, first].map(|t| el.later(cx, t));
                    let met = el.compare(Site::new(cx, at, Late::Types), Some(ty), a, b, false)?;
                    el.horizon(mark, Ends::TheText).map(|_| met)
                };
                // (it is compared with its copy)
                let outer = std::mem::replace(&mut el.m.reads_empty_types, true);
                let met = meet(el);
                el.m.reads_empty_types = outer;
                let (met, again) = (met?, el.m.zonk(cx.k, again));
                if !matches!(met, Compared::Differs(_)) && el.is_settled(again, mark) {
                    return Ok(own(el).or(Some(first)));
                }
            }
            Ok(own(el))
        });
        // (what was put goes with the trial)
        let lasts = self.lifted_so_far() == lifted;
        self.drop_trial(trial)
            .does_not_count(Because::TheKernelIsAsked);
        let (read, levels) = (
            read.ok()?.filter(|_| lasts)?,
            Vec::from_iter(noted.functions.iter().map(|it| it.1)),
        );
        self.matches.again.apart.insert(was.leaf);
        Some(match noted.whose {
            Whose::Function(..) => read,
            Whose::Form(..) => self.one_side(read, cx.depth(), &levels, false),
        })
    }

    /// Each blank and universe that is open in the first term meets what stands at its place in the second, also where no value is read.
    /// False: the terms part here, and what follows may be of other types. `bound`: past `base`, with the value of each `let`.
    fn as_it_was_filled(
        &mut self,
        [a, b]: [Tm; 2],
        (base, bound): (Cx, &mut Vec<Option<Tm>>),
        at: At,
        seen: &mut Map<([Tm; 2], u32), bool>,
    ) -> Res<bool> {
        if !self.m.terms.hole(a) {
            return Ok(a == b);
        }
        let depth = base.depth() + bound.len() as u32;
        if let Some(&known) = seen.get(&([a, b], depth)) {
            return Ok(known);
        }
        self.m.deeper();
        let terms = self.m.terms;
        let alike = match (self.m.node(a), self.m.node(b)) {
            (Node::Blank(id), _) => {
                let (cx, row, place) = (self.origin(id).cx, self.m.row(id), self.m.place(a));
                let home = cx.depth() == depth
                    && place.shared == row.cx.depth
                    && (place.shared == 0 || place.shared_indices().end == depth);
                // (what the node shares is the blank's; past that the clause's entries, and the term's own binders)
                let known = place.shared.max(base.depth()).min(depth);
                let front = self.m.outer(base.k, base.depth().min(known));
                let variable =
                    (known..depth).find(|l| bound[(l - base.depth()) as usize].is_none());
                let home = home
                    && self.m.is_made_from(cx.k, front)
                    && variable.is_none_or(|l| !terms.mentions(b, 0, depth - l));
                home && self.role(id) == crate::wait::Role::Free && {
                    let (ty, site) = (row.ty, Site::new(cx, at, Late::Types));
                    let mut env = self.m.outer(cx.k, known).env;
                    for l in known..depth {
                        let it = bound[(l - base.depth()) as usize];
                        let it = it.filter(|_| variable.is_none_or(|first| l < first));
                        let v = it.map_or(Val::DEAD, |t| self.m.later_in(env, t));
                        env = self.m.push_on(env, v);
                    }
                    let [a, b] = [self.eval(cx, a), self.m.eval_in(env, b)];
                    let met = self.compare(site, Some(ty), a, b, false)?;
                    !matches!(met, Compared::Differs(_))
                }
            }
            (Node::Type(l), Node::Type(k)) => {
                _ = self.levels_equal(l, k);
                true
            }
            _ if let (Some(_), Some(levels)) = (terms.levels_at(a), terms.levels_at(b)) => {
                self.m.at_levels(a, levels) == b
            }
            // (a blank at arguments, or taken apart, is not met part by part)
            _ if matches!(self.m.node(self.spine(a).0), Node::Blank(_)) => false,
            (Node::App(f, args), _)
                if let Some(&on) = terms.cases(f).and_then(|it| args.get(it.1))
                    && matches!(self.m.node(self.spine(on).0), Node::Blank(_)) =>
            {
                false
            }
            _ => {
                let [xs, ys] = [a, b].map(|t| Vec::from_iter(terms.kids(t)));
                let mut alike = terms.alike_but_children(a, b) && xs.len() == ys.len();
                let value = if let Node::Let(_, it, _) = self.m.node(b) {
                    Some(it)
                } else {
                    None
                };
                for (x, y) in xs.iter().zip(&ys) {
                    let outer = bound.len();
                    bound.resize(outer + x.1 as usize, value);
                    let here = (base, &mut *bound);
                    alike = alike && self.as_it_was_filled([x.0, y.0], here, at, seen)?;
                    bound.truncate(outer);
                }
                alike
            }
        };
        seen.insert(([a, b], depth), alike);
        Ok(alike)
    }

    /// In a statement's context: its number, whether the clause is a function's, and the depths of the leaf and of the statement.
    pub fn statement_around(&self, cx: Cx) -> Option<(u32, bool, [u32; 2])> {
        let there = self.ambient(cx).there;
        let it = &self.matches.clauses.there[there.checked_sub(1)? as usize];
        let function = matches!(it.noted.whose, Whose::Function(..));
        Some((there, function, [it.noted.cx.depth(), it.stated.cx.depth()]))
    }

    /// The text has bound the same variables on the way to `cx` as the first reading on the way to `was`.
    pub fn bound_alike(&self, there: u32, cx: Cx, was: Cx) -> bool {
        let it = &self.matches.clauses.there[there as usize - 1];
        let inner = self
            .where_it_was_read(it.noted.cx)
            .expect("the clause has been read")
            .0;
        let mut now = self.named_since(cx, it.stated.cx);
        now.retain(|x| !it.noted.named_hypotheses.contains(x));
        now == self.named_since(was, inner)
    }

    /// The index in the statement's context of the leaf's variable of level `l`.
    pub fn image_of_a_variable(&mut self, there: u32, l: u32) -> Option<u32> {
        let leaf = self.matches.clauses.there[there as usize - 1].noted.cx;
        let x = self.m.out().var(leaf.index(l));
        let image = self.carried_over(there, x, leaf).ok()?;
        self.m.terms.var(image)
    }

    pub fn stated_in(&self, there: u32) -> Cx {
        self.matches.clauses.there[there as usize - 1].stated.cx
    }

    /// A term of the first reading, from `was`, which extends the leaf's context, to the like extension of the statement's: with each
    /// call as it is written, and each variable of the leaf at its place.
    pub fn carried_over(&mut self, there: u32, t: Tm, was: Cx) -> Result<Tm, &'static str> {
        self.hold_the_leaf(there)?;
        let it = &self.matches.clauses.there[there as usize - 1];
        let (noted, head, to) = (it.noted.clone(), it.head, it.stated.cx.depth());
        let (levels, function) = (
            Vec::from_iter(noted.functions.iter().map(|it| it.1)),
            matches!(noted.whose, Whose::Function(..)),
        );
        let (from, local, t) = (
            noted.cx.depth(),
            was.depth() - noted.cx.depth(),
            self.m.zonk(was.k, t),
        );
        let mut t = self.one_side(t, was.depth(), &levels, function);
        // (a name for a hypothesis stands for its value)
        for &h in &noted.named_hypotheses {
            if let Some(Named::Level(l)) = self.named(noted.cx, h)
                && self.m.entry_at(noted.cx.k, l) == Entry::Let
                && self.m.terms.mentions(t, was.index(l), was.index(l) + 1)
            {
                let (mut bare, depth) = (was.k, was.depth());
                bare.lets = Val::NONE;
                let both = [self.m.type_at(was.k, l), self.m.value_at(was.k, l)];
                let [ty, value] = both.map(|v| self.m.quote(bare, v));
                let value = self.mk(Node::The(ty, value));
                let put = |m: &mut Machine, k| {
                    Some(if k == l {
                        value
                    } else {
                        m.out().var(depth - 1 - k)
                    })
                };
                t = self
                    .m
                    .moved_by(t, [depth, depth, l], &put)
                    .expect("a variable of the term was given no value");
            }
        }
        // (a form stands as one more variable of its leaf)
        let more = u32::from(!function);
        let named = |l: &u32| self.m.terms.mentions(t, was.index(*l), was.index(*l) + 1);
        let calls = !matches!(noted.whose, Whose::Form(_, _, Some(_)))
            && noted.hypotheses.iter().any(named);
        if !function {
            let past = |l| Some(l + u32::from(l >= from));
            t = (self.m.renamed(t, [from + local, from + 1 + local], &past))
                .expect("a variable of the term was given no value");
        }
        if calls {
            let (text, ty) = (
                Text::aside(noted.at, noted.outer),
                self.m.type_at(
                    self.matches.clauses.there[there as usize - 1].stated.cx.k,
                    head,
                ),
            );
            let mut j = Judge::new(self, noted.cx, &text);
            (j.base, j.own) = (noted.base, noted.own.clone());
            if !function {
                j.binder(ty, Hint::Nothing);
            }
            let (of, most) = (
                (if function { head } else { from }, &levels[..]),
                noted.nodes.label.rows.len(),
            );
            let pairs = j.as_calls(j.cx, &noted.nodes, of, &noted.hypotheses, (most, false));
            t = self.with_calls(
                t,
                local,
                &pairs,
                (&noted.hypotheses, from + more),
                &mut Map::default(),
            );
        }
        let level = |x: u32| from + more + local - 1 - x;
        let mut images = Map::default();
        for l in self
            .free_in(t)
            .into_iter()
            .filter(|&x| x >= local + more)
            .map(level)
        {
            if l >= noted.base && self.m.entry_at(noted.cx.k, l) != Entry::Dead {
                images.insert(l, self.image(there, l)?);
            }
        }
        let put = |m: &mut Machine, l: u32| match l.checked_sub(from + more) {
            Some(k) => Some(m.out().var(local - 1 - k)),
            None if l == from => Some(m.out().var(to + local - 1 - head)),
            None => images.get(&l).map(|&it| m.shift(it, local)),
        };
        let t = self
            .m
            .moved_by(t, [from + more + local, to + local, noted.base], &put);
        t.ok_or("the compiled case of this clause names a variable that is out of scope")
    }

    /// What stands in the statement for this variable of the leaf.
    fn image(&mut self, there: u32, level: u32) -> Result<Tm, &'static str> {
        let mut it = self.matches.clauses.there.swap_remove(there as usize - 1);
        let found = it.image(self, level);
        self.matches.clauses.there.push(it);
        found
    }

    fn hold_the_leaf(&mut self, there: u32) -> Result<(), &'static str> {
        let mut it = self.matches.clauses.there.swap_remove(there as usize - 1);
        let found = if it.leaf.is_none() {
            it.hold(self)
        } else {
            Ok(())
        };
        self.matches.clauses.there.push(it);
        found
    }

    fn read_the_leaf(&mut self, noted: &Noted, there: Cx, head: u32) -> Result<Read, &'static str> {
        let text = Text::aside(noted.at, noted.outer);
        let mut j = Judge::new(self, noted.cx, &text);
        (j.base, j.own) = (noted.base, noted.own.clone());
        j.read_off(noted, there, head)
            .map_err(|_| "the compiled case of this clause could not be read")
    }
}

/// A clause that is being stated; it is the last of `State::there` while its body is read.
struct There {
    noted: Rc<Noted>,
    head: u32,
    stated: Stated,
    /// once something is carried over from the leaf
    leaf: Option<(Read, Bridge)>,
    images: Map<u32, Tm>,
}

impl There {
    /// The leaf stands at the statement's arguments, and its names at the statement's values.
    fn hold(&mut self, el: &mut El) -> Result<(), &'static str> {
        let (tree, noted, depth) = (el.tree, &*self.noted, self.noted.cx.depth() + 1);
        let read = el.read_the_leaf(noted, self.stated.cx, self.head)?;
        let Stated {
            cx,
            columns,
            names,
            hypotheses,
            ..
        } = &self.stated;
        let (at_the_leaf, fields_of, inside) = (&read.columns, &read.fields_of, read.inner);
        // The leaf's variables, by their places.
        let there = columns;
        let (mut bridge, inner) = (Bridge::default(), cx.depth() as usize);
        at_the_leaf
            .iter()
            .zip(there)
            .for_each(|(a, &(b, ty))| _ = bridge.meet(el, noted.base, a.0, b, ty));
        let same = |el: &mut El, bridge: &mut Bridge, a, b, ty: Val| {
            let a = bridge.over(el, a);
            a == b || ty != Val::INTERVAL && el.m.conv(inner, ty, a, b)
        };
        if !at_the_leaf
            .iter()
            .zip(there)
            .all(|(a, &(b, ty))| same(el, &mut bridge, a.0, b, ty))
        {
            return Err("the compiled case of this clause has other arguments than its patterns");
        }
        let met = |x: Var| tree[x].origin == Origin::Blank || read.names.iter().any(|it| it.0 == x);
        if !names
            .iter()
            .map(|it| it.0)
            .chain(hypotheses.iter().map(|it| it.1))
            .all(met)
        {
            return Err("the compiled case of this clause does not bind one of its names");
        }
        for &(x, leafs, hypothesis) in &read.names {
            if let Some(&(field, _)) = hypotheses.iter().find(|it| it.1 == x) {
                let mut value = el.m.force(leafs);
                while el.m.kind_of(value) == Some(Kind::Clo) {
                    let x = el.m.var(depth as usize, Val::NONE);
                    value = el.m.app(value, x);
                    value = el.m.force(value);
                }
                let h = el.m.principal_of(value);
                let its = fields_of
                    .iter()
                    .find(|it| el.m.kind_of(h).is_some() && el.m.header(it[0]) == el.m.header(h));
                if !its.is_some_and(|it| {
                    let ty = bridge.over(el, it[3]);
                    same(el, &mut bridge, it[2], field, ty)
                }) {
                    return Err("a name stands for the hypothesis of another field");
                }
            }
            let Some(&(_, value, _)) = names.iter().find(|it| it.0 == x) else {
                match hypothesis {
                    true => continue,
                    false => return Err("a name from around a clause is bound again"),
                }
            };
            let ty = match el.named(inside, x) {
                Some(Named::Level(l)) => match bridge.found.iter().find(|it| it.0 == l) {
                    Some(known) => known.2,
                    None => {
                        let ty = bridge.over(el, el.m.type_at(noted.cx.k, l));
                        bridge.found.push((l, value, ty));
                        ty
                    }
                },
                Some(it) if let Some([_, ty]) = it.written(el.m, noted.cx.k) => {
                    let ty = el.m.eval_in(ty.cx.env, ty.tm);
                    bridge.over(el, ty)
                }
                _ => continue,
            };
            if !same(el, &mut bridge, leafs, value, ty) {
                return Err(
                    "the compiled case of this clause gives one of its names another value",
                );
            }
        }
        self.leaf = Some((read, bridge));
        Ok(())
    }

    fn image(&mut self, el: &mut El, level: u32) -> Result<Tm, &'static str> {
        if let Some(&known) = self.images.get(&level) {
            return Ok(known);
        }
        let (noted, cx, (read, bridge)) = (
            &*self.noted,
            self.stated.cx,
            self.leaf.as_mut().expect("held"),
        );
        let known = bridge
            .found
            .iter()
            .find(|it| it.0 == level)
            .map(|it| (it.1, it.2));
        let its = |it: &&[Val; 4]| matches!(el.m.view(it[0]), View::Var(l) if l == level);
        let (value, ty) = match (known, read.fields_of.iter().find(its)) {
            (Some(it), _) => it,
            (_, Some(&[_, ty, field, of])) => {
                let (field, of) = (bridge.over(el, field), bridge.over(el, of));
                let cases = el.cases_of(noted, cx, self.head, &self.stated.columns);
                (el.hypothesis(cx, cases, field, of), bridge.over(el, ty))
            }
            _ => {
                let ty = bridge.over(el, el.m.type_at(noted.cx.k, level));
                let (inner, x) = el.m.assume(cx.k, ty);
                let barred = Barred::of(el.m, [x]);
                let one =
                    Walk::new(el.m, &mut el.matches.reach, &barred).witness(inner, x, Some(ty));
                (
                    one.map_err(
                        |_| "the compiled case of this clause has a variable that its patterns lack",
                    )?,
                    ty,
                )
            }
        };
        let mut tm = el.quote(cx, value);
        if !el.m.infers(tm) {
            let ty = el.quote(cx, ty);
            tm = el.mk(Node::The(ty, tm));
        }
        self.images.insert(level, tm);
        Ok(tm)
    }
}

/// What is read off the leaf.
struct Read {
    /// values and types
    columns: Vec<(Val, Val)>,
    /// a hypothesis and its field, with their types
    fields_of: Vec<[Val; 4]>,
    /// where the body was read, and each name there with its value, and whether it names a hypothesis
    inner: Cx,
    names: Vec<(Var, Val, bool)>,
}

struct Equation {
    cx: Cx,
    ty: Val,
    left: Tm,
    right: Tm,
}

/// What the leaf's variables are in the statement.
#[derive(Default)]
struct Bridge {
    puts: Puts,
    /// level, value, type
    found: Vec<(u32, Val, Val)>,
    met: Set<Val>,
}

impl Judge<'_, '_, '_> {
    /// The body of a clause as its leaf takes it; the clause is kept for its check.
    pub fn noted(&mut self, leaf: &Leaf<K>, cx: Cx, body: Tm) -> Ask<Tm> {
        if !self.text.local {
            self.a_leaf_ends(leaf, cx)?;
        }
        if self.el.reads_blanks(self.cx) {
            return Ok(body);
        }
        let functions = self.el.functions_around(cx);
        let (whose, calls) = (
            self.text.clauses[leaf.clause.0 as usize].whose,
            self.el.has_calls(cx),
        );
        let body = if calls && !self.text.local {
            self.el.m.zonk(cx.k, body)
        } else {
            body
        };
        if let Some(mut whose) = whose.filter(|_| !self.el.sketch) {
            if let Whose::Form(_, _, con) = &mut whose {
                *con = self.drive.cases_of;
            }
            let live = leaf.live.iter().map(|&x| self.bound(x).level).collect();
            let hypotheses = self.left_out(leaf);
            let tree = self.el.tree;
            let named = leaf.names.iter().filter(|it| it.hypothesis);
            let named_hypotheses = named.filter_map(|it| pats::var(tree, it.name)).collect();
            let around = self.el.ambient(self.text.outer).reading;
            let number = self.el.matches.clauses.made;
            self.el.matches.clauses.made += 1;
            self.el.matches.clauses.noted.push(Rc::new(Noted {
                number,
                whose,
                at: self.text.clauses[leaf.clause.0 as usize].at,
                covers: leaf.covers.clone(),
                cx,
                base: self.base,
                own: self.own.clone(),
                outer: self.text.outer,
                around,
                functions: functions.clone(),
                named_hypotheses,
                unnamed: leaf
                    .names
                    .iter()
                    .any(|it| pats::var(tree, it.name).is_none()),
                subject: self.text.subject.map(|it| it.0),
                live,
                hypotheses,
                nodes: super::calls::lean(&leaf.nodes, &|_| false),
                body,
                against: leaf.against.val,
            }));
        }
        if !calls || self.text.local {
            return Ok(body);
        }
        let levels = Vec::from_iter(functions.iter().map(|it| it.1));
        Ok(self.el.one_side(body, cx.depth(), &levels, false))
    }

    /// A case of a flat form, with what stands for it in the method, if its names are the binders of its fields in their order.
    pub fn a_flat_case(&mut self, leaf: &Leaf<K>, cx: Cx, whole: T) -> Option<()> {
        let clause = self.text.clauses[leaf.clause.0 as usize];
        clause.whose.filter(|&it| !self.el.is_compiled(Some(it)))?;
        let super::drive::Left::Case(pattern) = clause.left else {
            return None;
        };
        let label = &leaf.nodes.label;
        let last = label.columns.last().map(|&it| &label.row(it).parts);
        let (c, slots) = match (self.drive.cases_of, last) {
            (Some(c), _) => (c, &label.columns),
            (None, Some(Parts::Con(c, slots))) => (*c, slots),
            _ => return None,
        };
        let (mut binders, mut names) = (Vec::new(), 0);
        let recs = &self.el.m.con_of(c).3.recs;
        for (k, (&slot, (x, h))) in slots
            .iter()
            .zip(flat_names(self.el, pattern, c)?)
            .enumerate()
        {
            let own = label.row(slot).own?;
            let rows = &leaf.nodes.list.first()?.telescope;
            let its = rows
                .iter()
                .find(|it| it.part == Part::Hypothesis(k))
                .map(|it| it.was);
            for (name, binder) in [(x, Some(own)), (h, its)] {
                if let Some(name) = name.filter(|&x| self.el.tree[x].origin != Origin::Blank) {
                    let mut value = self.el.variable(cx, name, clause.at).ok()?.0.val;
                    while binder == its && self.kind(value) == Some(Kind::Clo) {
                        let x = self.el.m.var(cx.depth() as usize, Val::NONE);
                        value = self.el.m.app(value, x);
                        value = self.el.m.force(value);
                    }
                    let value = if binder == its {
                        self.el.m.principal_of(value)
                    } else {
                        value
                    };
                    (value == self.bound(binder?).val).then_some(())?;
                    names += 1;
                }
            }
            binders.push(Some(own));
            binders.extend(recs.get(k).is_some_and(Option::is_some).then_some(its));
        }
        let subject = usize::from(self.text.subject.is_some());
        (self.el.named_since(cx, self.text.outer).len() == names + subject).then_some(())?;
        self.drive.flat.push((c, binders, whole));
        Some(())
    }

    /// A flat form is held if each case stands as the method of its constructor. `since`: how much had been noted before it.
    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {
        let Some(Whose::Form(number, ..)) = self.text.clauses.iter().find_map(|it| it.whose) else {
            return;
        };
        let its = |it: &Rc<Noted>| matches!(it.whose, Whose::Form(k, ..) if k == number);
        let since = self
            .el
            .matches
            .clauses
            .noted
            .partition_point(|it| it.number < since);
        let (flat, noted) = (
            std::mem::take(&mut self.drive.flat),
            &self.el.matches.clauses.noted[since..],
        );
        let written = self
            .text
            .clauses
            .iter()
            .filter(|it| it.whose.is_some())
            .count();
        if flat.len() == written
            && noted.iter().filter(|it| its(it)).count() == written
            && flat
                .into_iter()
                .all(|(c, binders, whole)| self.method_of(form, c, &binders) == Some(whole))
        {
            let noted = &mut self.el.matches.clauses.noted;
            noted.extract_if(since.., |it| its(it)).for_each(drop);
        }
    }

    /// The function is the entry `head` of `there`.
    fn read_off(&mut self, noted: &Noted, there: Cx, head: u32) -> Ask<Read> {
        let (label, tree) = (&noted.nodes.label, self.el.tree);
        let matched = match noted.whose {
            Whose::Form(_, _, c) => c,
            _ => None,
        };
        let inner = self
            .el
            .where_it_was_read(noted.cx)
            .map_or(noted.cx, |it| it.0);
        let mut names = Vec::new();
        for x in self.el.named_since(inner, noted.outer) {
            if !matches!(self.el.named(inner, x), Some(Named::Subject(_))) {
                let found = self.el.variable(inner, x, tree[x].at);
                names.push((
                    x,
                    self.outside(found)?.0.val,
                    noted.named_hypotheses.contains(&x),
                ));
            }
        }
        let mut columns = Vec::new();
        for &slot in &label.columns {
            let (value, ty) = label.read(self, slot)?;
            columns.push((value.val, ty.map_or(Val::INTERVAL, |ty| ty.val)));
        }
        let mut fields_of = Vec::new();
        for node in noted
            .nodes
            .list
            .iter()
            .filter(|_| matches!(noted.whose, Whose::Form(..)))
        {
            for row in &node.telescope {
                if let Part::Hypothesis(k) = row.part {
                    let field = node
                        .telescope
                        .iter()
                        .find(|it| it.part == Part::Field(k))
                        .expect("its field");
                    let ((h, ty), field) = (
                        row.held.read(self, &label.trail)?,
                        field.held.read(self, &label.trail)?,
                    );
                    fields_of.push(
                        [h, ty.expect("a type"), field.0, field.1.expect("a type")]
                            .map(|it| it.val),
                    );
                }
            }
        }
        // Under a written motive the label has the fields: the columns are the indices and the constructor.
        if let Some(c) = matched {
            let (m, cases) = (&mut *self.el.m, there.k.env);
            let cases = m.at_level(cases, head);
            let cases = m.force(cases);
            let cases = m.elim_part(cases, None);
            let ((d, data, con, info), lv) = (m.con_of(c), Lenv::of(m.part(cases, 0)));
            let lv = Lenv::new(
                m.levels(&m.terms.levels(lv.levels())[..data.levels as usize]),
                lv.held(),
            );
            let mut all = m.params(cases).to_vec();
            let (params, fields) = (all.len(), Vec::from_iter(columns.iter().map(|it| it.0)));
            let before = [&all[..], &fields[..con.fields.len()]].concat();
            all.extend(
                info.target
                    .iter()
                    .map(|&t| m.later_with(Scope::empty(lv), &before, t)),
            );
            let ty = m.data_value(d, con.sort, lv, &all);
            let index = |k: usize| {
                (
                    all[params + k],
                    m.entry_type(ty, INDICES, k, |_, j| all[params + j]),
                )
            };
            columns = (0..all.len() - params).map(index).collect();
            let levels = m.terms.levels(lv.levels());
            columns.push((self.con_value(c, levels, &all[..params], &fields), ty));
        }
        Ok(Read {
            columns,
            fields_of,
            inner,
            names,
        })
    }
}

/// The clause over its leaf's own variables, where the indices leave the text's stuck; the text is held to what stands there.
fn over_the_leaf(
    el: &mut El,
    noted: &Noted,
    mut cx: Cx,
    leaf: &Read,
    wanted: &[Wanted],
) -> Option<Stated> {
    let (columns, names) = (
        &leaf.columns,
        Vec::from_iter(leaf.names.iter().map(|it| (it.0, it.1))),
    );
    wanted
        .iter()
        .zip(columns)
        .all(|(&p, &it)| fits(el, p, it, &names))
        .then_some(())?;
    let mut bridge = Bridge::default();
    for &l in noted.live.iter().filter(|l| !noted.hypotheses.contains(l)) {
        let (x, ty) = (
            el.m.at_level(noted.cx.k.env, l),
            el.m.type_at(noted.cx.k, l),
        );
        let new;
        let ty = bridge.over(el, ty);
        (cx, new) = el.bind(cx, Called::Hint(Name(0)), ty);
        bridge.puts.add(el.m, x, new);
    }
    let typed = leaf.names.iter().filter(|it| !it.2).filter_map(|it| {
        let ty = el.variable(leaf.inner, it.0, noted.at).ok()?.1;
        Some((it.0, bridge.over(el, it.1), bridge.over(el, ty)))
    });
    let typed = Vec::from_iter(typed).into_iter();
    Some(Stated {
        spelled: Vec::new(),
        cx,
        columns: columns
            .iter()
            .map(|it| (bridge.over(el, it.0), bridge.over(el, it.1)))
            .collect(),
        names: typed.collect(),
        hypotheses: Vec::new(),
    })
}

impl Bridge {
    fn over(&mut self, el: &mut El, v: Val) -> Val {
        el.m.put(v, &mut self.puts, &mut el.matches.reach)
    }

    /// `a`, of the leaf, stands where the statement has `b : ty`. `true`: it was gone through to its ends.
    fn meet(&mut self, el: &mut El, base: u32, a: Val, b: Val, ty: Val) -> bool {
        el.m.deeper();
        let closed = a.flags() & ATOMS == 0 && el.m.reach(a, &mut el.matches.reach) <= base;
        let a = if closed { a } else { el.m.force(a) };
        if closed || self.met.contains(&a) {
            return true;
        }
        let parts = |bridge: &mut Self, el: &mut El, ty, which, xs: &[Val], ys: &[Val]| {
            (0..xs.len()).fold(true, |all, k| {
                let of = el.m.entry_type(ty, which, k, |_, j| ys[j]);
                bridge.meet(el, base, xs[k], ys[k], of) && all
            })
        };
        let whole = match el.m.view(a) {
            View::Var(l) | View::Dim(l) | View::CofVar(l) if l >= base => {
                self.found.push((l, b, ty));
                self.puts.add(el.m, a, b);
                true
            }
            View::Con(c, xs) => {
                let (b, ty) = (el.m.force(b), el.m.force(ty));
                let theirs = (!b.neutral() && b.tag() != Tag::Obj).then(|| el.m.as_con(b));
                theirs.flatten().is_some_and(|(d, ys)| {
                    c == d && parts(self, el, ty, el.m.con_ref(c).at, &xs.to_vec(), &ys.to_vec())
                })
            }
            View::PathCon(c, ..) => {
                let (b, ty) = (el.m.force(b), el.m.force(ty));
                matches!(el.m.view(b), View::PathCon(d, ..) if c == d) && {
                    let [(at, xs, rs), (_, ys, ss)] = [a, b].map(|v| el.m.path_parts(v));
                    let fields = parts(self, el, ty, at, &xs.to_vec(), &ys.to_vec());
                    (rs.iter().zip(ss.iter()))
                        .for_each(|(r, s)| _ = self.meet(el, base, r, s, Val::INTERVAL));
                    fields
                }
            }
            View::Rec(labels, xs) => {
                let ys = Vec::from_iter(el.m.terms.labels(labels).iter().map(|&l| el.m.proj(b, l)));
                let ty = el.m.force(ty);
                parts(self, el, ty, FIELDS, &xs.to_vec(), &ys)
            }
            _ => true,
        };
        if whole {
            self.met.insert(a);
        }
        whole
    }
}
