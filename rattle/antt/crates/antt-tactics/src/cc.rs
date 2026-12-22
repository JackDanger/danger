// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `cc` (s4 §4.13): an equation from ground equations by congruence closure, with computation, η and the laws of constructors.
//!
//! `graph` holds the terms in sight, `classes` which of them are equal and why, and `proof` reads a path off that. The other files
//! bring in more terms and equations, by means that `means` tries in order, the cheap ones first.

mod ahead;
mod classes;
mod forms;
mod graph;
mod hidden;
mod late;
mod laws;
mod means;
mod open;
mod proof;
mod shares;
mod told;

use crate::list::Opened;
use crate::no::{Class, Part};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::finding::Kind;
use antt_values::{Binder, Cx, Level, Map, Name, Node, Set, Sort, Tm, Val, View};
use classes::{Classes, Why};
use graph::{Graph, Id};
use means::Came;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// Where an equation comes from.
#[derive(Clone, Copy)]
enum By {
    /// the entry of this number
    Entry(usize),
    Hypothesis,
    /// a field of a hypothesis, or of the listed term of this number
    Field(Option<usize>),
    /// a term that `search` lists
    Listed(usize),
    /// of the entry of this number, which waits; if it is no copy, its term is the entry's
    Instance {
        entry: usize,
        copied: bool,
    },
    /// `from` are equal, and the law concludes
    Law {
        law: laws::Law,
        from: [Id; 2],
    },
}

#[derive(Clone)]
struct Equation {
    sides: [Id; 2],
    /// the path, whose type the kernel infers; of a law's, nothing
    term: Tm,
    by: By,
}

impl Equation {
    /// It rests on no law, and is not left out.
    fn is_given(&self, left_out: Option<Tm>, plain: bool) -> bool {
        match self.by {
            By::Law { .. } => false,
            By::Field(_) if plain => false,
            _ => left_out != Some(self.term),
        }
    }
}

/// All that a try may change. A copy of it undoes the try.
#[derive(Clone, Default)]
struct State {
    graph: Graph,
    classes: Classes,
    equations: Vec<Equation>,
    /// pairs of terms that convert
    computed: Vec<[Id; 2]>,
    by_computing: classes::Forms,
    /// the paths that were taken, and of each term those that have it for a side, instances apart
    taken: Set<Tm>,
    sides_of: Map<Id, Vec<u32>>,
    /// the equation without which a further proof is sought
    left_out: Option<Tm>,
    /// and without those of fields
    plain: bool,
    forms: forms::Forms,
    laws: laws::Laws,
    late: late::Late,
    instances: open::Instances,
    /// pairs of types with constructors put in that were compared
    tried_types: antt_values::Set<[Tm; 2]>,
    /// the fields have given their equations
    has_fields: bool,
}

struct Goal {
    /// the path type, its ends, and theirs
    path: Val,
    ends: [Val; 2],
    ty: Val,
    sides: [Id; 2],
}

struct Cc<'t, 'a, 'h> {
    tc: &'t mut Tc<'a, 'h>,
    /// where the goal stands, under its binders
    cx: Cx,
    goal: Goal,
    /// the call's list, in the call's context
    entries: Vec<Opened>,
    /// those that leave something open
    waiting: Vec<std::rc::Rc<open::Waits>>,
    /// records whose fields count as those of hypotheses do
    listed: Vec<(Tm, Val)>,
    for_search: bool,
    s: State,
    shares: shares::Shares,
    in_vain: forms::InVain,
    /// the paths among the fields, once these were walked, and what the walk did not look into
    fields: Option<Vec<(Tm, Val, Option<usize>)>>,
    missed: crate::fields::Missed,
    /// for words: terms that were read, each with the names of its binders
    named: Vec<[Tm; 2]>,
    names: antt_values::Map<Tm, Tm>,
}

/// Of a path whose line of types does not vary: its ends and their type.
fn equation(tc: &mut Tc, cx: Cx, ty: Val) -> Option<([Val; 2], Val)> {
    let (from, to, at) = tc.ends(ty)?;
    let path = tc.m.force(ty);
    let View::Ext(_, family, _) = tc.m.view(path) else {
        return None;
    };
    let constant = !tc.m.terms.mentions(family, 0, 1) || {
        let i = tc.m.new_dims(cx.depth, path);
        let along = tc.m.family(path, i);
        tc.m.conv_ty(cx.depth as usize + 1, along, at)
    };
    constant.then_some(([from, to], at))
}

impl<'t, 'a, 'h> Cc<'t, 'a, 'h> {
    fn new(tc: &'t mut Tc<'a, 'h>, cx: Cx, path: Val, (ends, ty): ([Val; 2], Val)) -> Self {
        let sides = [Id::NONE; 2];
        Cc {
            tc,
            cx,
            goal: Goal {
                path,
                ends,
                ty,
                sides,
            },
            entries: Vec::new(),
            waiting: Vec::new(),
            listed: Vec::new(),
            for_search: false,
            s: State::default(),
            shares: Default::default(),
            in_vain: Default::default(),
            fields: None,
            missed: Default::default(),
            named: Vec::new(),
            names: Default::default(),
        }
    }

    fn reads_the_goal(&mut self) {
        self.goal.sides = self.goal.ends.map(|it| self.read(it, self.goal.ty));
    }

    /// Takes the path for an equation, unless it has been taken.
    fn takes(&mut self, term: Tm, (ends, ty): ([Val; 2], Val), by: By) {
        if !(self.s.taken.insert(term) || matches!(by, By::Entry(_) | By::Instance { .. })) {
            return;
        }
        let (sides, e) = (
            ends.map(|it| self.read(it, ty)),
            self.s.equations.len() as u32,
        );
        self.s.equations.push(Equation { sides, term, by });
        for &n in sides.iter().filter(|_| !matches!(by, By::Instance { .. })) {
            self.s.sides_of.entry(n).or_default().push(e);
        }
        self.s.classes.join(sides[0], sides[1], Why::By(e));
    }

    /// Of a hypothesis or a field: the equation that it is, if nothing is open in it.
    fn stated(&mut self, ty: Val) -> Option<([Val; 2], Val)> {
        equation(self.tc, self.cx, ty).filter(|_| !self.tc.is_open(self.cx, ty))
    }

    /// The hypotheses, each with its type.
    fn hypotheses(&mut self) -> Vec<(Tm, Val)> {
        let (cx, mut all) = (self.cx, Vec::new());
        for l in self.tc.reach.clone() {
            let ty = self.tc.m.type_at(cx, l);
            if self.tc.in_sight(l) {
                all.push((self.tc.var(cx, l), ty));
            }
        }
        all
    }

    /// The two terms convert.
    fn computes(&mut self, a: Id, b: Id) {
        if a != b {
            self.s.computed.push([a, b]);
            let (graph, terms) = (&self.s.graph, self.tc.m.terms);
            (self.s.by_computing).join([a, b], |n| terms.weight(graph[n].term));
            self.s.classes.join(a, b, Why::Computes);
        }
    }

    /// The sides are joined, and nothing more is wanted.
    fn joined(&self) -> bool {
        self.s.classes.same(self.goal.sides[0], self.goal.sides[1])
            && !self.an_entry_has_no_instance()
    }

    /// Draws what follows, the dearer only while the sides are apart. Whether they are joined.
    fn close(&mut self) -> bool {
        loop {
            self.s.classes.close(&self.s.graph);
            self.tc.spend(std::mem::take(&mut self.s.classes.work) / 2);
            if self.joined() {
                return true;
            }
            if !(self.joins_by_eta() || self.reads_types() || self.uses_laws()) {
                return false;
            }
        }
    }
}

/// The goal under its leading binders over terms, which become hypotheses.
fn enter(tc: &mut Tc) -> (Cx, Val) {
    let (mut cx, mut goal) = (tc.cx, tc.goal);
    while let Some((dom, pi)) = tc.term_pi(goal) {
        tc.names.truncate(cx.depth as usize);
        let name = Some(tc.m.terms.binder(tc.m.text_in(pi))).filter(|&it| it != Name(0));
        let name = name.unwrap_or_else(|| tc.m.name("x"));
        tc.names.push(name);
        tc.reach.push(cx.depth);
        let (inner, x) = tc.m.assume(cx, dom);
        (cx, goal) = (inner, tc.m.pi_cod(pi, x));
    }
    tc.entered = cx.depth;
    (cx, goal)
}

/// The path from `Unit` to a type of this level.
fn from_the_unit(tc: &mut Tc, cx: Cx, goal: Val, level: Level) -> Option<Val> {
    let (unit, levels) = (tc.m.record_id(tc.looks.prim()?.unit), tc.m.levels(&[level]));
    let unit = tc.m.reference(Node::Record(unit, levels));
    let (universe, goal) = (tc.mk(Node::Type(level)), tc.m.quote(cx, goal));
    let path = tc.path_type(universe, unit, goal);
    Some(tc.m.eval_in(cx.env, path))
}

/// The tactic.
pub fn cc(tc: &mut Tc, given: Given) -> Res<Made> {
    // (whoever called may go on, also if the work is broken off; the names stay for the words of a refusal)
    let (reach, entered) = (tc.reach.len(), tc.entered);
    let done = catch_unwind(AssertUnwindSafe(|| under_its_binders(tc, given)));
    tc.reach.truncate(reach);
    tc.entered = entered;
    done.unwrap_or_else(|it| resume_unwind(it))
}

fn under_its_binders(tc: &mut Tc, given: Given) -> Res<Made> {
    if let Some(open) = tc.first_open(tc.cx, tc.goal) {
        let shown = Part::Val(tc.cx, tc.goal);
        return Err(told::not_determined(tc.at, "TheGoal", shown).about(open));
    }
    let (outer, (cx, goal)) = (tc.cx, enter(tc));
    let (at, shown) = (tc.at, Part::Val(cx, goal));
    let no_equation = |inner: Part| {
        No::new(
            Kind::RewriteNeedsPath,
            Class::NothingFound,
            "cc-goal-is-no-equation",
            at,
        )
        .with("goal", shown.clone())
        .with("from_the_unit", inner)
        .with("@vain", shown.clone())
    };
    let (path, ends, carried) = match equation(tc, cx, goal) {
        Some(ends) => (goal, ends, false),
        None => {
            let level = match tc.m.sort_of(cx.depth, goal) {
                Sort::Kan(level) => from_the_unit(tc, cx, goal, level),
                _ => None,
            };
            let path = level.ok_or_else(|| no_equation(Part::Absent))?;
            (path, equation(tc, cx, path).expect("a path"), true)
        }
    };
    let mut it = Cc::new(tc, cx, path, ends);
    let proof = it
        .proves(&given)
        .map_err(|no| match carried && no.looked() {
            true => no_equation(Part::No(no)),
            false => no,
        })?;
    let mut term = match carried {
        true => {
            let none = tc.m.out().labels(&[]);
            let [zero, one, unit] =
                [Node::Zero, Node::One, Node::Rec(none, &[])].map(|it| tc.mk(it));
            let i = tc.m.name("i");
            (tc.m.out()).named(Node::Coe([zero, one, proof, unit]), &[i])
        }
        false => tc.path(proof),
    };
    for l in (outer.depth..cx.depth).rev() {
        let name = tc.name_at(l);
        term = tc.m.out().lam(name, Binder::Term, term);
    }
    Ok(Made::of(term))
}

impl Cc<'_, '_, '_> {
    /// The call's proof, under a dimension.
    fn proves(&mut self, given: &Given) -> Res<Tm> {
        self.reads_the_goal();
        let under = self.cx.depth - self.tc.cx.depth;
        for (k, it) in given.list.iter().flatten().enumerate() {
            let it = open::opened(self.tc, it)?;
            self.entries.push(it.clone());
            let at = self.tc.tree.at(it.text);
            let Some(ends) = equation(self.tc, self.cx, it.ty) else {
                let code = "cc-entry-is-no-equation";
                let a_function = self.tc.m.force(it.ty).tag() == antt_values::Tag::Pi;
                return Err(
                    No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, at)
                        .with("entry", told::quoted(it.text))
                        .with("its_type", Part::Val(self.tc.cx, it.ty))
                        .with("a_function", Part::Flag(a_function)),
                );
            };
            if !self.waits(k, ends)? {
                let term = self.tc.m.shift(it.term, under);
                self.takes(term, ends, By::Entry(k));
            }
        }
        self.takes_the_hypotheses();
        self.seeks_instances();
        let proof = match self.tries_the_means() {
            Came::Proof(it) => it,
            Came::No(no) => return Err(no),
            Came::Apart => {
                let at_fault = self.an_entry_is_at_fault();
                return Err(at_fault.unwrap_or_else(|| self.sides_apart()));
            }
            Came::IllTyped(first, tried) => return Err(self.ill_typed(&first, tried)),
        };
        self.tells_of(&proof);
        Ok(proof.body)
    }

    fn takes_the_hypotheses(&mut self) {
        for (term, ty) in self.hypotheses() {
            if let Some(ends) = self.stated(ty) {
                self.takes(term, ends, By::Hypothesis);
            }
        }
    }
}

/// What the closure has come to for `search`.
pub enum Closed {
    /// the proof, which has been checked, and of each listed term whether it served, itself or by a field
    Proof(Tm, Vec<bool>),
    /// the goal is no equation or is open, or there is no equation to prove it from
    NothingToGoBy,
    /// `cut_short`: a bound has left something out, to which `cc` may come
    Apart { cut_short: bool },
    /// each proof that was read off is refused
    IllTyped,
}

/// Whether `goal`, a type of `cx`, follows by the cheap means from the hypotheses in reach, the listed terms, and the fields of both.
/// Nothing is noted or refused.
pub fn closes(tc: &mut Tc, (cx, goal): (Cx, Val), listed: &[(Tm, Val)]) -> Closed {
    let ends = (!tc.is_open(cx, goal)).then(|| equation(tc, cx, goal));
    let Some(ends) = ends.flatten() else {
        return Closed::NothingToGoBy;
    };
    let mut it = Cc::new(tc, cx, goal, ends);
    (it.for_search, it.listed) = (true, listed.to_vec());
    let mut paths = Vec::new();
    for (k, &(term, ty)) in listed.iter().enumerate() {
        paths.extend(
            equation(it.tc, cx, ty).map(|ends| (it.inferred(term, ty), ends, By::Listed(k))),
        );
    }
    for (term, ty) in it.hypotheses() {
        paths.extend(it.stated(ty).map(|ends| (term, ends, By::Hypothesis)));
    }
    if paths.is_empty() && it.paths_among_fields().is_empty() {
        return Closed::NothingToGoBy;
    }
    it.reads_the_goal();
    (paths.into_iter()).for_each(|(term, ends, by)| it.takes(term, ends, by));
    match it.tries_the_means() {
        Came::Proof(proof) => {
            let mut used = vec![false; listed.len()];
            for e in proof.takes() {
                if let By::Listed(k) | By::Field(Some(k)) = it.s.equations[e as usize].by {
                    used[k] = true;
                }
            }
            Closed::Proof(it.tc.path(proof.body), used)
        }
        Came::Apart => Closed::Apart {
            cut_short: it.shares.ran_out
                || it.shares.met_any()
                || it.missed.cut != crate::fields::Cut::No,
        },
        Came::IllTyped(..) | Came::No(_) => Closed::IllTyped,
    }
}
