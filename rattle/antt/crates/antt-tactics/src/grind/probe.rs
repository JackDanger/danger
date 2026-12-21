// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The note of a probe of `grind`: a call of `grind_qf` on the instances that the proof has used, and whether it proves the goal.

use super::list::Listed;
use super::proof::{Bound, P, Pf, V};
use super::read::quoted;
use super::{Call, STEPS, Search, courses};
use crate::Tc;
use crate::lemma::Lemma;
use crate::list::Function;
use crate::no::Part;
use antt_values::{Binder, Cx, Name, Set, Tm, Val};
use std::rc::Rc;

/// An instance: its proof, the function with its type, and a term for each argument that is no premise.
pub type Use = (P, (P, Val), Vec<Option<Val>>);

struct Entry {
    term: Tm,
    ty: Val,
    /// it begins with a λ for a premise
    stated: bool,
    plain: bool,
}

impl Search<'_, '_, '_> {
    pub fn notes_a_use(&mut self, by: P, f: (P, Val), terms: &[Option<Val>]) {
        if self.tc.stands.probe == Some(true) && terms.iter().any(Option::is_some) {
            self.uses.push((by, f, terms.to_vec()));
        }
    }

    /// The value of a term at hand, or of a field of one.
    pub fn value_at_hand(&mut self, mut p: P) -> Option<Val> {
        let mut labels = Vec::new();
        while let Pf::Proj(of, label) = self.proofs.row(p).is {
            labels.push(label);
            p = of;
        }
        let whole = match self.proofs.row(p).is {
            Pf::Val(v, _) => v,
            Pf::Tm(t) => self.tc.m.eval_in(self.call.cx.env, t),
            _ => return None,
        };
        Some((labels.iter().rev()).fold(whole, |v, &label| self.tc.m.proj(v, label)))
    }

    /// The rows on which the proof rests.
    fn rows_of(&mut self, proof: P) -> Set<P> {
        let (mut all, mut todo) = (Set::default(), vec![proof]);
        while let Some(p) = todo.pop() {
            if !all.insert(p) {
                continue;
            }
            todo.extend(self.proofs.row(p).is.rows());
            let named = match self.proofs.row(p).is {
                Pf::Val(v, _) => self.bound_in(v),
                Pf::Term(n) => self.bound_in(self.shown(n)),
                _ => Vec::new(),
            };
            let stands = |x| {
                if let Bound::For(p) = self.proofs.var(x).is {
                    Some(p)
                } else {
                    None
                }
            };
            todo.extend(named.into_iter().filter_map(stands));
        }
        all
    }

    /// The function as a value, and how many of the goal's first binders the instance needs; none if it names what a case has bound.
    fn written_at(&mut self, (_, f, terms): &Use, first: &[V]) -> Option<(Val, usize)> {
        let f = self.value_at_hand(f.0)?;
        let mut far = 0;
        for &v in terms.iter().flatten().chain([&f]) {
            for x in self.bound_in(v) {
                far = far.max(1 + first.iter().position(|&it| it == x)?);
            }
        }
        Some((f, far))
    }
}

/// The function applied up to its last term, under a λ for each premise before that.
fn applied(tc: &mut Tc, cx: Cx, (f, mut ty): (Tm, Val), terms: &[Option<Val>]) -> Option<Entry> {
    let last = terms.iter().rposition(Option::is_some)?;
    let (mut inner, mut args, mut doms) = (cx, Vec::new(), Vec::new());
    for term in &terms[..=last] {
        let (dom, pi) = tc.term_pi(ty)?;
        let mut x = term.unwrap_or(Val::NONE);
        if term.is_none() {
            doms.push(quoted(tc.m, inner, dom, Val::NONE)?);
            (inner, x) = tc.m.assume(inner, dom);
        }
        args.push((x, dom));
        ty = tc.m.pi_cod(pi, x);
    }
    let args = args.into_iter().map(|(x, dom)| quoted(tc.m, inner, x, dom));
    let args = args.collect::<Option<Vec<_>>>()?;
    let (f, h) = (tc.m.shift(f, doms.len() as u32), tc.m.name("h"));
    let (mut term, mut whole) = (tc.app(f, &args), quoted(tc.m, inner, ty, Val::NONE)?);
    for &dom in doms.iter().rev() {
        term = tc.m.out().lam(h, Binder::Term, term);
        whole = tc.m.out().pi(h, dom, whole);
    }
    let ty = tc.m.eval_in(cx.env, whole);
    Some(Entry {
        term,
        ty,
        stated: !doms.is_empty(),
        plain: true,
    })
}

/// What `grind_qf` makes of the goal from these entries.
fn came_to(
    tc: &mut Tc,
    call: &Call,
    (cx, goal): (Cx, Val),
    all: &[&Entry],
    steps: u64,
) -> &'static str {
    let listed = |it: &&Entry| {
        let term = match tc.m.infers(it.term) {
            true => it.term,
            false => {
                let ty = tc.m.quote(cx, it.ty);
                tc.mk(antt_values::Node::The(ty, it.term))
            }
        };
        let function = Function {
            term,
            ty: it.ty,
            levels: Vec::new(),
            in_brackets: Vec::new(),
        };
        Listed::a_term(Lemma::Term(term), function)
    };
    let list = all.iter().map(listed).collect();
    let call = Call {
        kit: call.kit.clone(),
        pieces: call.pieces.clone(),
        any_term: Default::default(),
        plain: Default::default(),
        chose_past_a_cut: Default::default(),
        cx,
        goal,
        ground: true,
        for_search: false,
        steps,
        list,
    };
    let (reach, notes) = (tc.reach.len(), tc.notes.len());
    tc.reach.extend(
        tc.cx
            .depth
            .max(tc.reach.iter().max().map_or(0, |it| it + 1))..cx.depth,
    );
    let done = tc.for_words(|tc| tc.a_later_step(2 * steps, |tc| courses::on_trial(tc, &call)));
    tc.reach.truncate(reach);
    tc.notes.truncate(notes);
    match done {
        Some(Ok(())) => "proved",
        Some(Err(None)) => "not-proved",
        _ => "at-a-limit",
    }
}

/// Makes the note, once the proof has been checked.
pub fn offer(mut s: Search, proof: P) {
    let probe = s.tc.stands.probe;
    match probe.map(|it| it && s.can_be_shown(s.call.cx, s.call.goal)) {
        Some(true) if !s.ground => {}
        Some(false) if !s.ground => {
            return s.tc.note(s.tc.at, "grind-used-stopped", Vec::new());
        }
        _ => return,
    }
    let (call, rows, tried) = (s.call, s.rows_of(proof), s.how.offers);
    let first = if let Pf::Lam(_, vars, _) = &s.proofs.row(proof).is {
        vars.clone()
    } else {
        Rc::default()
    };
    let mut used = std::mem::take(&mut s.uses);
    used.retain(|it| rows.contains(&it.0));
    let written = Vec::from_iter(used.iter().map(|it| s.written_at(it, &first)));
    let far = written.iter().flatten().map(|it| it.1).max().unwrap_or(0);
    let (mut cx, mut goal, mut put, mut names) = (call.cx, call.goal, Vec::new(), Vec::new());
    for &x in &first[..far] {
        let Some((dom, pi)) = s.tc.term_pi(goal) else {
            return;
        };
        let new;
        (cx, new) = s.tc.m.assume_so(cx, dom, false);
        goal = s.tc.m.pi_cod(pi, new);
        let (old, name) = (s.proofs.var(x).val, s.proofs.var(x).name);
        put.push((old, new));
        names.push(if name == Name(0) {
            s.tc.m.name("h")
        } else {
            name
        });
    }
    let (tc, mut entries, mut texts) = (s.tc, Vec::<Entry>::new(), Vec::new());
    for it in &call.list {
        let f = &it.function;
        let (term, ty) = tc.at_level_0(call.cx, (f.term, f.ty), &f.levels);
        let text = it.text.filter(|_| !it.bare);
        texts.extend(text.map(|text| (text, tc.m.shift(term, far as u32))));
        let fact = it.filled.or((!it.is_a_lemma).then_some((term, ty)));
        let plain = |tc: &Tc, t| it.filled.is_none() || is_plain(tc, call.cx, t);
        entries.extend(fact.map(|(t, ty)| Entry {
            plain: plain(tc, t),
            term: tc.m.shift(t, far as u32),
            ty,
            stated: false,
        }));
    }
    let mut unwritten = 0;
    for ((_, (by, ty), terms), written) in used.iter().zip(written) {
        let entry = written.and_then(|(f, _)| {
            let [f, ty] = [f, *ty].map(|v| tc.m.replaced(v, &put));
            let terms = Vec::from_iter(terms.iter().map(|it| Some(tc.m.replaced((*it)?, &put))));
            let f = match s.proofs.row(*by).is {
                Pf::Tm(t) => tc.m.shift(t, far as u32),
                _ => quoted(tc.m, cx, f, Val::NONE)?,
            };
            applied(tc, cx, (f, ty), &terms)
        });
        match entry {
            Some(it) if entries.iter().any(|had| had.term == it.term) => {}
            Some(it) => entries.push(Entry {
                plain: is_plain(tc, cx, it.term),
                ..it
            }),
            None => unwritten += 1,
        }
    }
    let (began, all) = (tc.steps(), Vec::from_iter(&entries));
    let with = match tried {
        true => came_to(tc, call, (cx, goal), &all, STEPS.min(tc.room() / 2)),
        false => "not-tried",
    };
    let plain = Vec::from_iter(entries.iter().filter(|it| it.plain));
    let without = match with == "proved" && plain.len() < all.len() {
        true => came_to(
            tc,
            call,
            (cx, goal),
            &plain,
            4 * (tc.steps() - began) + 100_000,
        ),
        false => with,
    };
    let names = Rc::<[Name]>::from(names);
    let here = |t| Part::TmUnder(cx, t, names.clone());
    let text = |(text, t)| Part::Row(vec![("text", Part::Text(text)), ("term", here(t))]);
    let stated = |it: &Entry| match it.stated {
        true => Part::Under(cx, it.ty, names.clone()),
        false => Part::Absent,
    };
    let steps = tc.more(STEPS);
    let fields = vec![
        ("under", Part::Under(cx, goal, names.clone())),
        ("texts", Part::List(texts.into_iter().map(text).collect())),
        (
            "entries",
            Part::List(entries.iter().map(|it| here(it.term)).collect()),
        ),
        ("types", Part::List(entries.iter().map(stated).collect())),
        (
            "plain",
            Part::List(entries.iter().map(|it| Part::Flag(it.plain)).collect()),
        ),
        ("unwritten", Part::Number(unwritten)),
        ("only", Part::Flag(tc.by_its_list_alone)),
        ("came_to", Part::Word(with)),
        ("without", Part::Word(without)),
        (
            "steps",
            if steps > STEPS {
                Part::Number(steps.into())
            } else {
                Part::Absent
            },
        ),
    ];
    tc.note(tc.at, "grind-used", fields);
}

/// It names no variable of the call's context that the text cannot write.
fn is_plain(tc: &Tc, cx: Cx, t: Tm) -> bool {
    let mut levels =
        tc.m.terms
            .all_free(t)
            .into_iter()
            .map(|ix| cx.depth - 1 - ix);
    levels.all(|l| l >= tc.cx.depth || tc.written.contains(&l))
}
