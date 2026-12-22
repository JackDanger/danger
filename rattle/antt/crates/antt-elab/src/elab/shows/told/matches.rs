// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal of the match compiler's.

use super::tactics::grind_cc::alike;
use super::{Here, Teller, span};
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::matches_sem::given::Hypotheses;
use crate::elab::shows::matches_sem::{
    AsTold, ByClauses, Kernel, MVar, a_records_pattern_is_at, as_told, names_as_told,
};
use crate::elab::shows::{Cx, WrittenAs};
use crate::scope::ScopedKind;
use crate::span::Span;
use antt_matches::judge::map::Map;
use antt_matches::why::Failed;
use antt_terms::syntax::{ConRef, DataId, Ix, LevelId, MetaId, Name, RecordId, SortRef, Tm};
use antt_tree::Place;
use antt_tree::finding::of_match::{Case, Handed, Refused};
use antt_tree::finding::{Aside, Calls, Finding, Leaf, Meta, Shown, ShownLevel, Sym, Thing};
use antt_tree::ids::{Con, Sort};

struct Taking<'x, 't, 'a, 'g, 'v> {
    t: &'x mut Teller<'t, 'a, 'g, 'v>,
    here: Here,
}

fn ours(here: &Here, level: u32) -> Lvl {
    let past = level.checked_sub(here.levels.len() as u32);
    Lvl(past.map_or_else(|| here.levels[level as usize], |n| here.cx.lvl().0 + n))
}

impl<'v> Map<Handed, Kernel> for Taking<'_, '_, '_, '_, 'v> {
    fn v(&mut self, it: &Shown) -> Val {
        self.t.val(*it)
    }
    fn cof(&mut self, it: &Shown) -> Val {
        self.t.val(*it)
    }
    fn sort(&mut self, &Sort { data, sort }: &Sort) -> SortRef {
        let data = DataId(data);
        SortRef { data, sort }
    }
    fn con(&mut self, &Con { data, con }: &Con) -> ConRef {
        let data = DataId(data);
        ConRef { data, con }
    }
    fn record(&mut self, it: &u32) -> RecordId {
        RecordId(*it)
    }
    fn field(&mut self, it: &Sym) -> Name {
        self.t.kernel_name(self.t.spelled(*it))
    }
    fn meta(&mut self, it: &Meta) -> Option<MetaId> {
        match *it {
            Meta::Blank(b) => Some(self.t.meta(b)),
            Meta::Level(_) => None,
        }
    }
    fn at(&mut self, it: &Place) -> Span {
        span(*it)
    }
    fn lv(&mut self, it: &ShownLevel) -> LevelId {
        self.t.el.terms().level(self.t.level(*it))
    }
    fn var(&mut self, it: &u32) -> MVar {
        MVar(ours(&self.here, *it))
    }
    fn limit(&mut self, _: &()) -> std::convert::Infallible {
        unreachable!("a limit unwinds")
    }
    fn kernel(&mut self, _: &()) -> Box<ElabError> {
        Box::new(ElabError::internal(
            Span::default(),
            "the kernel refused a part of a match",
        ))
    }
}

type Remade = (Failed<Kernel, Cx>, Vec<MVar>);

impl<'a, 'g, 'v> Teller<'_, 'a, 'g, 'v> {
    fn case(&mut self, it: &Case) -> Remade {
        let here = self.place_of(it.here).0;
        let mut by = Taking { t: self, here };
        let (taken, empty) = (it.taken.mapped(&mut by), it.empty.iter().map(|x| by.var(x)));
        let empty = empty.collect();
        (taken.failed(by.here.cx), empty)
    }

    pub(super) fn calls(&mut self, here: &Here, it: &Calls<u32>) -> Option<Hypotheses> {
        let mut pairs = Vec::new();
        for &(both, more) in &it.pairs {
            let lacked = std::mem::take(&mut self.lacks);
            let open = |t| {
                let t = self.term(t);
                let (t, ts) = (self.moved(here, t), self.el.terms());
                (0..more).fold(t, |t, _| match ts.get(t) {
                    Tm::Lam(_, body) => body,
                    _ => t,
                })
            };
            let both = both.map(open);
            pairs.extend((!std::mem::replace(&mut self.lacks, lacked)).then_some((both, more)));
        }
        let levels = it.hypotheses.iter().map(|l| ours(here, *l).0).collect();
        let told = (ours(here, it.function), here.cx.lvl().0, pairs);
        Some(Hypotheses::as_told(levels, told))
    }

    pub(super) fn at_a_leaf(&mut self, here: &Here, it: &Leaf<u32>) -> Cx {
        let (cx, level) = (here.cx.at_a_leaf(), |l: &u32| ours(here, *l));
        let (depth, ts) = (cx.lvl().0, self.el.terms());
        let written = cx.writable_in(ts);
        let is_written = |l: &Lvl| written[l.0 as usize].is_some();
        let mut defined = Vec::new();
        for l in (it.own[1]..here.levels.len() as u32).map(|l| level(&l)) {
            let value = cx.k.value(self.st, depth - 1 - l.0);
            let ty = cx.k.lookup(self.st, depth - 1 - l.0).expect("in scope").ty;
            if it.named.iter().map(level).any(|it| it == l) {
                cx.the_text_writes(value, WrittenAs::Name(l), None);
            } else if is_written(&l) {
                let below = |t| crate::elab::shows::matches_sem::given::outside(ts, t, depth - l.0);
                let [ty, term] = [ty, value].map(|v| below(cx.k.quote(self.st, v)));
                defined.extend(ty.zip(term).map(|(ty, term)| (l, value, [ty, term])));
            }
        }
        let own = Vec::from_iter((it.own[0]..it.own[1]).map(|l| level(&l)));
        let named = Vec::from_iter(own.iter().copied().filter(is_written));
        let copy_of = it.copy_of.map(span);
        names_as_told(
            self.el,
            self.st,
            &cx,
            (own.clone(), &named),
            &defined,
            copy_of,
        );
        let written =
            |at: &Span| self.el.written_at(*at) == "_" || a_records_pattern_is_at(self.el, *at);
        let blanks = it.blanks.iter().map(|(l, at)| (level(l), span(*at)));
        let cx = cx.passing_over(blanks.filter(|it| written(&it.1)));
        let (gone, unnamed) = (
            it.gone.iter().map(level),
            it.unnamed.iter().map(|it| level(&it.0)),
        );
        let name = |n: Sym| self.kernel_name(self.spelled(n));
        let arguments = it.arguments.iter().flatten();
        let arguments = Vec::from_iter(arguments.map(|(x, is)| (name(*x), is.as_ref().map(level))));
        let so_named = |l: Lvl| {
            let name = cx.k.lookup(self.st, depth - 1 - l.0)?.name;
            arguments.iter().any(|it| it.0 == name).then_some((l, name))
        };
        let live = own
            .iter()
            .copied()
            .filter(|l| !gone.clone().any(|it| it == *l));
        let in_view = (0..level(&it.own[0]).0).map(Lvl).chain(live);
        let so_named = in_view.filter_map(so_named).collect();
        let whose = (it.unnamed.iter()).filter_map(|(l, of)| Some((level(l), (*of)?.map(name))));
        let cx = (cx.leaving_behind(gone.clone()))
            .displaying_a_clause(
                gone.chain(unnamed.clone()),
                [],
                unnamed,
                (arguments, so_named),
            )
            .with_the_hypotheses_of(whose.collect(), it.arguments.is_none());
        for &both in &it.now {
            let [was, now] = both.map(|t| self.term(t));
            let (was, now) = (self.eval(here, was), self.moved(here, now));
            // (in a copy, a value with a part that the text cannot write is shown by the name that stands for it)
            let mut unwritten = false;
            let ts = self.el.terms();
            crate::elab::derived::free_levels(ts, now, depth, &mut |l| {
                unwritten |= !is_written(&Lvl(l))
            });
            let is = |it: &&(_, _, _)| alike(ts, cx.k.quote(self.st, it.1), now);
            let name = defined
                .iter()
                .filter(|_| unwritten && copy_of.is_some())
                .find(is);
            let name = name.map(|it| self.el.terms().add(Tm::Var(Ix(depth - 1 - it.0.0))));
            cx.the_text_writes(was, WrittenAs::Term(name.unwrap_or(now), cx.lvl()), None);
        }
        cx
    }

    /// Served calls that wait to be noted, stand around `at`, and hold no blank being made.
    pub(super) fn served_above(&mut self, at: Option<u32>) {
        let (told, ts) = (&self.made.told, self.el.terms());
        let above = Vec::from_iter(std::iter::successors(at, |k| told.steps[*k as usize].0));
        let now = |(both, _): &mut ([Shown; 2], _)| {
            let [(served, at, _), (call, ..)] = both.map(|it| told.shown[it.0 as usize]);
            let terms = [served, call].map(|it| self.nodes.get(it as usize).copied().flatten());
            let mut waits = false;
            ts.for_each_reachable(&Vec::from_iter(terms.into_iter().flatten()), |_, it| {
                waits |= matches!(it, Tm::Meta(m) if self.under_way.contains(&m.0.wrapping_sub(super::FIRST_BLANK)));
            });
            !waits && at.is_some_and(|k| above.contains(&k))
        };
        for (both, dead) in Vec::from_iter(self.to_serve.extract_if(.., now)) {
            self.served(both, &dead);
        }
    }

    /// `dead`: the levels not read.
    pub(super) fn served(&mut self, both: [Shown; 2], dead: &[u32]) {
        let [(served, at, _), (call, ..)] = both.map(|it| self.made.told.shown[it.0 as usize]);
        let (lacked, here) = (std::mem::take(&mut self.lacks), self.here_but(at, dead));
        let built = [served, call].map(|it| {
            let t = self.term(it);
            self.moved(&here, t)
        });
        let (cx, call) = (here.cx, built[1]);
        let served = cx.k.lazy(self.st, built[0]);
        let (ts, mut head) = (self.el.terms(), call);
        while let Tm::App(f, _) = ts.get(head) {
            head = f;
        }
        if let Tm::ExtApp(run) = ts.get(head) {
            head = ts.ext_app_parts(run).0;
            while let Tm::App(f, _) = ts.get(head) {
                head = f;
            }
        }
        if let (Tm::Var(i), false) = (ts.get(head), std::mem::replace(&mut self.lacks, lacked)) {
            let function = Lvl(cx.lvl().0 - 1 - i.0);
            let call = WrittenAs::Call(cx.k.lazy(self.st, call), function);
            cx.the_text_writes(served, call, Some(built));
        }
    }

    /// The variable as an `elim` around the place writes it, in a text that antt has read for a host: that may have lent it under another name.
    pub(super) fn subject_as_written(&self, x: Thing, at: Place) -> Option<&str> {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let tree = self.tree;
        (0..tree.tms()).map(Node::new).find_map(|e| match tree[e] {
            Text::Elim {
                subject: Some(s), ..
            } if span(tree.at(e)).covers(span(at)) => {
                let (arena, node) = self.back.nodes[s.ix()];
                let read = self.arena(arena).guest(node).is_some();
                let its = read && matches!(tree[s], Text::Var(y) if Thing::Var(y) == x);
                Some(self.el.written_at(span(tree.at(s)))).filter(|it| its && !it.is_empty())
            }
            _ => None,
        })
    }

    pub(super) fn asides(&mut self, it: &Finding, mut told: ElabError) -> ElabError {
        for aside in it
            .asides
            .iter()
            .filter(|_| told.blames_the_text())
            .collect::<Vec<_>>()
        {
            match aside {
                Aside::InACopy(case) => told = self.of_a_match(&case.0, Some(told)),
                &Aside::WasKept(at) => {
                    let called = self.dropped_text(at);
                    told.message.prepend(format!("the kernel rejects {called} (checked once everything it depends on had been inferred): "));
                }
                &Aside::GoalNamesTheSubject(x) => {
                    let written = self.subject_as_written(Thing::Var(x), it.at);
                    let matched = written.map_or_else(
                        || self.named(Thing::Var(x)),
                        |it| self.el.named_as_shown(it),
                    );
                    let said = crate::matter::the_goal_names_what_is_matched_on(matched.spelled());
                    let added = crate::matter::Added::TheGoalNamesWhatIsMatchedOn { matched };
                    (told.message).adding(|| Some(added), |message| message.add_aside(&said));
                }
                &Aside::ItsLambdaFits(constructor, lacks) => {
                    use antt_tree::finding::TypeMismatch::{
                        ConstructorBuildsAnotherType as Builds, OfATerm,
                    };
                    use antt_tree::finding::{Matter, parts::Solvers::OutOfScope};
                    let why = match &it.matter {
                        Matter::TypeMismatch(OfATerm { reason, .. } | Builds { reason, .. })
                            if matches!(reason.as_deref(), Some(OutOfScope { .. })) =>
                        {
                            "and its type cannot depend on what is missing"
                        }
                        _ => "whose type is compared as a whole",
                    };
                    let (name, s) = (self.named(constructor), if lacks == 1 { "" } else { "s" });
                    let name = crate::names::shown(name.spelled());
                    told.message.prepend(format!(
                        "`{name}` lacks {lacks} argument{s}, so it is a plain function, {why}: "
                    ));
                    told.message.advise("write it as a λ that gives it what it lacks (a tactic's call beneath that λ sees its variables)".to_string());
                }
                Aside::BlankIsNotFixed(..) => {}
                &Aside::OfABlocksParameter(x) => {
                    let x = self.named(Thing::Var(x));
                    told.message.prepend(format!(
                        "of the block's parameter `{}`, which this name takes: ",
                        crate::names::shown(x.spelled())
                    ));
                }
            }
        }
        let mut open = Vec::new();
        // (a refusal of a call that changes an argument names that itself)
        let advised = told
            .message
            .advice()
            .map(crate::message::antt_syntax::parts)
            .unwrap_or_default();
        for aside in it
            .asides
            .iter()
            .filter(|_| it.code() == "match-not-structural")
        {
            if let &Aside::BlankIsNotFixed(call, _, left_out, nth) = aside {
                let what = match left_out {
                    Thing::None => format!("argument {nth}, in place of the `_`,"),
                    _ => format!("`{}`", self.binder(left_out).given("…")),
                };
                let said = format!(
                    "{what} in the call `{}`",
                    self.el.written_briefly(span(call))
                );
                let new = !open.contains(&said) && !advised.contains(what.trim_start_matches('`'));
                open.extend(new.then_some(said));
            }
        }
        if !open.is_empty() {
            told.message = told.message.without_the_advice();
            told.message.advise(format!(
                "write {}: what antt finds there can change when a variable is given a value, so it reads no argument that the calls leave out",
                open.join(", ")
            ));
        }
        told
    }

    /// A call that differs at a blank is told as one that leaves the argument to a tactic.
    pub(super) fn left_to_a_tactic(&self, differs: ElabError) -> ElabError {
        use crate::matter::{Matter, not_structural::Finding as F};
        if let Some(Matter::NotStructural(it)) = differs.message.matter()
            && let F::MatchCallChangesAnArgumentThatTheRecursionKeeps {
                of, call, argument, ..
            } = &**it
        {
            let (of, call, argument) = (of.clone(), call.clone(), *argument);
            let it =
                F::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps { of, call, argument };
            return ElabError::of(differs.span, it);
        }
        differs
    }

    /// The `elim` at this place. Several nodes may share a place (in a `do` block, or in a host's tree): then the smallest that holds the text in hand is taken.
    /// With `around`, that text itself does not count as holding it.
    fn form_at(&mut self, at: Place, around: bool) -> Option<crate::ast::TmRef> {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let (tree, in_hand) = (self.tree, self.in_hand);
        let placed = |&e: &Node| matches!(tree[e], Text::Elim { .. }) && tree.at(e) == at;
        let apart_and_size = |&e: &Node| {
            let (mut holds, mut size) = (false, 0usize);
            tree.walk(e, |part| {
                (holds, size) = (
                    holds || Some(part) == in_hand && !(around && part == e),
                    size + 1,
                );
                true
            });
            (!holds, size)
        };
        let form = (0..tree.tms())
            .map(Node::new)
            .filter(placed)
            .min_by_key(apart_and_size)?;
        Some(self.node_of(form))
    }

    pub(super) fn of_a_match(&mut self, it: &Refused, in_a_copy: Option<ElabError>) -> ElabError {
        let (outer, here) = (self.cx(it.outer), self.place_of(it.case.here).0);
        let (failed, at) = (self.case(&it.case).0, span(it.at));
        let missing = Vec::from_iter(it.missing.iter().map(|case| self.case(case)));
        let calls = (it.case.calls.clone()).and_then(|calls| {
            let calls = calls.map(|t| self.made.told.shown[t.0 as usize].0);
            self.calls(&here, &calls)
        });
        let mut members = Vec::new();
        for &(d, ty) in &it.members {
            let (scoped, ty) = (self.back.decls[d.ix()], self.val(ty));
            let ScopedKind::Function {
                name,
                ty: text,
                clauses,
            } = &scoped.kind
            else {
                unreachable!("a function")
            };
            self.el.in_arena(&scoped.ast);
            members.push((&scoped.ast, clauses, self.el.skeleton(*text), ty, *name));
        }
        let told_at = span(it.case.taken.at);
        let in_a_clause = members
            .iter()
            .find(|m| m.1.iter().any(|c| c.span.covers(told_at)));
        if let Some(its) = in_a_clause.or(members.first()) {
            self.el.in_arena(its.0);
        }
        self.stands_in(&here);
        let form = members
            .is_empty()
            .then(|| self.form_at(it.at, in_a_copy.is_some()));
        if self.lacks || form == Some(None) {
            self.lacks = in_a_copy.is_none();
            return in_a_copy.unwrap_or_else(|| ElabError::internal(at, ""));
        }
        let declared = members
            .iter()
            .map(|(ast, clauses, skeleton, ty, name)| ByClauses {
                ast,
                clauses,
                skeleton,
                ty: *ty,
                name: *name,
                at: self.el.toks.span(*name),
            });
        let of = form
            .flatten()
            .map_or_else(|| Ok(Vec::from_iter(declared)), Err);
        let con = |Con { data, con }| ConRef {
            data: DataId(data),
            con,
        };
        let told = AsTold {
            outer,
            of,
            cases_of: it.cases_of.map(con),
            serving: it.serving.map(|callee| (span(it.case.taken.at), callee)),
            names: self.back.vars.clone(),
            missing,
            calls,
            in_a_copy,
        };
        let mut told = as_told(self.el, self.st, told, failed);
        if let Some(more) = it.unlisted {
            told.message.append(match more {
                0 => "; this case is long, so antt stopped there, and more cases may be missing".into(),
                1 => "; at least 1 more is missing, which antt didn't list because the cases are long".into(),
                _ => format!("; at least {more} more are missing, which antt didn't list because the cases are long"),
            });
        }
        told
    }
}
