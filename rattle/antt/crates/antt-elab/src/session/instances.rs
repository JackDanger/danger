// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the session reads off a group, and writes into its copy, for the look-up of instances (spec §4.11a).

use crate::ast::{
    ArgLabel, ArgPat, Binder, BinderKind, GlobalId, ImplicitBinder, LamBinder, LetPat, Pat,
    PatHead, Tm,
};
use crate::names::Origin;
use crate::scope::{ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::TokIx;

/// The binders of a constructor's fields.
pub(crate) type Fields<'f> = &'f dyn Fn(GlobalId) -> &'f [Option<ImplicitBinder>];

/// The `⦃x⦄` among the fields of the constructors that `head` may be, each with its constructor and its position.
fn instance_fields<'f>(
    head: &PatHead,
    fields: Fields<'f>,
) -> impl Iterator<Item = (&'f ImplicitBinder, (GlobalId, usize))> {
    let candidates = match head {
        PatHead::Con(these) | PatHead::As(_, these) => &these[..],
        PatHead::Sibling(_) | PatHead::Def(_) | PatHead::Rest => &[],
    };
    let of = move |c: &GlobalId| {
        let (c, all) = (*c, fields(*c).iter().enumerate());
        all.filter_map(move |(k, b)| Some((b.as_ref().filter(|b| b.instance)?, (c, k))))
    };
    candidates.iter().flat_map(of)
}

/// Each field `⦃x⦄` that the pattern of `head` passes over, or writes `⦃x = _⦄`, gets a name in `pats` that no text can write, as an argument does
/// ([`Scoped::name_the_instances_passed_over`]). Which constructor the pattern means is not known yet, so each that it may mean has its fields named.
pub(crate) fn name_the_fields(
    (head, at): (&PatHead, Span),
    pats: &mut Vec<ArgPat>,
    tk: Toks<'_>,
    fields: Fields<'_>,
) {
    for pat in pats.iter_mut() {
        if let ArgPat::Named(label, blank @ Pat::Anon(_)) = pat
            && label.instance
        {
            *blank = Pat::Var(tk.tokens().twin_of(tk.src(), label.tok));
        }
    }
    for (field, (c, k)) in instance_fields(head, fields) {
        // (a label is for the first field of its name)
        let first = !fields(c)[..k].iter().flatten().any(|b| b == field);
        let takes = |x: ArgLabel| first && field.takes(x, tk.text(x.tok));
        let (written, _) = ArgPat::written_and_passed_over(pats);
        if !(written.iter()).any(|p| matches!(p, ArgPat::Named(x, _) if takes(*x))) {
            let mut explicit = fields(c)[..k].iter().filter(|b| b.is_none()).count();
            let earlier = |p: &&ArgPat| match p {
                ArgPat::Explicit(_) => explicit.checked_sub(1).map(|it| explicit = it).is_some(),
                ArgPat::Named(x, _) => {
                    (fields(c)[..k].iter().flatten()).any(|b| b.takes(*x, tk.text(x.tok)))
                }
            };
            let before = written.iter().take_while(earlier).count();
            let tok = (tk.tokens()).field_passed_over(&field.name, (c.0, k, before), at);
            let instance = true;
            pats.push(ArgPat::Named(ArgLabel { tok, instance }, Pat::Var(tok)));
        }
    }
}

impl Scoped {
    /// [`name_the_fields`] in each of its own patterns.
    pub(super) fn name_the_fields_passed_over(&mut self, tk: Toks<'_>, fields: Fields<'_>) {
        let (mut args, mut todo): (Vec<&mut Vec<ArgPat>>, Vec<&mut Pat>) = Default::default();
        if let ScopedKind::Function { clauses, .. } = &mut self.kind {
            args.extend(clauses.iter_mut().filter_map(|c| match &mut c.lhs {
                ClauseLhs::Patterns { pats, .. } => Some(pats),
                ClauseLhs::Alias => None,
            }));
        }
        for tm in self.ast.terms_mut() {
            let Tm::Elim { cases, .. } = tm else { continue };
            for case in cases {
                name_the_fields((&case.con, case.con_span), &mut case.pats, tk, fields);
                args.push(&mut case.pats);
            }
        }
        loop {
            let each = args.drain(..).flatten();
            todo.extend(each.map(|(ArgPat::Explicit(p) | ArgPat::Named(_, p))| p));
            match todo.pop() {
                Some(Pat::Con { con, span, pats }) => {
                    name_the_fields((con, *span), pats, tk, fields);
                    args.push(pats);
                }
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {}
                None => return,
            }
        }
    }

    /// Whether it declares something `pub`. A function under a generated name is in no module's table.
    pub(super) fn declares_something_public(&self, tk: Toks<'_>) -> bool {
        let generated = |g: &Scoped| matches!(g.kind, ScopedKind::Function { name, .. } if matches!(tk.origin(name), Origin::Generated { .. }));
        let public = |g: &Scoped| !g.private && !generated(g);
        match &self.kind {
            ScopedKind::Mutual(members) => !self.private && members.iter().any(public),
            _ => public(self),
        }
    }

    /// The terms of its arena that are part of it.
    pub(super) fn terms_in_use(&self) -> Vec<&Tm> {
        let reached = self.ast.reached_from(self.roots());
        let all = self.ast.terms().zip(reached);
        all.filter_map(|(tm, reached)| reached.then_some(tm))
            .collect()
    }

    /// The names that it binds itself in `⦃ ⦄` or by `let instance`, in its parameters and patterns or in the given `terms` of its arena: not those of the groups below it. And whether it matches a constructor that has a field in `⦃ ⦄`.
    pub(super) fn instance_binders<'g>(
        &'g self,
        terms: impl IntoIterator<Item = &'g Tm>,
        fields: Fields<'_>,
    ) -> (Vec<TokIx>, bool) {
        let has_one = |head: &PatHead| instance_fields(head, fields).next().is_some();
        let mut matches_one = false;
        let (mut found, mut args): (Vec<TokIx>, Vec<&ArgPat>) = Default::default();
        let mut telescopes: Vec<&[Binder]> = self.modules.iter().map(|m| &m.1[..]).collect();
        match &self.kind {
            ScopedKind::Data(d) => telescopes.push(&d.params),
            ScopedKind::Record(r) => telescopes.push(&r.params),
            ScopedKind::Function { clauses, .. } => {
                for clause in clauses {
                    if let ClauseLhs::Patterns { pats, .. } = &clause.lhs {
                        args.extend(pats);
                    }
                }
            }
            ScopedKind::Mutual(_) | ScopedKind::Open { .. } | ScopedKind::Ruleset { .. } => {}
        }
        for tm in terms {
            match tm {
                Tm::Pi(binders, _) => telescopes.push(binders),
                Tm::Lam(binders, _) => found.extend(binders.iter().filter_map(|b| match b {
                    LamBinder::Implicit { field, name } if field.instance => Some(*name),
                    _ => None,
                })),
                Tm::Let {
                    pat: LetPat::Instance(name),
                    ..
                } => found.push(*name),
                Tm::Elim { cases, .. } => {
                    matches_one |= cases.iter().any(|c| has_one(&c.con));
                    args.extend(cases.iter().flat_map(|c| &c.pats));
                }
                _ => {}
            }
        }
        let binders = telescopes.into_iter().flatten();
        found.extend(binders.filter_map(|b| b.name.filter(|_| b.kind == BinderKind::Instance)));
        let mut todo = Vec::new();
        loop {
            for arg in args.drain(..) {
                match arg {
                    ArgPat::Named(label, Pat::Var(name)) if label.instance => found.push(*name),
                    ArgPat::Explicit(p) | ArgPat::Named(_, p) => todo.push(p),
                }
            }
            match todo.pop() {
                Some(Pat::Con { con, pats, .. }) => {
                    matches_one |= has_one(con);
                    args.extend(pats);
                }
                Some(Pat::Tuple(parts) | Pat::Record(.., parts)) => todo.extend(parts),
                Some(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {}
                None => return (found, matches_one),
            }
        }
    }

    /// Each `⦃x⦄` of its signature that a clause's left-hand side passes over, or writes `⦃x = _⦄`, gets a name there that no text can write: so whoever reads the clause binds it, and every reading by one name.
    /// What lies further on is bound where the body is checked.
    pub(super) fn name_the_instances_passed_over(&mut self, tk: Toks<'_>) {
        let ScopedKind::Function { ty, clauses, .. } = &mut self.kind else {
            return;
        };
        let (ast, mut binders, mut rest) = (&self.ast, Vec::new(), *ty);
        while let Tm::Pi(these, cod) = ast.get(rest) {
            binders.extend(these.iter().map(|b| (b.kind, b.name)));
            rest = *cod;
        }
        let explicit_from = |k: usize| {
            (k..binders.len())
                .find(|k| binders[*k].0 == BinderKind::Explicit)
                .unwrap_or(binders.len())
        };
        // (The position that is taken by a label, or by what has none, from `k` on. A label that fits nothing is the elaborator's to refuse.)
        let taken = |k: usize, label: Option<ArgLabel>| match label {
            None => Some(explicit_from(k)),
            Some(label) => (k..explicit_from(k)).find(|k| {
                let binder =
                    (binders[*k].1).and_then(|x| ImplicitBinder::of(binders[*k].0, tk.text(x)));
                binder.is_some_and(|it| it.takes(label, tk.text(label.tok)))
            }),
        };
        let instances = |from: usize, to: usize| {
            let passed = binders[from.min(to)..to].iter();
            passed.filter_map(|(kind, x)| {
                let tok = x.filter(|_| *kind == BinderKind::Instance)?;
                Some(ArgLabel {
                    tok,
                    instance: true,
                })
            })
        };
        let twin = |label: ArgLabel| tk.tokens().twin_of(tk.src(), label.tok);
        let pattern = |label: ArgLabel| ArgPat::Named(label, Pat::Var(twin(label)));
        if instances(0, binders.len()).next().is_none() {
            return;
        }
        // per clause: the position after its patterns, and the first after that which is explicit or which its body's λ names
        let mut reached = Vec::with_capacity(clauses.len());
        // (What one clause names on its left, or its `where` block is to have, is an argument of them all, which a λ of another can then not name.)
        let mut on_the_left = 0;
        for clause in clauses.iter_mut() {
            let mut k = 0;
            if let ClauseLhs::Patterns { pats, .. } = &mut clause.lhs {
                for pat in std::mem::take(pats) {
                    let label = match &pat {
                        ArgPat::Explicit(_) => None,
                        ArgPat::Named(label, _) => Some(*label),
                    };
                    if let Some(at) = taken(k, label) {
                        pats.extend(instances(k, at).map(pattern));
                        k = binders.len().min(at + 1);
                    }
                    pats.push(match pat {
                        ArgPat::Named(label, Pat::Anon(_)) if label.instance => pattern(label),
                        pat => pat,
                    });
                }
            }
            let by_a_lambda = match ast.get(clause.body) {
                Tm::Lam(bs, _) if let [LamBinder::Implicit { field, .. }, ..] = bs[..] => {
                    taken(k, Some(field)).or(Some(k))
                }
                _ => None,
            };
            let until = by_a_lambda.unwrap_or(explicit_from(k));
            let last = (k..until).rfind(|k| binders[*k].0 == BinderKind::Instance);
            let for_its_block = last.filter(|_| !clause.where_.is_empty());
            on_the_left = on_the_left.max(for_its_block.map_or(k, |last| last + 1));
            reached.push((k, until));
        }
        let before_a_lambda = reached.iter().map(|it| it.1).min().unwrap_or(0);
        for (clause, (k, until)) in clauses.iter_mut().zip(reached) {
            let until = until.min(on_the_left.max(before_a_lambda)).max(k);
            let trailing: Vec<ArgPat> = instances(k, until).map(pattern).collect();
            match &mut clause.lhs {
                ClauseLhs::Patterns { pats, .. } => pats.extend(trailing),
                ClauseLhs::Alias if trailing.is_empty() => {}
                alias => {
                    *alias = ClauseLhs::Patterns {
                        pats: trailing,
                        head_parts: Vec::new(),
                    }
                }
            }
        }
    }
}
