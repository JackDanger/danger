// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows that a type argument is live, from its lifetimes and the tokens of its variables.
//!
//! As in `outliving.rt`, the logic gets its name again, with a mark in place of each of those.

use super::Need;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::relaxed::{Span, substituted};
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::terms::expr::{Expr, Node, count};
use crate::terms::instances::Type;
use base::ItemPath;
use statements::{Form, Region, Scope, Sort};
use types::{DataRef, Head, HeadRef, LangItem};

/// What the logic's `life_in` reaches in a type.
#[derive(Drop)]
struct Reached<'a> {
    lifetimes: Vec<Expr<'a>>,
    variables: Vec<Type<'a>>,
}

/// The logic reaches only some of the types in a `dyn`'s bounds.
#[derive(Clone, Copy)]
enum InDyns {
    Entered,
    Skipped,
}

/// A type's name without and with marks, and each mark's lifetime and need.
#[derive(Drop)]
pub(crate) struct Marked<'a> {
    names: [Expr<'a>; 2],
    lives: Vec<Expr<'a>>,
    needs: Vec<Need<'a>>,
}

/// A lifetime or a variable's token, which lasts for as long as some type lives.
#[derive(Clone, Copy)]
pub(crate) struct KeptAlive<'a> {
    pub(crate) life: Expr<'a>,
    pub(crate) proof: Expr<'a>,
    pub(crate) is_token: bool,
}

impl<'a> Builder<'a> {
    /// By the function's own constraint, if it has one for this type.
    pub(crate) fn show_lives(&mut self, ty: &Type<'a>, span: Span<'a>) -> Showing<'a> {
        if let Some(given) = self.token_from_pointer(ty, span) {
            let x = self.exprs;
            return Ok(Next::Shown(x.call("relaxed_lasts", &[x.refl(), given])));
        }

        let need = Need::TypeLives(ty.clone());
        let Some((position, constraint)) = &self.own_constraint(&need) else {
            return self.show_type_lasts(ty, span);
        };
        Ok(Next::Shown(self.show_own_at(*position, constraint, &need, span)?))
    }

    /// A pointer's code gets it from each call, if the pointer's signature has this variable.
    fn token_from_pointer(&self, ty: &Type<'a>, span: Span<'a>) -> Option<Expr<'a>> {
        let (during, tokens) = self.calling.described.pointer_tokens.as_ref()?;
        if span != Span::Throughout(*during) {
            return None;
        }

        let (x, wanted) = (self.exprs, self.token_of(ty));
        let mut rest = x.the("tokens");
        for token in tokens {
            if *token == wanted {
                return Some(x.field(rest, "0"));
            }
            rest = x.field(rest, "1");
        }
        None
    }

    fn token_of(&self, ty: &Type<'a>) -> Expr<'a> {
        self.tokens_lemma("life_in", &[self.type_name(ty)])
    }

    /// The converse of `show_lives`. It leaves out a variable that takes lifetimes.
    pub(crate) fn kept_alive_by(
        &mut self,
        ty: &Type<'a>,
    ) -> Result<Vec<KeptAlive<'a>>, Unsupported> {
        let (x, marked) = (self.exprs, self.with_marks(ty, &[])?);
        let (surely, mut tokens) = (self.reached_in(ty, InDyns::Skipped)?, Vec::new());
        for variable in &surely.variables {
            if self.lifetimes_in(variable).is_empty() {
                tokens.push(self.token_of(variable));
            }
        }

        let ([name, with_marks], mut all) = (marked.names, Vec::new());
        let rule = self.tokens_lemma(
            "outlived_by_mark",
            &[name, with_marks, x.list(&marked.lives)],
        );
        for (mark, &life) in marked.lives.iter().enumerate() {
            let is_token = tokens.contains(&life);
            if is_token || surely.lifetimes.contains(&life) {
                all.push(KeptAlive {
                    life,
                    proof: x.apply(rule, &[x.number(count(mark)), x.refl(), x.refl()]),
                    is_token,
                });
            }
        }
        Ok(all)
    }

    pub(crate) fn show_type_lasts(&mut self, ty: &Type<'a>, span: Span<'a>) -> Showing<'a> {
        if self.is_assumed(ty) {
            if self.comes_from_a_dyn(ty)? {
                return Ok(Next::Shown(self.future_lasts(ty)));
            }
            return self.show_family_lasts(ty, span);
        }
        let marked = self.with_marks(ty, &[])?;
        Ok(self.lasts_by_marks(marked.names, &marked, span))
    }

    /// The `picked` variables get none.
    pub(crate) fn with_marks(
        &mut self,
        ty: &Type<'a>,
        picked: &[Type<'a>],
    ) -> Result<Marked<'a>, Unsupported> {
        let (x, name) = (self.exprs, self.type_name(ty));
        let reached = self.reached_in(ty, InDyns::Entered)?;

        let (mut lives, mut marks, mut needs) = (Vec::new(), Vec::new(), Vec::new());
        for variable in &reached.variables {
            if picked.iter().any(|it| it.head == variable.head) {
                continue;
            }
            let (source, mark) = (
                self.source_of_variable(variable)?,
                x.number(count(lives.len())),
            );
            marks.push((source, self.tokens_lemma("as_mark", &[mark, source])));
            lives.push(self.tokens_lemma("life_in", &[self.type_name(variable)]));
            needs.push(Need::TypeLives(variable.clone()));
        }
        for &lifetime in &reached.lifetimes {
            // A type that a bound fixes has the function's own lifetime in place of its position.
            let mark = x.list(&[x.number(count(lives.len()))]);
            marks.push((lifetime, mark));
            marks.push((self.at_bound_lifetimes(lifetime), mark));
            lives.push(lifetime);
            needs.push(Need::Lasts(lifetime));
        }

        let marked = if marks.is_empty() {
            name
        } else {
            substituted(x, name, &marks)
        };
        Ok(Marked {
            names: [name, marked],
            lives,
            needs,
        })
    }

    /// The rule takes that each of these needs is met if the given ones are.
    pub(crate) fn entailed_by_marks(
        &mut self,
        ty: &Type<'a>,
    ) -> Result<(Expr<'a>, Vec<Need<'a>>), Unsupported> {
        let (x, marked) = (self.exprs, self.with_marks(ty, &[])?);
        let [name, with_marks] = marked.names;
        let arguments = [name, with_marks, x.list(&marked.lives), x.refl(), x.refl()];
        Ok((
            x.call("entailed_by_marks", &arguments),
            marked.needs.clone(),
        ))
    }

    fn lasts_by_marks(
        &self,
        names: [Expr<'a>; 2],
        marked: &Marked<'a>,
        span: Span<'a>,
    ) -> Next<'a> {
        let x = self.exprs;
        if marked.needs.is_empty() {
            return Next::Shown(x.call("lasts_always", &[x.refl()]));
        }
        let arguments = [
            names[0],
            names[1],
            x.list(&marked.lives),
            x.refl(),
            x.refl(),
        ];
        after_each(
            &marked.needs,
            span,
            self.tokens_lemma("lasts_by_marks", &arguments),
        )
    }

    // An opened `dyn` promises a token for each of its types but its futures

    pub(crate) fn comes_from_a_dyn(&self, variable: &Type<'a>) -> Result<bool, Unsupported> {
        let (terms, value, _) = self.in_own_scope(variable)?;
        Ok(matches!(value.form(), Form::Variable(slot) if terms.is_opened(slot.index)))
    }

    fn future_lasts(&mut self, future: &Type<'a>) -> Expr<'a> {
        let (x, mut unsealed) = (self.exprs, Vec::new());
        for form in ["opened_future", "plain_future"] {
            unsealed.push((
                self.import(&statements::logic(form), &[]),
                self.tokens_lemma(&format!("unsealed_{form}"), &[]),
            ));
        }
        let name = substituted(x, self.type_name(future), &unsealed);
        self.tokens_lemma("lasts_if_sealed", &[name, x.refl()])
    }

    // Associated types that take types

    fn show_family_lasts(&mut self, ty: &Type<'a>, span: Span<'a>) -> Showing<'a> {
        let x = self.exprs;
        if let Some((fact, needs)) = &self.tokens_of_family(ty)
            && let Node::Apply(function, all) = x.node(self.source_of_variable(ty)?)
            && let Node::Apply(at_types, family) = x.node(function)
            && let Node::Apply(_, others) = x.node(at_types)
        {
            let rule = self.tokens_lemma(
                "lasts_by_family",
                &[others, family, all, x.refl(), *fact],
            );
            return Ok(after_each(needs, span, rule));
        }
        self.unsupported("a call at a type that isn't known to be live")
    }

    /// For an impl's, whose arguments are in the variable `picked`.
    pub(crate) fn lasts_without_arguments(
        &self,
        picked: &str,
        marked: &Marked<'a>,
        span: Span<'a>,
    ) -> Next<'a> {
        let (x, [plain, with_marks]) = (self.exprs, marked.names);
        let alone = [
            self.tokens_lemma("without_arguments", &[x.function(&[picked], plain)]),
            self.tokens_lemma("without_arguments", &[x.function(&[picked], with_marks)]),
        ];
        self.lasts_by_marks(alone, marked, span)
    }

    pub(crate) fn lives_with_arguments(
        &self,
        picked: &str,
        marked: &Marked<'a>,
        taken: usize,
    ) -> Expr<'a> {
        let (x, [plain, with_marks]) = (self.exprs, marked.names);
        let arguments = [
            x.number(count(taken)),
            x.function(&[picked], plain),
            x.function(&[picked], with_marks),
            x.list(&marked.lives),
            x.refl(),
            x.constantly(x.refl()),
        ];
        x.call(
            "has_that_fact",
            &[x.pair(
                x.refl(),
                self.tokens_lemma("lives_with_arguments", &arguments),
            )],
        )
    }

    // What has a mark

    pub(crate) fn has_no_life(&mut self, ty: &Type<'a>) -> Result<bool, Unsupported> {
        let reached = self.reached_in(ty, InDyns::Entered)?;
        Ok(reached.lifetimes.is_empty() && reached.variables.is_empty())
    }

    /// Those that `show_lives` needs.
    pub(crate) fn lifetimes_to_last(
        &mut self,
        ty: &Type<'a>,
    ) -> Result<Vec<Expr<'a>>, Unsupported> {
        Ok(self.reached_in(ty, InDyns::Entered)?.lifetimes.clone())
    }

    fn reached_in(&mut self, root: &Type<'a>, in_dyns: InDyns) -> Result<Reached<'a>, Unsupported> {
        let mut found = Reached {
            lifetimes: Vec::new(),
            variables: Vec::new(),
        };
        let mut pending = vec![root.clone()];
        while let Some(next) = pending.pop() {
            let ty = &next;
            if self.is_assumed(ty) {
                if self.is_a_type(ty)? {
                    found.variables.push(ty.clone());
                }
                continue;
            }
            let data = match ty.named {
                HeadRef::Named(it) => Some(it),
                _ => None,
            };
            if matches!(ty.head, Head::Function { .. } | Head::Pointer { .. })
                || data.is_some_and(|it| it.item().hiding_function().is_some())
                || data.is_some_and(|it| it.item().lang() == Some(LangItem::NonNull))
            {
                continue;
            }

            for (index, &lifetime) in ty.lifetimes.iter().enumerate() {
                if lifetime != self.exprs.list(&[])
                    && !self.is_higher_ranked(lifetime)
                    && !found.lifetimes.contains(&lifetime)
                    && !data.is_some_and(|it| it.outlasts_lifetime(count(index)))
                {
                    found.lifetimes.push(lifetime);
                }
            }
            if matches!((ty.head, in_dyns), (Head::Dyn, InDyns::Skipped)) {
                continue;
            }

            let mut has_witness = false;
            for (index, part) in ty.parts.iter().enumerate() {
                if data.is_some_and(|it| it.outlasts_parameter(count(index))) {
                    continue;
                }
                match self.bound_at(ty.named, index) {
                    Some(_) => has_witness = true,
                    None => pending.push(part.clone()),
                }
            }
            if has_witness
                && let Some(data) = data
            {
                self.add_associated(ty, data, &mut pending);
            }
        }
        Ok(found)
    }

    fn is_a_type(&self, assumed: &Type<'a>) -> Result<bool, Unsupported> {
        let (_, value, _) = self.in_own_scope(assumed)?;
        Ok(match value.form() {
            Form::Variable(slot) => slot.sort != Sort::Const,
            other => !matches!(other, Form::Assumed(_)),
        })
    }

    /// Its name has each one that its fields take from its bounds.
    fn add_associated(
        &mut self,
        ty: &Type<'a>,
        data: DataRef<'a>,
        all: &mut Vec<Type<'a>>,
    ) -> Option<()> {
        let (mut terms, value, variables) = self.in_own_scope(ty).ok()?;
        // This refuses a type whose associated types lead back to it.
        self.tried(terms.source(&value))?;

        let (scope, mut at) = (self.tried(Scope::new(data.item()))?, value.arguments());
        self.tried(terms.scope.fit_witnesses(data.item(), &mut at))?;
        let mut own = self.itself();
        own.lifetimes.clear();
        for &region in &terms.scope.own().regions {
            own.lifetimes.push(match region {
                Region::Slot(_) => self.import_stated(terms.lifetime(region), &variables),
                _ => self.exprs.list(&[]),
            });
        }

        for slot in scope.slots() {
            if slot.sort == Sort::Type
                && let [root, _, ..] = slot.path.as_slice()
                && !data.outlasts_parameter(*root)
            {
                let inner = self.tried(terms.scope.follow(&slot.path, &at))?;
                all.push(self.translate(&mut terms, &inner, &own, &variables));
            }
        }
        Some(())
    }

    fn source_of_variable(&self, variable: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let (mut terms, value, variables) = self.in_own_scope(variable)?;
        Ok(self.import_stated(terms.source(&value), &variables))
    }

    fn tokens_lemma(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        let (x, tokens) = (
            self.exprs,
            ItemPath::root("RattleGlue").child("Proofs").child("Tokens"),
        );
        x.apply(x.global(&tokens, name), arguments)
    }
}

fn after_each<'a>(needs: &[Need<'a>], span: Span<'a>, rule: Expr<'a>) -> Next<'a> {
    let mut goals = Vec::new();
    for need in needs {
        goals.push(Goal::Relaxed(need.clone(), span));
    }
    Next::After(goals, Then::Each(rule))
}
