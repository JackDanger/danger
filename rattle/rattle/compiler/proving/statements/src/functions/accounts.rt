// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads rules off a spec whose triples bind the thread's account.
//!
//! Under `acquiring` and `releasing`, the four plain clauses leave the account out, and `f-debt` says what
//! changes. Under any other triple they are for a caller whose account is left alone, and `f-rule` is the
//! triple itself.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::Function;
use super::specs::{is_picked_partial, is_triple, raised};
use crate::Error;
use crate::closures::account::condition_of_rule;
use crate::names::{Named, logic, quote_bool};
use crate::stating::Stated;
use crate::terms::{Binding, Selection};
use antt::{Product, Term};

impl<'w, 'a> Function<'w, 'a> {
    pub(super) fn define_change_rules(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let (count, summary) = (self.define_change_triples(stated, text)?, self.summary);
        for keyword in ["requires", "ensures", "total_if", "allows"] {
            if summary.binds_account() && keyword != "allows" {
                self.define_kept_clause(stated, keyword)?;
            } else {
                self.define_by_rules(stated, keyword, count)?;
            }
        }
        self.define_panics_by_limit(stated)
    }

    /// Defines `f-triple-0` and so on, and then `f-rule` or `f-debt`. Gives the number of triples.
    pub(super) fn define_change_triples(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<usize, Error>
        panics_only_if { AnttMayPanic }
    {
        let (product, summary) = (Product::new(text.as_str()), self.summary);
        let mut count: usize = 0;
        for factor in &product.factors {
            if is_triple(factor) {
                let triple = self.written.part_of(text, factor)?;
                let triple = Term::let_in(&product.variable, logic("no_ghosts"), triple);
                self.define_change_rule(stated, count, &factor.head, triple)?;
                count = count.saturating_add(1);
            }
        }

        if summary.binds_account() {
            self.define_picked_text(stated, count)?;
            self.define_picked_rule(stated, &product, count)?;
        } else {
            let binders = self.terms.bind(Selection::Plain, 0)?;
            let (ty, debt) = (self.debt_reader()?, Term::project(self.rule(0)?, "debt"));
            self.written
                .define(stated, self.library, "debt", binders, ty, debt);
        }
        Ok(count)
    }

    fn define_change_rule(
        &mut self,
        stated: &mut Stated,
        index: usize,
        head: &str,
        triple: Term,
    ) -> Result<(), Error> {
        let summary = self.summary;
        if !summary.releases() {
            self.define_text(stated, index, head, triple)?;
            return self.define_raised_rule(stated, index, head);
        }

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let arguments = self.value_binders(Named::new(), false)?;
        let as_rule = logic("as_releasing").apply(self.debt_reader()?);
        let as_rule = self
            .at_clause_types(as_rule)?
            .apply(arguments.lambdas(logic("Trivial")))
            .apply(
                self.value_binders(Named::new(), true)?
                    .lambdas(logic("Trivial")),
            );
        let ty = logic("GuardRule").apply(self.debt_reader()?);
        let (ty, body) = (
            self.at_clause_types(ty)?,
            self.with_members(Term::let_in(head, as_rule, triple))?,
        );
        self.written.define(
            stated,
            self.library,
            &format!("triple-{index}"),
            binders,
            ty,
            body,
        );
        Ok(())
    }

    /// `f-triple-0`, from the parts of its text.
    fn define_raised_rule(
        &mut self,
        stated: &mut Stated,
        index: usize,
        head: &str,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (first, count) = (Term::project(self.text(index)?, "first"), binders.len());
        let (second, last) = (
            self.raised_part(index, "second", count)?,
            self.raised_part(index, "last", count)?,
        );
        let arguments = self.value_binders(Named::new(), false)?;

        let summary = self.summary;
        let (ty, rule) = if summary.acquires {
            let ty = logic("GuardRule").apply(self.debt_reader()?);
            let rule = Named::new()
                .with("debt", self.extra_part(index)?)
                .with("requires", arguments.lambdas(logic("Trivial")))
                .with("ensures", last)
                .with("total_if", second)
                .with("allows", first);
            (self.at_clause_types(ty)?, rule)
        } else {
            let is_total = head == "total_triple";
            let ends = self
                .value_binders(Named::new().with("_", logic("Account")), false)?
                .lambdas(logic(if is_total { "Trivial" } else { "Never" }));
            let rule = Named::new()
                .with("requires", second)
                .with("ensures", last)
                .with("total_if", ends)
                .with("allows", first.apply(Named::new().into_record()))
                .with("serves_in_debt", quote_bool(!is_total));
            (self.at_change_types(logic("ChangeRule"))?, rule)
        };
        let part = format!("triple-{index}");
        self.written.define(stated, self.library, &part, binders, ty, rule.into_record());
        Ok(())
    }

    /// The type of `f-debt`, which reads the result or else the parameters.
    pub(super) fn debt_reader(&mut self) -> Result<Term, Error> {
        let summary = self.summary;
        let read = if summary.acquires {
            Named::new().with("result", self.result_value_type()?)
        } else {
            self.parameter_binders(Named::new(), false)?
        };
        Ok(read.into_pis(logic("Debt")))
    }

    fn result_value_type(&mut self) -> Result<Term, Error> {
        let (result_type, _) = self
            .terms
            .split_signature(self.header, &self.terms.scope.own())?;
        self.terms.value_type(&result_type)
    }

    fn at_change_types(&mut self, head: Term) -> Result<Term, Error> {
        let condition = self.value_binders(Named::new(), false)?;
        let limit = self.value_binders(Named::new(), false)?;
        let promise = self
            .value_binders(Named::new(), true)?
            .with("_", logic("Account"));
        Ok(
            head.apply(condition.into_pis(Term::UniverseAboveLevel(0)))
                .apply(limit.into_pis(logic("Effects")))
                .apply(promise.into_pis(Term::UniverseAboveLevel(0))),
        )
    }

    /// `f-rule T .. ghosts`
    fn define_picked_rule(
        &mut self,
        stated: &mut Stated,
        product: &Product,
        count: usize,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;
        let (at, inside) = (binders.len(), binders.len().saturating_add(ghosts.len()));

        let mut rule = Named::new();
        for (field, part) in [("requires", "second"), ("ensures", "last")] {
            let written = Term::project(self.picked_text(count, at)?, part);
            rule.push(field, raised(written, inside, self.part_binders(part)?));
        }
        let ends = self.picked_ending(product, at, inside)?;
        let ends = self.part_binders("second")?.lambdas(ends);
        let allows = self.picked_limit(count, at)?;
        let rule = rule
            .with("total_if", ends)
            .with("allows", allows)
            .with("serves_in_debt", is_picked_partial(product, at));

        let body = ghosts.lambdas(rule.into_record());
        let ty = ghosts.into_pis(self.at_change_types(logic("ChangeRule"))?);
        self.written
            .define(stated, self.library, "rule", binders, ty, body);
        Ok(())
    }

    /// `f-rule` and `f-locking`, for the method of a closure whose spec binds the account.
    pub(super) fn define_closure_rule(&mut self, stated: &mut Stated) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let (written, library, own) = (self.written, self.library, self.terms.scope.own());
        let signature = self.terms.signature(self.header, &own)?;
        let ([output, _, tuple], true) = (signature.as_slice(), written.item.name() == "call_once")
        else {
            return Err(Error::MisplacedSpec);
        };

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;
        let depth = binders.len().saturating_add(ghosts.len());
        let mut rule = Named::new();
        for keyword in ["requires", "ensures"] {
            let types = (tuple, output);
            rule.push(
                keyword,
                condition_of_rule(written, &mut self.terms, keyword, types, depth)?,
            );
        }
        let rule = rule
            .with(
                "total_if",
                self.part_binders("second")?.lambdas(logic("Trivial")),
            )
            .with("allows", self.own_part("allows")?)
            .with("serves_in_debt", quote_bool(false));
        let body = ghosts.lambdas(rule.into_record());
        let ty = ghosts.into_pis(self.at_change_types(logic("ChangeRule"))?);
        written.define(stated, library, "rule", binders, ty, body);

        self.terms.binding = Binding::Record(1);
        let change = self
            .terms
            .apply_to_signature(logic("changes_by"), library, self.header, &own, 2)?;
        let given = logic("given_rule").apply(self.own_part("rule")?.apply(logic("no_ghosts")));
        let change = change.apply(Term::lambda("κ", given));
        let contract = Named::new()
            .with("function", library.cite(written.item, "contract"))
            .with(
                "change",
                Term::lambda("this-declarations", Term::lambda("_", change)),
            );
        let ty = logic("ChangingContract");
        written.define(
            stated,
            library,
            "locking",
            Named::new(),
            ty,
            contract.into_record(),
        );
        Ok(())
    }

    pub(super) fn own_part(&mut self, part: &str) -> Result<Term, Error> {
        let own = self.terms.scope.own();
        self.terms.cite(
            self.library,
            self.written.item,
            part,
            &own,
            Selection::Plain,
        )
    }

    fn define_kept_clause(&mut self, stated: &mut Stated, keyword: &str) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let takes_ghosts = keyword != "total_if" || !self.ghosts().is_empty();
        let (ghosts, _) = if takes_ghosts {
            self.ghost_parameters(binders.len())?
        } else {
            (Named::new(), Named::new())
        };

        let this_call = binders.len().saturating_add(ghosts.len());
        let after_arguments = this_call.saturating_add(
            self.value_binders(Named::new(), false)?.len(),
        );
        let values = self.value_binders(ghosts, keyword == "ensures")?;
        let account = binders.len().saturating_add(values.len());

        let mut claim = logic(&format!("Kept-{keyword}")).apply(self.result_value_type()?);
        for field in ["requires", "total_if", "ensures"] {
            let picked = if takes_ghosts {
                Term::Local(binders.len())
            } else {
                logic("no_ghosts")
            };
            let rule = self.own_part("rule")?.apply(picked);
            let mut clause = Term::project(rule, field).apply(Term::Local(account));
            for variable in this_call..after_arguments {
                clause = clause.apply(Term::Local(variable));
            }
            claim = claim.apply(Term::lambda("account", clause));
        }
        if keyword == "ensures" {
            claim = claim.apply(Term::Local(after_arguments));
        } else if keyword == "total_if" {
            claim = claim.apply(Term::Local(this_call));
        }

        let body = values.lambdas(claim);
        self.written.define(
            stated,
            self.library,
            keyword,
            binders,
            values.into_pis(Term::UniverseAboveLevel(0)),
            body,
        );
        Ok(())
    }

    /// The logic's `WrittenChange`, at the ghosts in this variable.
    pub(super) fn written_change(&mut self, ghosts: usize) -> Result<Term, Error> {
        let summary = self.summary;
        if summary.binds_account() {
            return Ok(logic("written_change").apply(
                self.own_part("rule")?.apply(Term::Local(ghosts)),
            ));
        }

        let allows = Term::project(self.rule(0)?, "allows");
        if !summary.acquires {
            return Ok(
                logic("releasing_rule")
                    .apply(allows)
                    .apply(self.own_part("debt")?),
            );
        }
        Ok(
            logic("acquiring_rule")
                .apply(allows)
                .apply(self.own_part("debt")?)
                .apply(self.own_part("total_if")?)
                .apply(self.own_part("ensures")?.apply(Term::Local(ghosts))),
        )
    }
}
