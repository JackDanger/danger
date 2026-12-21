// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads rules for callers off `spec { λ run. .. }`, which the crate's README describes.
//!
//! Each triple among the conjuncts becomes `requires`, `ensures`, `total_if` and `allows`, as plain clauses
//! do. The author proves the other conjuncts as `f-spec-by_hand`.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

mod triples;

use crate::Error;
use crate::callable::is_raised;
use crate::functions::{Function, Role};
use crate::names::{Named, list, logic, lowered, quote_bool, sort_of, take_from};
use crate::special::generic_names;
use crate::stating::Stated;
use crate::terms::{Binding, Selection};
use antt::{Product, Term};
pub(super) use triples::is_triple;
pub(crate) use triples::{
    check_binders, check_is_alone, check_triples, conjuncts_of, is_one_triple, limits_method,
    only_triple, spec_of, summarize,
};

/// The prelude's words for a limit, which nothing in a header may hide.
pub(crate) const EFFECT_WORDS: [&str; 16] = [
    "all_but",
    "any_effects",
    "at_some",
    "call_named",
    "call_on",
    "futexes",
    "maps_pages",
    "no_effects",
    "only_if",
    "panic",
    "panics",
    "panics_only_if",
    "runs_out_of_heap",
    "spawns",
    "system_calls",
    "unmaps_pages",
];

/// The variables of `λ D g. λ κ R S run rules rest.`
const REGIONS: usize = 2;

/// A rule is under `λ D g. λ κ ghosts.` instead.
const GHOSTS: usize = 3;

const RESOURCES: usize = 3;

const SETTING: usize = 4;

const RUN: usize = 5;

const RULES: usize = 6;

const REST: usize = 7;

impl<'w, 'a> Function<'w, 'a> {
    /// Defines `f-triple-0` and so on, and the clauses by them.
    pub(crate) fn define_rules(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let count = self.define_triples(stated, text)?;
        self.define_picked_text(stated, count)?;
        for keyword in ["requires", "ensures", "allows"] {
            self.define_by_rules(stated, keyword, count)?;
        }
        if count > 1 {
            self.define_picked_ending(stated, &Product::new(text.as_str()))?;
        } else {
            self.define_by_rules(stated, "total_if", count)?;
        }
        self.define_panics_by_limit(stated)
    }

    /// The same for an impl's method, whose other clauses are its trait's.
    pub(crate) fn define_method_rule(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let count = self.define_triples(stated, text)?;
        for keyword in ["requires", "ensures"] {
            self.define_repeats(stated, keyword)?;
        }
        for keyword in ["total_if", "allows"] {
            self.define_by_rules(stated, keyword, count)?;
        }
        self.define_panics_by_limit(stated)
    }

    /// `f-repeats-requires` checks only if that part of the triple computes to the trait's.
    fn define_repeats(&mut self, stated: &mut Stated, keyword: &str) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;

        let of_trait = self.own_part(keyword)?.apply(Term::Local(binders.len()));
        let claim = logic("IsItsTraits")
            .apply(Term::project(self.rule(0)?, keyword))
            .apply(of_trait);
        let body = ghosts.lambdas(logic("is_its_traits"));
        self.written.define(
            stated,
            self.library,
            &format!("repeats-{keyword}"),
            binders,
            ghosts.into_pis(claim),
            body,
        );
        Ok(())
    }

    fn define_triples(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<usize, Error>
        panics_only_if { AnttMayPanic }
    {
        let product = Product::new(text.as_str());
        let mut count: usize = 0;
        for factor in &product.factors {
            if is_triple(factor) {
                let triple = self.written.part_of(text, factor)?;
                let triple = Term::let_in(&product.variable, logic("no_ghosts"), triple);
                if let Role::ImplMethod(..) = self.role {
                    self.define_repeating_rule(stated, &factor.head, triple)?;
                } else {
                    self.define_rule(stated, count, &factor.head, triple)?;
                }
                count = count.saturating_add(1);
            }
        }
        Ok(count)
    }

    /// A spec sees the names that a plain clause does.
    pub(super) fn with_members(&mut self, text: Term) -> Result<Term, Error> {
        Ok(self.members_in_scope()?.into_lets(text))
    }

    /// Defines `f-specified`: the spec as it is written, and why the rules and the other conjuncts give it.
    pub(crate) fn define_specified(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let (written, library, summary) = (self.written, self.library, self.summary);
        let own = self.terms.scope.own();
        let product = Product::new(text.as_str());
        self.terms.binding = Binding::Record(1);

        let (rest, suffice) = if product.factors.is_empty() {
            let whole = self.with_members(written.snippet(text))?;
            (self.of_runs(&[], whole), Term::Local(REST))
        } else {
            (
                self.other_conjuncts(text, &product)?,
                self.each_conjunct(&product)?,
            )
        };

        let of_contract = |field: &str| Term::project(
            library.cite(written.item, "contract"),
            field,
        );
        let head = logic(if summary.is_locking {
            "changing_by"
        } else {
            "specified_by"
        })
        .apply(
            of_contract("at_generics")
                .apply(Term::Local(0))
                .apply(Term::Local(1)),
        );
        let rules = if summary.is_locking {
            let signature = self
                .terms
                .apply_to_signature(head, library, self.header, &own, REGIONS)?;
            signature.apply(Term::lambda("κ", Term::lambda("ghosts", self.written_change(GHOSTS)?)))
        } else {
            self.terms
                .apply_to_clauses(head, written.summaries, self.header, &own, REGIONS)?
        };
        let whole = self.with_members(written.snippet(text))?;
        let instance = rules
            .apply(rest)
            .apply(self.of_runs(&[], whole))
            .apply(self.of_runs(&["_", "_", "_"], suffice));

        let specified = Named::new()
            .with("id", of_contract("id"))
            .with("is_confined", of_contract("is_confined"))
            .with("Generics", of_contract("Generics"))
            .with(
                "at_generics",
                Term::lambda("this-declarations", Term::lambda("_", instance)),
            );
        written.define(
            stated,
            library,
            "specified",
            Named::new(),
            logic("SpecifiedFunction"),
            specified.into_record(),
        );

        if summary.is_locking {
            let changes = logic("changes_from").apply(library.cite(written.item, "specified"));
            written.define(
                stated,
                library,
                "locking",
                Named::new(),
                logic("ChangingContract"),
                changes,
            );
        }
        Ok(())
    }

    fn define_rule(
        &mut self,
        stated: &mut Stated,
        index: usize,
        head: &str,
        triple: Term,
    ) -> Result<(), Error> {
        self.define_text(stated, index, head, triple)?;

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let count = binders.len();
        let arguments = self.value_binders(Named::new(), false)?;
        let ends = arguments.lambdas(self.ending(index, head, count)?);
        let rule = Named::new()
            .with("requires", self.raised_part(index, "second", count)?)
            .with("ensures", self.raised_part(index, "last", count)?)
            .with("total_if", ends)
            .with("allows", Term::project(self.text(index)?, "first"));

        let ty = self.at_clause_types(logic("Rule"))?;
        let part = format!("triple-{index}");
        self.written.define(stated, self.library, &part, binders, ty, rule.into_record());
        Ok(())
    }

    /// An impl's triple repeats its trait's contract, so nothing in it is lifted.
    fn define_repeating_rule(
        &mut self,
        stated: &mut Stated,
        head: &str,
        triple: Term,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let mut as_rule = self.at_clause_types(logic("as_rule"))?;
        if head != "total_if" {
            let ends = logic(if head == "total" { "Trivial" } else { "Never" });
            as_rule = as_rule.apply(self.value_binders(Named::new(), false)?.lambdas(ends));
        }

        let ty = self.at_clause_types(logic("Rule"))?;
        let body = self.with_members(Term::let_in(head, as_rule, triple))?;
        self.written
            .define(stated, self.library, "triple-0", binders, ty, body);
        Ok(())
    }

    /// `f-triple-0-as-written`, whose parts are at their own levels.
    pub(super) fn define_text(
        &mut self,
        stated: &mut Stated,
        index: usize,
        head: &str,
        triple: Term,
    ) -> Result<(), Error> {
        let body = if head == "total_if" || head == "acquiring" {
            self.define_longer_text(stated, index, head, triple)?;
            Term::project(self.own_part(&format!("triple-{index}-whole"))?, "text")
        } else {
            let take_apart = self.at_text_types(logic("triple_text"))?;
            self.with_members(Term::let_in(head, take_apart, triple))?
        };

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let ty = self.at_text_types(logic("TripleText"))?;
        let part = format!("triple-{index}-as-written");
        self.written
            .define(stated, self.library, &part, binders, ty, body);
        Ok(())
    }

    /// `f-triple-0-whole`, for a triple that has one part more.
    fn define_longer_text(
        &mut self,
        stated: &mut Stated,
        index: usize,
        head: &str,
        triple: Term,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let ty = logic("LongerText").apply(self.extra_type()?);
        let take_apart = logic(&format!("{head}_text")).apply(self.extra_type()?);
        let (ty, take_apart) = (self.at_text_types(ty)?, self.at_text_types(take_apart)?);

        let part = format!("triple-{index}-whole");
        let body = self.with_members(Term::let_in(head, take_apart, triple))?;
        self.written
            .define(stated, self.library, &part, binders, ty, body);
        Ok(())
    }

    fn extra_type(&mut self) -> Result<Term, Error> {
        let summary = self.summary;
        if summary.acquires {
            return self.debt_reader();
        }
        Ok(
            self.value_binders(Named::new(), false)?
                .into_pis(Term::UniverseOfBody),
        )
    }

    /// The debt of `acquiring`, or the first condition of `total_if`.
    pub(super) fn extra_part(&mut self, index: usize) -> Result<Term, Error> {
        let whole = self.own_part(&format!("triple-{index}-whole"))?;
        Ok(Term::project(whole, "extra"))
    }

    /// When a triple ends, at the values in the variables from `values` on.
    fn ending(&mut self, index: usize, head: &str, values: usize) -> Result<Term, Error> {
        if head != "total_if" {
            let is_total = head.starts_with("total");
            return Ok(logic(if is_total { "Trivial" } else { "Never" }));
        }
        let count = self.value_binders(Named::new(), false)?.len();
        let mut written = self.extra_part(index)?;
        for variable in values..values.saturating_add(count) {
            written = written.apply(Term::Local(variable));
        }
        Ok(logic("Raised").apply(written))
    }

    /// The same, for the triple that the ghosts in this variable pick.
    pub(super) fn picked_ending(
        &mut self,
        product: &Product,
        ghosts: usize,
        values: usize,
    ) -> Result<Term, Error> {
        let mut each = Vec::new();
        for factor in &product.factors {
            if is_triple(factor) {
                each.push(self.ending(each.len(), &factor.head, values)?);
            }
        }
        let later = take_from(&mut each, 1);
        Ok(picked(each.pop().unwrap_or(logic("Never")), later, ghosts))
    }

    pub(super) fn picked_limit(&mut self, count: usize, ghosts: usize) -> Result<Term, Error> {
        let limit = Term::project(self.picked_text(count, ghosts)?, "first");
        Ok(if self.summary.binds_account() {
            limit.apply(Named::new().into_record())
        } else {
            limit
        })
    }

    fn at_text_types(&mut self, head: Term) -> Result<Term, Error> {
        let skipped = if self.summary.binds_account() {
            Named::new().with("_", logic("Skipped"))
        } else {
            Named::new()
        };
        let limit = self.value_binders(skipped, false)?;
        Ok(
            head.apply(limit.into_pis(logic("Effects")))
                .apply(self.part_binders("second")?.into_pis(Term::UniverseOfBody))
                .apply(self.part_binders("last")?.into_pis(Term::UniverseOfBody)),
        )
    }

    /// What the second or the last part of a triple binds.
    pub(super) fn part_binders(&mut self, part: &str) -> Result<Named, Error> {
        if !self.summary.binds_account() {
            return self.value_binders(Named::new(), part == "last");
        }
        let before = Named::new().with("account", logic("Account"));
        let values = self.value_binders(before, part == "last")?;
        Ok(if part == "last" {
            values.with("account_after", logic("Account"))
        } else {
            values
        })
    }

    /// That part at the logic's level, under `outer` binders.
    pub(super) fn raised_part(
        &mut self,
        index: usize,
        part: &str,
        outer: usize,
    ) -> Result<Term, Error> {
        let written = Term::project(self.text(index)?, part);
        Ok(raised(written, outer, self.part_binders(part)?))
    }

    pub(super) fn text(&mut self, index: usize) -> Result<Term, Error> {
        let own = self.terms.scope.own();
        self.terms.cite(
            self.library,
            self.written.item,
            &format!("triple-{index}-as-written"),
            &own,
            Selection::Plain,
        )
    }

    pub(super) fn at_clause_types(&mut self, head: Term) -> Result<Term, Error> {
        let condition = self
            .value_binders(Named::new(), false)?
            .into_pis(Term::UniverseAboveLevel(0));
        let limit = self
            .value_binders(Named::new(), false)?
            .into_pis(logic("Effects"));
        Ok(
            head.apply(condition).apply(limit).apply(
                self.value_binders(Named::new(), true)?
                    .into_pis(Term::UniverseAboveLevel(0)),
            ),
        )
    }

    pub(super) fn define_by_rules(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
        count: usize,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let takes_ghosts = count > 1 || keyword == "requires" || keyword == "ensures";
        let (ghosts, _) = if takes_ghosts {
            self.ghost_parameters(binders.len())?
        } else {
            (Named::new(), Named::new())
        };

        if is_raised(self.written.summaries, self.header, keyword)? {
            let text = self.picked_text(count, binders.len())?;
            return self.define_as_written(stated, keyword, text, binders, ghosts);
        }

        let body = ghosts.lambdas(if count > 1 {
            self.picked_limit(count, binders.len())?
        } else {
            Term::project(self.rule(0)?, keyword)
        });
        let ty = self
            .value_binders(ghosts, keyword == "ensures")?
            .into_pis(sort_of(keyword));
        self.written
            .define(stated, self.library, keyword, binders, ty, body);
        Ok(())
    }

    /// `f-text T .. ghosts`, if there are several triples. Their parts have to agree on their levels.
    pub(super) fn define_picked_text(
        &mut self,
        stated: &mut Stated,
        count: usize,
    ) -> Result<(), Error> {
        if count <= 1 {
            return Ok(());
        }
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;

        let mut later = Vec::new();
        for index in 1..count {
            later.push(self.text(index)?);
        }
        let body = ghosts.lambdas(picked(self.text(0)?, later, binders.len()));
        let ty = ghosts.into_pis(self.at_text_types(logic("TripleText"))?);
        self.written
            .define(stated, self.library, "text", binders, ty, body);
        Ok(())
    }

    /// The text that the ghosts in this variable pick.
    pub(super) fn picked_text(&mut self, count: usize, ghosts: usize) -> Result<Term, Error> {
        if count <= 1 {
            return self.text(0);
        }
        let own = self.terms.scope.own();
        let text = self.terms.cite(
            self.library,
            self.written.item,
            "text",
            &own,
            Selection::Plain,
        )?;
        Ok(text.apply(Term::Local(ghosts)))
    }

    /// `f-total_if`, if there are several triples.
    fn define_picked_ending(
        &mut self,
        stated: &mut Stated,
        product: &Product,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = self.ghost_parameters(binders.len())?;
        let inside = binders.len().saturating_add(ghosts.len());
        let ends = self.picked_ending(product, binders.len(), inside)?;
        let values = self.value_binders(ghosts, false)?;
        let body = values.lambdas(ends);
        let ty = values.into_pis(Term::UniverseAboveLevel(0));
        self.written
            .define(stated, self.library, "total_if", binders, ty, body);
        Ok(())
    }

    /// A clause that is a part of the text.
    fn define_as_written(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
        text: Term,
        binders: Named,
        ghosts: Named,
    ) -> Result<(), Error> {
        let (summary, takes_ghosts) = (self.summary, ghosts.len() > 0);
        let written = match keyword {
            "ensures" => Term::project(text, "last"),
            "total_if" if !summary.acquires => self.extra_part(0)?,
            _ => Term::project(text, "second"),
        };
        let body = ghosts.lambdas(written);
        let ty = self
            .value_binders(ghosts, keyword == "ensures")?
            .into_pis(Term::UniverseOfBody);
        let part = format!("{keyword}-as-written");
        self.written
            .define(stated, self.library, &part, binders, ty, body);

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, _) = if takes_ghosts {
            self.ghost_parameters(binders.len())?
        } else {
            (Named::new(), Named::new())
        };
        let values = self.value_binders(ghosts, keyword == "ensures")?;
        self.define_raised(stated, keyword, binders, values);
        Ok(())
    }

    pub(super) fn rule(&mut self, index: usize) -> Result<Term, Error> {
        let own = self.terms.scope.own();
        self.terms.cite(
            self.library,
            self.written.item,
            &format!("triple-{index}"),
            &own,
            Selection::Plain,
        )
    }

    fn other_conjuncts(
        &mut self,
        text: syntax::Term<'_>,
        product: &Product,
    ) -> Result<Term, Error> {
        let mut rest = logic("NoRest");
        for factor in product.factors.iter().rev() {
            if !is_triple(factor) {
                let conjunct = self.written.part_of(text, factor)?;
                rest = logic("AndRest")
                    .apply(self.with_members(conjunct)?)
                    .apply(rest);
            }
        }
        Ok(self.of_runs(&[product.variable.as_str()], rest))
    }

    /// A proof of the whole product, which is a record with numbered fields unless it has only one.
    fn each_conjunct(&mut self, product: &Product) -> Result<Term, Error> {
        let (mut all, mut triples): (Named, usize) = (Named::new(), 0);
        for (index, factor) in product.factors.iter().enumerate() {
            let holds = if is_triple(factor) {
                self.triple_holds(&factor.head, triples)?
            } else {
                other_holds(index.saturating_sub(triples))
            };
            if product.factors.len() == 1 {
                return Ok(holds);
            }
            triples = triples.saturating_add(is_triple(factor) as usize);
            all.push(&format!("{index}"), holds);
        }
        Ok(all.into_record())
    }

    fn triple_holds(&mut self, head: &str, index: usize) -> Result<Term, Error> {
        let ghosts = if self.ghosts().is_empty() {
            logic("no_ghosts")
        } else {
            let picked = Named::new().with("triple", Term::Number(index as u64));
            Named::new()
                .with("lower", picked.into_record())
                .into_record()
        };
        let (summary, holds) = (self.summary, Term::Local(RULES).apply(ghosts));
        if summary.has_guard() {
            return Ok(holds);
        }

        let mut gives = logic(&format!("gives_{head}")).apply(Term::Local(RUN));
        if summary.binds_account() {
            for field in ["allows", "requires", "ensures"] {
                gives = gives.apply(Term::project(self.rule(index)?, field));
            }
        } else {
            gives = gives.apply(self.rule(index)?);
        }
        Ok(gives.apply(holds))
    }

    /// `λ κ R S more. body`, where `R` and `S` are instances and the generics have their names.
    fn of_runs(&self, more: &[&str], body: Term) -> Term {
        let mut term = generic_names(&self.terms).into_lets(body);
        term = Term::LetInstance(Box::new(Term::Local(SETTING)), Box::new(term));
        term = Term::LetInstance(Box::new(Term::Local(RESOURCES)), Box::new(term));

        for name in more.iter().rev() {
            term = Term::lambda(name, term);
        }
        Term::lambda("_", Term::lambda("_", Term::lambda("_", term)))
    }
}

fn picked(first: Term, later: Vec<Term>, ghosts: usize) -> Term {
    if later.is_empty() {
        return first;
    }
    let index = Term::project(lowered(Term::Local(ghosts)), "triple");
    logic("pick_rule")
        .apply(first)
        .apply(list(later))
        .apply(index)
}

pub(super) fn is_picked_partial(product: &Product, ghosts: usize) -> Term {
    let mut each = Vec::new();
    for is_total in totality(product) {
        each.push(quote_bool(!is_total));
    }
    let later = take_from(&mut each, 1);
    picked(each.pop().unwrap_or(quote_bool(true)), later, ghosts)
}

fn totality(product: &Product) -> Vec<bool> {
    let mut each = Vec::new();
    for factor in &product.factors {
        if is_triple(factor) {
            each.push(factor.head.as_str().starts_with("total"));
        }
    }
    each
}

/// `λ values. Raised (written values)`, under `outer` binders.
pub(super) fn raised(mut written: Term, outer: usize, values: Named) -> Term {
    for variable in outer..outer.saturating_add(values.len()) {
        written = written.apply(Term::Local(variable));
    }
    values.lambdas(logic("Raised").apply(written))
}

fn other_holds(index: usize) -> Term {
    let mut rest = Term::Local(REST);
    for _ in 0..index {
        rest = logic("later_facts").apply(rest);
    }
    logic("first_fact").apply(rest)
}
