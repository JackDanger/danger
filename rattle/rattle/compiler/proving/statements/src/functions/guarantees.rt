// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When a function ends, and what it may do.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::callable::{constantly, guarantees_see_ghosts, is_raised, no_guarantee};
use crate::clauses::{all_of, limit_of, named_clause, plain_clauses, spec_beside};
use crate::entry::is_main;
use crate::functions::{Function, Role, beside};
use crate::names::{Named, list, logic};
use crate::stating::Stated;
use crate::summary::bounds_word;
use crate::terms::Selection;
use crate::traits::generic_methods::is_generic_method;
use crate::traits::summary_name;
use crate::{Error, Summary, closures};
use antt::Term;

impl<'w, 'a> Function<'w, 'a> {
    /// `f-total_if T .. this-call x ..`. Each impl gives its own for a trait's method.
    pub(super) fn define_guarantee(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let names_bounds = self.summary.names_bounds(keyword);
        if names_bounds {
            self.define_of_bounds(stated, keyword)?;
        }

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (first, mut names) = self.ghosts_of_guarantees(binders.len())?;

        let this_call = binders.len().saturating_add(first.len());
        let values = self.value_binders(first, false)?;
        if names_bounds {
            let cited = self.at_own_variables(&format!("bounds-{keyword}"), &binders, &values);
            names.push(bounds_word(keyword), cited);
        }
        let is_written = !plain_clauses(self.written.syntax, keyword).is_empty();
        let by_contents = self.by_contents(keyword, this_call)?;

        let body = match self.guarantee_of_trait(keyword)? {
            Some(given) => given,
            None if is_written => values.lambdas(
                self.members_in_scope()?
                    .into_lets(names.into_lets(all_of(self.written, keyword)?)),
            ),
            None if beside::says(self.summary, &format!("{keyword}-by-spec")) => self.part_of_spec(
                keyword,
            )?,
            None if let Some(claim) = by_contents => values.lambdas(claim),
            None => values.lambdas(
                match closures::guarantee(
                    self.written,
                    &mut self.terms,
                    self.header,
                    keyword,
                    this_call,
                )? {
                    Some(claim) => claim,
                    None => self.default_guarantee(self.summary, keyword == "total_if", this_call)?,
                },
            ),
        };

        let written = self.written;
        if !is_raised(written.summaries, self.header, keyword)? {
            written.define(
                stated,
                self.library,
                keyword,
                binders,
                values.into_pis(Term::UniverseAboveLevel(0)),
                body,
            );
            return Ok(());
        }

        written.define(
            stated,
            self.library,
            &format!("{keyword}-as-written"),
            binders,
            values.into_pis(Term::UniverseOfBody),
            body,
        );
        let (binders, values) = self.guarantee_binders()?;
        self.define_raised(stated, keyword, binders, values);
        Ok(())
    }

    /// `f-bounds-total_if` or `f-bounds-panics_only_if`, which is what a mark would give that guarantee.
    fn define_of_bounds(&mut self, stated: &mut Stated, keyword: &str) -> Result<(), Error> {
        let (binders, values) = self.guarantee_binders()?;
        let (first, _) = self.ghosts_of_guarantees(binders.len())?;
        let this_call = binders.len().saturating_add(first.len());

        let body = values.lambdas(self.guarantee_of_bounds(keyword == "total_if", this_call)?);
        let ty = values.into_pis(Term::UniverseAboveLevel(0));
        let part = format!("bounds-{keyword}");
        self.written
            .define(stated, self.library, &part, binders, ty, body);
        Ok(())
    }

    /// Three lemmas, which split a markable method's guarantees into its member's and its own
    /// bounds'.
    pub(super) fn define_by_bounds(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let Role::TraitMethod(_, witness) = self.role.clone() else {
            return Ok(());
        };
        for (lemma, claim, keyword) in [
            ("ends_with_own", "EndsWithOwn", "total_if"),
            ("panics_with_own", "PanicsWithOwn", "allows"),
            ("does_with_own", "DoesWithOwn", "allows"),
        ] {
            let (ty, body) = (
                self.at_own_bounds(claim, &witness, keyword)?,
                self.at_own_bounds(lemma, &witness, keyword)?,
            );
            let binders = self.terms.bind(Selection::Plain, 0)?;
            self.written
                .define(stated, self.library, lemma, binders, ty, body);
        }
        Ok(())
    }

    fn at_own_bounds(
        &mut self,
        definition: &str,
        witness: &crate::Value<'a>,
        keyword: &str,
    ) -> Result<Term, Error> {
        let (member, claims) = self.terms.member_and_claims(witness, keyword)?;
        let stated = logic(definition)
            .apply(member)
            .apply(Term::lambda("this-call", claims));
        if keyword == "total_if" {
            return Ok(stated);
        }
        let does = self.terms.effects_of_own_bounds(witness)?;
        Ok(stated.apply(Term::lambda("this-call", does)))
    }

    /// A member, or whatever else the trait decides.
    fn guarantee_of_trait(&mut self, keyword: &str) -> Result<Option<Term>, Error> {
        Ok(Some(match &self.role.clone() {
            Role::TraitMethod(_, witness)
                if crate::is_counted(self.written.summaries, self.header) => {
                let head = if keyword == "total_if" {
                    "EndsWith"
                } else {
                    "effects_with"
                };
                let (member, claims) = self.terms.member_and_claims(witness, keyword)?;
                let this_call = Term::Variable(base::Name::new("this-call"));
                let mut claim = logic(head).apply(member).apply(this_call).apply(claims);
                if keyword != "total_if" {
                    claim = claim.apply(self.terms.effects_of_own_bounds(witness)?);
                }
                for _ in 0..crate::callable::parameter_count(self.header) {
                    claim = Term::lambda("_", claim);
                }
                Term::lambda("this-call", claim)
            }
            Role::TraitMethod(..) if self.header.is_supplied() => {
                let is_ending = keyword == "total_if";
                constantly(
                    self.header,
                    if is_ending { "Trivial" } else { "no_effects" },
                )
            }
            Role::TraitMethod(..) if is_generic_method(self.header) => no_guarantee(
                self.header,
                keyword,
            ),
            Role::TraitMethod(_, witness) => Term::project(
                self.terms.members(&witness)?,
                &format!("{}-{keyword}", self.written.item.name()),
            ),
            Role::ImplMethod(method, witness)
                if self.is_hidden_method() || self.has_traits_spec()? || method.is_supplied() =>
                self.inherit(*method, &witness, keyword)?,
            _ => return Ok(None),
        }))
    }

    /// `f-allows` and `f-panics_only_if`, which take what `f-total_if` does. A plain clause or a mark limits
    /// only panics.
    pub(super) fn define_limit(&mut self, stated: &mut Stated) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        if let Some(text) = limit_of(self.written.syntax) {
            self.define_written_limit(stated, text)?;
        }
        let has_both = self.limits_panics_apart();
        if has_both {
            self.define_guarantee(stated, "panics_only_if")?;
        }
        if let Some(given) = self.given_limit()? {
            let (binders, values) = self.guarantee_binders()?;
            let ty = values.into_pis(logic("Effects"));
            self.written
                .define(stated, self.library, "allows", binders, ty, given);
            if has_both {
                return Ok(());
            }
            return self.define_panics_by_limit(stated);
        }

        self.define_guarantee(stated, "panics_only_if")?;
        let summary = self.summary;
        if summary.never_panics
            || beside::says(summary, beside::PANICS)
            || crate::allowance_of(summary).restricts()
            || is_raised(self.written.summaries, self.header, "panics_only_if")?
        {
            return self.define_limit_by_panics(stated);
        }

        let (binders, values) = self.guarantee_binders()?;
        let body = values.lambdas(logic("any_effects"));
        let ty = values.into_pis(logic("Effects"));
        self.written
            .define(stated, self.library, "allows", binders, ty, body);
        Ok(())
    }

    /// The limit that its trait gives it, a spec beside its clauses, its closure's spec, or the function that its
    /// closure is the path of.
    fn given_limit(&mut self) -> Result<Option<Term>, Error>
        panics_only_if { AnttMayPanic }
    {
        let (written, summary) = (self.written, self.summary);
        if limit_of(written.syntax).is_some() {
            return Ok(Some(self.narrowed_limit()?));
        }
        if summary.has_limit && spec_beside(written.syntax).is_some() {
            return Ok(Some(self.part_of_spec("allows")?));
        }
        if written.closure.is_none() || !summary.has_limit {
            return self.guarantee_of_trait("allows");
        }

        let (binders, values) = self.guarantee_binders()?;
        let limit = closures::guarantee(
            written,
            &mut self.terms,
            self.header,
            "allows",
            binders.len(),
        )?
        .ok_or(Error::MisplacedSpec)?;
        Ok(Some(values.lambdas(limit)))
    }

    /// antt checks that the spec is `λ run. limited_to allows this-clauses run` at this `allows`.
    fn define_written_limit(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (ghosts, names) = self.ghosts_of_guarantees(binders.len())?;

        let mut text = self.written.snippet(text);
        for name in ["this-clauses", "limited_to", "_", "_", "_"] {
            text = Term::lambda(name, text);
        }
        let limit = if is_main(self.written.item.get()) {
            self.define_limit_of_main(stated, text)
        } else {
            logic("limit_in")
                .apply(self.type_of_limit()?)
                .apply(text)
                .apply(logic("refl"))
        };
        let body = ghosts.lambdas(self.members_in_scope()?.into_lets(names.into_lets(limit)));

        let ty = ghosts.into_pis(self.type_of_limit()?);
        self.written.define(stated, self.library, "allows-as-written", binders, ty, body);
        Ok(())
    }

    /// Defines `main-limit`, which is in `Type 0` as a program's claim is, and returns it as a function's limit.
    fn define_limit_of_main(&self, stated: &mut Stated, text: Term) -> Term {
        let limit = logic("limit_of_main").apply(text).apply(logic("refl"));
        let ty = logic("SmallEffects");
        self.written
            .define(stated, self.library, "limit", Named::new(), ty, limit);

        let own = self.library.cite(self.written.item, "limit");
        Term::lambda("_", logic("raised_effects").apply(own))
    }

    /// Whether it has a `panics_only_if` beside its limit.
    fn limits_panics_apart(&self) -> bool {
        let written = self.written.syntax;
        limit_of(written).is_some() && !plain_clauses(written, "panics_only_if").is_empty()
    }

    /// It does only what its written limit allows, and so does its `panics_only_if` or its crate's mark.
    fn narrowed_limit(&mut self) -> Result<Term, Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (first, _) = self.ghosts_of_guarantees(binders.len())?;
        let this_call = binders.len().saturating_add(first.len());
        let values = self.value_binders(first, false)?;

        let summary = self.summary;
        let others = if self.limits_panics_apart() {
            let condition = self.at_own_variables("panics_only_if", &binders, &values);
            self.panicking_if(condition, this_call)?
        } else if summary.never_panics {
            let condition = self.guarantee_of_bounds(false, this_call)?;
            self.panicking_if(condition, this_call)?
        } else if crate::allowance_of(summary).restricts() {
            self.panicking_if(logic("Trivial"), this_call)?
        } else {
            logic("any_effects")
        };
        let own = self.at_own_variables("allows-as-written", &binders, &values);
        Ok(values.lambdas(logic("in_both").apply(own).apply(others)))
    }

    /// It panics only on this condition. With an allowance, it otherwise does only that and what its bounds do.
    fn panicking_if(&mut self, condition: Term, this_call: usize) -> Result<Term, Error> {
        if !crate::allowance_of(self.summary).restricts() {
            return Ok(logic("panics_only_if").apply(condition));
        }
        let bounds = logic("any_among").apply(self.of_each_bound("MayDo", this_call)?);
        Ok(
            logic("keeping_to")
                .apply(super::allowances::allowance_term(self.summary))
                .apply(bounds)
                .apply(condition),
        )
    }

    pub(super) fn type_of_limit(&mut self) -> Result<Term, Error> {
        Ok(
            self.value_binders(Named::new(), false)?
                .into_pis(logic("Effects")),
        )
    }

    pub(super) fn define_limit_by_panics(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (binders, values) = self.guarantee_binders()?;
        let condition = self.at_own_variables("panics_only_if", &binders, &values);

        let (first, _) = self.ghosts_of_guarantees(binders.len())?;
        let this_call = binders.len().saturating_add(first.len());
        let body = values.lambdas(self.panicking_if(condition, this_call)?);
        let ty = values.into_pis(logic("Effects"));
        self.written
            .define(stated, self.library, "allows", binders, ty, body);
        Ok(())
    }

    pub(super) fn define_panics_by_limit(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (binders, values) = self.guarantee_binders()?;
        let limit = self.at_own_variables("allows", &binders, &values);

        let body = values.lambdas(limit.apply(logic("panic")));
        let ty = values.into_pis(Term::UniverseAboveLevel(0));
        self.written
            .define(stated, self.library, "panics_only_if", binders, ty, body);
        Ok(())
    }

    /// Those of the slots, and then of any ghosts and the values.
    fn guarantee_binders(&mut self) -> Result<(Named, Named), Error> {
        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (first, _) = self.ghosts_of_guarantees(binders.len())?;
        Ok((binders, self.value_binders(first, false)?))
    }

    pub(super) fn at_own_variables(&self, part: &str, binders: &Named, values: &Named) -> Term {
        let mut term = self.library.cite(self.written.item, part);
        for variable in 0..binders.len().saturating_add(values.len()) {
            term = term.apply(Term::Local(variable));
        }
        term
    }

    /// For a default body with a mark or an allowance. Its method's own guarantees are each impl's.
    pub(super) fn define_guarantees_of_body(&mut self, stated: &mut Stated) -> Result<(), Error> {
        if crate::unassumed_methods(self.header, self.summary).is_empty() {
            return Ok(());
        }

        for keyword in ["total_if", "panics_only_if", "allows"] {
            let (binders, values) = self.guarantee_binders()?;
            let mut claim = self.default_guarantee(
                self.summary,
                keyword == "total_if",
                binders.len(),
            )?;
            let mut sort = Term::UniverseAboveLevel(0);
            if keyword == "allows" {
                claim = self.panicking_if(claim, binders.len())?;
                sort = logic("Effects");
            }

            let (part, body) = (
                format!("{keyword}{}", crate::BY_DEFAULT),
                values.lambdas(claim),
            );
            self.written.define(
                stated,
                self.library,
                &part,
                binders,
                values.into_pis(sort),
                body,
            );
        }
        Ok(())
    }

    /// `spec defaults { proof }` shows that the written guarantees give all that `#[total]` would, so that
    /// a caller who needs no more has nothing to prove. `f-defaults` takes what `f-total_if` does. A limit
    /// alone needs no proof.
    pub(super) fn define_defaults(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (written, summary) = (self.written, self.summary);
        if !summary.keeps_defaults {
            return Ok(());
        }

        let binders = self.terms.bind(Selection::Plain, 0)?;
        let (first, names) = self.ghosts_of_guarantees(binders.len())?;
        let this_call = binders.len().saturating_add(first.len());
        let values = self.value_binders(first, false)?;

        let mut law = logic("KeepsDefaults");
        for keyword in ["total_if", "panics_only_if"] {
            let part = if is_raised(written.summaries, self.header, keyword)? {
                format!("{keyword}-as-written")
            } else {
                String::from(keyword)
            };
            let mut own = self.library.cite(written.item, &part);
            for variable in 0..binders.len().saturating_add(values.len()) {
                own = own.apply(Term::Local(variable));
            }
            law = law
                .apply(self.guarantee_of_bounds(keyword == "total_if", this_call)?)
                .apply(own);
        }

        let proof = match named_clause(written.syntax, "spec", "defaults") {
            Some(proof) => names.into_lets(written.snippet(proof)),
            None => self
                .by_contents("defaults", this_call)?
                .unwrap_or(logic("limit_keeps_defaults")),
        };
        let body = values.lambdas(proof);
        written.define(
            stated,
            self.library,
            "defaults",
            binders,
            values.into_pis(law),
            body,
        );
        Ok(())
    }

    pub(super) fn ghosts_of_guarantees(
        &mut self,
        variable: usize,
    ) -> Result<(Named, Named), Error> {
        if guarantees_see_ghosts(self.written.summaries, self.header)? {
            return self.ghost_parameters(variable);
        }
        Ok((Named::new(), Named::new()))
    }

    /// A total function keeps what its bounds' methods keep at all their arguments. Any other may run
    /// forever or panic.
    pub(super) fn default_guarantee(
        &mut self,
        summary: &Summary,
        is_termination: bool,
        this_call: usize,
    ) -> Result<Term, Error> {
        if !(if is_termination {
            summary.is_marked_total
        } else {
            summary.never_panics
        }) {
            return Ok(logic(if is_termination { "Never" } else { "Trivial" }));
        }
        self.guarantee_of_bounds(is_termination, this_call)
    }

    pub(super) fn guarantee_of_bounds(
        &mut self,
        is_termination: bool,
        this_call: usize,
    ) -> Result<Term, Error> {
        let (join, part) = if is_termination {
            ("AllOf", "AlwaysEnds")
        } else {
            ("AnyOf", "MayPanic")
        };
        Ok(logic(join).apply(self.of_each_bound(part, this_call)?))
    }

    fn of_each_bound(&mut self, part: &str, this_call: usize) -> Result<Term, Error> {
        let mut each = Vec::new();
        for witness in self.terms.callable_bounds() {
            if !self.terms.is_marker(&witness)? {
                let name = summary_name(part, &self.terms.unassumed_of(&witness));
                let claim = self.terms.cite_trait(&witness, &name)?;
                each.push(
                    claim
                        .apply(self.terms.members(&witness)?)
                        .apply(Term::Local(this_call)),
                );
            }
        }
        Ok(list(each))
    }
}
