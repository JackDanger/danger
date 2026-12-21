// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `main`'s `spec`, which is one triple.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::Error;
use crate::functions::Function;
use crate::functions::specs::only_triple;
use crate::names::{Named, logic, quote_bool, sort_of};
use crate::stating::{Stated, Written};
use antt::{Factor, Product, Term};
use base::Name;

impl<'w, 'a> Function<'w, 'a> {
    /// Defines its clauses, and `main-may_panic` for the claim.
    pub(super) fn define_main_triple(
        &mut self,
        stated: &mut Stated,
        text: syntax::Term<'_>,
    ) -> Result<(), Error>
        panics_only_if { AnttMayPanic }
    {
        let (written, summary, library) = (self.written, self.summary, self.library);
        let product = Product::new(text.as_str());
        let triple = only_triple(&product).ok_or(Error::MisplacedSpec)?;

        // Its description refuses any other precondition.
        self.define_triple_clause(stated, "requires")?;

        let promise = part_of(written, text, &product, triple, "ensures")?.apply(Term::Variable(
            Name::new("result"),
        ));
        self.define_clause(stated, "ensures", "ensures-as-written", promise)?;
        let (binders, values, _) = self.clause_binders("ensures")?;
        self.define_raised(stated, "ensures", binders, values);

        // antt finds whether the limit lets it panic, by which of two instances fits it.
        let mut may_panic = logic("whether").apply(part_of(
            written, text, &product, triple, "allows",
        )?);
        for instance in ["is_true", "is_false"] {
            may_panic = Term::LetInstance(Box::new(logic(instance)), Box::new(may_panic));
        }
        written.define(
            stated,
            library,
            "may_panic",
            Named::new(),
            logic("Bool"),
            may_panic,
        );

        let ends = logic("OnlyIf").apply(quote_bool(summary.may_be_total));
        self.define_constantly(stated, "total_if", ends)?;
        let allows = logic("effects_of_main").apply(library.cite(written.item.path(), "may_panic"));
        self.define_constantly(stated, "allows", allows)?;
        self.define_panics_by_limit(stated)
    }

    fn define_constantly(
        &mut self,
        stated: &mut Stated,
        keyword: &str,
        claim: Term,
    ) -> Result<(), Error> {
        let values = self.value_binders(Named::new(), false)?;
        let body = values.lambdas(claim);
        let ty = values.into_pis(sort_of(keyword));
        self.written
            .define(stated, self.library, keyword, Named::new(), ty, body);
        Ok(())
    }
}

fn part_of(
    written: &Written<'_>,
    text: syntax::Term<'_>,
    product: &Product,
    triple: &Factor,
    keyword: &str,
) -> Result<Term, Error> {
    let text = Term::let_in(
        &product.variable,
        logic("no_call"),
        written.part_of(text, triple)?,
    );
    Ok(Term::project(
        Term::let_in(&triple.head, logic("as_main_rule"), text),
        keyword,
    )
    .apply(logic("no_call")))
}
