// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A total recursive function's size, which mustn't read a `&mut`'s last value.
//!
//! Computing usually shows that. If not, `Invariants.antt` has `NAME-size-settled`, for the function or else
//! once for the type that it recurses on.

use crate::{Callee, Library, Offer, Plan, Planned, linking};
use antt::Term;
use base::ItemPath;
use statements::{
    Binding, Error, Form, Named, Scope, Selection, Sort, Terms, Value, apply_all, list, logic,
    part_name,
};
use types::{Access, DataRef};

impl<'a> Plan<'a> {
    /// The definition of its `Size`. The author's `NAME-size` takes the generics that a clause sees, and
    /// then the arguments.
    pub fn define_size(
        &self,
        function: &Planned,
        callee: &Callee<'_>,
        offer: Offer,
    ) -> Result<Term, Error> {
        let written = function.cite(Library::Invariants, "size");
        let of = with_generics(own_generics(callee, offer), on_models(callee, written, 1)?);

        let lemma = format!("{}-size-settled", function.name());
        let is_settled = if self.in_invariants.contains(&lemma) {
            function
                .cite(Library::Invariants, "size-settled")
                .apply(Term::Local(1))
        } else {
            Term::lambda(
                "ends",
                Term::lambda("arguments", self.settled_by_type(callee)?),
            )
        };
        let is_settled = with_generics(own_generics(callee, offer), is_settled);

        Ok(
            Named::new()
                .with("of", Term::lambda("g", of))
                .with("is_settled", Term::lambda("g", is_settled))
                .into_record(),
        )
    }

    /// The name of a type's lemma, if `Invariants.antt` has it.
    pub fn settled_name(&self, ty: DataRef<'_>) -> Option<String> {
        let (item, own) = (ty.item(), part_name(ty.item().path(), "size-settled"));
        let name = if item.krate() == self.krate() {
            own
        } else {
            format!("{}-{own}", item.krate())
        };
        if self.in_invariants.contains(&name) {
            Some(name)
        } else {
            None
        }
    }

    /// By the first parameter whose type has a lemma, even behind references, or else by computing.
    fn settled_by_type(&self, callee: &Callee<'_>) -> Result<Term, Error> {
        let mut terms = terms_at(callee, 1)?;
        let own = terms.scope.own();

        let mut position = 0usize;
        for parameter in terms.signature(callee.function, &own)?.into_iter().skip(1) {
            let (ty, model) = behind_references(parameter, argument_at(position));
            if let Some(data) = ty.as_data()
                && let Some(name) = &self.settled_name(data)
            {
                let lemma = Library::Invariants.cite(self.krate(), name);
                let at_types = apply_all(lemma, decoding_of(&mut terms, data, &ty)?);
                let no_ends = quote::cite("RattleDescriptions", "Function", "no_ends");
                let rest = vec![
                    linking("no_declarations"),
                    no_ends,
                    Term::Innermost(1),
                    model
                ];
                return Ok(apply_all(at_types, rest));
            }
            position = position.saturating_add(1);
        }
        Ok(linking("refl"))
    }
}

/// The type of a function's `NAME-size`.
pub fn type_of_size(callee: &Callee<'_>) -> Result<Term, Error> {
    let mut terms = Terms::new(callee.function.item())?;
    let (mut binders, own) = (terms.bind(Selection::Plain, 0)?, terms.scope.own());
    for parameter in terms.signature(callee.function, &own)?.into_iter().skip(1) {
        binders.push("_", terms.value_type(&parameter)?);
    }
    Ok(binders.into_pis(linking("ℕ")))
}

/// The type and the body of a function's `NAME-size-settled-goal`, which takes its `NAME-size`.
pub fn settled_goal_of_function(callee: &Callee<'_>) -> Result<(Term, Term), Error> {
    let ty = Term::pi("size", type_of_size(callee)?, Term::UniverseOfBody);

    let size = with_generics(Term::Local(1), on_models(callee, Term::Local(0), 2)?);
    let claim = Term::pi(
        "g",
        callee.statement("Generics"),
        settling("IsSettled").apply(size),
    );
    Ok((ty, Term::lambda("size", claim)))
}

/// The same for a type, whose size takes `(T ..) (value)`. The claim takes
/// `(T ..) (T-decode ..) (declarations) (ends) (other ends) (model)`.
pub fn settled_goal_of_type(ty: DataRef<'_>) -> (Term, Term) {
    let (path, parameters) = (ty.item().path(), statements::type_parameters(ty));
    let (mut types, mut binders) = (Named::new(), Named::new());
    let (mut value, mut size) = (
        statements::Library::Contracts.cite(path, "Value"),
        Term::Local(0),
    );
    let mut read = statements::Library::Contracts
        .cite(path, "read")
        .apply(Term::Innermost(2));
    for (name, _) in &parameters {
        value = value.apply(Term::Local(types.len()));
        types.push(name.as_str(), Term::Universe(0));
        binders.push(name.as_str(), Term::Universe(0));
        size = size.apply(Term::Local(binders.len()));
        read = read.apply(Term::Local(binders.len()));
    }

    let mut decoded = 0usize;
    read = read.apply(Term::Innermost(1));
    for (name, _) in &parameters {
        decoded = decoded.saturating_add(1);
        let decoder = Term::pi(
            "_",
            logic("Ends"),
            logic("Reader").apply(Term::Local(decoded)),
        );
        binders.push(&format!("{name}-decode"), decoder);
        read = read.apply(Term::Local(binders.len()).apply(Term::Innermost(1)));
    }

    let sizes = types.with("_", value).into_pis(linking("ℕ"));
    let of_model = Term::lambda("model", size.apply(read.apply(Term::Innermost(0))));
    let ignores = settling("IgnoresEnds").apply(Term::lambda("ends", of_model));
    let claim = binders
        .with("declarations", logic("Declarations"))
        .into_pis(ignores);
    (
        Term::pi("size", sizes, Term::UniverseOfBody),
        Term::lambda("size", claim),
    )
}

fn settling(name: &str) -> Term {
    let module = ItemPath::root("RattleStatements")
        .child("Proofs")
        .child("Settled");
    Term::global(&module, name)
}

/// A contract about IO pairs the generics with what the program allows.
fn own_generics(callee: &Callee<'_>, offer: Offer) -> Term {
    if offer == Offer::Io && !statements::is_main(callee.item()) {
        Term::project(Term::Local(0), "0")
    } else {
        Term::Local(0)
    }
}

fn with_generics(generics: Term, body: Term) -> Term {
    Named::new()
        .with("generics", generics)
        .with("D", linking("no_declarations"))
        .with("κ", linking("no_regions"))
        .into_lets(body)
}

/// For a term inside a `with_generics` whose first variable is this one.
fn terms_at<'a>(callee: &Callee<'a>, generics: usize) -> Result<Terms<'a>, Error> {
    let mut terms = Terms::new(callee.function.item())?;
    terms.binding = Binding::Record(generics);
    terms.declarations = generics.saturating_add(1);
    terms.regions = (generics.saturating_add(2), 0);
    Ok(terms)
}

/// The author's size, as a function of the last values and the arguments' model.
fn on_models(callee: &Callee<'_>, mut size: Term, generics: usize) -> Result<Term, Error> {
    let mut terms = terms_at(callee, generics)?;
    let own = terms.scope.own();
    for (_, argument) in terms.instantiate(callee.function.item(), &own, Selection::Plain)? {
        size = size.apply(argument);
    }

    let mut parameters = Vec::new();
    for parameter in terms.signature(callee.function, &own)?.into_iter().skip(1) {
        parameters.push(terms.source(&parameter)?);
    }
    Ok(
        linking("on_models")
            .apply(list(parameters))
            .apply(linking("ℕ"))
            .apply(size),
    )
}

/// The innermost variable has all of the arguments' models.
fn argument_at(position: usize) -> Term {
    let mut rest = Term::Innermost(0);
    for _ in 0..position {
        rest = quote::cite("RattleOwnership", "Model", "right_of").apply(rest);
    }
    quote::cite("RattleOwnership", "Model", "left_of").apply(rest)
}

/// What a value of this type leads to now, and that one's model.
fn behind_references<'a>(mut ty: Value<'a>, mut model: Term) -> (Value<'a>, Term) {
    while let Some((access, target)) = target_of(&ty) {
        if matches!(access, Access::Unique | Access::Pinned) {
            model = quote::cite("RattleOwnership", "References", "mut_now").apply(model);
        }
        ty = target;
    }
    (ty, model)
}

fn target_of<'a>(ty: &Value<'a>) -> Option<(Access, Value<'a>)> {
    match ty.form() {
        Form::Reference(access, target) => Some((*access, target.clone())),
        _ => None,
    }
}

/// The values of each of a type's arguments, and then how each is decoded.
fn decoding_of<'a>(
    terms: &mut Terms<'a>,
    data: DataRef<'a>,
    ty: &Value<'a>,
) -> Result<Vec<Term>, Error> {
    let (scope, at) = (Scope::new(data.item())?, ty.arguments());
    let (mut values, mut decoders) = (Vec::new(), Vec::new());
    for slot in scope.slots() {
        if slot.sort == Sort::Type {
            let argument = terms.scope.follow(&slot.path, &at)?;
            values.push(Term::project(terms.source(&argument)?, "Value"));
            decoders.push(Term::project(terms.source(&argument)?, "decode"));
        }
    }
    values.append(&mut decoders);
    Ok(values)
}
