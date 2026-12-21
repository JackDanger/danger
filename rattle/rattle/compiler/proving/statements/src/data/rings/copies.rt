// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A member's data type, and the copies that its fields are the first to need. For a copy `Node-list`:
//!
//! | Name | What it is |
//! |---|---|
//! | `Node-list-nil`, `Node-list-cons` | Its constructors. An option has `none` and `some`, and a pair `make`. |
//! | `Node-list-view` | From the copy to the list. |
//! | `Node-list-back` | The way back. |
//! | `Node-list-view-back` | That the first undoes the second. |

use crate::Error;
use crate::data::Data;
use crate::data::rings::{Constructor, Content, Copied, CopyName, Held, Ring};
use crate::data::values::{declared_part, field_name, locals};
use crate::names::{Library, Named, apply_all};
use crate::stating::Stated;
use antt::Term;
use base::{ItemPath, Name};
use types::{Field, ItemRef};

/// The arguments of a type's declaration: the first variables, and then these types' values.
#[derive(Drop)]
pub(crate) struct InBlock<'a> {
    pub variables: usize,
    pub described: Vec<ItemRef<'a>>,
}

impl InBlock<'_> {
    pub fn given_to(&self, head: Term) -> Term {
        let mut term = apply_all(head, locals(0, self.variables));
        for item in &self.described {
            term = term.apply(Library::Contracts.cite(item.path(), "Value"));
        }
        term
    }
}

pub(crate) fn rings(name: &str) -> Term {
    quote::cite("RattleGlue", "Rings", name)
}

pub(super) fn variable(name: &str) -> Term {
    Term::Variable(Name::new(name))
}

/// A field's own name may be a constructor's, which no pattern can bind.
pub(super) fn pattern_name(field: &Field) -> String {
    format!("this-field-{}", field.position())
}

/// `λ this-i. body`, as a path.
pub(super) fn path(body: Term) -> Term {
    rings("along").apply(Term::lambda("this-i", body))
}

pub(super) fn equation(left: Term, right: Term) -> Term {
    quote::cite("std", "Path", "◌≡◌").apply(left).apply(right)
}

pub(super) fn two(body: Term) -> Term {
    Term::lambda("this-first", Term::lambda("this-second", body))
}

impl CopyName<'_> {
    /// The copy itself, or one of its definitions.
    pub(super) fn cite(&self, library: Library, suffix: &str) -> Term {
        library.cite(self.owner.item().path(), &format!("{}{suffix}", self.part))
    }
}

impl Held<'_> {
    /// Applies a copy's `-view` or `-back`. `at` is the block's arguments.
    pub(super) fn through(&self, suffix: &str, at: &InBlock<'_>, value: Term) -> Term {
        match self {
            Held::Copy(name) => at.given_to(name.cite(Library::Values, suffix)).apply(value),
            _ => value,
        }
    }

    /// Along `this-i`, from the view of the value's copy to the value.
    pub(super) fn undone(&self, at: &InBlock<'_>, value: Term) -> Term {
        match self {
            Held::Copy(_) => self
                .through("-view-back", at, value)
                .apply(variable("this-i")),
            _ => value,
        }
    }
}

impl Constructor<'_> {
    /// Its fields' values are the variables of their names.
    pub(crate) fn applied(&self, krate: &str, at: &InBlock<'_>) -> Term {
        let mut made = Term::global(&Library::Values.path(krate), &self.name);
        for (field, held) in &self.fields {
            made = made.apply(held.through("-back", at, variable(&field_name(*field))));
        }
        made
    }

    pub(super) fn lambdas(&self, mut body: Term) -> Term {
        for (field, _) in self.fields.iter().rev() {
            body = Term::lambda(&pattern_name(*field), body);
        }
        body
    }
}

impl Copied<'_> {
    /// A function on the copy. `full` sees `this-first`, and for a list or a pair `this-second`.
    pub(super) fn by_cases(&self, empty: Term, full: Term) -> Term {
        let name = self.name.in_full();
        let cases = match &self.content {
            Content::List(_) => Named::new()
                .with(&format!("{name}-nil"), empty)
                .with(&format!("{name}-cons"), two(full)),
            Content::Option(_) => Named::new()
                .with(&format!("{name}-none"), empty)
                .with(&format!("{name}-some"), Term::lambda("this-first", full)),
            Content::Pair(..) => Named::new().with(&format!("{name}-make"), two(full)),
        };
        let module = Library::Values.path(self.name.owner.item().krate());
        Term::Cases(module, Box::new(cases.into_fields()))
    }

    /// The same on what it is a copy of.
    fn by_original(&self, empty: Term, full: Term) -> Term {
        let (module, cases) = match &self.content {
            Content::List(_) => (
                "List",
                Named::new().with("[]", empty).with("◌∷◌", two(full)),
            ),
            Content::Option(_) => {
                let present = Term::lambda("this-first", full);
                (
                    "Option",
                    Named::new().with("none", empty).with("some", present),
                )
            }
            Content::Pair(..) => {
                let halves = Named::new()
                    .with("this-first", Term::project(variable("this-pair"), "0"))
                    .with("this-second", Term::project(variable("this-pair"), "1"));
                return Term::lambda("this-pair", halves.into_lets(full));
            }
        };
        Term::Cases(
            ItemPath::root("std").child(module),
            Box::new(cases.into_fields()),
        )
    }

    /// What its last constructor holds, and the variable for each.
    pub(super) fn parts(&self) -> Vec<(Held<'_>, &'static str)> {
        let (first, second) = ("this-first", "this-second");
        match &self.content {
            Content::List(inner) => vec![
                (inner.clone(), first),
                (Held::Copy(self.name.clone()), second)
            ],
            Content::Option(inner) => vec![(inner.clone(), first)],
            Content::Pair(left, right) => vec![(left.clone(), first), (right.clone(), second)],
        }
    }

    /// The empty one, which a pair doesn't use, and the other.
    fn constructors(&self) -> (Term, Term) {
        let own = |suffix: &str| self.name.cite(Library::Values, suffix);
        match &self.content {
            Content::List(_) => (own("-nil"), own("-cons")),
            Content::Option(_) => (own("-none"), own("-some")),
            Content::Pair(..) => (quote::none(), own("-make")),
        }
    }

    /// The same of what it is a copy of.
    fn of_original(&self) -> (Term, Term) {
        match &self.content {
            Content::List(_) => (
                quote::cite("std", "List", "[]"),
                quote::cite("std", "List", "◌∷◌"),
            ),
            Content::Option(_) => (quote::none(), quote::cite("std", "Option", "some")),
            Content::Pair(..) => (quote::none(), rings("pair_of")),
        }
    }
}

impl<'w, 'a> Data<'w, 'a> {
    pub(crate) fn declare_in_ring(
        &mut self,
        ring: &Ring<'a>,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let (binders, mut constructors) = (self.declared_binders()?, Named::new());
        let at = InBlock {
            variables: binders.len(),
            described: Vec::new(),
        };

        for constructor in &ring
            .member(self.id())
            .ok_or(Error::NeedsModel)?
            .constructors
        {
            let mut fields = Named::new();
            for (field, held) in &constructor.fields {
                fields.push(&field_name(*field), self.type_in_block(held, &at)?);
            }
            let own = self.type_in_block(&Held::Member(0, self.ty), &at)?;
            constructors.push(&constructor.name, fields.into_pis(own));
        }

        let (part, data) = (
            declared_part(self.written.item),
            Term::Data(Box::new(constructors.into_fields())),
        );
        self.written.define(
            stated,
            Library::Values,
            part,
            binders,
            Term::Universe(0),
            data,
        );

        for copy in &ring.copies {
            if copy.original.holder.id() == self.id() {
                self.declare_copy(copy, &at, stated)?;
                self.define_views(copy, &at, stated)?;
            }
        }
        Ok(())
    }

    fn type_in_block(&mut self, held: &Held<'a>, at: &InBlock<'_>) -> Result<Term, Error> {
        let head = match held {
            Held::Leaf(_, ty) => {
                let value = self.field_type(*ty)?;
                return self
                    .terms
                    .value_type_in(&value, Some(self.written.item.krate()));
            }
            Held::Member(_, member) => Library::Values.cite(
                member.item().path(),
                declared_part(member.item()),
            ),
            Held::Copy(name) => name.cite(Library::Values, ""),
        };
        Ok(at.given_to(head))
    }

    fn declare_copy(
        &mut self,
        copy: &Copied<'a>,
        at: &InBlock<'_>,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let (name, own) = (
            copy.name.in_full(),
            || { at.given_to(copy.name.cite(Library::Values, "")) },
        );

        let (mut constructors, mut fields) = (Named::new(), Named::new());
        let last = match &copy.content {
            Content::List(inner) => {
                constructors.push(&format!("{name}-nil"), own());
                fields.push("_", self.type_in_block(inner, at)?);
                fields.push("_", own());
                "cons"
            }
            Content::Option(inner) => {
                constructors.push(&format!("{name}-none"), own());
                fields.push("_", self.type_in_block(inner, at)?);
                "some"
            }
            Content::Pair(left, right) => {
                fields.push("_", self.type_in_block(left, at)?);
                fields.push("_", self.type_in_block(right, at)?);
                "make"
            }
        };
        constructors.push(&format!("{name}-{last}"), fields.into_pis(own()));

        let data = Term::Data(Box::new(constructors.into_fields()));
        let owner = self.written.for_item(copy.name.owner.item());
        owner.define(
            stated,
            Library::Values,
            &copy.name.part,
            self.declared_binders()?,
            Term::Universe(0),
            data,
        );
        Ok(())
    }

    fn define_views(
        &mut self,
        copy: &Copied<'a>,
        at: &InBlock<'_>,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let (itself, original) = (
            Held::Copy(copy.name.clone()),
            Held::Leaf(0, copy.original.ty),
        );
        let own = || at.given_to(copy.name.cite(Library::Values, ""));

        let ((nothing, mut viewed), (empty, mut copied)) = (
            copy.of_original(),
            copy.constructors(),
        );
        let (_nothing, mut undone) = copy.of_original();
        for (held, value) in &copy.parts() {
            viewed = viewed.apply(held.through("-view", at, variable(value)));
            copied = copied.apply(held.through("-back", at, variable(value)));
            undone = undone.apply(held.undone(at, variable(value)));
        }

        let there = itself.through("-back", at, variable("this-value"));
        let claim = equation(itself.through("-view", at, there), variable("this-value"));
        let proof = copy.by_original(quote::cite("std", "Path", "refl"), path(undone));

        let owner = self.written.for_item(copy.name.owner.item());
        for (suffix, ty, body) in [
            (
                "view",
                Term::pi("_", own(), self.type_in_block(&original, at)?),
                copy.by_cases(nothing, viewed),
            ),
            (
                "back",
                Term::pi("_", self.type_in_block(&original, at)?, own()),
                copy.by_original(empty, copied),
            ),
            (
                "view-back",
                Term::pi("this-value", self.type_in_block(&original, at)?, claim),
                proof,
            ),
        ] {
            let part = format!("{}-{suffix}", copy.name.part);
            owner.define(
                stated,
                Library::Values,
                &part,
                self.declared_binders()?,
                ty,
                body,
            );
        }
        Ok(())
    }
}
