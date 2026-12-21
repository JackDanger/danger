// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ConstructorArity`: a constructor has another number of arguments, or a binder of another number of names, than its declaration gives it.

use super::matches::{Entry, Of};
use super::{NamedItem, Quoted, Worded, Wording};
use crate::span::Span;

shaped! {
/// What is found.
pub enum Finding in ConstructorArity {
    /// In a face of a constructor's boundary an earlier constructor of the declaration has another number of arguments than one for each explicit field and then one for each dimension.
    InAFace = "arguments-of-a-constructor-in-a-face" {
        constructor: NamedItem,
        /// how many explicit fields it has
        fields: usize,
        /// how many dimensions it has
        dimensions: usize,
        /// how many arguments are written
        given: usize,
    },
    /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, the λs bind more names than the field has arguments.
    InfinitaryFieldBindsTooMany = "infinitary-field-binds-too-many" {
        constructor: NamedItem,
        /// which of the constructor's fields, from 1
        nth_field: usize,
        /// how many arguments the field has
        arguments: usize,
        /// how many names the λs there bind, one inside the other
        bound: usize,
    },
    /// A constructor's pattern writes, without braces, another number of patterns than the constructor has explicit fields and dimensions (the matches specification, 4.6).
    MatchConstructorArity = "match-constructor-arity" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// how many patterns are written after the constructor, without braces
        written: u32,
        /// how many explicit fields it has
        fields: u32,
        /// how many dimensions it has: a pattern writes one for each, after the fields'
        dimensions: u32,
    },
    /// `(r → h)` names the hypothesis of a field that is not recursive, and so has none (the matches specification, 12.4).
    MatchHypothesisOfNoRecursiveField = "match-hypothesis-of-no-recursive-field" {
        of: Box<Of>,
        /// the name `h`
        named: Box<NamedItem>,
        /// the field `r`
        field: Box<Entry>,
    },
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern names an implicit field that the constructor has not (the matches specification, 4.6).
    MatchNoSuchImplicitField = "match-no-such-implicit-field" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// the name as it is written
        name: Quoted,
        /// where the name is written
        name_at: Span,
        /// the implicit fields that the constructor has, in order
        implicit_fields: Vec<NamedItem>,
    },
    /// `{z = p}` or `⦃z = p⦄` in a constructor's pattern stands before or after the place that the field `z` has in the constructor's type, among the patterns of the explicit fields (the matches specification,
    /// 4.6).
    MatchImplicitFieldNamedOutOfOrder = "match-implicit-field-named-out-of-order" {
        of: Box<Of>,
        /// the pattern's constructor
        constructor: Box<NamedItem>,
        /// the name as it is written
        name: Quoted,
        /// where the name is written
        name_at: Span,
        /// on which side of its place it stands
        stands: OutOfOrder,
    },
}
}

shaped! {
/// On which side of its place `{z = p}` or `⦃z = p⦄` stands.
pub enum OutOfOrder {
    /// the field comes later in the constructor's type: after an explicit field for which no pattern is written yet
    TooEarly,
    /// the field comes earlier in the constructor's type than the patterns before the name reach
    TooLate,
    /// too early, and the field is an instance field, written in `⦃ ⦄`
    InstanceTooEarly,
    /// too late, likewise
    InstanceTooLate,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::InAFace {
                constructor,
                fields,
                dimensions,
                ..
            } => {
                to.words("in a face, `")
                    .name(constructor)
                    .words("` takes exactly ")
                    .number(*fields as u64);
                match dimensions {
                    0 => to.words(" argument(s), one per explicit field"),
                    _ => to
                        .words(" argument(s), one per explicit field, and then its ")
                        .number(*dimensions as u64)
                        .words(" dimension(s)"),
                };
            }
            Finding::InfinitaryFieldBindsTooMany {
                constructor,
                nth_field,
                arguments,
                ..
            } => {
                to.words("in this face, `")
                    .name(constructor)
                    .words("`'s infinitary field ")
                    .number(*nth_field as u64)
                    .words(" binds at most its ")
                    .number(*arguments as u64)
                    .words(" argument(s)");
            }
            Finding::MatchConstructorArity {
                constructor,
                written,
                fields,
                dimensions,
                ..
            } => {
                to.words("`").name(constructor).words("` has ");
                match fields {
                    0 => to.words("no explicit field"),
                    1 => to.words("one explicit field"),
                    _ => to.number(u64::from(*fields)).words(" explicit fields"),
                };
                match dimensions {
                    0 => &mut *to,
                    1 => to.words(" and one dimension"),
                    _ => to
                        .words(" and ")
                        .number(u64::from(*dimensions))
                        .words(" dimensions"),
                };
                to.words(", and this pattern writes ")
                    .number(u64::from(*written))
                    .advice();
                let expected = &(fields + dimensions);
                match expected {
                    0 => to.words("write `").name(constructor).words("` alone"),
                    1 => to
                        .words("write one pattern after `")
                        .name(constructor)
                        .words("`"),
                    _ => to
                        .words("write ")
                        .number(u64::from(*expected))
                        .words(" patterns after `")
                        .name(constructor)
                        .words("`"),
                };
            }
            Finding::MatchHypothesisOfNoRecursiveField { named, field, .. } => {
                to.words("`")
                    .name(named)
                    .words("` names the hypothesis of ")
                    .clause(&**field)
                    .words(", which is no recursive field: its type does not end in the type that is matched on")
                    .advice()
                    .words("write the field's pattern alone");
            }
            Finding::MatchImplicitFieldNamedOutOfOrder {
                constructor,
                name,
                stands,
                ..
            } => {
                use OutOfOrder::{InstanceTooEarly, InstanceTooLate, TooLate};
                let instance = matches!(stands, InstanceTooEarly | InstanceTooLate);
                if matches!(stands, TooLate | InstanceTooLate) {
                    to.words("`")
                        .braced_quoted_given(name, instance)
                        .words("` is written too late: constructor `")
                        .name(constructor)
                        .words("`'s implicit `")
                        .braced_quoted(name, instance)
                        .words("` comes earlier in its type than the patterns before this one reach (implicit arguments are matched by name in the type's order)")
                        .advice()
                        .words("move `")
                        .braced_quoted_given(name, instance)
                        .words("` left");
                } else {
                    to.words("constructor `")
                        .name(constructor)
                        .words("` has no implicit argument `")
                        .braced_quoted(name, instance)
                        .words("` before its next explicit argument (implicit arguments are matched by name in the type's order)")
                        .advice()
                        .words("move `")
                        .braced_quoted_given(name, instance)
                        .words("` right, behind the patterns for the explicit arguments that come before it in the type of `")
                        .name(constructor)
                        .words("`");
                }
            }
            Finding::MatchNoSuchImplicitField {
                constructor,
                name,
                implicit_fields,
                ..
            } => {
                to.words("`")
                    .name(constructor)
                    .words("` has no implicit field called `")
                    .quoted(name)
                    .words("`");
                if implicit_fields.is_empty() {
                    to.words(": it has no implicit field at all")
                        .advice()
                        .words("take the pattern for `")
                        .quoted(name)
                        .words("` out");
                } else {
                    to.advice().words("name one of its implicit fields: ").list(
                        implicit_fields,
                        ", ",
                        |to, field| {
                            match field.is_instance() {
                                true => to.words("`").braced(field),
                                false => to.words("`").name(field),
                            }
                            .words("`");
                        },
                    );
                }
            }
        }
    }
}

impl Finding {
    /// The match that this finding refuses, if it is one of the refusals of the compiler of matches ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchConstructorArity { of, .. }
            | Finding::MatchHypothesisOfNoRecursiveField { of, .. }
            | Finding::MatchImplicitFieldNamedOutOfOrder { of, .. }
            | Finding::MatchNoSuchImplicitField { of, .. } => Some(of),
            _ => None,
        }
    }
}
