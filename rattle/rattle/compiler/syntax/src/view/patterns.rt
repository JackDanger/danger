// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Views of patterns.

ghost { from Rattle.syntax.specs.Ast use Sort };
ghost { from Rattle.syntax.specs.Internal.Subtree use Plays, can_play };
ghost { from Rattle.syntax.specs.Internal.Tree use Role, Shape };

use crate::form::Form;
use crate::token::TokenKind;
use crate::view::expressions::LiteralToken;
use crate::view::items::BodyText;
use crate::view::types::{Access, Path};
use crate::view::{HasRole, Ident, List, Subtree, View};
use base::Span;

#[derive(Clone, Copy)]
pub enum PatternKind<'a> {
    Wildcard,
    /// `..`
    Rest,
    /// A lone name is a binding, unless it names a constant or a variant.
    Path(Path<'a>),
    Macro {
        path: Path<'a>,
        arguments: BodyText<'a>,
    },
    /// A name after `ref`, `mut` or `pin`, or a field's shorthand.
    Binding {
        by_reference: bool,
        access: Access,
        name: Ident<'a>,
    },
    At {
        binding: Pattern<'a>,
        pattern: Pattern<'a>,
    },
    Literal {
        is_negative: bool,
        literal: LiteralToken<'a>,
    },
    Range {
        start: Option<Pattern<'a>>,
        end: Option<Pattern<'a>>,
        is_inclusive: bool,
    },
    Reference {
        is_mutable: bool,
        target: Pattern<'a>,
    },
    Tuple(List<'a, Pattern<'a>>),
    Slice(List<'a, Pattern<'a>>),
    Or(List<'a, Pattern<'a>>),
    /// `Some(x)`, or a tuple struct.
    Variant {
        path: Path<'a>,
        fields: List<'a, Pattern<'a>>,
    },
    Struct {
        path: Path<'a>,
        fields: List<'a, FieldPattern<'a>>,
        has_rest: bool,
    },
}

#[derive(Clone, Copy)]
pub struct Pattern<'a> {
    node: Subtree<'a>,
    ghost is_sound: { can_play node (Role.of Sort.pat) ≡ true },
}

impl HasRole for Pattern<'_> {
    ghost role = { Role.of Sort.pat };
}

impl<'a> View<'a> for Pattern<'a> {
    ghost { from Rattle.syntax.specs.Views use pattern_of };

    ghost shape = { Shape.syntax Sort.pat };

    ghost denotes = { pattern_of };

    fn of(node: Subtree<'a>) -> Self {
        Pattern { node }
    }
}

impl<'a> Pattern<'a> {
    ghost { from Rattle.syntax.specs.Views use pattern_kind_of, pattern_of };

    #[inline(always)]
    fn node(self) -> Subtree<'a>
        ensures { (result ≡ self.node) × Plays result (Role.of Sort.pat) }
    {
        self.node
    }

    pub fn span(self) -> Span {
        self.node().span()
    }

    pub fn kind(self) -> PatternKind<'a>
        ensures { pattern_of self ≡ pattern_kind_of result }
    {
        let node = self.node();
        match node.form() {
            Form::Binding => PatternKind::Binding {
                by_reference: node.get(0),
                access: Access::at(node, 1),
                name: node.get(3),
            },
            Form::AtPattern => PatternKind::At {
                binding: node.get(0),
                pattern: node.get(1),
            },
            Form::LiteralPattern => PatternKind::Literal {
                is_negative: node.get(0),
                literal: node.get(1),
            },
            Form::RangePattern => PatternKind::Range {
                start: node.get(0),
                end: node.get(2),
                is_inclusive: node.child(1).is(TokenKind::DotDotEq),
            },
            Form::ReferencePattern => PatternKind::Reference {
                is_mutable: node.get(0),
                target: node.get(1),
            },
            Form::TuplePattern => PatternKind::Tuple(View::of(node)),
            Form::SlicePattern => PatternKind::Slice(View::of(node)),
            Form::OrPattern => PatternKind::Or(View::of(node)),
            Form::VariantPattern => PatternKind::Variant {
                path: node.get(0),
                fields: node.get(1),
            },
            Form::StructPattern => PatternKind::Struct {
                path: node.get(0),
                fields: node.get(1),
                has_rest: node.get(2),
            },
            Form::MacroPattern => PatternKind::Macro {
                path: node.get(0),
                arguments: node.get(1),
            },
            _ if node.is(TokenKind::Underscore) => PatternKind::Wildcard,
            _ if node.is(TokenKind::DotDot) => PatternKind::Rest,
            _ => PatternKind::Path(View::of(node)),
        }
    }
}

/// `S { mut x }` reads as `S { x: mut x }`.
#[derive(Clone, Copy)]
pub struct FieldPattern<'a> {
    name: Ident<'a>,
    pattern: Pattern<'a>,
}

impl<'a> FieldPattern<'a> {
    pub fn name(self) -> Ident<'a>
        ensures { result ≡ self.name }
    {
        self.name
    }

    pub fn pattern(self) -> Pattern<'a>
        ensures { result ≡ self.pattern }
    {
        self.pattern
    }
}

impl HasRole for FieldPattern<'_> {
    ghost role = { Role.of Sort.field_pat };
}

impl<'a> View<'a> for FieldPattern<'a> {
    ghost { from Rattle.syntax.specs.Views use field_pattern_of };

    ghost shape = { Shape.syntax Sort.field_pat };

    ghost denotes = { field_pattern_of };

    fn of(node: Subtree<'a>) -> Self {
        match node.form() {
            Form::FieldPattern => FieldPattern {
                name: node.get(0),
                pattern: node.get(1),
            },
            _ => FieldPattern {
                name: node.get(3),
                pattern: View::of(node),
            },
        }
    }
}
