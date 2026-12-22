// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The typed tree, stored flat. Its types are in the body's [`types::Inference`].

ghost { from Rattle.typeck.specs.Closed use IsEmpty };

mod closed;

use crate::context::Target;
use crate::{Arm, Closure, ExprKind, Opening, PatternKind, Statement};
use base::{ItemId, Span, checked};
pub use closed::ClosedTree;
use std::collections::HashMap;
use types::{Initializer, Settings, Ty, Variance};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expr(pub(crate) u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pattern(pub(crate) u32);

/// Variables are numbered through the whole body, its closures included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Variable(pub(crate) u32);

impl Variable {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Part of one of a tree's lists.
#[derive(Clone, Copy)]
pub struct Run {
    pub(crate) start: u32,
    pub(crate) end: u32,
}

/// A run that is being filled, with room for more items up to `end`. It moves when that is full.
#[derive(Clone, Copy)]
pub(crate) struct Filling {
    pub(crate) start: u32,
    pub(crate) next: u32,
    pub(crate) end: u32,
    /// How much room to make for the first item and those after it.
    pub(crate) wanted: usize,
}

impl Filling {
    #[inline]
    pub(crate) fn new(wanted: usize) -> Self
        ensures { (result.start ≡ 0) × (result.next ≡ 0) × (result.end ≡ 0) }
    {
        Filling {
            start: 0,
            next: 0,
            end: 0,
            wanted,
        }
    }

    /// The items so far.
    #[inline]
    pub(crate) fn run(self) -> Run
        ensures { (result.start ≡ self.start) × (result.end ≡ self.next) }
    {
        Run {
            start: self.start,
            end: self.next,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Declaration {
    name: Span,
    pub(crate) ty: Ty,
    is_mutable: bool,
    is_pinned: bool,
    keeps_temporary: bool,
}

impl Declaration {
    pub fn new(name: Span, ty: Ty, is_mutable: bool, is_pinned: bool) -> Self
        ensures { result.ty ≡ ty }
    {
        Declaration {
            name,
            ty,
            is_mutable,
            is_pinned,
            keeps_temporary: false,
        }
    }

    pub(crate) fn keeping(self, keeps_temporary: bool) -> Self
        ensures { result.ty ≡ self.ty }
    {
        Declaration {
            keeps_temporary,
            ..self
        }
    }

    /// Whether it is written with `ref`, and under no `&`, so that its `let` keeps a temporary.
    pub fn keeps_temporary(&self) -> bool {
        self.keeps_temporary
    }

    /// Empty for a variable that the source doesn't have.
    pub fn name(&self) -> Span {
        self.name
    }

    pub fn ty(&self) -> Ty
        ensures { result ≡ self.now.ty }
    {
        self.ty
    }

    pub fn is_mutable(&self) -> bool {
        self.is_mutable
    }

    pub fn is_pinned(&self) -> bool {
        self.is_pinned
    }
}

pub(crate) fn is_in(inner: Span, outer: Span) -> bool {
    outer.start() <= inner.start()
        && inner.start().saturating_add(inner.len()) <= outer.start().saturating_add(outer.len())
}

#[derive(Drop)]
pub struct Tree {
    pub(crate) settings: Settings,
    pub(crate) forwarded: Option<Initializer>,
    /// Each is a `Value`.
    pub(crate) const_blocks: Vec<u32>,
    pub(crate) strings: Vec<(ItemId, Vec<u8>)>,
    pub(crate) string_ids: HashMap<Vec<u8>, ItemId>,
    pub(crate) promoted: Vec<Closure>,
    /// Those whose bounds the solver assumes.
    pub(crate) openings: Vec<Opening>,
    pub(crate) hidden: Option<(Span, Ty)>,
    pub(crate) real_witnesses: Vec<(ItemId, Ty)>,
    pub(crate) nodes: Vec<(ExprKind, Ty, Span)>,
    /// Each coercion's result and operand, in the order of the results.
    pub(crate) coercions: Vec<(Expr, Expr)>,
    pub(crate) patterns: Vec<(PatternKind, Ty, Span)>,
    pub(crate) variables: Vec<Declaration>,
    pub(crate) closures: Vec<Closure>,
    pub(crate) exprs: Vec<Expr>,
    pub(crate) types: Vec<Ty>,
    pub(crate) fields: Vec<(u32, Expr)>,
    pub(crate) statements: Vec<Statement>,
    pub(crate) arms: Vec<Arm>,
    pub(crate) subpatterns: Vec<(u32, Pattern)>,
    pub(crate) written_instances: Vec<(Expr, Ty)>,
    pub(crate) written_types: Vec<(Pattern, Variance, Ty)>,
    pub(crate) annotations: Vec<(Variable, Ty)>,
    /// By the id of its label.
    pub(crate) targets: Vec<Target>,
}

impl Tree {
    pub fn new() -> Self
        ensures { IsEmpty result }
    {
        Tree {
            settings: Settings::all_off(),
            forwarded: None,
            const_blocks: Vec::new(),
            strings: Vec::new(),
            string_ids: HashMap::new(),
            promoted: Vec::new(),
            hidden: None,
            real_witnesses: Vec::new(),
            nodes: Vec::new(),
            coercions: Vec::new(),
            patterns: Vec::new(),
            variables: Vec::new(),
            closures: Vec::new(),
            openings: Vec::new(),
            exprs: Vec::new(),
            types: Vec::new(),
            fields: Vec::new(),
            statements: Vec::new(),
            arms: Vec::new(),
            subpatterns: Vec::new(),
            written_instances: Vec::new(),
            written_types: Vec::new(),
            annotations: Vec::new(),
            targets: Vec::new(),
        }
    }

    /// Whether it names a constant, or is a `const { .. }`.
    pub(crate) fn is_constant(&self, expr: Expr) -> bool {
        matches!(
            self.nodes.get(expr.0 as usize),
            Some((ExprKind::Const(..), _, _))
        ) || self.const_blocks.contains(&expr.0)
    }

    /// What the body forwards, if it is a constant's and does nothing else.
    pub fn forwarded(&self) -> Option<Initializer> {
        self.forwarded
    }

    /// A tuple of the real types that the result hides, and where the result is written.
    pub fn hidden(&self) -> Option<(Span, Ty)> {
        self.hidden
    }

    pub fn promoted_name(index: usize) -> String {
        format!("promoted-{index}")
    }

    pub fn string_name(index: usize) -> String {
        format!("string-{index}")
    }

    pub(crate) fn clear(&mut self)
        ensures { IsEmpty self.new }
    {
        self.promoted.clear();
        self.hidden = None;
        self.real_witnesses.clear();
        self.forwarded = None;
        self.const_blocks.clear();
        self.strings.clear();
        self.string_ids = HashMap::new();
        self.nodes.clear();
        self.coercions.clear();
        self.patterns.clear();
        self.variables.clear();
        self.closures.clear();
        self.exprs.clear();
        self.types.clear();
        self.fields.clear();
        self.statements.clear();
        self.arms.clear();
        self.subpatterns.clear();
        self.written_instances.clear();
        self.written_types.clear();
        self.annotations.clear();
        self.targets.clear();
    }

    /// Each expression, with its type and its span.
    pub fn nodes(&self) -> &[(ExprKind, Ty, Span)] {
        &self.nodes
    }

    /// That of the first of these `exprs`.
    pub fn first_span(&self, run: Run) -> Option<Span> {
        let first = self.exprs.get(run.start as usize)?;
        let node = self.nodes.get(first.0 as usize)?;
        (run.start < run.end).then_some(node.2)
    }

    /// Closures and `async` blocks, inner ones first.
    pub fn closures(&self) -> &[Closure]
        ensures { result.now ≡ self.now.closures }
    {
        &self.closures
    }
}

pub(crate) fn count<T>(list: &[T]) -> u32
    ensures { result ≡ length list.now }
{
    checked::to_u32(list.len())
}
