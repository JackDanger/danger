// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the large terms that a definition repeats.
//!
//! A witness holds one for each bound of its impl, so nested impls repeat exponentially many. Each
//! becomes a `let`. That changes no statement, and antt refuses a proof that cites the wrong one.

use crate::callees::bounds::reused::Reused;
use crate::terms::expr::{Binder, Braces, Expr, Exprs, Node, count};
use crate::terms::findings::{Mark, is_hypothesis};
use base::{ItemId, ItemIndex};

/// Outside a proof of nested impls' bounds, terms get names only beside a repeated one that has this many nodes.
const LARGE: u32 = 1024;

/// Then so does each repeated one that has this many.
const WORTH_A_NAME: u32 = 32;

/// The same, in a definition that no author reads.
const SMALLEST_NAMED: u32 = 3;

const ALL_SHOWN: &str = "all_shown";

/// What is known of a term from its parts.
#[derive(Clone, Copy)]
pub(crate) struct Extent {
    /// Its nodes when it is written out. It has none if it binds a variable or depends on where it is.
    size: u32,
    /// Whether it has a size, but for functions that read no variable from outside.
    is_movable: bool,
    /// Whether it applies a definition whose arguments are all written, so that antt infers its type.
    is_inferred: bool,
    makes_a_type: bool,
    /// Of the definition that it applies.
    pub(super) mark: Mark,
    pub(super) has_generics: bool,
    /// Whether it has a variable besides `declarations` and `generics`.
    pub(super) has_local: bool,
}

impl Extent {
    pub(super) fn of(node: Node<'_>) -> Self {
        match node {
            Node::Global(module, name) | Node::GlobalAt(module, name, _) => Extent {
                is_inferred: is_inferred(name.as_str()),
                makes_a_type: makes_a_type(name.as_str()),
                mark: Mark::of(module, name.as_str()),
                ..Self::sized(1)
            },
            Node::Bound(binder) => {
                let is_common = binder.number == 0;
                let has_generics = is_common && binder.name.as_str() == "generics";
                let is_declarations = is_common && binder.name.as_str() == "declarations";
                Extent {
                    has_generics,
                    has_local: !has_generics && !is_declarations,
                    ..Self::sized(1)
                }
            }
            Node::Number(_)
            | Node::WideNumber(_)
            | Node::LevelNumber(_)
            | Node::Universe(_)
            | Node::UniverseAt(_)
            | Node::UniverseAboveLevel(_)
            | Node::Record(Braces::Value, None) => Self::sized(1),
            Node::Apply(function, argument) => Extent {
                is_inferred: function.extent.is_inferred,
                makes_a_type: function.extent.makes_a_type,
                mark: function.extent.mark,
                ..function.extent.and(argument.extent)
            },
            Node::Pair(first, second) => first.extent.and(second.extent),
            Node::Record(Braces::Value, Some(field)) => field.value.extent.and(field.rest.extent),
            Node::Project(record, _) => Extent {
                makes_a_type: record.extent.is_inferred || record.extent.makes_a_type,
                ..record.extent.and(Self::sized(1))
            },
            Node::Lambda(binder, body) => {
                let is_identity = matches!(body.node(), Node::Bound(it) if it == binder);
                let is_closed = !body.extent.has_local && binder.name.as_str() != "generics";
                Extent {
                    is_movable: is_identity || is_closed && body.extent.is_movable,
                    has_generics: body.extent.has_generics,
                    ..Self::sized(0)
                }
            }
            _ => Self::sized(0),
        }
    }

    fn sized(size: u32) -> Self {
        Extent {
            size,
            is_movable: size > 0,
            is_inferred: false,
            makes_a_type: false,
            mark: Mark::Unmarked,
            has_generics: false,
            has_local: false,
        }
    }

    fn and(self, other: Self) -> Self {
        Extent {
            size: if self.size == 0 || other.size == 0 {
                0
            } else {
                self.size.saturating_add(other.size)
            },
            is_movable: self.is_movable && other.is_movable,
            is_inferred: false,
            makes_a_type: false,
            mark: Mark::Unmarked,
            has_generics: self.has_generics || other.has_generics,
            has_local: self.has_local || other.has_local,
        }
    }

    pub(super) fn is_large(self) -> bool {
        self.size >= LARGE
    }

    pub(super) fn may_have_a_name(self, names_all: bool) -> bool {
        if names_all {
            let is_worth_it = self.size == 0 || self.size >= SMALLEST_NAMED;
            (self.is_inferred || self.makes_a_type) && self.is_movable && is_worth_it
        } else {
            self.is_inferred && self.size >= WORTH_A_NAME
        }
    }
}

fn is_inferred(name: &str) -> bool {
    name == "witness_of"
        || name == "copy_of_data"
        || name.ends_with("-members")
        || name.ends_with("-source")
        || name.ends_with("-Value")
}

/// The same, of the small terms that types are made of.
fn makes_a_type(name: &str) -> bool {
    name.ends_with("_source")
        || matches!(
            name,
            "concrete_of"
                | "RefValue"
                | "any_dyn"
                | "droppable_dyn"
                | "dyn_method"
                | "method_promise"
                | "type_promise"
                | "hiding_name"
                | "bundle_name"
                | "never_total"
        )
}

/// What isn't written out, since a lemma proves it.
#[derive(Clone, Copy)]
pub(super) struct Cited<'p, 'a> {
    pub(super) findings: bool,
    pub(super) bounds: Option<&'p Reused<'a>>,
}

impl Cited<'_, '_> {
    fn nothing() -> Self {
        Cited {
            findings: false,
            bounds: None,
        }
    }
}

/// With whether each is applied to an argument there.
fn parts_of<'a>(
    x: &'a Exprs,
    expr: Expr<'a>,
    cited: Cited<'_, 'a>,
) -> [Option<(Expr<'a>, bool)>; 2] {
    if let Some((_, proof)) = x.as_finding(expr) {
        return [(!cited.findings).then_some((proof, false)), None];
    }
    if let Some(shown) = x.as_needs(expr, cited.bounds) {
        return [Some((shown, false)), None];
    }
    if let Some((binder, _, rest)) = x.as_reused(expr, cited.bounds) {
        return [Some((x.lambda(binder, rest), false)), None];
    }
    match x.node(expr) {
        Node::Apply(function, argument) => [Some((function, true)), Some((argument, false))],
        Node::Hole(hole) => [x.content(hole).map(|it| (it, false)), None],
        node => {
            let (first, last) = node.parts();
            [first.map(|it| (it, false)), last.map(|it| (it, false))]
        }
    }
}

/// What a search has noted of each term, as bits.
#[derive(Drop)]
pub(super) struct Marks(ItemIndex);

pub(super) const NAMED: usize = 1;

pub(super) const SEEN: usize = 2;

const HAS_INNER_VARIABLE: usize = 4;

const ONCE: usize = 8;

const TWICE: usize = 16;

/// It occurs with all of its arguments.
const COMPLETE: usize = 32;

impl Marks {
    pub(super) fn new() -> Self {
        Marks(ItemIndex::new())
    }

    pub(super) fn of(&self, term: Expr<'_>) -> usize {
        self.0.get(key_of(term)).unwrap_or(0)
    }

    pub(super) fn mark(&mut self, term: Expr<'_>, marks: usize) {
        self.0.insert(key_of(term), self.of(term) | marks);
    }
}

/// No two terms have the same.
pub(super) fn key_of(term: Expr<'_>) -> ItemId {
    ItemId::from_bits(term.number as u64)
}

impl Exprs {
    /// The logic's `Shown`, from its `ForAllOf`. Each impl in that repeats the witnesses of those inside it.
    pub(crate) fn all_shown<'a>(&'a self, each: Expr<'a>) -> Expr<'a> {
        self.has_large_terms.set(true);
        self.call(ALL_SHOWN, &[each])
    }

    pub(super) fn is_all_shown<'a>(&'a self, expr: Expr<'a>) -> bool {
        match self.node(expr) {
            Node::Apply(rule, _) if let Node::Global(_, name) = self.node(rule) => {
                name.as_str() == ALL_SHOWN
            }
            _ => false,
        }
    }

    /// When it is written out.
    pub(crate) fn has_more_nodes<'a>(&'a self, whole: Expr<'a>, most: u32) -> bool {
        let (mut left, mut pending) = (most, vec![whole]);
        while let Some(next) = pending.pop() {
            let Some(fewer) = left.checked_sub(1) else {
                return true;
            };
            left = fewer;

            let (first, last) = self.node(next).parts();
            if let Some(part) = first {
                pending.push(part);
            }
            if let Some(part) = last {
                pending.push(part);
            }
        }
        false
    }
}

impl Exprs {
    /// Whether writing it out more than doubles its nodes.
    pub(crate) fn repeats<'a>(&'a self, whole: Expr<'a>) -> bool {
        let distinct = distinct_parts(self, whole, &mut Marks::new(), Cited::nothing()).len();
        self.has_more_nodes(whole, count(distinct).saturating_mul(2))
    }
}

/// Each of its parts once, after its own parts. It leaves out those that have names.
fn distinct_parts<'a>(
    x: &'a Exprs,
    whole: Expr<'a>,
    marks: &mut Marks,
    cited: Cited<'_, 'a>,
) -> Vec<Expr<'a>> {
    let (mut all, mut pending) = (Vec::new(), vec![(whole, false)]);
    while let Some((next, is_done)) = pending.pop() {
        if is_done {
            all.push(next);
        } else if marks.of(next) & (NAMED | SEEN) == 0 {
            marks.mark(next, SEEN);
            pending.push((next, true));
            for (part, _) in parts_of(x, next, cited).iter().flatten() {
                pending.push((*part, false));
            }
        }
    }
    all
}

/// Which variables a named term may have.
#[derive(Clone, Copy)]
pub(super) struct Reach {
    pub(super) generics: bool,
    pub(super) locals: bool,
}

impl Reach {
    fn covers(self, extent: Extent) -> bool {
        (self.generics || !extent.has_generics) && (self.locals || !extent.has_local)
    }
}

/// Marks those that have a variable which one of them binds. Each comes after its own parts.
fn mark_inner_variables<'a>(
    x: &'a Exprs,
    all: &[Expr<'a>],
    marks: &mut Marks,
    cited: Cited<'_, 'a>,
) {
    // A finding may cite a hypothesis that is bound inside.
    let assumes = |it: &Expr<'a>| binder_of(x.node(*it)).is_some_and(is_hypothesis);
    let are_inner = all.iter().any(assumes);
    for expr in all {
        if let Some(binder) = binder_of(x.node(*expr)) {
            marks.mark(x.bound(binder), HAS_INNER_VARIABLE);
        } else if matches!(x.node(*expr), Node::Known(..))
            || are_inner && x.as_finding(*expr).is_some()
        {
            // A lemma's proof binds what this reads.
            marks.mark(*expr, HAS_INNER_VARIABLE);
        }
    }
    for expr in all {
        if expr.extent.is_movable && !expr.extent.has_local {
            continue;
        }
        for (part, _) in parts_of(x, *expr, cited).iter().flatten() {
            if marks.of(*part) & HAS_INNER_VARIABLE != 0 {
                marks.mark(*expr, HAS_INNER_VARIABLE);
            }
        }
    }
}

pub(super) fn binder_of<'a>(node: Node<'a>) -> Option<Binder<'a>> {
    match node {
        Node::Lambda(binder, _)
        | Node::Pi(binder, ..)
        | Node::InstancePi(binder, ..)
        | Node::Let(binder, ..)
        | Node::Given(binder, ..) => Some(binder),
        Node::Record(Braces::Telescope | Braces::Declared, Some(field)) => Some(field.binder),
        _ => None,
    }
}

/// Those to name. Each comes before those that are parts of it. `marks` has those that are `NAMED` so far.
pub(super) fn repeated_in<'a>(
    x: &'a Exprs,
    whole: Expr<'a>,
    mut marks: Marks,
    reach: Reach,
    names_all: bool,
    cited: Cited<'_, 'a>,
) -> Vec<Expr<'a>> {
    let (mut left, mut chosen) = (distinct_parts(x, whole, &mut marks, cited), Vec::new());
    let mut has_large = names_all || x.is_all_shown(whole);
    if has_large {
        mark_inner_variables(x, &left, &mut marks, cited);
    } else if !left.iter().any(|it| it.extent.is_large()) {
        return chosen;
    }

    while let Some(next) = left.pop() {
        let noted = marks.of(next);
        let mut is_repeated = noted & TWICE != 0;
        if is_repeated
            && next.extent.may_have_a_name(names_all)
            && noted & (COMPLETE | HAS_INNER_VARIABLE) == COMPLETE
            && reach.covers(next.extent)
        {
            has_large = has_large || next.extent.is_large();
            chosen.push(next);
            is_repeated = false;
        }

        for &(part, is_applied) in parts_of(x, next, cited).iter().flatten() {
            let is_again = is_repeated || marks.of(part) & ONCE != 0;
            let count = if is_again { ONCE | TWICE } else { ONCE };
            marks.mark(part, if is_applied { count } else { count | COMPLETE });
        }
    }
    if !has_large {
        chosen.clear();
    }
    chosen
}
