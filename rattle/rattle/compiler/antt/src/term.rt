// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that the compiler generates.

ghost { from Rattle.antt.specs.Internal.Size use size };
ghost {
  from Rattle.antt.specs.Term use
    field, fields_of, global, lambda, let_in, pair, pi, project, record_value, term_of, ◌·◌
};
ghost { from RattleLemmas.Lists use sum_by };

mod walks;

use crate::{Level, Snippet};
use base::{ItemPath, Name};
use walks::Children;
pub use walks::{Subterms, SubtermsMut};

/// A term of antt's surface language. antt infers its implicit arguments.
pub enum Term {
    /// An item that a module exports.
    Global(ItemPath, Name),
    /// The same, at these further levels. One that takes only the logic's level gets this one instead.
    GlobalAt(ItemPath, Name, Vec<Level>),
    /// A bound variable. The outermost binder is number 0, in a definition's type and again in its body.
    /// A binder named `_` counts too, though no snippet can name it.
    Local(usize),
    /// The same, where the innermost binder is number 0.
    Innermost(usize),
    /// The innermost variable of this name.
    Variable(Name),
    Number(u64),
    WideNumber(u128),
    Apply(Box<Term>, Box<Term>),
    Lambda(Name, Box<Term>),
    Pi(Name, Box<Term>, Box<Term>),
    Let(Name, Box<Term>, Box<Term>),
    /// `let instance _ = value in body`, which binds a variable.
    LetInstance(Box<Term>, Box<Term>),
    Snippet(Snippet),
    /// A call of one of antt's tactics, with its list.
    Tactic(Name, Box<Fields>),
    /// A function by cases. Each field is a constructor of this module, and its λs bind the
    /// constructor's arguments.
    Cases(ItemPath, Box<Fields>),
    /// No field is in scope in another's type.
    RecordType(Box<Fields>),
    /// A record type whose fields are binders for the later fields' types.
    Telescope(Box<Fields>),
    Record(Box<Fields>),
    Project(Box<Term>, Name),
    Pair(Box<Term>, Box<Term>),
    /// The first, unless it is or applies a global that another module doesn't export.
    OrElse(Box<Term>, Box<Term>),
    /// `Type n`
    Universe(u32),
    /// `Type (𝓁 + n)`, in a module that takes a level.
    UniverseAboveLevel(u32),
    UniverseAt(Level),
    /// A number that tells levels apart. The logic's is 0, `n` is `n + 1`, and a further level `m` has
    /// the variable `m-number`, which a definition takes implicitly if it needs it.
    LevelNumber(Level),
    /// `Type _`, where a body or a later argument decides it.
    UniverseOfBody,
    /// `Type κ`, in a definition whose sort is the next form, or whose body ends in this one.
    OwnUniverse,
    /// `Type ((κ ⊔ 𝓁) + 1)`, which gives a declared record a level parameter `κ` of its own.
    UniverseAboveBothLevels,
    /// `⦃name : domain⦄ → codomain`. With an empty name it binds no variable. Only that kind may
    /// come before a declaration's parameters.
    InstancePi(Name, Box<Term>, Box<Term>),
    /// The type of a declared record's field `f`, such that `r.x` also finds `r.f.x`.
    Opened(Box<Term>),

    // These two may only be a definition's whole body, after its λs.
    /// A data type, whose parameters are those λs. Each field is a constructor and its type.
    Data(Box<Fields>),
    /// A declared record, likewise. Its fields are binders for the later fields' types.
    Declared(Box<Fields>),
}

/// The fields of a record or a record type. One with an empty name is named by its position, from
/// `unnamed-1`.
pub enum Fields {
    Empty,
    Field(Name, Box<Term>, Box<Fields>),
}

/// A loop, so that a deep term doesn't run out of stack.
impl Drop for Term {
    fn drop(&mut self) {
        fn take(child: &mut Term, waiting: &mut Vec<Term>)
            ensures waits { sum_by size waiting.new ≤ sum_by size waiting.old + size child.old }
            ensures left { size child.new ≤ size child.old }
        {
            if !matches!(child.children(), Children::None) {
                waiting.push(std::mem::replace(child, Term::OwnUniverse));
            }
        }

        fn detach(term: &mut Term, waiting: &mut Vec<Term>)
            ensures waits { sum_by size waiting.new < sum_by size waiting.old + size term.old }
            ensures left { size term.new ≤ size term.old }
        {
            match term.children_mut() {
                Children::None => {}
                Children::One(only) => take(only, waiting),
                Children::Two(a, b) => {
                    take(a, waiting);
                    take(b, waiting);
                }
                Children::Fields(mut fields) => {
                    while let Fields::Field(_, child, rest) = fields {
                        take(&mut **child, waiting);
                        fields = &mut **rest;
                    }
                }
            }
        }

        let mut waiting = Vec::new();
        detach(self, &mut waiting);
        while let Some(mut next) = waiting.pop() {
            detach(&mut next, &mut waiting);
        }
    }
}

impl Drop for Fields {
    fn drop(&mut self) {
        let Fields::Field(_, _, rest) = self else {
            return;
        };
        while let Fields::Field(_, _, after) = &mut **rest {
            **rest = std::mem::replace(&mut **after, Fields::Empty);
        }
    }
}

impl Fields {
    pub fn cons(name: &str, term: Term, rest: Fields) -> Fields
        ensures { fields_of result ≡ field name.now (term_of term) (fields_of rest) }
    {
        Fields::Field(Name::new(name), Box::new(term), Box::new(rest))
    }
}

impl Term {
    pub fn global(path: &ItemPath, item: &str) -> Term
        ensures { term_of result ≡ global path.now item.now }
    {
        Term::Global(path.clone(), Name::new(item))
    }

    /// With no levels, it is `global`.
    pub fn global_at(path: &ItemPath, item: &str, levels: Vec<Level>) -> Term {
        if levels.is_empty() {
            Term::global(path, item)
        } else {
            Term::GlobalAt(path.clone(), Name::new(item), levels)
        }
    }

    /// A global at these further levels. Any other term stays as it is.
    pub fn at_levels(self, levels: Vec<Level>) -> Term {
        let placed = match &self {
            Term::Global(path, item) | Term::GlobalAt(path, item, _) => Term::global_at(
                path,
                item.as_str(),
                levels,
            ),
            _ => return self,
        };
        drop(self);
        placed
    }

    /// `self argument`
    pub fn apply(self, argument: Term) -> Term
        ensures { term_of result ≡ term_of self · term_of argument }
    {
        Term::Apply(Box::new(self), Box::new(argument))
    }

    /// `let name = value in body`
    pub fn let_in(name: &str, value: Term, body: Term) -> Term
        ensures { term_of result ≡ let_in name.now (term_of value) (term_of body) }
    {
        Term::Let(Name::new(name), Box::new(value), Box::new(body))
    }

    /// `(first, second)`
    pub fn pair(first: Term, second: Term) -> Term
        ensures { term_of result ≡ pair (term_of first) (term_of second) }
    {
        Term::Pair(Box::new(first), Box::new(second))
    }

    /// `record { name = term; .. }`
    pub fn record_value(fields: Fields) -> Term
        ensures { term_of result ≡ record_value (fields_of fields) }
    {
        Term::Record(Box::new(fields))
    }

    /// `operand.name`
    pub fn project(operand: Term, name: &str) -> Term
        ensures { term_of result ≡ project (term_of operand) name.now }
    {
        Term::Project(Box::new(operand), Name::new(name))
    }

    /// `λ name. body`
    pub fn lambda(name: &str, body: Term) -> Term
        ensures { term_of result ≡ lambda name.now (term_of body) }
    {
        Term::Lambda(Name::new(name), Box::new(body))
    }

    /// `(name : domain) → codomain`
    pub fn pi(name: &str, domain: Term, codomain: Term) -> Term
        ensures { term_of result ≡ pi name.now (term_of domain) (term_of codomain) }
    {
        Term::Pi(Name::new(name), Box::new(domain), Box::new(codomain))
    }
}
