// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that several fields have is released by one law, and what that says has one name. Without
//! them, an enum with two variants of another would double the proof at each depth.

use crate::Role;
use crate::builder::Builder;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Expr, Node};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::walks::{Fold, Visit};

/// What is said of a value with no more parts than this is written out.
const MOST_PARTS: u32 = 64;

/// The same in a closure whose contract is read off its body, since that leaves out a fact with a name.
const MOST_PARTS_READ: u32 = 1024;

/// A part's type, with the definition of what its law says.
#[derive(Clone, Drop)]
pub(crate) struct Named<'a> {
    ty: Type<'a>,
    /// The list of the lifetimes that end.
    ending: Expr<'a>,
    ended: Expr<'a>,
}

/// What stands for the law of a named type.
#[derive(Drop)]
pub(super) struct Law<'a> {
    ty: Type<'a>,
    binder: Binder<'a>,
    proof: Expr<'a>,
}

#[derive(Drop)]
struct Visited<'a> {
    ty: Type<'a>,
    /// With itself, when all are written out. It stays at its greatest value.
    part_count: u32,
    is_repeated: bool,
}

impl<'a> Builder<'a> {
    /// For each type that a large value has more than once, after those inside it.
    pub(super) fn name_repeated(&mut self, ty: &Type<'a>, ending: &[Expr<'a>]) -> Vec<Named<'a>> {
        let (x, mut named) = (self.exprs, Vec::new());
        let listed = x.list(ending);
        for part in self.repeated_parts(ty, ending) {
            let ended = match self.name_among(&self.named_ends, &part, listed) {
                Some(earlier) => earlier,
                None => self.declare_ended(&part, ending, &named),
            };
            named.push(Named {
                ty: part,
                ending: listed,
                ended,
            });
        }
        named
    }

    fn declare_ended(
        &mut self,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
        inside: &[Named<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        let claim = self.ended_with(ty, ending, Typed::fixed(x.the("value")), inside);
        let ended = self.declare_plain(
            &format!("ended-{}", self.named_ends.len()),
            Role::Abbreviation,
            x.arrow(self.value_type(ty), x.add(Node::UniverseAboveLevel(0))),
            x.function(&["value"], claim.term),
        );
        self.named_ends.push(Named {
            ty: ty.clone(),
            ending: x.list(ending),
            ended,
        });
        ended
    }

    pub(super) fn name_among(
        &self,
        named: &[Named<'a>],
        ty: &Type<'a>,
        ending: Expr<'a>,
    ) -> Option<Expr<'a>> {
        for it in named {
            if it.ending == ending && self.is_same_part(&it.ty, ty) {
                return Some(it.ended);
            }
        }
        None
    }

    /// The type's law, after that of each named type.
    pub(super) fn releases(
        &mut self,
        ty: &Type<'a>,
        ending: &[Expr<'a>],
        named: &[Named<'a>],
    ) -> Expr<'a> {
        let (x, mut laws) = (self.exprs, Vec::new());
        for it in named {
            let about = [self.type_name(&it.ty), self.decoder(&it.ty), it.ended];
            let claim = x.apply(x.call("Releases", &[x.the("ending")]), &about);
            let proof = self.releases_with(&it.ty, ending, &laws);
            laws.push(Law {
                ty: it.ty.clone(),
                binder: x.fresh("releases"),
                proof: x.call("as_typed", &[claim, proof]),
            });
        }

        let mut whole = self.releases_with(ty, ending, &laws);
        while let Some(it) = laws.pop() {
            whole = x.add(Node::Let(it.binder, it.proof, whole));
        }
        whole
    }

    pub(super) fn law_among(&self, laws: &[Law<'a>], ty: &Type<'a>) -> Option<Expr<'a>> {
        for it in laws {
            if self.is_same_part(&it.ty, ty) {
                return Some(self.exprs.bound(it.binder));
            }
        }
        None
    }

    /// A definition can't name an opened type.
    fn repeated_parts(&mut self, ty: &Type<'a>, ending: &[Expr<'a>]) -> Vec<Type<'a>> {
        if self.has_openings() {
            return Vec::new();
        }

        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(ty.clone()));
        let mut visited = Vec::<Visited<'a>>::new();
        let part_count = loop {
            visit = match visit {
                Visit::Enter(part) => match self.visit_again(&mut visited, &part) {
                    Some(part_count) => fold.value(part_count),
                    None => fold.after(self.released_parts(&part, ending), part),
                },
                Visit::Leave(part, counts) => {
                    let mut part_count = 1u32;
                    for it in &counts {
                        part_count = part_count.saturating_add(*it);
                    }
                    if !counts.is_empty() {
                        visited.push(Visited {
                            ty: part,
                            part_count,
                            is_repeated: false,
                        });
                    }
                    fold.value(part_count)
                }
                Visit::Done(part_count) => break part_count,
            };
        };

        let most = match self.asked.reading {
            Some(_) => MOST_PARTS_READ,
            None => MOST_PARTS,
        };
        let mut repeated = Vec::new();
        for it in visited {
            if it.is_repeated && part_count > most {
                repeated.push(it.ty.clone());
            }
        }
        repeated
    }

    fn visit_again(&self, visited: &mut [Visited<'a>], ty: &Type<'a>) -> Option<u32> {
        for it in visited {
            if self.is_same_part(&it.ty, ty) {
                it.is_repeated = true;
                return Some(it.part_count);
            }
        }
        None
    }

    /// Those whose laws make this one's.
    fn released_parts(&mut self, ty: &Type<'a>, ending: &[Expr<'a>]) -> Vec<Type<'a>> {
        if super::as_unique(ty).is_some() || !self.has_mut(ty, ending) {
            return Vec::new();
        }
        match ty.form() {
            Form::Array { element, .. } => vec![element.clone()],
            _ => self.all_field_types(ty),
        }
    }
}
