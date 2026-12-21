// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The generics that source doesn't declare.
//!
//! A function or an impl holds for every contract of each function pointer and `dyn` in its header, and for
//! all ghost parameters of each type there. Types that differ only in their lifetimes share one choice.
//! A type with no `impl Owns` stands for the types with ghost parameters in its fields, and shares their choices.
//! So does a trait, for those in its methods' headers.
//! A `dyn` has no choice if its trait has no ghost member, or if it lists `Unconditional`.
//! A function pointer has no choice if the item bounds its type by `Unconditional`, or is a closure's.
//! A future holds its `async fn`'s arguments, so it has the same choices.

use crate::Error;
use crate::futures::async_function_of;
use crate::terms::{boolean, generated, is_of_closure, variable, word};
use crate::values::{Arguments, Node, Value, Values};
use antt::Term;
use types::{
    DataRef, GhostMembers, Head, HeadRef, ImplRef, ItemRef, KindRef, LangItem, OwnerRef,
    ParameterRef, TraitRef, TypeRef,
};
use walk::{Postorder, Preorder, Step};

#[derive(Clone, Copy)]
pub enum Mention<'a> {
    Written(TypeRef<'a>),
    /// A type with ghost parameters that one of the header's traits takes.
    InTrait(DataRef<'a>),
}

/// Each such type in a header, and each such bound of a `dyn`, after those inside it.
pub fn subjects_of<'a>(item: ItemRef<'a>) -> Vec<Mention<'a>> {
    let function = match item.kind() {
        _ if let Some(it) = async_function_of(item) => it,
        KindRef::Impl(it) => return subjects_of_impl(it),
        KindRef::Trait(it) => return subjects_of_trait(it),
        KindRef::Function(it) => it,
        _ => return Vec::new(),
    };

    // A trait's method has the same type in every impl, so it has only its trait's or its impl's.
    let mut found = match function.owner() {
        OwnerRef::Module | OwnerRef::Final(_) => Vec::new(),
        OwnerRef::Trait(of, _) => return subjects_of_trait(of),
        OwnerRef::Impl(owner) if owner.implements().is_some() => return subjects_of_impl(owner),
        OwnerRef::Impl(owner) => subjects_of_impl(owner),
    };

    // A caller can't pick the contract of code that is returned to it.
    if let Some(future) = function.future() {
        search(future.polls.bound.ty, false, &mut found);
    }
    for (index, ty) in function.ty().children().enumerate() {
        search(ty, index > 0, &mut found);
    }
    search_bounds(function.item(), &mut found);
    found
}

fn subjects_of_trait<'a>(of: TraitRef<'a>) -> Vec<Mention<'a>> {
    let mut found = Vec::new();
    for source in of.ghost_sources() {
        found.push(Mention::InTrait(source));
    }
    found
}

/// An associated type is like a result: its user can't pick the contract of code in it.
fn subjects_of_impl<'a>(it: ImplRef<'a>) -> Vec<Mention<'a>> {
    let (header, mut found) = (it.implements().unwrap_or(it.self_ty()), Vec::new());
    for ty in header.children() {
        search(ty, !matches!(ty.head(), Head::Binding(_)), &mut found);
    }
    add_subjects(header, true, &mut found);
    search_bounds(it.item(), &mut found);
    found
}

fn search_bounds<'a>(item: ItemRef<'a>, found: &mut Vec<Mention<'a>>) {
    for parameter in item.parameters() {
        if let ParameterRef::Witness(bound) = parameter {
            search(bound.ty, true, found);
        }
    }
}

fn search<'a>(root: TypeRef<'a>, wants_code: bool, found: &mut Vec<Mention<'a>>) {
    let mut walk = Postorder::new(root);
    loop {
        match walk.step() {
            Step::Enter(ty) => {
                let children: Vec<TypeRef<'a>> = ty.children().collect();
                walk.open(ty, &children);
            }
            Step::Leave(ty) => walk.finish(add_subjects(ty, wants_code, found)),
            Step::Done => return,
        }
    }
}

/// Adds the type itself or a `dyn`'s bounds, but nothing inside them.
fn add_subjects<'a>(ty: TypeRef<'a>, wants_code: bool, found: &mut Vec<Mention<'a>>) {
    match ty.head_ref() {
        HeadRef::Named(it) if it.takes_ghosts() => found.push(Mention::Written(ty)),
        HeadRef::Bound { of, .. } => found.append(&mut subjects_of_trait(of)),
        HeadRef::Plain(Head::Function { .. })
            if wants_code && !is_unconditional_pointer(ty) && !is_of_closure(ty.item()) => {
            found.push(Mention::Written(ty))
        }
        HeadRef::Plain(Head::Dyn) if wants_code && !is_unconditional(ty) => {
            // Its `Drop`, `Future` and `fmt::Write` always have the default members.
            for bound in ty.children() {
                if let HeadRef::Bound { of, .. } = bound.head_ref()
                    && !of.get().is_marker()
                    && of.get().ghosts() != GhostMembers::Absent
                    && !matches!(
                        of.item().lang(),
                        Some(LangItem::Drop | LangItem::Future | LangItem::FmtWrite)
                    )
                {
                    found.push(Mention::Written(bound));
                }
            }
        }
        _ => {}
    }
}

fn is_unconditional(object: TypeRef<'_>) -> bool {
    object.children().any(|bound| names_unconditional(bound))
}

/// Whether a function pointer's type has the bound `Unconditional` in its item.
fn is_unconditional_pointer(ty: TypeRef<'_>) -> bool {
    matches!(ty.head(), Head::Function { .. })
        && ty.item().parameters().iter().any(|parameter| {
            let ParameterRef::Witness(bound) = parameter else {
                return false;
            };
            names_unconditional(bound.ty) && bound.ty.children().any(|it| it.get() == ty.get())
        })
}

fn names_unconditional(bound: TypeRef<'_>) -> bool {
    matches!(bound.head_ref(), HeadRef::Bound { of, .. } if of.item().lang() == Some(LangItem::Unconditional))
}

/// A parameter's bound `DynDrop`.
pub fn dyn_drop_bound<'a>(item: ItemRef<'a>, index: usize) -> Option<TypeRef<'a>> {
    for parameter in &item.parameters() {
        if let ParameterRef::Witness(bound) = parameter
            && bound.of.item().lang() == Some(LangItem::DynDrop)
            && matches!(bound.subject.head(), Head::Parameter(it) if it as usize == index)
        {
            return Some(bound.ty);
        }
    }
    None
}

impl<'a> Values<'a> {
    pub fn subject_at(
        &mut self,
        mention: Mention<'a>,
        at: &Arguments<'a>,
    ) -> Result<Value<'a>, Error> {
        match mention {
            Mention::Written(ty) => self.evaluate(ty, at),
            Mention::InTrait(it) => Ok(self.add(Node::Built(
                HeadRef::Named(it),
                Arguments::none(),
            ))),
        }
    }

    /// The subject itself, or else the types that it stands for.
    pub fn chosen_for(&mut self, subject: &Value<'a>) -> Result<Vec<Value<'a>>, Error> {
        let mut all = Vec::new();
        match self.node(subject) {
            Node::Built(HeadRef::Named(it), _) if !it.get().has_ghost_parameters() => {
                for (_, value, _) in self.held_by(it)? {
                    all.push(value);
                }
            }
            _ => all.push(subject.clone()),
        }
        Ok(all)
    }

    /// Each other type whose ghost parameters a type takes, with their names.
    pub fn held_by(
        &mut self,
        ty: DataRef<'a>,
    ) -> Result<Vec<(DataRef<'a>, Value<'a>, Vec<&'a str>)>, Error> {
        let mut held = Vec::new();
        for (source, names) in ty.ghost_sources().ok_or(Error::NotDescribedYet)? {
            if source.id() != ty.id() {
                let value = self.add(Node::Built(HeadRef::Named(source), Arguments::none()));
                held.push((source, value, names));
            }
        }
        Ok(held)
    }

    /// The variable for a type's contract or its ghost parameters, if the header binds one.
    pub fn choice_for(&self, subject: &Value<'a>) -> Option<Term> {
        for (other, name) in &self.chosen {
            if self.is_same_type(other, subject) {
                return Some(variable(name));
            }
        }
        None
    }

    /// Of each function pointer that the header binds.
    pub fn pointer_measures(&self) -> Vec<Term> {
        let mut measures = Vec::new();
        for (subject, name) in &self.chosen {
            if matches!(self.node(subject), Node::Pointer(..)) {
                measures.push(variable(&format!("{name}-measure")));
            }
        }
        measures
    }

    /// Whether a function pointer is total, and the measure that its code needs.
    pub fn calling_of(&self, pointer: &Value<'a>) -> (Term, Term) {
        for (other, name) in &self.chosen {
            if self.is_same_type(other, pointer) {
                return (
                    variable(&format!("{name}-is_total")),
                    variable(&format!("{name}-measure")),
                );
            }
        }
        (boolean(false), word("least_pointer_measure"))
    }

    /// What a clause calls that variable, and its type.
    pub fn new_choice(&mut self, subject: &Value<'a>) -> Result<(String, Term), Error> {
        if self.has_namesake(subject) {
            return Err(Error::AmbiguousName);
        }

        Ok(match self.node(subject) {
            Node::Built(HeadRef::Named(it), at) => (
                format!("{}-ghosts", it.item().name()),
                if at.levels.is_empty() {
                    generated(it.item(), &["types"], "Ghosts")
                } else {
                    generated(it.item(), &["contracts"], "Ghosts").at_levels(at.describe_levels())
                },
            ),
            Node::Built(HeadRef::Bound { of, .. }, _) => (
                format!("dyn-{}", of.item().name()),
                self.contract_type(subject)?,
            ),
            _ => (String::from("the-fn"), self.contract_type(subject)?),
        })
    }

    /// Another type of the same name has a choice. Either may be in a private field, out of a reader's sight.
    fn has_namesake(&self, subject: &Value<'a>) -> bool {
        let Node::Built(HeadRef::Named(own), _) = self.node(subject) else {
            return false;
        };
        for (chosen, _) in &self.chosen {
            if let Node::Built(HeadRef::Named(other), _) = self.node(chosen)
                && other.id() != own.id()
                && other.item().name() == own.item().name()
            {
                return true;
            }
        }
        false
    }

    /// But for their lifetimes. It has to tell apart all that the trait solver does, or two impls would share
    /// their members.
    pub fn is_same_type(&self, left: &Value<'a>, right: &Value<'a>) -> bool {
        let mut walk = Preorder::new((left, right));
        while let Some((left, right)) = walk.next() {
            let (Some((head, ours)), Some((other, theirs))) = (
                left.as_added().spelled_out(),
                right.as_added().spelled_out(),
            ) else {
                match (left.as_added(), right.as_added()) {
                    _ if left.is(right) => {}
                    (Node::Family(name, ours), Node::Family(other, theirs)) if name == other => {
                        for pair in ours.iter().zip(theirs.iter()) {
                            walk.push(pair);
                        }
                    }
                    _ => return false,
                }
                continue;
            };

            let is_witness = matches!(head, Head::Impl(_) | Head::BuiltIn(_));
            if head.without_binder() != other.without_binder()
                || ours.values.len() != theirs.values.len()
                || !is_witness && ours.levels != theirs.levels
            {
                return false;
            }
            for pair in ours.values.iter().zip(theirs.values.iter()) {
                walk.push(pair);
            }
        }
        true
    }
}
