// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type parameter that no field holds, like that of a typed index. The type's values are the same at any
//! argument, so `struct Node { parent: Id<Node> }` doesn't recur.

use crate::data::derived::cycles::leads_to;
use crate::scope::{Arguments, Form, Scope, Value};
use stack::{Machine, Step, run};
use types::{DataRef, Head, HeadRef, LangItem, Parameter, ProofView, Scalar, TraitRef, TypeRef};

/// This also stops the search in a recursive type, which holds all its parameters.
const MOST_TYPES: u32 = 64;

/// Whether it is only ever inside a `PhantomData`, a `NonNull`, a raw pointer or a signature.
pub(crate) fn is_phantom(ty: DataRef<'_>, parameter: usize) -> bool {
    let mut pending = vec![(ty, parameter)];
    for _ in 0..MOST_TYPES {
        let Some((next, index)) = pending.pop() else {
            return true;
        };
        if matches!(
            next.item().lang(),
            Some(LangItem::PhantomData | LangItem::NonNull)
        ) {
            continue;
        }
        if !is_its_fields(next, index) || !passes_on(next, index, &mut pending) {
            return false;
        }
    }
    false
}

/// A type's arguments, but for those.
pub(super) fn held_arguments<'a>(ty: TypeRef<'a>) -> Vec<TypeRef<'a>> {
    let mut held = Vec::new();
    if matches!(
        ty.head(),
        Head::Pointer { .. } | Head::Function { .. } | Head::Dyn
    ) {
        return held;
    }
    for (index, argument) in ty.children().enumerate() {
        if !matches!(ty.head_ref(), HeadRef::Named(it) if is_phantom(it, index)) {
            held.push(argument);
        }
    }
    held
}

/// A derived comparison's members ignore a phantom argument, but take its members, which may be the ones being defined. So
/// this puts `bool` for each one that leads back, in the types that derive the trait.
pub(super) fn for_derive<'a>(scope: &mut Scope<'a>, of: TraitRef<'a>, ty: &Value<'a>) -> Value<'a> {
    let plain = run(scope, Task { ty, of });
    if plain.is_same_shape(ty) {
        ty.clone()
    } else {
        plain
    }
}

#[derive(Clone, Copy)]
struct Task<'v, 'a> {
    ty: &'v Value<'a>,
    of: TraitRef<'a>,
}

/// Each is named after the part that it waits for.
#[derive(Drop)]
enum Frame<'v, 'a> {
    /// With the array's length.
    Element(&'v Value<'a>),
    First(Task<'v, 'a>),
    /// With the new form, and the new others so far.
    Other(Task<'v, 'a>, Form<'a>, Vec<Value<'a>>),
}

type Next<'v, 'a> = Step<Task<'v, 'a>, Frame<'v, 'a>, Value<'a>>;

impl<'v, 'a> Machine<Task<'v, 'a>> for Scope<'a> {
    type Frame = Frame<'v, 'a>;

    type Value = Value<'a>;

    fn start(&mut self, task: Task<'v, 'a>) -> Next<'v, 'a> {
        let Task { ty, of } = task;
        match ty.form() {
            Form::Other(HeadRef::Named(_)) => next_part(self, task, ty.form().clone(), Vec::new()),
            Form::Array(element, length) => Step::Call(
                Task { ty: element, of },
                Frame::Element(length),
            ),
            Form::Tuple(first) => Step::Call(Task { ty: first, of }, Frame::First(task)),
            _ => Step::Done(ty.clone()),
        }
    }

    fn resume(&mut self, frame: Frame<'v, 'a>, part: Value<'a>) -> Next<'v, 'a> {
        match frame {
            Frame::Element(length) => {
                let form = Form::Array(part, length.clone());
                Step::Done(self.add_node(form, Arguments::none(), &[]))
            }
            Frame::First(task) => next_part(self, task, Form::Tuple(part), Vec::new()),
            Frame::Other(task, form, mut others) => {
                others.push(part);
                next_part(self, task, form, others)
            }
        }
    }
}

fn next_part<'v, 'a>(
    scope: &mut Scope<'a>,
    task: Task<'v, 'a>,
    form: Form<'a>,
    mut others: Vec<Value<'a>>,
) -> Next<'v, 'a> {
    let Task { ty, of } = task;
    while let Some(part) = ty.others().get(others.len()) {
        if !is_replaced(scope, task, others.len(), part) {
            return Step::Call(Task { ty: part, of }, Frame::Other(task, form, others));
        }
        others.push(scope.scalar(Scalar::Bool));
    }

    let at = Arguments {
        values: others,
        regions: ty.regions().to_vec(),
        levels: ty.levels().to_vec(),
    };
    Step::Done(scope.add_node(form, at, &[]))
}

fn is_replaced<'a>(scope: &Scope<'a>, task: Task<'_, 'a>, index: usize, part: &Value<'a>) -> bool {
    let Some(it) = task.ty.as_data() else {
        return false;
    };
    let derived = format!("impl-{}", task.of.item().name());
    is_phantom(it, index)
        && leads_back(scope, part)
        && scope.items().get().find_child(it.id(), &derived).is_some()
}

/// Whether it mentions the type whose impl this scope is, however deeply.
fn leads_back<'a>(scope: &Scope<'a>, ty: &Value<'a>) -> bool {
    if let types::KindRef::Impl(it) = scope.item().kind()
        && let HeadRef::Named(own) = it.self_ty().head_ref()
    {
        let mut walk = ty.within();
        while let Some(part) = walk.next() {
            if matches!(part.as_data(), Some(other) if leads_to(other, own)) {
                return true;
            }
        }
    }
    false
}

/// A bound may lead from the parameter to a field.
fn is_its_fields(ty: DataRef<'_>, parameter: usize) -> bool {
    let parameters = ty.item().generics().parameters();
    matches!(parameters.get(parameter), Some(Parameter::Type(_)))
        && !parameters
            .iter()
            .any(|it| matches!(it, Parameter::Witness(_)))
        && ty.get().origin() == types::Origin::Written
        && ty.get().proof_view() == ProofView::Plain
        && ty.item().lang().is_none()
        && !ty.get().variants().iter().any(|it| it.has_hidden_fields())
}

/// Whether each mention of it is in another type's argument. It adds those.
fn passes_on<'a>(ty: DataRef<'a>, parameter: usize, found: &mut Vec<(DataRef<'a>, usize)>) -> bool {
    let (wanted, mut pending) = (
        Head::Parameter(base::checked::to_u32(parameter)),
        Vec::new(),
    );
    for (_, mut fields) in ty.variants() {
        pending.append(&mut fields);
    }

    while let Some(next) = pending.pop() {
        if next.head() == wanted {
            return false;
        }
        if matches!(next.head(), Head::Pointer { .. } | Head::Function { .. }) {
            continue;
        }
        for (index, argument) in next.children().enumerate() {
            match next.head_ref() {
                HeadRef::Named(it) if mentions(argument, wanted) => found.push((it, index)),
                _ => pending.push(argument),
            }
        }
    }
    true
}

fn mentions(ty: TypeRef<'_>, head: Head) -> bool {
    let mut walk = ty.parts();
    while let Some(part) = walk.next() {
        if part.head() == head {
            return true;
        }
    }
    false
}
