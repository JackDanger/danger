// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function of an `extern "Rust"` block can take and return.

ghost { from Rattle.types.specs.Table use Has };

use crate::Refusal;
use crate::c::{children_of, head_of};
use base::{ItemId, Name};
use types::{Access, FloatTy, Head, IntTy, Item, ItemKind, Items, LangItem, Lifetime, Scalar, Ty};

#[derive(Drop)]
pub(crate) struct Signature {
    pub(crate) parameters: Vec<Value>,
    pub(crate) returned: Value,
}

/// A value that crosses, as the foreign side sees it.
#[derive(Drop)]
pub(crate) struct Value {
    pub(crate) holder: Holder,
    pub(crate) base: Base,
}

/// A lifetime is a parameter's number, or `None` for `'static`.
#[derive(Clone, Copy)]
pub(crate) enum Holder {
    Owned,
    /// Owned, but passed by address, as to a `drop`.
    InPlace,
    Shared(Option<u32>),
    Unique(Option<u32>),
}

#[derive(Drop)]
pub(crate) enum Base {
    /// Both languages spell it this way, and lay it out alike.
    Primitive(String),
    /// Rattle holds a `Box` of it.
    Opaque { path: Name, bounds: String },
    Slice(&'static str),
    Str,
}

impl Signature {
    pub(crate) fn new(items: &Items, item: &Item, function: Ty) -> Result<Self, Refusal>
        requires { Has item.now.table function }
    {
        let table = item.table();
        let [returned, types @ ..] = table.children_at(function) else {
            return Err(Refusal::Result);
        };

        let mut parameters = Vec::new();
        for index in 0..types.len() {
            let found = parameter(items, item, types[index]);
            parameters.push(found.ok_or(Refusal::Parameter(index))?);
        }

        let returned = returned_value(items, item, *returned).ok_or(Refusal::Result)?;
        Ok(Signature {
            parameters,
            returned,
        })
    }
}

fn parameter(items: &Items, item: &Item, ty: Ty) -> Option<Value>
    requires { Has item.now.table ty }
{
    let found = value(items, item, ty)?;
    match found.holder {
        Holder::Shared(None) | Holder::Unique(None) => None,
        _ => Some(found),
    }
}

fn returned_value(items: &Items, item: &Item, ty: Ty) -> Option<Value>
    requires { Has item.now.table ty }
{
    let found = match item.table().head_at(ty) {
        Head::Scalar(Scalar::Unit) => owned(Base::Primitive(String::from("()"))),
        Head::Never => owned(Base::Primitive(String::from("!"))),
        _ => value(items, item, ty)?,
    };

    match found.holder {
        Holder::Owned => Some(found),
        // Our reference to an opaque value points to a box, and the foreign side may have none.
        Holder::Shared(_) if !matches!(&found.base, Base::Opaque { .. }) => Some(found),
        _ => None,
    }
}

fn value(items: &Items, item: &Item, ty: Ty) -> Option<Value>
    requires { Has item.now.table ty }
{
    if let Some(name) = plain(item, ty).or(callback(items, item, ty)) {
        return Some(owned(Base::Primitive(name)));
    }

    let table = item.table();
    let inner = match table.children_at(ty) {
        [first, ..] => Some(table.head_at(*first)),
        [] => None,
    };
    let (access, base) = match table.head_at(ty) {
        Head::Reference(access) => (access, sized(items, item, inner?)?),
        Head::Named(id) => match items.find(id)?.lang() {
            Some(LangItem::RefStr) => (Access::Shared, Base::Str),
            Some(LangItem::RefSlice) => (Access::Shared, Base::Slice(primitive(inner?)?)),
            Some(LangItem::MutSlice) => (Access::Unique, Base::Slice(primitive(inner?)?)),
            _ => return Some(owned(opaque(items, item, id)?)),
        },
        _ => return None,
    };

    let lifetime = match *table.lifetimes_at(ty).first()? {
        Lifetime::Static => None,
        Lifetime::Declared(number) => Some(number),
        _ => return None,
    };
    let holder = match access {
        Access::Shared => Holder::Shared(lifetime),
        Access::Unique => Holder::Unique(lifetime),
        Access::Owning => Holder::InPlace,
        Access::Pinned | Access::OwningPinned => return None,
    };
    Some(Value { holder, base })
}

fn owned(base: Base) -> Value {
    let holder = Holder::Owned;
    Value { holder, base }
}

fn sized(items: &Items, item: &Item, head: Head) -> Option<Base> {
    match head {
        Head::Named(id) => opaque(items, item, id),
        _ => Some(Base::Primitive(String::from(primitive(head)?))),
    }
}

/// Another crate's type can't cross, since its path may lead to another foreign crate of the same name.
fn opaque(items: &Items, item: &Item, id: ItemId) -> Option<Base> {
    let found = items.find(id).filter(|it| it.krate() == item.krate())?;
    let ItemKind::Type(definition) = found.kind() else {
        return None;
    };

    let mut bounds = String::from("Sized");
    for marker in ["Send", "Sync"] {
        if items.find_child(id, &format!("impl-{marker}")).is_some() {
            bounds.push_str(&format!(" + {marker}"));
        }
    }
    let path = definition.rust_path()?.clone();
    Some(Base::Opaque { path, bounds })
}

/// A primitive, or a raw pointer to one.
fn plain(item: &Item, ty: Ty) -> Option<String> {
    let Head::Pointer { is_mutable } = head_of(item, ty) else {
        return Some(String::from(primitive(head_of(item, ty))?));
    };
    let pointee = primitive(head_of(item, *children_of(item, ty).first()?))?;
    let access = if is_mutable { "mut" } else { "const" };
    Some(format!("*{access} {pointee}"))
}

/// An `extern "C" fn` of plain values.
fn callback(items: &Items, item: &Item, ty: Ty) -> Option<String> {
    if head_of(item, ty) != Head::Named(items.lang(LangItem::ExternFn)?) {
        return None;
    }
    let function = *children_of(item, ty).first()?;
    let (&returned, parameters) = children_of(item, function).split_first()?;

    let mut text = String::new();
    if matches!(
        head_of(item, function),
        Head::Function {
            is_unsafe: true,
            ..
        }
    ) {
        text.push_str("unsafe ");
    }
    text.push_str("extern \"C\" fn(");
    for &parameter in parameters {
        text.push_str(&format!("{}, ", plain(item, parameter)?));
    }
    text.push_str(")");
    if head_of(item, returned) != Head::Scalar(Scalar::Unit) {
        text.push_str(&format!(" -> {}", plain(item, returned)?));
    }
    Some(text)
}

fn primitive(head: Head) -> Option<&'static str> {
    let Head::Scalar(scalar) = head else {
        return None;
    };

    Some(match scalar {
        Scalar::Bool => "bool",
        Scalar::Char => "char",
        Scalar::Int(IntTy::U8) => "u8",
        Scalar::Int(IntTy::U16) => "u16",
        Scalar::Int(IntTy::U32) => "u32",
        Scalar::Int(IntTy::U64) => "u64",
        Scalar::Int(IntTy::U128) => "u128",
        Scalar::Int(IntTy::Usize) => "usize",
        Scalar::Int(IntTy::I8) => "i8",
        Scalar::Int(IntTy::I16) => "i16",
        Scalar::Int(IntTy::I32) => "i32",
        Scalar::Int(IntTy::I64) => "i64",
        Scalar::Int(IntTy::I128) => "i128",
        Scalar::Int(IntTy::Isize) => "isize",
        Scalar::Float(FloatTy::Binary32) => "f32",
        Scalar::Float(FloatTy::Binary64) => "f64",
        _ => return None,
    })
}
