// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an author's text sees of a const parameter. Everything else has its bits.

use antt::Term;
use base::{ItemPath, Name};
use types::{Generics, IntTy, Parameter, Scalar};

/// Gives each signed or `bool` parameter that the text may name its value.
pub fn seeing_constants(generics: &Generics, text: &str, mut snippet: Term) -> Term {
    for (name, value) in constants_named(generics, text) {
        snippet = Term::let_in(name, value.apply(Term::Variable(Name::new(name))), snippet);
    }
    snippet
}

/// Those parameters, each with the function from its bits to its value.
pub fn constants_named<'a>(generics: &'a Generics, text: &str) -> Vec<(&'a str, Term)> {
    let mut named = Vec::new();
    for (index, parameter) in generics.parameters().iter().enumerate() {
        if let Parameter::Const(name) = parameter
            && let Some(value) = value_by(generics.const_type(index))
            && may_name(text, name.as_str())
        {
            named.push((name.as_str(), value));
        }
    }
    named
}

/// An `isize`'s value depends on the target.
pub fn names_an_isize(generics: &Generics, text: &str) -> bool {
    for (index, parameter) in generics.parameters().iter().enumerate() {
        if let Parameter::Const(name) = parameter
            && generics.const_type(index) == Scalar::Int(IntTy::Isize)
            && may_name(text, name.as_str())
        {
            return true;
        }
    }
    false
}

fn value_by(ty: Scalar) -> Option<Term> {
    let logic = ItemPath::root("RattleGenerated").child("Source");
    let size = match ty {
        Scalar::Bool => return Some(Term::global(&logic, "bool_parameter")),
        Scalar::Int(IntTy::I8) => "i8",
        Scalar::Int(IntTy::I16) => "i16",
        Scalar::Int(IntTy::I32) => "i32",
        Scalar::Int(IntTy::I64) => "i64",
        _ => return None,
    };
    Some(Term::global(&logic, "signed_parameter").apply(Term::global(&logic, size)))
}

/// It may say so of a longer name, such as `T-NAME`.
fn may_name(text: &str, name: &str) -> bool {
    text.split(|it: char| it.is_ascii() && !it.is_ascii_alphanumeric() && it != '_')
        .any(|word| word.contains(name) && (word == name || !word.is_ascii()))
}
