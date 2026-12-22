// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A finished body, with what is proved of it.

ghost { from Rattle.body.specs.Ranges use CanStart, IsInRange };
ghost { from Rattle.elaborate.specs.Bodies use Body, function_in };
ghost { from Rattle.elaborate.specs.Internal.Bodies use body_of, function_of };
ghost { from RattleLemmas.Options use IfSome };

use body::{Coroutine, Function, Ranged};
use std::marker::Model;

#[derive(Drop)]
pub(crate) enum Form {
    Function(Function),
    Coroutine(Coroutine),
}

#[derive(Drop)]
pub struct TypedBody {
    /// A body changes hands often.
    form: Box<Form>,
    ghost invariant: {
        IsInRange (function_of form) × CanStart (function_of form)
    },
}

impl Model for TypedBody {
    ghost Value = { Body };

    ghost TypedBody = {
        λ form. body_of form
    };
}

impl TypedBody {
    pub(crate) fn of_function(it: Function) -> Self
        requires { IsInRange it × CanStart it }
    {
        TypedBody {
            form: Box::new(Form::Function(it)),
        }
    }

    pub(crate) fn of_coroutine(it: Coroutine) -> Self
        requires { IsInRange it.function × CanStart it.function }
    {
        TypedBody {
            form: Box::new(Form::Coroutine(it)),
        }
    }

    pub fn function(&self) -> &Function
        ensures value { result.now ≡ function_in self.now }
        ensures ranged { IsInRange result.now × CanStart result.now }
    {
        match &*self.form {
            Form::Function(function) => function,
            Form::Coroutine(coroutine) => coroutine.function(),
        }
    }

    pub fn coroutine(&self) -> Option<&Coroutine>
        ensures some { IfSome result (λ it. self.now ≡ inr it.now) }
        ensures none { result ≡ None → self.now ≡ inl (function_in self.now) }
    {
        match &*self.form {
            Form::Function(_) => None,
            Form::Coroutine(coroutine) => Some(coroutine),
        }
    }

    pub(crate) fn into_form(self) -> Form {
        Box::into_inner(self.form)
    }

    pub fn ranged(&self) -> Ranged<'_>
        ensures starts { IsInRange result.function.now × CanStart result.function.now }
    {
        Ranged::proved(self.function())
    }
}
