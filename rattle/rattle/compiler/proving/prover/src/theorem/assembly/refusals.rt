// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says which instruction of an `asm fn` doesn't assemble, and why.
//!
//! One that has no form may do nothing in the author's goals, so this doesn't wait for their proof.

use super::{code_of, location_within};
use crate::Error;
use crate::target::for_the_build;
use antt::{Location, Module, Term};
use base::{ItemPath, Name};
use descriptions::{AsmFunction, assembly_library};
use goals::linking;
use quote::{cite, quote_bool};
use statements::{Named, apply_all, logic};

// A refusal is the number `position * CAUSES + cause`. Positions count from 1, so 0 is none.
const NO_FORM: u64 = 0;
const NEEDS_AVX512: u64 = 1;
const MISSING_LABEL: u64 = 2;
const REPEATED_LABEL: u64 = 3;
const CAUSES: u64 = 4;

pub(super) const DOES_NOT_COMPUTE: &str = "this function's machine code doesn't assemble, since antt can't compute it
all that computes the code has to be an `abbrev`";

#[never_panics]
pub(super) fn library(krate: &str) -> ItemPath {
    assembly_library(krate).child("refusals")
}

/// It checks that no function has a refusal.
#[never_panics]
pub(super) fn checks(krate: &str, functions: &[AsmFunction]) -> Module {
    let mut checks = Module::new();
    checks.take_level();
    define_cause(&mut checks);
    define_step(krate, &mut checks);

    for it in functions {
        let has_none = cite("std", "Path", "◌≡◌")
            .apply(first_refusal(krate, it))
            .apply(Term::Number(0));
        checks.define_opaque(
            &format!("{}-has-none", it.name.as_str()),
            for_the_build(has_none),
            linking("refl"),
            Some(location_of(it)),
        );
    }
    checks
}

/// Why an instruction is refused, if it is.
#[never_panics]
fn define_cause(checks: &mut Module) {
    let exists = cite("RattleAssembly", "Forms", "exists").apply(Term::Innermost(0));
    let of_operation = cond(exists, Term::Number(NEEDS_AVX512), Term::Number(NO_FORM));
    let cases = Named::new()
        .with("label", Term::lambda("_", Term::Number(REPEATED_LABEL)))
        .with("jump", Term::lambda("_", Term::Number(MISSING_LABEL)))
        .with(
            "jump_if",
            Term::lambda("_", Term::lambda("_", Term::Number(MISSING_LABEL))),
        )
        .with("ret", Term::Number(NO_FORM))
        .with("perform", Term::lambda("operation", of_operation));

    let machine = ItemPath::root("RattleAssembly").child("Machine");
    let cause = Term::Cases(machine, Box::new(cases.into_fields()));
    checks.define(
        "cause",
        Term::pi("_", instruction(), logic("ℕ")),
        cause,
        None,
    );
}

/// The first refusal from the instruction `it` on, where `later` gives the first after it.
#[never_panics]
fn define_step(krate: &str, checks: &mut Module) {
    let can_encode = cite("RattleAssembly", "Encoding", "can_encode")
        .apply(variable("has_avx512"))
        .apply(variable("code"))
        .apply(variable("it"));
    let step = cond(
        can_encode,
        variable("later").apply(plus(variable("here"), Term::Number(CAUSES))),
        plus(
            variable("here"),
            Term::global(&library(krate), "cause").apply(variable("it")),
        ),
    );

    let parameters = Named::new()
        .with("has_avx512", logic("Bool"))
        .with("code", cite("std", "List", "List").apply(instruction()))
        .with("it", instruction())
        .with("later", Term::pi("_", logic("ℕ"), logic("ℕ")))
        .with("here", logic("ℕ"));
    let body = parameters.lambdas(step);
    checks.define("step", parameters.into_pis(logic("ℕ")), body, None);
}

#[never_panics]
fn first_refusal(krate: &str, function: &AsmFunction) -> Term {
    let name = function.name.as_str();
    let step = Term::global(&library(krate), "step")
        .apply(quote_bool(function.has_avx512))
        .apply(code_of(krate, name));
    cite("std", "List", "foldr")
        .apply(step)
        .apply(Term::lambda("_", Term::Number(0)))
        .apply(code_of(krate, name))
        .apply(Term::Number(CAUSES))
}

/// Words the errors of `checks`.
#[never_panics]
pub(super) fn explain(mut errors: Vec<Error>, functions: &[AsmFunction]) -> Vec<Error> {
    if errors
        .iter()
        .any(|error| !misses_the_code(error, functions))
    {
        errors.retain(|error| !misses_the_code(error, functions));
    }

    let mut explained = Vec::new();
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = &error
            && let Some(function) = functions.iter().find(|it| location_of(it) == *location)
        {
            let text = match refusal_in(message) {
                Some(refusal) => describe(refusal),
                None => format!("{DOES_NOT_COMPUTE}\n{message}"),
            };
            explained.push(Error::NoRule(function.location, text));
        } else {
            explained.push(error);
        }
    }
    explained
}

/// It only follows from an error below the code's module.
#[never_panics]
fn misses_the_code(error: &Error, functions: &[AsmFunction]) -> bool {
    let Error::Antt(antt::Error::Undefined { location, .. }) = error else {
        return false;
    };
    functions.iter().any(|it| location_of(it) == *location)
}

/// A check that fails gives no values, but its message shows what the equation computes to.
#[never_panics]
fn refusal_in(message: &str) -> Option<u64> {
    let (equation, _) = message.split_once(" 0` (expected)")?;
    let (_, number) = equation.rsplit_once("ℕ ")?;
    number.parse::<u64>().ok()
}

#[never_panics]
fn describe(refusal: u64) -> String {
    let cause = match refusal % CAUSES {
        NEEDS_AVX512 => "needs AVX-512, which the processor after `for` lacks",
        MISSING_LABEL => "jumps to a label that isn't placed",
        REPEATED_LABEL => "is a label that is placed again later",
        _ => "has no form with these operands",
    };
    let position = refusal / CAUSES;
    format!(
        "this function's machine code doesn't assemble: instruction {position} {cause}\ninstructions count from 1, and labels count too"
    )
}

#[never_panics]
fn location_of(function: &AsmFunction) -> Location {
    location_within(function, 3)
}

#[never_panics]
fn instruction() -> Term {
    cite("RattleAssembly", "Machine", "Instruction")
}

#[never_panics]
fn variable(name: &str) -> Term {
    Term::Variable(Name::new(name))
}

#[never_panics]
fn cond(test: Term, if_true: Term, if_false: Term) -> Term {
    apply_all(cite("std", "Bool", "cond"), vec![test, if_true, if_false])
}

#[never_panics]
fn plus(a: Term, b: Term) -> Term {
    let numbers = ItemPath::root("Prim").child("Native").child("Nat");
    Term::global(&numbers, "◌+◌").apply(a).apply(b)
}
