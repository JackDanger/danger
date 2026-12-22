// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a function needs a thunk, and what the thunk has to convert.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost {
  from Rattle.x64_backend.specs.Thunks use
    AreCovered, MayBuild, conversion_from, is_named_in, names_type, plan_of, returning_from, typed
};
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
ghost { use Rattle.x64_refinement.specs.Internal.Thunk as spec };
ghost { from std.List use map };

use crate::frame::{Repr, Scalar};
use crate::thunks::{Conversion, Returning};
use layout::Layouts;
use mir::{Function, Term, TermIndex, Ty};

pub fn ways_agree(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures {
        (plan : Plan)
        → AreCovered (plan_of plan function.now layouts.now)
        → result ≡ true
        → spec.WaysAgree (plan_of plan function.now layouts.now)
    }
{
    let parameters = parameters_are_alike(function, layouts);
    let returned = matches!(returning(function, layouts), Returning::AsItIs);
    parameters & returned & layouts.terms_have_values()
}

fn parameters_are_alike(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures {
        (plan : Plan)
        → spec.HaveReprs (plan_of plan function.now layouts.now) (map ty_of function.now.parameters)
        → result ≡ true
        → spec.AreAlike (plan_of plan function.now layouts.now) (map ty_of function.now.parameters)
    }
{
    for ty in function.parameters.clone() {
        if !is_alike(function, Repr::of(ty, layouts)) {
            return false;
        }
    }
    true
}

/// Whether both kinds of call pass an argument the same way.
fn is_alike(function: &Function<'_>, repr: Repr) -> bool
    ensures { (plan : Plan) → result ≡ spec.is_alike (typed plan function.now) (repr_from repr) }
{
    match repr {
        Repr::Unit => false,
        Repr::Scalar(Scalar::Float(_)) => false,
        Repr::Scalar(Scalar::Bool) => true,
        Repr::Scalar(Scalar::Int(_)) => true,
        Repr::Fixed(size, _) => size > 16,
        Repr::Open(term) => is_named(function, term),
    }
}

pub fn must_instantiate(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures {
        (plan : Plan)
        → AreCovered (plan_of plan function.now layouts.now)
        → MayBuild (plan_of plan function.now layouts.now) result
    }
{
    let parameters = descriptor_serves_parameters(function, layouts);
    let returned = !matches!(returning(function, layouts), Returning::SpilledIfSmall(_));
    !(parameters & returned & layouts.terms_have_values())
}

fn descriptor_serves_parameters(function: &Function<'_>, layouts: &Layouts<'_>) -> bool
    ensures {
        (plan : Plan)
        → spec.HaveReprs (plan_of plan function.now layouts.now) (map ty_of function.now.parameters)
        → result ≡ true
        → spec.DescriptorServes
            (plan_of plan function.now layouts.now)
            (map ty_of function.now.parameters)
    }
{
    for ty in function.parameters.clone() {
        if !descriptor_serves(function, conversion_of(function, Repr::of(ty, layouts))) {
            return false;
        }
    }
    true
}

/// The descriptor has the generic arguments where the function's table does.
fn descriptor_serves(function: &Function<'_>, conversion: Conversion) -> bool
    ensures {
        (plan : Plan)
        → result ≡ true
        → spec.NeedsOnlyArguments (typed plan function.now) (conversion_from conversion)
    }
{
    match conversion {
        Conversion::SpilledIfScalar(term) => term < function.generics.parameter_count,
        _ => true,
    }
}

pub fn conversion_of(function: &Function<'_>, repr: Repr) -> Conversion
    ensures {
        (plan : Plan)
        → conversion_from result ≡ spec.conversion_of (typed plan function.now) (repr_from repr)
    }
{
    match repr {
        Repr::Unit => Conversion::Unconverted,
        Repr::Scalar(_) => Conversion::Unconverted,
        Repr::Fixed(size, _) => if size <= 16 {
            Conversion::FirstWord
        } else {
            Conversion::Unconverted
        },
        Repr::Open(term) => if is_named(function, term) {
            Conversion::Unconverted
        } else {
            Conversion::SpilledIfScalar(term)
        },
    }
}

/// An open type that has a shape is large.
pub fn returning(function: &Function<'_>, layouts: &Layouts<'_>) -> Returning
    ensures {
        (plan : Plan)
        → returning_from result ≡ spec.returning (plan_of plan function.now layouts.now)
    }
{
    match Repr::of(function.result, layouts) {
        Repr::Scalar(Scalar::Float(_)) => Returning::FromFloat,
        Repr::Open(term) if layouts.shape(Ty::Term(term)).is_none() => {
            Returning::SpilledIfSmall(term)
        }
        _ => Returning::AsItIs,
    }
}

fn is_named(function: &Function<'_>, term: TermIndex) -> bool
    ensures { result ≡ names_type function.now.generics term }
{
    if term < function.generics.parameter_count {
        return false;
    }
    is_named_at(
        function.generics.terms.clone(),
        term - function.generics.parameter_count,
    )
}

fn is_named_at(terms: mir::List<'_, Term<'_>>, index: u32) -> bool
    ensures { result ≡ is_named_in terms index }
{
    let mut ahead = index;
    for term in terms {
        if ahead == 0 {
            return is_named_term(term);
        }
        ahead -= 1;
    }
    false
}

fn is_named_term(term: Term<'_>) -> bool
    ensures { result ≡ is_named_in [ term ] 0 }
{
    matches!(term, Term::Named(..))
}
