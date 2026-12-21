// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spare locals. A vector's spare holds one of its lanes, so that the code for scalars can work on it.

ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use term_of, ty_of };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost {
  from Rattle.x64_backend.specs.Frames.Spares use
    AreKept, AreScopeSpares, AreSpares, AreVectors, IsLaneOf, IsSpare, LacksSpares, MakesLanes
};
ghost {
  from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanes use HasLanes, IsLane, ShowsLanes
};
ghost { from Rattle.x64_refinement.specs.Internal.Layouts use shapes_of };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.List use List as Items, map };

use crate::frame::Repr;
use layout::{Kind, Layouts};
use mir::{Function, Generics, IntTy, List, Term, Ty};

/// A term that is a vector type.
#[derive(Clone, Copy)]
pub struct VectorTerm {
    /// Its place among the terms, which come after the generic parameters.
    pub position: usize,
    pub lane: Ty,
}

/// A type for each local's spare. A spare of type `()` is unused.
pub fn spare_types(function: &Function<'_>, layouts: &Layouts<'_>) -> Vec<Ty>
    ensures {
        AreSpares
          (shapes_of layouts.now)
          (generics_of function.now.generics)
          (map ty_of function.now.parameters ++ map ty_of function.now.variables)
          (map ty_of result)
    }
{
    let generics = &function.generics;
    let vectors = vector_terms(generics);
    let mut spare = Vec::new();

    add_spares(
        &mut spare,
        function.parameters.clone(),
        &vectors,
        generics,
        layouts,
    );
    add_spares(
        &mut spare,
        function.variables.clone(),
        &vectors,
        generics,
        layouts,
    );
    spare
}

/// The same inside a scope. The `count` locals from outside keep theirs.
pub fn scope_spare_types(
    outer: &[Ty],
    count: u32,
    variables: List<'_, Ty>,
    generics: &Generics<'_>,
    layouts: &Layouts<'_>,
) -> Vec<Ty>
    ensures {
        AreScopeSpares
          (shapes_of layouts.now)
          (generics_of generics.now)
          (map ty_of outer.now)
          count
          (map ty_of variables)
          (map ty_of result)
    }
{
    let vectors = vector_terms(generics);
    let mut more = Vec::new();
    add_spares(&mut more, variables, &vectors, generics, layouts);

    let mut spare = kept_spares(outer, count);
    spare.extend_from_slice(&more);
    spare
}

fn kept_spares(outer: &[Ty], count: u32) -> Vec<Ty>
    ensures { AreKept (map ty_of outer.now) count (map ty_of result) }
{
    let mut kept = outer.to_vec();
    kept.resize(count as usize, Ty::Unit);
    kept
}

fn add_spares(
    spare: &mut Vec<Ty>,
    types: List<'_, Ty>,
    vectors: &[VectorTerm],
    generics: &Generics<'_>,
    layouts: &Layouts<'_>,
)
    requires { AreVectors (generics_of generics.now) vectors.now }
    ensures {
        (all rest : Items Syntax.Ty)
        → LacksSpares
            (shapes_of layouts.now)
            (generics_of generics.now)
            all
            (map ty_of spare.old)
            (map ty_of types ++ rest)
        → LacksSpares
            (shapes_of layouts.now)
            (generics_of generics.now)
            all
            (map ty_of spare.new)
            rest
    }
{
    for ty in types {
        spare.push(spare_type(ty, vectors, generics, layouts));
    }
}

fn spare_type(ty: Ty, vectors: &[VectorTerm], generics: &Generics<'_>, layouts: &Layouts<'_>) -> Ty
    requires { AreVectors (generics_of generics.now) vectors.now }
    ensures { IsSpare (shapes_of layouts.now) (generics_of generics.now) (ty_of ty) (ty_of result) }
{
    let Some(lane) = lane_of(ty, vectors, generics, layouts) else {
        return Ty::Unit;
    };
    if is_lane(Repr::of(lane, layouts), layouts) {
        lane
    } else {
        Ty::Unit
    }
}

fn lane_of(
    ty: Ty,
    vectors: &[VectorTerm],
    generics: &Generics<'_>,
    layouts: &Layouts<'_>,
) -> Option<Ty>
    requires { AreVectors (generics_of generics.now) vectors.now }
    ensures {
        IfSome result λ lane.
          IsLaneOf (shapes_of layouts.now) (generics_of generics.now) (ty_of ty) (ty_of lane)
    }
{
    match lane_type(ty, vectors, generics) {
        Some(lane) => Some(lane),
        None => shown_lane(ty, layouts),
    }
}

/// For a vector that its term doesn't spell out, such as a witness's associated type.
fn shown_lane(ty: Ty, layouts: &Layouts<'_>) -> Option<Ty>
    ensures { IfSome result λ lane. ShowsLanes (shapes_of layouts.now) (ty_of ty) (ty_of lane) }
{
    let whole = layouts.shape(ty)?;
    let Kind::Simd(_) = layouts.kind(whole) else {
        return None;
    };
    let element = layouts.element(whole)?;
    let Kind::Scalar(lane) = layouts.kind(element) else {
        return None;
    };
    if layouts.shape(lane)? == element {
        Some(lane)
    } else {
        None
    }
}

/// Whether the layouts say that it is a vector.
#[inline(always)]
pub fn shows_lanes(repr: Repr, layouts: &Layouts<'_>) -> bool {
    match repr {
        Repr::Fixed(_, shape) => matches!(layouts.kind(shape), Kind::Simd(_)),
        Repr::Open(term) => shown_lane(Ty::Term(term), layouts).is_some(),
        Repr::Unit | Repr::Scalar(_) => false,
    }
}

pub fn name_vectors<'a>(terms: List<'a, Term<'a>>) -> bool {
    for term in terms {
        if matches!(term, Term::Simd(..) | Term::FixedSimd(..)) {
            return true;
        }
    }
    false
}

/// No spares take more room than these.
pub fn widest_spares(count: usize) -> Vec<Ty> {
    let mut spare = Vec::new();
    spare.resize(count, Ty::Int(IntTy::U128));
    spare
}

fn is_lane(repr: Repr, layouts: &Layouts<'_>) -> bool
    ensures { result ≡ true → IsLane (shapes_of layouts.now) (repr_from repr) }
{
    match repr {
        Repr::Scalar(_) => true,
        Repr::Unit | Repr::Fixed(..) | Repr::Open(_) => repr.is_long(layouts),
    }
}

/// A term's parts are earlier terms, so one pass finds every vector.
fn vector_terms(generics: &Generics<'_>) -> Vec<VectorTerm>
    ensures { AreVectors (generics_of generics.now) result }
{
    let mut vectors = Vec::new();
    let mut terms = generics.terms.clone();
    let count = terms.len();

    while let Some(term) = terms.next() {
        let position = count - terms.len() - 1;
        if let Some(lane) = lane_of_term(term, &vectors, generics) {
            vectors.push(VectorTerm { position, lane });
        }
    }
    vectors
}

fn lane_of_term(term: Term<'_>, earlier: &[VectorTerm], generics: &Generics<'_>) -> Option<Ty>
    requires { AreVectors (generics_of generics.now) earlier.now }
    ensures {
        IfSome result
          λ lane. MakesLanes (generics_of generics.now) (term_of term) (ty_of lane)
    }
{
    match term {
        Term::Simd(lane, _) => Some(Ty::Term(lane)),
        Term::FixedSimd(lane, _) => Some(lane),
        Term::Type(ty) => lane_type(ty, earlier, generics),
        _ => None,
    }
}

fn lane_type(ty: Ty, vectors: &[VectorTerm], generics: &Generics<'_>) -> Option<Ty>
    requires { AreVectors (generics_of generics.now) vectors.now }
    ensures { IfSome result λ lane. HasLanes (generics_of generics.now) (ty_of ty) (ty_of lane) }
{
    let Ty::Term(term) = ty else {
        return None;
    };
    let position = term.checked_sub(generics.parameter_count)?;

    for vector in vectors {
        if vector.position == position as usize {
            return Some(vector.lane);
        }
    }
    None
}
