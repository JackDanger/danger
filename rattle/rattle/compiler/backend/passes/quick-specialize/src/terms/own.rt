// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads an item's terms.

ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, term_of };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use CanHead, IsBare };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Meaning use
    Mean, Reads, called, callee_in, closed, scope_at, valued
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Reading use
    IsCallee, MeansOwn, Picks, PicksKnown, are_known, is_unknown
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    CanUse, HasMore, HasTable, IsNode, IsPicked, IsPickedType, Leaves, Steps
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use graph_of, value_of };
ghost { from RattleLanguage.Types use Environment, a_const, concrete_term, part_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::table::Table;
use crate::terms::{
    BOOL, CLOSED, Kind, NON_NULL, NOTHING, POINTER, TermId, Terms, UNIT, USIZE, evaluate, fields,
    intern,
};
use mir::{Element, Format, FunctionRef, GenericArg, Generics, IntTy, List, Term, TermIndex, Ty};

/// Starts on an item, whose terms the functions below take.
#[never_panics]
pub(crate) fn read(terms: &mut Terms<'_>, generics: &Generics<'_>)
    ensures steps {
        Steps terms.old terms.new λ declarations.
          Reads declarations (graph_of terms.new) (generics_of generics.now) terms.new.own
    }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures output { terms.new.output ≡ terms.old.output }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
{
    terms.own.clear();
    let start = terms.pending.len();
    'parameters: for index in 0..generics.parameter_count {
        let parameter = intern::intern(terms, Kind::Parameter, index, start);
        terms.own.push(parameter);
    }
    'terms: for term in generics.terms.copy() {
        let id = read_term(terms, term);
        terms.own.push(id);
    }
}

/// Evaluates the terms of an item with no parameters, and says whether each has a value.
#[never_panics]
pub(crate) fn close_own(terms: &mut Terms<'_>) -> bool
    requires { HasTable terms.old }
    ensures steps {
        Steps terms.old terms.new λ declarations. (environment : Environment)
          → IsTrue result
          → Mean
              (scope_at declarations declarations.limits.max_type_depth [])
              (graph_of terms.old)
              terms.old.own
              (map valued environment)
          → Mean closed (graph_of terms.new) terms.new.own (map valued environment)
            × ((term : ℕ) → IsIn term terms.new.own → CanUse declarations terms.new term)
    }
    ensures pending { terms.new.pending ≡ terms.old.pending }
{
    for index in 0..terms.own.len() {
        let term = terms.own.item(index);
        let value = evaluate::value(terms, term, CLOSED);
        if !fields::is_usable(terms, value) {
            return false;
        }
        terms.own.put(index, value);
    }
    true
}

#[never_panics]
pub(crate) fn own_count(terms: &Terms<'_>) -> u32
    ensures { result ≡ length terms.now.own }
{
    terms.own.len()
}

#[inline]
#[never_panics]
pub(crate) fn own_term(terms: &Terms<'_>, index: TermIndex) -> TermId
    requires { index < length terms.now.own }
    ensures { slice_get terms.now.own index ≡ Some result }
{
    terms.own.item(index)
}

/// `NOTHING` if the item has no such term. Nothing has checked the MIR's indices.
#[inline(always)]
#[never_panics]
fn pick(own: &Table<TermId>, index: TermIndex) -> TermId
    ensures { IsPicked own.now index result }
{
    own.item_if_any(index, NOTHING)
}

#[never_panics]
pub(crate) fn picked(terms: &Terms<'_>, index: TermIndex) -> TermId
    ensures { result < length terms.now.nodes }
{
    pick(&terms.own, index)
}

#[inline]
#[never_panics]
pub(crate) fn own_type(terms: &Terms<'_>, ty: Ty) -> TermId
    ensures { IsPickedType terms.now.own ty result }
{
    type_in(&terms.own, ty)
}

#[inline]
#[never_panics]
pub(crate) fn type_in(own: &Table<TermId>, ty: Ty) -> TermId
    ensures { IsPickedType own.now ty result }
{
    match ty {
        Ty::Term(index) => pick(own, index),
        Ty::Unit => UNIT,
        Ty::Bool => BOOL,
        Ty::Usize => USIZE,
        Ty::Isize => 3,
        Ty::RawPointer => POINTER,
        Ty::NonNull => NON_NULL,
        Ty::Int(IntTy::U8) => 6,
        Ty::Int(IntTy::I8) => 7,
        Ty::Int(IntTy::U16) => 8,
        Ty::Int(IntTy::I16) => 9,
        Ty::Int(IntTy::U32) => 10,
        Ty::Int(IntTy::I32) => 11,
        Ty::Int(IntTy::U64) => 12,
        Ty::Int(IntTy::I64) => 13,
        Ty::Int(IntTy::U128) => 14,
        Ty::Int(IntTy::I128) => 15,
        Ty::Float(Format::Binary32) => 16,
        Ty::Float(Format::Binary64) => 17,
        Ty::MaybeNan(Format::Binary32) => 18,
        Ty::MaybeNan(Format::Binary64) => 19,
    }
}

/// `None` if the callee depends on a pointer or a table.
#[never_panics]
pub(crate) fn own_callee(terms: &mut Terms<'_>, callee: &FunctionRef<'_>) -> Option<TermId>
    ensures steps {
        Steps terms.old terms.new λ declarations. IfSome result λ term.
          MeansOwn declarations terms.new term (λ _ environment.
            called (callee_in declarations environment (function_ref_of callee.now)))
          × IsCallee terms.new term
    }
    ensures unknown { result ≡ None → is_unknown (function_ref_of callee.now) ≡ true }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
{
    match callee {
        FunctionRef::Function(id, arguments) => {
            let item = terms.item(*id);
            of_known(terms, Kind::Function, item, List::empty(), arguments.copy())
        }
        FunctionRef::Method(witness, _, index, arguments) => {
            let GenericArg::Known(witness) = *witness else {
                return None;
            };
            let first = [witness];
            of_known(
                terms,
                Kind::Method,
                *index,
                List::new(&first),
                arguments.copy(),
            )
        }
        _ => None,
    }
}

#[never_panics]
fn of_known(
    terms: &mut Terms<'_>,
    kind: Kind,
    payload: u32,
    first: List<'_, TermIndex>,
    arguments: List<'_, GenericArg>,
) -> Option<TermId>
    requires { CanHead kind payload terms.old.items }
    ensures steps {
        Steps terms.old terms.new λ _. IfSome result λ term.
          (front : List ℕ) × (back : List ℕ) × Picks terms.new.own first front
          × PicksKnown terms.new.own arguments back
          × IsNode terms.new term kind payload (front ++ back)
    }
    ensures unknown { result ≡ None → are_known arguments ≡ false }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
{
    let start = terms.pending.len();
    push_all(&mut terms.pending, &terms.own, first);
    if !push_known(&mut terms.pending, &terms.own, arguments) {
        terms.pending.truncate(start);
        return None;
    }
    Some(intern::intern(terms, kind, payload, start))
}

#[never_panics]
fn push_known(
    pending: &mut Table<TermId>,
    own: &Table<TermId>,
    arguments: List<'_, GenericArg>,
) -> bool
    ensures picks {
        (picked : List ℕ) × (pending.new ≡ pending.old ++ picked)
        × (IsTrue result → PicksKnown own.now arguments picked)
    }
    ensures unknown { result ≡ false → are_known arguments ≡ false }
{
    for argument in arguments {
        let GenericArg::Known(index) = argument else {
            return false;
        };
        pending.push(pick(own, index));
    }
    true
}

#[never_panics]
fn read_term(terms: &mut Terms<'_>, term: Term<'_>) -> TermId
    ensures steps {
        Steps terms.old terms.new λ declarations.
          MeansOwn declarations terms.new result λ depth environment. valued (
            concrete_term declarations.target
              (part_of declarations depth)
              environment
              (term_of term))
    }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
{
    match term {
        Term::Type(ty) => own_type(terms, ty),
        Term::Const(number) => constant(terms, number),
        Term::Named(id, arguments) => {
            let item = terms.item(id);
            of_own(terms, Kind::Named, item, List::empty(), arguments)
        }
        Term::Impl(id, arguments) => {
            let item = terms.item(id);
            of_own(terms, Kind::Impl, item, List::empty(), arguments)
        }
        Term::Part(witness, index) => of_own(
            terms,
            Kind::Part,
            index,
            List::new(&[witness]),
            List::empty(),
        ),
        Term::Apply(witness, more) => of_own(terms, Kind::Apply, 0, List::new(&[witness]), more),
        Term::MaybeUninit(inner) => {
            let inner = own_type(terms, inner);
            terms.wrap(Kind::MaybeUninit, &[inner])
        }
        Term::FixedArray(element, length) => counted(terms, Kind::Array, element, length),
        Term::FixedSimd(lane, count) => counted(terms, Kind::Simd, lane, count as u64),
        Term::Array(element, length) => of_own(
            terms,
            Kind::Array,
            0,
            List::new(&[element, length]),
            List::empty(),
        ),
        Term::Simd(lane, count) => of_own(
            terms,
            Kind::Simd,
            0,
            List::new(&[lane, count]),
            List::empty(),
        ),
    }
}

#[inline]
#[never_panics]
fn of_own(
    terms: &mut Terms<'_>,
    kind: Kind,
    payload: u32,
    first: List<'_, TermIndex>,
    more: List<'_, TermIndex>,
) -> TermId
    requires { CanHead kind payload terms.old.items }
    ensures steps {
        Steps terms.old terms.new λ _.
          (front : List ℕ) × (back : List ℕ) × Picks terms.new.own first front
          × Picks terms.new.own more back
          × IsNode terms.new result kind payload (front ++ back)
    }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
{
    let start = terms.pending.len();
    push_all(&mut terms.pending, &terms.own, first);
    push_all(&mut terms.pending, &terms.own, more);
    intern::intern(terms, kind, payload, start)
}

#[inline]
#[never_panics]
pub(crate) fn push_all(
    pending: &mut Table<TermId>,
    own: &Table<TermId>,
    indices: List<'_, TermIndex>,
)
    ensures {
        (picked : List ℕ) × (pending.new ≡ pending.old ++ picked)
        × Picks own.now indices picked
    }
{
    for index in indices {
        pending.push(pick(own, index));
    }
}

#[never_panics]
fn counted(terms: &mut Terms<'_>, kind: Kind, element: Ty, count: u64) -> TermId
    requires { IsBare kind }
    ensures steps {
        Steps terms.old terms.new λ _.
          (first : ℕ) × (second : ℕ) × IsPickedType terms.new.own element first
          × (value_of terms.new second ≡ some (a_const count))
          × IsNode terms.new result kind 0 (first ∷ second ∷ [])
    }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
{
    let (element, count) = (own_type(terms, element), constant(terms, count));
    terms.wrap(kind, &[element, count])
}

#[never_panics]
pub(crate) fn constant(terms: &mut Terms<'_>, number: u64) -> TermId
    ensures steps {
        Steps terms.old terms.new λ _. value_of terms.new result ≡ some (a_const number)
    }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
{
    let start = terms.pending.len();
    let high = intern::intern(terms, Kind::Const, (number / 0x1_0000_0000) as u32, start);
    terms.pending.push(high);
    intern::intern(terms, Kind::Const, (number % 0x1_0000_0000) as u32, start)
}
