// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layout of declarations. All brackets are LIST nodes. The loader hands over, with texts numbered as on the wire:
//!
//! ```text
//! data    aux id        [NAT number of levels, UNIV, [parameters], [[indices] of each sort], [constructors]]
//! con     aux sort      [[fields], [target indices], NAT dimensions, [faces], [their terms]]
//! field   aux 0 [type], or aux 1 + sort [[domains], [indices]]
//! record  aux id        [NAT number of levels, UNIV, [parameters], [NAT labels], [fields]]
//! ```
//!
//! derive.rs makes of that the one tree `d` that stands in the table, with a row `c` for each constructor. Its texts are those of
//! the proof's rules at variables, under the declaration's levels.
use crate::prelude::*;

/// Of a record too.
#[inline(always)]
pub fn levels(d: T) -> u64 {
    aux(kid(d, 0))
}

/// Of a record too.
#[inline(always)]
pub fn np(d: T) -> usize {
    len(kid(d, 2))
}

#[inline(always)]
pub fn ns(d: T) -> usize {
    len(kid(d, 3))
}

#[inline(always)]
pub fn nc(d: T) -> usize {
    len(kid(d, 4))
}

/// Parameters, motives and methods.
#[inline(always)]
pub fn ne(d: T) -> usize {
    np(d) + ns(d) + nc(d)
}

#[inline(always)]
pub fn ni(d: T, k: usize) -> usize {
    len(kid(kid(d, 3), k))
}

#[inline(always)]
pub fn is_plain(d: T) -> bool {
    aux(kid(d, 5)) == 1
}

#[inline(always)]
pub fn is_closed(d: T) -> bool {
    aux(kid(d, 6)) == 1
}

/// `paramTy`, closed.
#[inline(always)]
pub fn param_type(d: T) -> T {
    kid(d, 7)
}

/// `formerTy`, closed.
#[inline(always)]
pub fn former_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 0)
}

/// `elimTy`, closed, with one more level.
#[inline(always)]
pub fn elim_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 1)
}

/// `indexTy k p`, under the tuple p.
#[inline(always)]
pub fn index_type(d: T, k: usize) -> T {
    kid(kid(kid(d, 8), k), 2)
}

/// `pis (envTele κ) (univ 0)`, closed, with one more level.
#[inline(always)]
pub fn methods_obligation(d: T) -> T {
    kid(d, 9)
}

#[inline(always)]
pub fn con(d: T, c: usize) -> T {
    kid(kid(d, 4), c)
}

#[inline(always)]
pub fn sort(c: T) -> usize {
    aux(c) as usize
}

#[inline(always)]
pub fn nf(c: T) -> usize {
    len(kid(c, 0))
}

/// As the loader wrote it: its aux is 0, or 1 + the sort of a recursive field.
#[inline(always)]
pub fn field(c: T, j: usize) -> T {
    kid(kid(c, 0), j)
}

/// A recursive field has neither domain nor index.
#[inline(always)]
pub fn is_simple(field: T) -> bool {
    len(kid(field, 0)) == 0 && len(kid(field, 1)) == 0
}

#[inline(always)]
pub fn dims(c: T) -> usize {
    aux(kid(c, 2)) as usize
}

/// Under the dimensions; BOT just if there is no face.
#[inline(always)]
pub fn face(c: T) -> T {
    kid(c, 3)
}

/// A LIST of NAT: 1 where G1 composes the field by `com`, else 0.
#[inline(always)]
pub fn com_marks(c: T) -> T {
    kid(c, 5)
}

/// `(x̄ : fields) → X p̄ ē`, under the parameters.
#[inline(always)]
pub fn con_text(c: T) -> T {
    kid(c, 6)
}

/// `fieldsTy p`, a TUPLETY under the tuple p.
#[inline(always)]
pub fn fields_type(c: T) -> T {
    kid(c, 7)
}

/// `target p x`, under the tuples p and x.
#[inline(always)]
pub fn target(c: T) -> T {
    kid(c, 8)
}

/// `bdryAt`, under the parameters, the fields and the dimensions.
#[inline(always)]
pub fn boundary(c: T) -> T {
    kid(c, 9)
}

/// `pathConTy`, closed.
#[inline(always)]
pub fn path_type(c: T) -> T {
    kid(c, 10)
}

/// `conObligation`, closed.
#[inline(always)]
pub fn obligation(c: T) -> T {
    kid(c, 11)
}

/// Of a recursive field x: `λ ȳ. F ē (x ȳ)`, under the parameters, all fields, and F, the eliminator of x's sort at its shared arguments.
#[inline(always)]
pub fn hypothesis(c: T, j: usize) -> T {
    kid(kid(c, 12), j)
}

/// Of a record: its closed type.
#[inline(always)]
pub fn record_former(r: T) -> T {
    kid(r, 5)
}

/// Its RECTY, under the parameters.
#[inline(always)]
pub fn record_fields(r: T) -> T {
    kid(r, 6)
}

#[inline(always)]
pub fn has_levels(c: T, n: u64) {
    assert!(!is_none(kid(c, 0)));
    want(len(kid(c, 0)) as u64 == n, LEVEL_ARITY)
}

/// The type of a DATA, ELIM or PATHCON constant of the declaration, which has its number of levels.
pub fn constant_type(d: T, c: T) -> T {
    let k = (aux(c) % PAIR) as usize;
    if tag(c) == ELIM {
        has_levels(c, levels(d) + 1);
        return elim_type(d, k);
    }
    has_levels(c, levels(d));
    if tag(c) == DATA {
        return former_type(d, k);
    }
    assert!(tag(c) == PATHCON);
    want(dims(con(d, k)) != 0, CONSTRUCTOR_ARITY);
    path_type(con(d, k))
}
