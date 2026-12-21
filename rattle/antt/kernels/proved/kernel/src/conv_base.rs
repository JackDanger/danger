// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Conversion under a binder or a hypothesis. `knot::eq` is told the type of its sides by a value; or by HOW [a neutral of that
//! type]; or not at all, by none.
use crate::cof;
use crate::prelude::*;

/// A variable of the type `dom` that is fresh for all these.
pub fn fresh(m: &mut M, cx: T, dom: T, ty: T, a: T, b: T) -> T {
    fvar(m, above(above(above(above(top(cx), dom), ty), a), b), dom)
}

pub fn fresh_dim(m: &mut M, cx: T, ty: T, a: T, b: T) -> T {
    let dom = mk0(m, DIMT, 0);
    fresh(m, cx, dom, ty, a, b)
}

/// Equal where φ holds. `ty` is a value or none.
pub fn under(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) -> bool {
    if same(a, b) {
        return true;
    }
    let all = cof::clauses(m, cx, phi);
    let mut k = 0;
    while k < len(all) {
        if !knot::eq(m, g, kid(all, k), ty, a, b) {
            return false;
        }
        k += 1;
    }
    true
}

/// Two lines in `ty`, or with none of types, are equal where φ holds.
pub fn lines(m: &mut M, g: &G, cx: T, phi: T, ty: T, a: T, b: T) -> bool {
    let dom = mk0(m, DIMT, 0);
    let z = fvar(m, above(above(above(above(top(cx), phi), ty), a), b), dom);
    let x = app(m, a, z);
    let y = app(m, b, z);
    under(m, g, cx, phi, ty, x, y)
}

/// A type that is given, and is no HOW.
#[inline(always)]
pub fn given(ty: T) -> T {
    assert!(tag(ty) != HOW);
    ty
}
