// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is read off a data or record declaration.
use crate::prelude::*;
use crate::{decl, globals};

/// The declaration is the one whose faces are being checked. It has no constants yet, so its DATA1 and PCON1 are head forms.
#[inline(always)]
pub fn is_open(g: &G, id: u64) -> bool {
    !is_none(g.draft) && aux(g.draft) == id
}

/// The data declaration, for the functions of decl.rs.
#[inline(always)]
pub fn declaration(m: &mut M, g: &G, id: u64) -> T {
    if is_open(g, id) {
        g.draft
    } else {
        globals::item(m, g, DATA, id)
    }
}

/// The same of a DATA, PATHCON, DATA1, PCON1, FCOE or TCOE node, which has its number of levels.
#[inline(always)]
pub fn declaration_of(m: &mut M, g: &G, v: T) -> T {
    let d = declaration(m, g, aux(v) / PAIR);
    decl::has_levels(v, decl::levels(d));
    d
}

/// The function of an application; anything else itself.
#[inline(always)]
pub fn head(v: T) -> T {
    if tag(v) == APP { kid(v, 0) } else { v }
}

/// How many arguments that has.
#[inline(always)]
pub fn count(v: T) -> usize {
    if tag(v) == APP { len(v) - 1 } else { 0 }
}

/// A text at these levels and at the kids of `v` from `from` up to `to`.
#[inline(always)]
pub fn at_kids(m: &mut M, lv: T, t: T, v: T, from: usize, to: usize) -> T {
    let mut vals = buffer(m);
    push_kids(&mut vals, v, from, to);
    let e = Env {
        vals,
        base: none(),
        lv,
    };
    let r = later(m, &e, t);
    leave(m, e);
    r
}

/// A text under one variable, at these levels and a value.
pub fn at_one(m: &mut M, lv: T, t: T, a: T) -> T {
    let mut e = empty(m, lv);
    bind(&mut e, a);
    let r = later(m, &e, t);
    leave(m, e);
    r
}

/// The RECTY or TUPLETY node that a type in head form is or unfolds to; else none.
#[expect(unused_variables)]
pub fn record_type(m: &mut M, g: &G, cx: T, ty: T) -> T {
    if tag(ty) == RECTY || tag(ty) == TUPLETY {
        return ty;
    }
    let c = head(ty);
    if tag(c) != RECORD {
        return none();
    }
    let r = globals::item(m, g, RECORD, aux(c));
    if count(ty) != decl::np(r) {
        return none();
    }
    decl::has_levels(c, decl::levels(r));
    let v = at_kids(m, kid(c, 0), decl::record_fields(r), ty, 1, 1 + decl::np(r));
    let v = expose(m, v);
    assert!(tag(v) == RECTY);
    v
}

/// The number of fields of a RECTY or TUPLETY.
#[inline(always)]
pub fn width(rt: T) -> usize {
    if tag(rt) == RECTY {
        len(kid(rt, 0))
    } else {
        aux(rt) as usize
    }
}

#[inline(always)]
pub fn label(rt: T, k: usize) -> u64 {
    if tag(rt) == RECTY {
        aux(kid(kid(rt, 0), k))
    } else {
        k as u64
    }
}

/// Its telescope: a chain of PI that ends in NIL.
#[inline(always)]
pub fn telescope(rt: T) -> T {
    if tag(rt) == RECTY {
        kid(rt, 1)
    } else {
        kid(rt, 0)
    }
}

/// The place of the label; the width if it has none.
pub fn position(rt: T, l: u64) -> usize {
    let mut k = 0;
    while k < width(rt) && label(rt, k) != l {
        k += 1;
    }
    k
}

/// The domain number `k` of a text, if it is written with so many PI; else none.
fn domain(mut t: T, mut k: usize) -> T {
    while k > 0 && tag(t) == PI {
        t = kid(t, 1);
        k -= 1;
    }
    if tag(t) == PI { kid(t, 0) } else { none() }
}

/// The text may name this variable.
#[inline(always)]
fn may_name(t: T, i: usize) -> bool {
    if i < 64 {
        (mask(t) >> i) & 1 == 1
    } else {
        i < loose(t)
    }
}

/// Binds the first `k` fields of `r`, but for those that `t` does not name.
fn bind_fields(m: &mut M, e: &mut Env, rt: T, r: T, t: T, k: usize) {
    let mut j = 0;
    while j < k {
        let x = if may_name(t, k - 1 - j) {
            mk1(m, PROJ, label(rt, j), r)
        } else {
            r
        };
        bind(e, x);
        j += 1;
    }
}

fn entry_slowly(m: &mut M, rt: T, r: T, k: usize) -> T {
    let mut v = expose(m, telescope(rt));
    let mut j = 0;
    while j < k {
        assert!(former(v) == PI);
        let x = mk1(m, PROJ, label(rt, j), r);
        let rest = inst(m, v, 1, x);
        v = expose(m, rest);
        j += 1;
    }
    assert!(former(v) == PI);
    part(m, v, 0)
}

/// The type of field number `k` of `r : rt`.
pub fn entry(m: &mut M, rt: T, r: T, k: usize) -> T {
    assert!(k < width(rt));
    let t = domain(text(telescope(rt)), k);
    if is_none(t) {
        return entry_slowly(m, rt, r, k);
    }
    let mut e = enter(m, telescope(rt));
    bind_fields(m, &mut e, rt, r, t, k);
    let v = later(m, &e, t);
    leave(m, e);
    v
}

/// The type of the field `label` of `r : ty`, with `ty` in head form; none if that is no record type.
pub fn field_type(m: &mut M, g: &G, cx: T, ty: T, r: T, label: u64) -> T {
    let rt = record_type(m, g, cx, ty);
    if is_none(rt) {
        return rt;
    }
    let k = position(rt, label);
    want(k < width(rt), UNKNOWN_FIELD);
    entry(m, rt, r, k)
}

/// The row of a point constructor of the sort that the DATA or DATA1 node names; else none.
#[inline(always)]
fn point(g: &G, d: T, x: T, con: u64) -> T {
    if aux(x) / PAIR != con / PAIR {
        return none();
    }
    let c = decl::con(d, (con % PAIR) as usize);
    if aux(c) != aux(x) % PAIR {
        return none();
    }
    want(decl::dims(c) == 0, CONSTRUCTOR_ARITY);
    if is_open(g, con / PAIR) {
        want(con % PAIR < g.stage, INVALID_SIGNATURE)
    }
    c
}

/// For a CON's aux and a type in head form: `(x̄ : fields) → X p̄ ē` at the type's levels and parameters. It is written with just
/// one PI for each field. None if the type is not the constructor's sort.
pub fn con_type(m: &mut M, g: &G, ty: T, con: u64) -> T {
    if tag(ty) == DATA1 {
        let d = declaration_of(m, g, ty);
        let c = point(g, d, ty, con);
        let p = expose(m, kid(ty, 1));
        if is_none(c) || tag(p) != TUPLE || len(p) != decl::np(d) {
            return none();
        }
        return at_kids(m, kid(ty, 0), decl::con_text(c), p, 0, len(p));
    }
    let x = head(ty);
    if tag(x) != DATA || is_open(g, aux(x) / PAIR) {
        return none();
    }
    let d = declaration_of(m, g, x);
    let c = point(g, d, x, con);
    if is_none(c) || count(ty) != decl::np(d) + decl::ni(d, decl::sort(c)) {
        return none();
    }
    at_kids(m, kid(x, 0), decl::con_text(c), ty, 1, 1 + decl::np(d))
}

/// The number of fields of a CON's aux.
pub fn con_fields(m: &mut M, g: &G, con: u64) -> usize {
    let d = declaration(m, g, con / PAIR);
    decl::nf(decl::con(d, (con % PAIR) as usize))
}
