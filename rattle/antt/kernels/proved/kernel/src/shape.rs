// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rules that go by the shape of a declaration, on the loader's tree.
//!
//! A boundary term is read into LIST nodes, whose aux is the tag of the former:
//! NONE [t]; BVAR [NAT field, [arguments]]; CON [NAT constructor, [boundary terms], [dimensions]]; LAM [NAT class, m];
//! HCOM [NAT sort, [indices], r, s, φ, N, b]; FCOE [NAT sort, [indices], r, s, m]; ABORT []; SPLIT [φ, m, ψ, m', NAT aux].
use crate::open_text::*;
use crate::prelude::*;
use crate::{data, decl, level};

/// Where a boundary term stands: in the declaration `d`, whose own levels are `lv`, at constructor `c`, with `under` variables
/// after the fields.
#[derive(Clone, Copy)]
pub struct Place {
    pub d: T,
    pub lv: T,
    pub c: usize,
    pub under: usize,
}

fn deeper(p: Place) -> Place {
    Place {
        d: p.d,
        lv: p.lv,
        c: p.c,
        under: p.under + 1,
    }
}

fn shaped(it: bool) {
    want(it, INVALID_SIGNATURE)
}

/// The number of the sort or constructor at the head, which is the declaration's own, at its levels and parameters.
fn own(m: &mut M, p: Place, t: T) -> usize {
    let h = data::head(t);
    shaped(aux(h) / PAIR == aux(p.d));
    let levels = level::put_in(m, none(), kid(h, 0));
    shaped(level::equal(levels, p.lv));
    shaped(data::count(t) >= decl::np(p.d));
    let all = decl::np(p.d) + decl::nf(decl::con(p.d, p.c)) + p.under;
    let mut i = 0;
    while i < decl::np(p.d) {
        i += 1;
        shaped(tag(kid(t, i)) == BVAR);
        shaped(aux(kid(t, i)) as usize + i == all);
    }
    (aux(h) % PAIR) as usize
}

/// The arguments of an application, but for the first `n`.
fn arguments(m: &mut M, t: T, n: usize) -> T {
    slice(m, LIST, 0, t, 1 + n, 1 + data::count(t))
}

/// [NAT sort, [indices]] of a sort of the declaration.
fn sort_parts(m: &mut M, p: Place, ty: T) -> Vec<T> {
    shaped(tag(data::head(ty)) == DATA);
    let k = own(m, p, ty);
    let indices = arguments(m, ty, decl::np(p.d));
    shaped(len(indices) == decl::ni(p.d, k));
    let mut out = buffer(m);
    out.push(number(m, k));
    out.push(indices);
    out
}

fn read_field(m: &mut M, p: Place, t: T, length: usize) -> T {
    let c = decl::con(p.d, p.c);
    let i = aux(data::head(t)) as usize;
    shaped(p.under <= i);
    shaped(i - p.under < decl::nf(c));
    let j = decl::nf(c) - 1 - (i - p.under);
    let args = arguments(m, t, 0);
    shaped(aux(decl::field(c, j)) != 0);
    shaped(len(kid(decl::field(c, j), 0)) == length + len(args));
    let j = number(m, j);
    mk2(m, LIST, BVAR as u64, j, args)
}

fn read_argument(m: &mut M, p: Place, t: T, field: T) -> T {
    if aux(field) == 0 {
        mk1(m, LIST, NONE as u64, t)
    } else {
        knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, len(kid(field, 0)), false)
    }
}

fn read_arguments(m: &mut M, p: Place, xs: T, c: T) -> T {
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(xs) {
        out.push(read_argument(m, p, kid(xs, j), decl::field(c, j)));
        j += 1;
    }
    finish(m, LIST, 0, out)
}

fn read_con(m: &mut M, p: Place, k: usize, xs: T, rs: T) -> T {
    shaped(k < p.c);
    let c = decl::con(p.d, k);
    want(len(xs) == decl::nf(c), CONSTRUCTOR_ARITY);
    want(len(rs) == decl::dims(c), CONSTRUCTOR_ARITY);
    let args = read_arguments(m, p, xs, c);
    let k = number(m, k);
    mk3(m, LIST, CON as u64, k, args, rs)
}

fn read_path(m: &mut M, p: Place, t: T) -> T {
    let k = own(m, p, t);
    let first = decl::np(p.d) + decl::nf(decl::con(p.d, k));
    want(first < data::count(t), CONSTRUCTOR_ARITY);
    let xs = slice(m, LIST, 0, t, 1 + decl::np(p.d), 1 + first);
    let rs = arguments(m, t, first);
    read_con(m, p, k, xs, rs)
}

fn again(m: &mut M, p: Place, t: T, length: usize, tubes: bool) -> T {
    knot::read_boundary(m, p.d, p.lv, p.c, p.under, t, length, tubes)
}

fn read_lam(m: &mut M, p: Place, t: T, length: usize) -> T {
    let class = mk0(m, NAT, aux(t));
    let body = again(m, deeper(p), kid(t, 0), length, false);
    mk2(m, LIST, LAM as u64, class, body)
}

fn read_tubes(m: &mut M, p: Place, t: T) -> T {
    if tag(t) == LAM {
        return read_lam(m, p, t, 0);
    }
    if tag(t) == ABORT {
        return mk0(m, LIST, ABORT as u64);
    }
    shaped(tag(t) == SPLIT);
    let a = again(m, p, kid(t, 1), 0, true);
    let b = again(m, p, kid(t, 3), 0, true);
    let x = mk0(m, NAT, aux(t));
    mk5(m, LIST, SPLIT as u64, kid(t, 0), a, kid(t, 2), b, x)
}

fn read_hcom(m: &mut M, p: Place, t: T) -> T {
    let mut out = sort_parts(m, p, kid(t, 2));
    out.push(kid(t, 0));
    out.push(kid(t, 1));
    out.push(kid(t, 3));
    out.push(again(m, p, kid(t, 4), 0, true));
    out.push(again(m, p, kid(t, 5), 0, false));
    finish(m, LIST, HCOM as u64, out)
}

fn read_fcoe(m: &mut M, p: Place, t: T) -> T {
    shaped(tag(kid(t, 2)) == LAM);
    let mut out = sort_parts(m, deeper(p), kid(kid(t, 2), 0));
    shaped(len(out[1]) != 0);
    out.push(kid(t, 0));
    out.push(kid(t, 1));
    out.push(again(m, p, kid(t, 3), 0, false));
    finish(m, LIST, FCOE as u64, out)
}

/// A system of tubes, or else a boundary term that still takes `length` arguments.
pub fn read_boundary(
    m: &mut M,
    d: T,
    lv: T,
    c: usize,
    under: usize,
    t: T,
    length: usize,
    tubes: bool,
) -> T {
    advice::tick(&mut m.adv, 64);
    let p = Place { d, lv, c, under };
    if tubes {
        read_tubes(m, p, t)
    } else if tag(data::head(t)) == BVAR {
        read_field(m, p, t, length)
    } else if length > 0 {
        shaped(tag(t) == LAM);
        shaped(aux(t) == 0);
        read_lam(m, p, t, length - 1)
    } else if tag(t) == CON {
        shaped(aux(t) / PAIR == aux(d));
        let rs = mk0(m, LIST, 0);
        read_con(m, p, (aux(t) % PAIR) as usize, t, rs)
    } else if tag(t) == HCOM {
        read_hcom(m, p, t)
    } else if tag(t) == LCOE {
        read_fcoe(m, p, t)
    } else {
        shaped(tag(data::head(t)) == PATHCON);
        read_path(m, p, t)
    }
}

fn dimension(r: T, n: usize) {
    if tag(r) == BVAR {
        shaped((aux(r) as usize) < n)
    } else if tag(r) != I0 {
        shaped(tag(r) == I1)
    }
}

/// S6: an equation on the `n` dimensions, which can hold.
fn equation(phi: T, n: usize) {
    shaped(tag(phi) == CEQ);
    dimension(kid(phi, 0), n);
    dimension(kid(phi, 1), n);
    if tag(kid(phi, 0)) != BVAR {
        shaped(tag(kid(phi, 1)) == BVAR)
    }
}

/// The disjunction of the faces, and the system of their terms.
fn read_faces(m: &mut M, p: Place, faces: T, terms: T) -> (T, T) {
    let mut i = len(faces);
    assert!(len(terms) == i);
    if i == 0 {
        return (mk0(m, BOT, 0), mk0(m, LIST, ABORT as u64));
    }
    i -= 1;
    equation(kid(faces, i), p.under);
    let mut face = kid(faces, i);
    let mut system = again(m, p, kid(terms, i), 0, false);
    while i > 0 {
        i -= 1;
        equation(kid(faces, i), p.under);
        let a = again(m, p, kid(terms, i), 0, false);
        let x = mk0(m, NAT, 0);
        system = mk5(m, LIST, SPLIT as u64, kid(faces, i), a, face, system, x);
        face = mk2(m, COR, 0, kid(faces, i), face);
    }
    (face, system)
}

/// The texts of a field as one. The counts of a recursive field are tested.
fn field_text(m: &mut M, d: T, field: T) -> T {
    if aux(field) == 0 {
        return kid(field, 0);
    }
    let k = aux(field) as usize - 1;
    shaped(k < decl::ns(d));
    shaped(len(kid(field, 1)) == decl::ni(d, k));
    let nil = mk0(m, NIL, 0);
    let last = chain(m, CONS, kid(field, 1), nil);
    chain(m, PI, kid(field, 0), last)
}

/// S10: a field is marked unless it stays the same with NIL for the external fields before it.
fn read_marks(m: &mut M, d: T, fields: T) -> T {
    let id = shift(m, 0);
    let mut s = id;
    let mut out = buffer(m);
    let mut j = 0;
    while j < len(fields) {
        let t = field_text(m, d, kid(fields, j));
        let a = knot::subst(m, none(), t, id);
        let b = knot::subst(m, none(), t, s);
        out.push(mk0(m, NAT, if same(a, b) { 0 } else { 1 }));
        if aux(kid(fields, j)) == 0 {
            let nil = mk0(m, NIL, 0);
            let rest = after(m, s, 1);
            s = cons(m, nil, rest);
        }
        j += 1;
    }
    finish(m, LIST, 0, out)
}

fn kids_avoid(m: &mut M, id: T, t: T) {
    let mut i = 0;
    while i < len(t) {
        knot::avoids(m, id, kid(t, i));
        i += 1;
    }
}

/// No node of the tree names the data declaration whose id is the aux of `id`.
pub fn avoids(m: &mut M, id: T, t: T) {
    if tag(t) == CON || tag(t) == CON1 || DATA <= tag(t) && tag(t) <= TCOE {
        shaped(aux(t) / PAIR != aux(id))
    }
    if len(t) != 0 && is_none(store::get(&m.memo, MEMO_AVOIDS, id, t, none(), none())) {
        kids_avoid(m, id, t);
        store::put(&mut m.memo, MEMO_AVOIDS, id, t, none(), none(), id)
    }
}

/// The first six kids of the row of constructor `k`: fields, target, dimensions, face, boundary and marks.
pub fn constructor(m: &mut M, d: T, lv: T, k: usize) -> T {
    let c = decl::con(d, k);
    shaped(decl::sort(c) < decl::ns(d));
    shaped(len(kid(c, 1)) == decl::ni(d, decl::sort(c)));
    let marks = read_marks(m, d, kid(c, 0));
    let (face, system) = read_faces(
        m,
        Place {
            d,
            lv,
            c: k,
            under: decl::dims(c),
        },
        kid(c, 3),
        kid(c, 4),
    );
    advice::data::grammar(&mut m.adv, d, c, system);
    let (row, id) = (
        mk6(
            m,
            LIST,
            aux(c),
            kid(c, 0),
            kid(c, 1),
            kid(c, 2),
            face,
            system,
            marks,
        ),
        mk0(m, NAT, aux(d)),
    );
    knot::avoids(m, id, row);
    row
}
