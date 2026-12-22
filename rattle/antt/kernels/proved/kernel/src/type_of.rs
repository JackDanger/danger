// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The type of a neutral.
use crate::prelude::*;
use crate::{cof, data, globals, kan};

/// What is left of the function type `ty` after the kids of `v` from `from` up to `to`; or none.
pub fn along(m: &mut M, g: &G, cx: T, mut ty: T, v: T, mut from: usize, to: usize) -> T {
    while from < to {
        let pi = knot::whnf(m, g, cx, ty);
        if former(pi) != PI {
            return none();
        }
        (ty, from) = along_text(m, pi, v, from, to);
    }
    ty
}

/// The same as far as the Π's text goes on with Πs, and where that is.
fn along_text(m: &mut M, pi: T, v: T, mut from: usize, to: usize) -> (T, usize) {
    let mut e = enter(m, pi);
    let mut t = text(pi);
    while from < to && tag(t) == PI {
        assert!(len(t) == 2);
        bind(&mut e, kid(v, from));
        t = kid(t, 1);
        from += 1;
    }
    let ty = later(m, &e, t);
    leave(m, e);
    (ty, from)
}

/// Of an APP, CASES, PROJ, EAPP or OUTS.
fn of_frame(m: &mut M, g: &G, cx: T, v: T) -> T {
    let below = knot::type_of(m, g, cx, kid(v, 0));
    if is_none(below) {
        return below;
    }
    if tag(v) == APP || tag(v) == CASES {
        return along(m, g, cx, below, v, 1, len(v));
    }
    let ty = knot::whnf(m, g, cx, below);
    if advice::cut(&m.adv) {
        none()
    } else if tag(v) == PROJ {
        data::field_type(m, g, cx, ty, kid(v, 0), aux(v))
    } else if tag(v) == EAPP && former(ty) == EXT {
        inst(m, ty, 0, kid(v, 1))
    } else if tag(v) == OUTS && tag(ty) == SUB {
        kid(ty, 0)
    } else {
        none()
    }
}

fn anew(m: &mut M, g: &G, cx: T, v: T) -> T {
    let k = tag(v);
    if DEF <= k && k <= ELIM {
        let ty = globals::type_text(m, g, v);
        return at_levels(m, kid(v, 0), ty);
    }
    match k {
        APP | CASES | PROJ | EAPP | OUTS => of_frame(m, g, cx, v),
        COE | LCOE => app(m, kid(v, 2), kid(v, 1)),
        HCOM | FHCOM | VPROJ | CAP => kid(v, 2),
        FCOE | TCOE => kan::type_of(m, g, v),
        _ => none(),
    }
}

/// The type of a variable, a constant, a Kan operation, or an elimination of such; none of anything else, or in a trial that is cut short.
pub fn type_of(m: &mut M, g: &G, cx: T, v: T) -> T {
    if tag(v) == FVAR {
        return kid(v, 0);
    }
    let cx = cof::narrow(cx, marks(v));
    let known = store::get(&m.memo, MEMO_TYPE, cx, v, none(), none());
    if !is_none(known) {
        return known;
    }
    advice::tick(&mut m.adv, 1);
    let w = expose(m, v);
    let ty = anew(m, g, cx, w);
    if !is_none(ty) {
        store::put(&mut m.memo, MEMO_TYPE, cx, v, none(), none(), ty);
    }
    ty
}
