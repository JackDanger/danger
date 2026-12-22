// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the nodes of a part to lasting trees. The door has held them to the grammar, so a node of another shape is a fault.
use crate::prelude::*;
use crate::wire::{Con, Field, Node, Tele};

/// The tree of a node that was built.
#[inline(always)]
pub fn root(made: &Vec<T>, k: u64) -> T {
    let t = made[k as usize];
    assert!(!is_none(t));
    t
}

/// The child at this distance from the node that comes next.
#[inline(always)]
fn child(made: &Vec<T>, c: u64) -> T {
    root(made, made.len() as u64 - c)
}

/// Appends the children `xs[first]`, `xs[first + stride]`… of the node that lies `back` behind the next.
fn children(
    mut out: Vec<T>,
    made: &Vec<T>,
    back: u64,
    xs: &Vec<u64>,
    mut first: usize,
    stride: usize,
) -> Vec<T> {
    while first < xs.len() {
        out.push(child(made, back + xs[first]));
        first += stride;
    }
    out
}

/// The LIST of `xs[0]`, `xs[stride]`…
pub fn numbers(m: &mut M, xs: &Vec<u64>, stride: usize) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(mk0(m, NAT, xs[i]));
        i += stride;
    }
    finish(m, LIST, 0, out)
}

fn one_level(m: &mut M, l: &Vec<u64>) -> T {
    let (mut out, mut i) = (buffer(m), 1);
    while i < l.len() {
        out.push(mk0(m, PARAM, l[i]));
        out.push(mk0(m, NAT, l[i + 1]));
        i += 2;
    }
    finish(m, LEVEL, l[0], out)
}

fn leveled(m: &mut M, told: &Vec<Vec<u64>>, kind: u8, id: u64, xs: &Vec<u64>) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(one_level(m, &told[xs[i] as usize]));
        i += 1;
    }
    let levels = finish(m, LIST, 0, out);
    mk1(m, kind, id, levels)
}

/// The table has it, with so many levels, unless it is of the data declaration `own`.
fn constant(
    m: &mut M,
    g: &G,
    own: u64,
    told: &Vec<Vec<u64>>,
    kind: u8,
    id: u64,
    xs: &Vec<u64>,
) -> T {
    let c = leveled(m, told, kind, id, xs);
    if kind < DATA || id / PAIR != own {
        crate::globals::type_text(m, g, c);
    }
    c
}

#[inline(always)]
fn pair(n: &Node) -> u64 {
    assert!(n.b < PAIR);
    n.a * PAIR + n.b
}

/// The next node, an application, with the `count` last arguments of its spine in one tree.
fn spine(m: &mut M, nodes: &Vec<Node>, made: &Vec<T>, kind: u8, mut count: usize) -> T {
    let (mut out, mut k) = (buffer(m), made.len() as u64);
    while count > 0 {
        let n = &nodes[k as usize];
        assert!(n.tag == 7 && n.a > 0 && n.b > 0);
        out.push(root(made, k - n.b));
        k -= n.a;
        count -= 1;
    }
    out.push(root(made, k));
    out.reverse();
    finish(m, kind, 0, out)
}

/// The disjunction of the faces, and the system.
pub fn system(m: &mut M, faces: &Vec<T>, terms: &Vec<T>) -> (T, T) {
    assert!(faces.len() == terms.len());
    if faces.len() == 0 {
        return (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    }
    let mut i = faces.len() - 1;
    let (mut phi, mut t) = (faces[i], terms[i]);
    while i > 0 {
        i -= 1;
        t = mk4(m, SPLIT, 0, faces[i], terms[i], phi, t);
        phi = mk2(m, COR, 0, faces[i], phi);
    }
    (phi, t)
}

/// The same of the rows of `width` children from `first` on, with the terms at this place of a row.
fn rows(
    m: &mut M,
    made: &Vec<T>,
    back: u64,
    xs: &Vec<u64>,
    first: usize,
    width: usize,
    place: usize,
) -> (T, T) {
    let faces = children(Vec::new(), made, back, xs, first, width);
    let terms = children(Vec::new(), made, back, xs, first + place, width);
    system(m, &faces, &terms)
}

/// The same of an extension type. If the last term is itself a system, the tree does not show where the rows end, so their number is its aux.
fn boundary(m: &mut M, made: &Vec<T>, back: u64, xs: &Vec<u64>) -> (T, T) {
    let (phi, u) = rows(m, made, back, xs, 0, 2, 1);
    if xs.len() == 0 {
        return (phi, u);
    }
    let (last, count) = (
        tag(child(made, back + xs[xs.len() - 1])),
        xs.len() as u64 / 2,
    );
    if last != SPLIT && last != ABORT {
        (phi, u)
    } else if tag(u) == SPLIT {
        (
            phi,
            mk4(m, SPLIT, count, kid(u, 0), kid(u, 1), kid(u, 2), kid(u, 3)),
        )
    } else if tag(u) == ABORT {
        (phi, mk0(m, ABORT, count))
    } else {
        (phi, u)
    }
}

fn written_system(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (phi, t) = rows(m, made, 0, xs, 0, 2, 1);
    if xs.len() != 2 {
        return t;
    }
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    mk4(m, SPLIT, 0, phi, t, bot, abort)
}

/// The node of this kind with all of `xs`, which are so many, for its kids.
fn plain(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>, count: usize) -> T {
    assert!(xs.len() == count);
    node(m, kind, 0, &children(Vec::new(), made, 0, xs, 0, 1))
}

fn record_type(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (labels, fields) = (numbers(m, xs, 2), children(Vec::new(), made, 0, xs, 1, 2));
    let (mut i, mut t) = (fields.len(), mk0(m, NIL, 0));
    while i > 0 {
        i -= 1;
        t = mk2(m, PI, 0, fields[i], t);
    }
    mk2(m, RECTY, 0, labels, t)
}

fn ext_app(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (mut t, mut i) = (child(made, xs[0]), 1);
    while i < xs.len() {
        t = mk2(m, EAPP, (xs.len() - i - 1) as u64, t, child(made, xs[i]));
        i += 1;
    }
    t
}

/// One more binder over an `ExtBody`, which is built as a SUB, or over an `Ext`.
fn ext(m: &mut M, inside: T) -> T {
    if tag(inside) == SUB {
        return mk3(m, EXT, 0, kid(inside, 0), kid(inside, 1), kid(inside, 2));
    }
    assert!(tag(inside) == EXT);
    let (bot, abort) = (mk0(m, BOT, 0), mk0(m, ABORT, 0));
    mk3(m, EXT, aux(inside) + 1, inside, bot, abort)
}

fn spec(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let head = child(made, xs[0]);
    assert!(tag(head) == DATA);
    let (p, nil) = (
        node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 1, 1)),
        mk0(m, NIL, 0),
    );
    mk3(m, DATA1, aux(head), kid(head, 0), p, nil)
}

fn tcoe(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let line = child(made, xs[2]);
    let sort = kid(line, 0);
    assert!(tag(line) == LAM && len(line) == 1 && tag(sort) == DATA1);
    let p = mk1(m, LAM, DIMT as u64, kid(sort, 1));
    let indices = node(m, TUPLE, 0, &children(Vec::new(), made, 0, xs, 4, 1));
    mk6(
        m,
        TCOE,
        aux(sort),
        kid(sort, 0),
        child(made, xs[0]),
        child(made, xs[1]),
        p,
        indices,
        child(made, xs[3]),
    )
}

fn composite(m: &mut M, made: &Vec<T>, kind: u8, xs: &Vec<u64>) -> T {
    let (phi, tube) = rows(m, made, 0, xs, 4, 2, 1);
    mk6(
        m,
        kind,
        0,
        child(made, xs[0]),
        child(made, xs[1]),
        child(made, xs[2]),
        phi,
        tube,
        child(made, xs[3]),
    )
}

fn boxed(m: &mut M, made: &Vec<T>, xs: &Vec<u64>) -> T {
    let (phi, tube) = rows(m, made, 0, xs, 4, 3, 1);
    let (_, side) = rows(m, made, 0, xs, 4, 3, 2);
    let kids = [
        child(made, xs[0]),
        child(made, xs[1]),
        child(made, xs[2]),
        phi,
        tube,
        side,
        child(made, xs[3]),
    ];
    node(m, BOX, 0, &kids)
}

/// The number in up to eight bytes from `first` on, the lowest first.
fn limb(xs: &Vec<u64>, first: usize) -> u64 {
    let (mut i, mut sum) = (
        if first + 8 < xs.len() {
            first + 8
        } else {
            xs.len()
        },
        0u64,
    );
    while i > first {
        i -= 1;
        sum = sum * 256 + xs[i];
    }
    sum
}

fn numeral(m: &mut M, xs: &Vec<u64>) -> T {
    if xs.len() <= 8 {
        return mk0(m, NAT, limb(xs, 0));
    }
    let (mut limbs, mut i) = (Vec::new(), 0);
    while i < xs.len() {
        limbs.push(limb(xs, i));
        i += 8;
    }
    let all = numbers(m, &crate::numeral::to_digits(&limbs), 1);
    mk1(m, BIG, 0, all)
}

/// UTF-8, read from the end.
fn scalars(xs: &Vec<u64>) -> Vec<u64> {
    let (mut out, mut i, mut low, mut scale) = (Vec::new(), xs.len(), 0u64, 1u64);
    while i > 0 {
        i -= 1;
        let x = xs[i];
        if x / 64 == 2 {
            low += x % 64 * scale;
            scale *= 64;
        } else {
            out.push(low + lead(x) * scale);
            low = 0;
            scale = 1;
        }
    }
    out.reverse();
    out
}

fn lead(x: u64) -> u64 {
    if x < 128 {
        x
    } else if x < 224 {
        x % 32
    } else {
        x % 16
    }
}

fn literal(m: &mut M, n: &Node) -> T {
    match n.a {
        0 => numeral(m, &n.xs),
        1 => mk0(m, CHAR, scalars(&n.xs)[0]),
        _ => {
            assert!(n.a == 2);
            let all = numbers(m, &scalars(&n.xs), 1);
            mk1(m, STR, 0, all)
        }
    }
}

/// The tree of the next node, `n`, which is no application.
fn build(
    m: &mut M,
    g: &G,
    own: u64,
    told: &Vec<Vec<u64>>,
    nodes: &Vec<Node>,
    made: &Vec<T>,
    n: &Node,
) -> T {
    match n.tag {
        0 => mk0(m, BVAR, n.a),
        1 => constant(m, g, own, told, DEF, n.a, &n.xs),
        2 => mk3(
            m,
            LET,
            0,
            child(made, n.a),
            child(made, n.b),
            child(made, n.c),
        ),
        3 => mk2(m, THE, 0, child(made, n.a), child(made, n.b)),
        4 => leveled(m, told, UNIV, 0, &n.xs),
        5 => mk2(m, PI, 0, child(made, n.a), child(made, n.b)),
        6 => mk1(m, LAM, 0, child(made, n.a)),
        8 => record_type(m, made, &n.xs),
        9 => {
            let mut kids = buffer(m);
            kids.push(numbers(m, &n.xs, 2));
            finish(m, REC, 0, children(kids, made, 0, &n.xs, 1, 2))
        }
        10 => mk1(m, PROJ, n.b, child(made, n.a)),
        11 => constant(m, g, own, told, DATA, pair(n), &n.xs),
        12 => {
            let kids = buffer(m);
            finish(m, CON, pair(n), children(kids, made, 0, &n.xs, 0, 1))
        }
        13 => constant(m, g, own, told, ELIM, pair(n), &n.xs),
        14 => constant(m, g, own, told, PATHCON, pair(n), &n.xs),
        15 => constant(m, g, own, told, RECORD, n.a, &n.xs),
        16 => mk0(m, DIMT, 0),
        17 => mk0(m, I0, 0),
        18 => mk0(m, I1, 0),
        19 => mk0(m, COFT, 0),
        20 => mk2(m, CEQ, 0, child(made, n.a), child(made, n.b)),
        21 => mk2(m, CAND, 0, child(made, n.a), child(made, n.b)),
        22 => mk2(m, COR, 0, child(made, n.a), child(made, n.b)),
        23 => mk0(m, TOP, 0),
        24 => mk0(m, BOT, 0),
        25 => mk1(m, PRF, 0, child(made, n.a)),
        26 => mk0(m, STAR, 0),
        27 | 28 => mk1(m, LAM, DIMT as u64, child(made, n.a)),
        29 => mk1(m, LAM, COFT as u64, child(made, n.a)),
        30 => mk2(m, LAMP, 0, child(made, n.a), child(made, n.b)),
        31 => ext(m, child(made, n.a)),
        32 => {
            let (phi, u) = boundary(m, made, n.b, &nodes[made.len() - n.b as usize].xs);
            mk3(m, SUB, 0, child(made, n.a), phi, u)
        }
        33 => mk1(m, ELAM, 0, child(made, n.a)),
        34 => ext_app(m, made, &n.xs),
        35 => mk3(
            m,
            SUB,
            0,
            child(made, n.a),
            child(made, n.b),
            child(made, n.c),
        ),
        36 => mk1(m, INS, 0, child(made, n.a)),
        37 => mk1(m, OUTS, 0, child(made, n.a)),
        38 => written_system(m, made, &n.xs),
        39 => plain(m, made, COE, &n.xs, 4),
        40 => plain(m, made, LCOE, &n.xs, 4),
        41 => tcoe(m, made, &n.xs),
        42 => composite(m, made, HCOM, &n.xs),
        43 => plain(m, made, VTY, &n.xs, 4),
        44 => plain(m, made, VIN, &n.xs, 6),
        45 => plain(m, made, VPROJ, &n.xs, 5),
        46 => boxed(m, made, &n.xs),
        47 => composite(m, made, CAP, &n.xs),
        48 => literal(m, n),
        49 => mk0(m, SYM, n.a),
        50 => spec(m, made, &n.xs),
        _ => panic!(),
    }
}

#[inline(always)]
fn planned(
    m: &mut M,
    g: &G,
    own: u64,
    told: &Vec<Vec<u64>>,
    nodes: &Vec<Node>,
    made: &Vec<T>,
    plan: usize,
) -> T {
    if plan == 0 {
        none()
    } else if plan == 1 {
        build(m, g, own, told, nodes, made, &nodes[made.len()])
    } else {
        spine(
            m,
            nodes,
            made,
            if plan % 2 == 0 { APP } else { CASES },
            plan / 2,
        )
    }
}

/// The trees of the nodes. `plan` is advice: 0 leaves a node out, 1 builds it, 2k and 2k + 1 make an APP or CASES of k arguments.
pub fn all(
    m: &mut M,
    g: &G,
    own: u64,
    told: &Vec<Vec<u64>>,
    nodes: &Vec<Node>,
    plan: &Vec<usize>,
) -> Vec<T> {
    let mut made = Vec::with_capacity(nodes.len());
    while made.len() < nodes.len() {
        let t = planned(m, g, own, told, nodes, &made, plan[made.len()]);
        made.push(t);
    }
    made
}

// Declarations, as decl.rs lays them out.

fn roots(m: &mut M, made: &Vec<T>, ks: &Vec<u64>, mut first: usize, stride: usize) -> T {
    let mut out = buffer(m);
    while first < ks.len() {
        out.push(root(made, ks[first]));
        first += stride;
    }
    finish(m, LIST, 0, out)
}

fn universe_at(m: &mut M, l: &Vec<u64>) -> T {
    let one = one_level(m, l);
    let levels = mk1(m, LIST, 0, one);
    mk1(m, UNIV, 0, levels)
}

fn field(m: &mut M, made: &Vec<T>, f: &Field) -> T {
    if !f.recursive {
        return mk1(m, LIST, 0, root(made, f.sort));
    }
    let (domains, indices) = (
        roots(m, made, &f.domains, 0, 1),
        roots(m, made, &f.indices, 0, 1),
    );
    mk2(m, LIST, 1 + f.sort, domains, indices)
}

fn all_fields(m: &mut M, made: &Vec<T>, xs: &Vec<Field>) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(field(m, made, &xs[i]));
        i += 1;
    }
    finish(m, LIST, 0, out)
}

fn all_sorts(m: &mut M, made: &Vec<T>, xs: &Vec<Tele>) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(roots(m, made, &xs[i].roots, 0, 1));
        i += 1;
    }
    finish(m, LIST, 0, out)
}

fn all_cons(m: &mut M, made: &Vec<T>, xs: &Vec<Con>) -> T {
    let (mut out, mut i) = (buffer(m), 0);
    while i < xs.len() {
        out.push(con(m, made, &xs[i]));
        i += 1;
    }
    finish(m, LIST, 0, out)
}

fn con(m: &mut M, made: &Vec<T>, c: &Con) -> T {
    let (fields, target, dims) = (
        all_fields(m, made, &c.fields),
        roots(m, made, &c.indices, 0, 1),
        mk0(m, NAT, c.dims),
    );
    let (faces, terms) = (
        roots(m, made, &c.boundary, 0, 2),
        roots(m, made, &c.boundary, 1, 2),
    );
    mk5(m, LIST, c.sort, fields, target, dims, faces, terms)
}

pub fn data(
    m: &mut M,
    made: &Vec<T>,
    id: u64,
    arity: u64,
    l: &Vec<u64>,
    params: &Tele,
    sorts: &Vec<Tele>,
    cons: &Vec<Con>,
) -> T {
    let (n, u, p) = (
        mk0(m, NAT, arity),
        universe_at(m, l),
        roots(m, made, &params.roots, 0, 1),
    );
    let (s, c) = (all_sorts(m, made, sorts), all_cons(m, made, cons));
    mk5(m, LIST, id, n, u, p, s, c)
}

pub fn record(
    m: &mut M,
    made: &Vec<T>,
    id: u64,
    arity: u64,
    l: &Vec<u64>,
    params: &Tele,
    fields: &Tele,
) -> T {
    let (n, u, p) = (
        mk0(m, NAT, arity),
        universe_at(m, l),
        roots(m, made, &params.roots, 0, 1),
    );
    let (labels, f) = (
        numbers(m, &fields.names, 1),
        roots(m, made, &fields.roots, 0, 1),
    );
    mk5(m, LIST, id, n, u, p, labels, f)
}
