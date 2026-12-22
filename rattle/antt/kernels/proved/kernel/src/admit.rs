// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part goes through `prepare`, `judge` and `names` (on any earlier state of the table, beside other parts) and `commit`.
use crate::globals::{key, store_row, stored};
use crate::packed::{Packed, unpack};
use crate::prelude::*;
use crate::wire::{Body, Node, Part};
use crate::{bind, check, cof, declare, derive, kan, load};

pub struct Session {
    pub g: G,
    /// under an item's key, the LIST of the keys that it names; its aux is a height, above theirs
    pub order: Vec<Vec<T>>,
    pub shelf: Vec<Shelved>,
}

/// The entry of a definition, while `g` has only a stub: an entry with no body, whose seal is a STAR of one more than this place.
pub struct Shelved {
    pub id: u64,
    /// empty, once `g` has it
    pub row: Packed,
}

/// `m` is a lasting machine here, in `names` and in `commit`.
pub fn begin(m: &mut M) -> Session {
    store::forget(&mut m.memo);
    let mut pages = Vec::new();
    store_row(&mut pages, key(COE, 0), kan::texts(m));
    Session {
        g: G {
            pages,
            draft: none(),
            stage: 0,
        },
        order: Vec::new(),
        shelf: Vec::new(),
    }
}

fn entry(m: &mut M, arity: u64, ty: T, body: T, seal: T) -> T {
    assert!(closed(ty) && closed(body));
    mk3(m, LIST, arity, ty, body, seal)
}

/// The entry of a definition whose body is still to come.
fn late(g: &G, id: u64) -> T {
    let it = stored(&g.pages, key(DEF, id));
    want(tag(it) == LIST, DUPLICATE_DEFINITION);
    want(is_none(kid(it, 1)), DUPLICATE_DEFINITION);
    want(tag(kid(it, 2)) == STAR, DUPLICATE_DEFINITION);
    want(aux(kid(it, 2)) == 0, DUPLICATE_DEFINITION);
    it
}

fn definition(m: &mut M, made: &Vec<T>, arity: u64, kind: u8, ty: T, body: u64) -> T {
    match kind {
        0 => entry(m, arity, ty, load::root(made, body), none()),
        1 => entry(m, arity, ty, none(), none()),
        2 => {
            want(tag(ty) == SUB, INVALID_SEAL);
            want(advice::cof::is_seal(kid(ty, 1)), INVALID_SEAL);
            assert!(!is_none(kid(ty, 2)));
            entry(m, arity, kid(ty, 0), kid(ty, 2), kid(ty, 1))
        }
        3 => mk1(m, PRF, 0, ty),
        _ => {
            want(kind == 4, NO_FRAME);
            let star = mk0(m, STAR, 0);
            entry(m, arity, ty, none(), star)
        }
    }
}

/// The id of a data declaration; of any other part, one that none has.
fn own_id(p: &Part) -> u64 {
    assert!(p.id < PAIR);
    match p.body {
        Body::Data(_, _, _, _) => p.id,
        _ => PAIR,
    }
}

/// The row that the part would add; of a judgment, its terms. `told`: the door's levels.
pub fn prepare(m: &mut M, g: &G, told: &Vec<Vec<u64>>, p: &Part, plan: &Vec<usize>) -> T {
    store::forget(&mut m.memo);
    let made = load::all(m, g, own_id(p), told, &p.nodes, plan);
    match &p.body {
        Body::Def(_, kind, ty, body) => {
            definition(m, &made, p.arity, *kind, load::root(&made, *ty), *body)
        }
        Body::Data(l, params, sorts, cons) => {
            let raw = load::data(m, &made, p.id, p.arity, l, params, sorts, cons);
            store::forget(&mut m.memo);
            derive::data(m, raw)
        }
        Body::Record(l, params, fields) => {
            let raw = load::record(m, &made, p.id, p.arity, l, params, fields);
            store::forget(&mut m.memo);
            derive::record(m, raw)
        }
        Body::Gift(body) => {
            let old = late(g, p.id);
            entry(m, aux(old), kid(old, 0), load::root(&made, *body), none())
        }
        Body::NoGift => {
            let old = late(g, p.id);
            entry(m, aux(old), kid(old, 0), none(), none())
        }
        Body::Judge(_, _, ts) => {
            let all = mk3(
                m,
                LIST,
                0,
                load::root(&made, ts[0]),
                load::root(&made, ts[1]),
                load::root(&made, ts[ts.len() - 1]),
            );
            assert!(closed(all));
            all
        }
        Body::BindSort(_) | Body::BindOp(_, _) => none(),
        Body::BuiltIn(_) => no!(NO_FRAME),
    }
}

fn judge_entry(m: &mut M, g: &G, it: T) {
    if tag(it) != LIST {
        return;
    }
    let cx = cof::outermost(m);
    if is_none(kid(it, 1)) {
        check::is_type(m, g, cx, kid(it, 0));
    } else if is_none(kid(it, 2)) {
        check::definition(m, g, cx, kid(it, 0), kid(it, 1));
    } else {
        check::is_type(m, g, cx, kid(it, 0));
        let held = advice::cof::assume(&mut m.adv, cx, kid(it, 2));
        let opened = mk0(m, HELD, held);
        check::element(m, g, opened, kid(it, 0), kid(it, 1));
    }
}

fn judgment(m: &mut M, g: &G, kind: u8, a: T, b: T, ty: T) -> bool {
    let cx = cof::outermost(m);
    if kind == 0 {
        check::definition(m, g, cx, a, b);
        true
    } else if kind == 1 {
        check::is_type(m, g, cx, a);
        check::is_type(m, g, cx, b);
        let (x, y) = (at_levels(m, none(), a), at_levels(m, none(), b));
        knot::conv_ty(m, g, cx, x, y)
    } else {
        check::definition(m, g, cx, ty, a);
        check::definition(m, g, cx, ty, b);
        let (x, y, z) = (
            at_levels(m, none(), a),
            at_levels(m, none(), b),
            at_levels(m, none(), ty),
        );
        knot::conv(m, g, cx, z, x, y)
    }
}

/// Checks the part, unless it comes on trust. The answer is for `commit`; of a judgment it is 1 if the two sides differ.
pub fn judge(m: &mut M, g: &mut G, p: &Part, row: T) -> u64 {
    if p.trusted {
        return 0;
    }
    store::forget(&mut m.memo);
    g.draft = none();
    match &p.body {
        Body::Def(_, _, _, _) | Body::Gift(_) => judge_entry(m, g, row),
        Body::Data(_, _, _, _) => declare::data(m, g, row),
        Body::Record(_, _, _) => declare::record(m, g, row),
        Body::Judge(_, kind, _) => {
            return if judgment(m, g, *kind, kid(row, 0), kid(row, 1), kid(row, 2)) {
                0
            } else {
                1
            };
        }
        Body::BindSort(x) => return bind::sort(m, g, *x, p.id),
        Body::BindOp(x, k) => return bind::op(m, g, *x, *k, p.id),
        Body::NoGift | Body::BuiltIn(_) => {}
    }
    0
}

/// The key of what the node names, or else `nothing`.
#[inline(always)]
fn named(n: &Node, nothing: u64) -> u64 {
    match n.tag {
        1 => key(DEF, n.a),
        11 | 12 | 13 | 14 => key(DATA, n.a),
        15 => key(RECORD, n.a),
        _ => nothing,
    }
}

/// The key is among the first 64.
fn has_key(keys: &Vec<T>, k: u64) -> bool {
    let mut i = 0;
    while i < keys.len() && i < 64 {
        if aux(keys[i]) == k {
            return true;
        }
        i += 1;
    }
    false
}

/// Appends the keys of all that the nodes name, but for `own`.
fn mentions(m: &mut M, mut out: Vec<T>, nodes: &Vec<Node>, own: u64) -> Vec<T> {
    let mut i = 0;
    while i < nodes.len() {
        let k = named(&nodes[i], own);
        if k != own && !has_key(&out, k) {
            out.push(mk0(m, NAT, k));
        }
        i += 1;
    }
    out
}

/// The keys of what the part names, for `commit`.
pub fn names(m: &mut M, p: &Part) -> Vec<T> {
    let out = buffer(m);
    match p.body {
        Body::Data(_, _, _, _) => mentions(m, out, &p.nodes, key(DATA, p.id)),
        _ => mentions(m, out, &p.nodes, key(COE, 0)),
    }
}

fn sort_if_bound(m: &mut M, s: &Session, mut out: Vec<T>, x: u64) -> Vec<T> {
    let bound = stored(&s.g.pages, key(NAT, x));
    if !is_none(bound) {
        out.push(mk0(m, NAT, key(DATA, aux(bound))));
    }
    out
}

/// The keys on which a part rests: its `names`, and the sorts that are bound.
fn rests_on(m: &mut M, s: &Session, mut out: Vec<T>) -> Vec<T> {
    out = sort_if_bound(m, s, out, 0);
    out = sort_if_bound(m, s, out, 1);
    sort_if_bound(m, s, out, 2)
}

/// All that `it` names stands, and lower.
fn above_all(order: &Vec<Vec<T>>, it: T) {
    let mut i = 0;
    while i < len(it) {
        let below = stored(order, aux(kid(it, i)));
        assert!(!is_none(below) && aux(below) < aux(it));
        i += 1;
    }
}

/// The item comes to name these too, at a height that is no greater than it was.
fn lower(m: &mut M, order: &mut Vec<Vec<T>>, k: u64, height: u64, mut names: Vec<T>) {
    let old = stored(order, k);
    assert!(!is_none(old) && height <= aux(old));
    push_kids(&mut names, old, 0, len(old));
    let it = finish(m, LIST, height, names);
    above_all(order, it);
    store_row(order, k, it);
}

fn lower_all(m: &mut M, order: &mut Vec<Vec<T>>, heights: &Vec<u64>) {
    let mut i = 0;
    while i < heights.len() {
        lower(m, order, heights[i], heights[i + 1], Vec::new());
        i += 2;
    }
}

fn give(m: &mut M, s: &mut Session, p: &Part, row: T, named: Vec<T>, heights: &Vec<u64>) {
    let (old, k) = (late(&s.g, p.id), key(DEF, p.id));
    assert!(aux(old) == aux(row) && same(kid(old, 0), kid(row, 0)));
    lower_all(m, &mut s.order, heights);
    let (height, names) = (aux(stored(&s.order, k)), rests_on(m, s, named));
    lower(m, &mut s.order, k, height, names);
    store_row(&mut s.g.pages, k, row);
}

fn add(m: &mut M, s: &mut Session, k: u64, named: Vec<T>, row: T, height: u64) {
    assert!(is_none(stored(&s.g.pages, k)) && is_none(stored(&s.order, k)));
    let names = rests_on(m, s, named);
    let it = finish(m, LIST, height, names);
    above_all(&s.order, it);
    store_row(&mut s.order, k, it);
    store_row(&mut s.g.pages, k, row);
}

fn add_binding(m: &mut M, s: &mut Session, p: &Part, ext: u64, k: u64, answer: u64) {
    assert!(!p.trusted && ext < 3 && is_none(stored(&s.g.pages, k)));
    store_row(&mut s.g.pages, k, mk0(m, NAT, answer));
}

/// The part stands. `heights` is advice: that of a new item, or for a gift key, height, key, height… of what has to sink below it.
pub fn commit(
    m: &mut M,
    s: &mut Session,
    p: &Part,
    row: T,
    answer: u64,
    named: Vec<T>,
    heights: &Vec<u64>,
) {
    match &p.body {
        Body::Def(_, _, _, _) => add(m, s, key(DEF, p.id), named, row, heights[0]),
        Body::Data(_, _, _, _) => add(m, s, key(DATA, p.id), named, row, heights[0]),
        Body::Record(_, _, _) => add(m, s, key(RECORD, p.id), named, row, heights[0]),
        Body::Gift(_) | Body::NoGift => give(m, s, p, row, named, heights),
        Body::BindSort(x) => add_binding(m, s, p, *x, key(NAT, *x), answer),
        Body::BindOp(x, _) => add_binding(m, s, p, *x, key(APP, p.id), answer),
        Body::Judge(_, _, _) | Body::BuiltIn(_) => panic!(),
    }
}

/// Returns only if the row is an entry with a body, `whole` unpacks to it, and `ty` to its type.
/// The answer is the entry without its body, made by the lasting machine `m`.
pub fn packs(h: &mut store::Heap, m: &mut M, row: T, ty: &Packed, whole: &Packed) -> T {
    assert!(tag(row) == LIST && !is_none(kid(row, 1)));
    assert!(same(unpack(h, ty), kid(row, 0)));
    assert!(same(unpack(h, whole), row));
    let a = unpack(&mut m.h, ty);
    mk1(m, LIST, aux(row), a)
}

/// In place of `commit`, with the answer of `packs`: the definition or gift stands, with its entry on the shelf.
pub fn shelve(
    m: &mut M,
    s: &mut Session,
    p: &Part,
    head: T,
    whole: Packed,
    named: Vec<T>,
    heights: &Vec<u64>,
) {
    match p.body {
        Body::Def(_, _, _, _) | Body::Gift(_) => {}
        _ => panic!(),
    }
    s.shelf.push(Shelved {
        id: p.id,
        row: whole,
    });
    let place = mk0(m, STAR, s.shelf.len() as u64);
    let stub = mk3(m, LIST, aux(head), kid(head, 0), none(), place);
    commit(m, s, p, stub, 0, named, heights);
}

/// The key and the entry of a copy from a place of the shelf that was not empty, made by the lasting machine `m`.
pub fn unpacked(m: &mut M, it: &Shelved) -> (u64, T) {
    assert!(it.row.code.len() != 0);
    (key(DEF, it.id), unpack(&mut m.h, &it.row))
}

/// Puts the answer of `unpacked` in the table, and empties the place from which the copy came.
pub fn unshelve(s: &mut Session, place: usize, k: u64, row: T) {
    store_row(&mut s.g.pages, k, row);
    s.shelf[place] = Shelved {
        id: 0,
        row: Packed {
            given: Vec::new(),
            code: Vec::new(),
        },
    };
}
