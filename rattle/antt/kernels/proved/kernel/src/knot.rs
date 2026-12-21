// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls that close a circle. Each is the function that it names, after a look at the stack; the translation to Lean ties them.
use crate::prelude::*;
use crate::scope::Scope;

macro_rules! knot {
    ($($name:ident = $md:ident::$f:ident($($a:ident: $t:ty),*) $(-> $r:ty)?;)*) => {$(
        #[inline]
        pub fn $name(m: &mut M, $($a: $t),*) $(-> $r)? {
            crate::advice::stack(&m.adv);
            crate::$md::$f(m, $($a),*)
        }
    )*};
}

knot! {
    env_value = env::value(e: &Env, t: T) -> T;

    subst = open_text::subst(lv: T, t: T, s: T) -> T;
    avoids = shape::avoids(id: T, t: T);
    read_boundary = shape::read_boundary(d: T, lv: T, c: usize, under: usize, t: T, length: usize, tubes: bool) -> T;
    read = derive::read(o: crate::derive::Own, w: crate::derive::Reading, b: T) -> (T, T);

    holds = cof::holds(cx: T, phi: T) -> bool;
    clauses = cof::clauses(cx: T, phi: T) -> T;

    kan_ground = kan::ground(g: &G, cx: T, v: T) -> T;
    kan_stays = kan::stays(g: &G, cx: T, ty: T, t: T) -> bool;
    abstracted = line::abstracted(z: u64, k: usize, v: T) -> T;

    type_of = type_of::type_of(g: &G, cx: T, v: T) -> T;

    opened = eval::opened(g: &G, cx: T, v: T) -> T;
    whnf = eval::whnf(g: &G, cx: T, v: T) -> T;
    eval_force = eval::force(g: &G, cx: T, eager: bool, v: T) -> T;
    eval_head = eval::head(g: &G, cx: T, eager: bool, e: &Env, t: T) -> T;
    eval_operation = eval::operation(g: &G, cx: T, strict: bool, e: &Env, t: T) -> T;
    eval_apply = eval::applied(g: &G, cx: T, f: T, s: &mut Vec<T>) -> T;
    eval_step = eval::step(g: &G, cx: T, v: T) -> T;

    shaped = rewrite::shaped(t: T) -> bool;
    rewrite = rewrite::rewrite(rules: &Vec<(T, T)>, done: &mut Vec<(T, T)>, t: T) -> T;
    text_of = rewrite::text_of(held: &Vec<T>, done: &mut Vec<(T, T)>, t: T) -> T;
    gather = rewrite::gather(held: &mut Vec<T>, t: T);
    simple = lower::simple(g: &G, cx: T, rules: &mut Vec<(T, T)>, v: T) -> T;
    block = lower::block(g: &G, cx: T, from: T, n: usize) -> T;
    execute = code::execute(g: &G, cx: T, code: T, regs: Vec<T>, s: &mut Vec<T>) -> T;

    twin_nodes = twins::nodes(p: &crate::twins::Place, q: &crate::twins::Place) -> bool;
    eq = conv::eq(g: &G, cx: T, ty: T, a: T, b: T) -> bool;
    eq_opened = conv::eq_opened(g: &G, cx: T, ty: T, a: T, b: T) -> bool;
    descend = conv::descend(g: &G, cx: T, v: T) -> T;
    spines = conv_rules::spines(g: &G, cx: T, a: T, b: T) -> bool;
    telescopes = conv_rules::telescopes(g: &G, cx: T, a: T, b: T) -> bool;
    conv = conv::conv(g: &G, cx: T, ty: T, a: T, b: T) -> bool;
    conv_ty = conv::conv_ty(g: &G, cx: T, a: T, b: T) -> bool;

    infer = check::infer(g: &G, cx: T, s: &mut Scope, t: T) -> T;
    sort_of = check::sort_of(g: &G, cx: T, s: &mut Scope, t: T) -> T;
    check = check::check(g: &G, cx: T, s: &mut Scope, t: T, ty: T);
    sides = check_cube::sides(g: &G, cx: T, s: &mut Scope, t: T, ty: T);
}
