// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Programs with one function that grows with a count.

const LOOP: &str = "let mut k = 0; while k < v.len() { t ^= v[k] as u64; k += 1; }";

fn program(body: &str) -> String {
    format!(
        "#![dialect(Rust)]
#[inline(never)] fn g(k: u64) -> u64 {{ k.rotate_left(3) }}
#[inline(never)] fn f(x: u64, v: &[u32]) -> u64 {{ let mut t = x; {body} t }}
fn main() -> u8 {{ f(g(1), &[1, 2, 3]) as u8 }}"
    )
}

fn each(count: usize, line: impl Drop + Fn(usize) -> String) -> String {
    let mut text = String::new();
    for i in 0..count {
        text.push_str(&line(i));
    }
    text
}

fn tests(count: usize) -> String {
    each(count, |i| format!("if t == {i} {{ t = g(t); }}"))
}

pub fn branches(count: usize) -> String {
    program(&tests(count))
}

pub fn branches_and_loop(count: usize) -> String {
    program(&format!("{}{LOOP}", tests(count)))
}

pub fn indexes(count: usize) -> String {
    program(&each(count, |i| format!("t = v[t as usize ^ {i}] as u64;")))
}

pub fn live_values(count: usize) -> String {
    let made = each(count, |i| format!("let a{i} = g({i});"));
    let read = each(count, |i| format!("t ^= a{i};"));
    program(&format!("{made}{}{read}", tests(count)))
}

/// Each test is inside the one before, and sets a variable of its own.
pub fn nested_merges(count: usize) -> String {
    let made = each(count, |i| format!("let mut a{i} = 0;"));
    let opened = each(count, |i| format!("if g(t) != {i} {{ a{i} = g({i});"));
    let closed = each(count, |i| format!("}} t ^= g({i});"));
    let read = each(count, |i| format!("t ^= a{i};"));
    program(&format!("{made}{opened}{closed}{read}"))
}

pub fn loops(count: usize) -> String {
    program(&each(count, |i| format!("if g(t) == {i} {{ {LOOP} }}")))
}

pub fn arms(count: usize) -> String {
    let arms = each(count, |i| format!("{} => g({i}),", i * 10));
    program(&format!("t = match t {{ {arms} _ => 0 }};"))
}

/// Each enum has the one before in both of its variants.
pub fn nested_enums(count: usize) -> String {
    let types = each(count, |i| format!("enum T{} {{ A(T{i}), B(T{i}) }}", i + 1));
    let made = each(count, |i| {
        let next = i + 1;
        format!("let v{next} = if g(t) == {i} {{ T{next}::A(v{i}) }} else {{ T{next}::B(v{i}) }};")
    });
    let opened = each(count, |i| {
        let (outer, inner) = (count - i, count - i - 1);
        format!("let v{inner} = match v{outer} {{ T{outer}::A(it) => it, T{outer}::B(it) => {{ t ^= 1; it }} }};")
    });
    format!("{}\ntype T0 = u64; {types}", program(&format!("let v0 = t; {made}{opened} t ^= v0;")))
}

/// The values of an enum with so many variants are built and matched.
pub fn variants(count: usize) -> String {
    let names = each(count, |i| format!("V{i},"));
    let uses = each(200, |i| {
        format!("let e = if g(t) == {i} {{ E::A(t) }} else if t == 3 {{ E::V{i} }} else {{ E::B(t ^ {i}) }};
t ^= match e {{ E::A(a) => a, E::B(b) => b ^ 1, _ => 7 }};")
    });
    format!("{}\nenum E {{ {names} A(u64), B(u64) }}", program(&uses))
}

/// Each instance lies behind a `dyn`. A function names a hundred of them.
pub fn exposed(count: usize) -> String {
    let groups = each(count / 100, |k| {
        let uses = each(100, |i| format!("^ h(&W::<{}>)", k * 100 + i));
        format!("#[inline(never)] fn a{k}(t: u64) -> u64 {{ t {uses} }}")
    });
    let calls = each(count / 100, |k| format!("t = a{k}(t);"));
    format!(
        "{}\ntrait T {{ fn v(&self) -> u64; }} struct W<const I: u64>;
impl<const I: u64> T for W<I> {{ fn v(&self) -> u64 {{ I }} }}
#[inline(never)] fn h(it: &dyn T) -> u64 {{ it.v() }} {groups}",
        program(&calls)
    )
}
