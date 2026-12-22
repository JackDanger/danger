// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search for what fuel buys stops sooner after an earlier one. Only the longer one meets `Secret`.

use crate::{bodies_of, object_of, unloaded};
use codegen::Unit;
use driver::Session;
use files::Memory;
use mir_library::{Bodies, Visible};
use pool::Pool;
use resolve::Interface;
use std::sync::Arc;

const ONE: &str = "#[inline(never)] fn one(on: bool) -> u64 { lib::inner::<u8>(on) }";

const TWO: &str = "#[inline(never)] fn two(on: bool) -> u64 { lib::outer::<u8>(on) }";

const MAIN: &str = "fn main() -> u8 { let on = core::hint::black_box(false); (one(on) ^ two(on)) as u8 }";

pub fn report(
    core: &mut Session,
    layouts: &Arc<Unit>,
    whole: &Bodies,
    alone: &Pool,
    pools: &[Pool],
) {
    let below = vec![interface_of(core, alone)];
    let mut lib = open("lib", &library(), below, &[layouts.clone()], alone);
    let lib_layouts = lib.codegen_interface(alone).ok().expect("lib compiles");
    let all_layouts = [layouts.clone(), lib_layouts];
    let mut app = |first: &str, second: &str| {
        let below = vec![interface_of(core, alone), interface_of(&mut lib, alone)];
        let text = format!("{first} {second} {MAIN}");
        bodies_of(&mut open("app", &text, below, &all_layouts, alone), alone)
    };
    let (own, reversed) = (app(ONE, TWO), app(TWO, ONE));
    let below = [
        whole.export(Visible::Generic),
        bodies_of(&mut lib, alone).export(Visible::Generic),
    ];

    let first = object_of(&own, &below, 2, alone).1;
    println!(
        "a search cut short: as long in another order {}, the same on any number of threads {}",
        object_of(&reversed, &below, 2, alone).1.len() == first.len(),
        pools.iter().all(|pool| object_of(&own, &below, 2, pool).1 == first)
    );
}

fn interface_of(session: &mut Session, pool: &Pool) -> Interface {
    session.interface(pool).ok().expect("the crate compiles")
}

fn open(
    name: &str,
    text: &str,
    interfaces: Vec<Interface>,
    layouts: &[Arc<Unit>],
    pool: &Pool,
) -> Session {
    let (mut session, mut files) = (unloaded(name, interfaces, layouts), Memory::new());
    files.insert("src/main.rt", text.as_bytes().to_vec());
    session.load(&files, "src/main.rt", pool).ok().expect("a source file");
    session
}

/// `large` costs more than the fuel buys, and less than a search may meet.
fn library() -> String {
    let mut text = String::from("use core::hint::black_box; pub struct Secret<T>(T, u8);");
    for chain in ["a", "b"] {
        for index in 0..500 {
            let next = match index {
                499 => String::from("1"),
                _ => format!("{chain}{}::<T>(on)", index + 1),
            };
            text.push_str(&format!(
                "#[inline(never)] pub fn {chain}{index}<T>(on: bool) -> u64 {{ if on {{ {next} }} else {{ black_box({index}) }} }}"
            ));
        }
    }
    text.push_str("#[inline(never)] pub fn large<T>(mut x: u64) -> u64 {");
    for factor in 3..153 {
        text.push_str(&format!("x = black_box(x).wrapping_mul({factor});"));
    }
    text.push_str(
        "x.wrapping_add(hidden::<T>()) }
        #[inline(never)] pub fn hidden<T>() -> u64 { core::mem::size_of::<Secret<T>>() as u64 }
        #[inline(never)] pub fn inner<T>(on: bool) -> u64 {
            let x = a0::<T>(on); let y = large::<T>(x); b0::<T>(on) ^ y
        }
        #[inline(never)] pub fn outer<T>(on: bool) -> u64 { let x = b0::<T>(on); inner::<T>(on) ^ x }",
    );
    text
}
