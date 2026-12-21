// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stream of one term (`docs/export-format.md`, sections 1 and 2): the bytes that
//! `antt_text::digest::hash_term` feeds to SHA-256, less the closing byte. Written from that
//! description and not from that module's encoder, which is private and writes into the hash.
//! `tests/digests.rs` holds it to that module's digests.

use antt_terms::level::Level;
use antt_terms::syntax::{LevelArgs, Name, Terms, Tm, TmId};
use antt_text::digest::RefNames;
use std::collections::HashMap;

/// Closes one root's stream inside a message.
pub const END: u8 = 255;

/// The primitives: fixed width, little-endian; what varies in length has a `u64` length before it.
pub trait Bytes {
    fn u8(&mut self, x: u8);
    fn u32(&mut self, x: u32);
    fn u64(&mut self, x: u64);
    fn bytes(&mut self, b: &[u8]);
    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
    /// How many of something follow.
    fn count(&mut self, n: usize) {
        self.u32(
            u32::try_from(n).expect("fewer than 2³²: the kernel's ids and runs are 32 bits wide"),
        );
    }
    fn level(&mut self, l: &Level) {
        let (constant, params) = l.summands();
        self.u64(constant);
        self.count(params.len());
        for (p, n) in params {
            self.u32(p.0);
            self.u64(*n);
        }
    }
    /// A record that binds a variable of this name comes next. No stream holds the name.
    fn binder(&mut self, _name: Name) {}
}

impl Bytes for Vec<u8> {
    fn u8(&mut self, x: u8) {
        self.push(x);
    }
    fn u32(&mut self, x: u32) {
        self.extend_from_slice(&x.to_le_bytes());
    }
    fn u64(&mut self, x: u64) {
        self.extend_from_slice(&x.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u64(b.len() as u64);
        self.extend_from_slice(b);
    }
}

fn levels(ts: &Terms, ls: LevelArgs, out: &mut impl Bytes) {
    out.count(ls.len());
    for k in 0..ls.len() {
        ts.with_level(ts.level_arg_id(ls, k), |l| out.level(l));
    }
}

/// What is still to be written: a node's stream, or a name that stands between or after streams.
enum Todo {
    Node(TmId),
    Name(Name),
}

/// Append the stream of the term at `root`, and [`END`]. A node that is the same tree as one written before under this root is
/// written as tag 0 and that one's ordinal.
pub fn root(ts: &Terms, names: &dyn RefNames, root: TmId, out: &mut impl Bytes) {
    let trees = trees_under(ts, names, root);
    let mut met: HashMap<usize, u32> = HashMap::new();
    // (a list of what is left and no recursion: a term is as deep as its source nests)
    let mut todo = vec![Todo::Node(root)];
    while let Some(next) = todo.pop() {
        let t = match next {
            Todo::Name(f) => {
                out.str(&ts.name_str(f));
                continue;
            }
            Todo::Node(t) => t,
        };
        if let Some(&ordinal) = met.get(&trees[&t]) {
            out.u8(0);
            out.u32(ordinal);
            continue;
        }
        let ordinal = u32::try_from(met.len()).expect("fewer than 2³² nodes");
        met.insert(trees[&t], ordinal);
        if let Tm::Let(x, ..)
        | Tm::Pi(x, ..)
        | Tm::Lam(x, _)
        | Tm::Bind(x, _)
        | Tm::ILam(x, _)
        | Tm::CLam(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtLam(x, _) = ts.get(t)
        {
            out.binder(x);
        }
        record(ts, names, t, out, &mut todo);
    }
    out.u8(END);
}

/// A number for each node under `root`, the same for two nodes exactly if they are one tree.
fn trees_under(ts: &Terms, names: &dyn RefNames, root: TmId) -> HashMap<TmId, usize> {
    let (mut trees, mut records) = (HashMap::new(), HashMap::<Vec<u8>, usize>::new());
    let (mut todo, mut after) = (vec![root], Vec::new());
    while let Some(&t) = todo.last() {
        if trees.contains_key(&t) {
            todo.pop();
            continue;
        }
        // its record, with a number in the place of each child's stream, once every child has one
        let (mut bytes, before) = (Vec::new(), todo.len());
        record(ts, names, t, &mut bytes, &mut after);
        for next in after.drain(..) {
            match next {
                Todo::Node(c) => match trees.get(&c) {
                    Some(tree) => bytes.count(*tree),
                    None => todo.push(c),
                },
                Todo::Name(f) => bytes.str(&ts.name_str(f)),
            }
        }
        if todo.len() == before {
            let next = records.len();
            trees.insert(t, *records.entry(bytes).or_insert(next));
        }
    }
    trees
}

/// Append the record of `t`, and push what follows it in its stream.
fn record(ts: &Terms, names: &dyn RefNames, t: TmId, out: &mut impl Bytes, todo: &mut Vec<Todo>) {
    // pushed last first, so that they are written first first
    let mut then = |kids: &[TmId]| todo.extend(kids.iter().rev().map(|&k| Todo::Node(k)));
    match ts.get(t) {
        Tm::Var(i) => {
            out.u8(1);
            out.u32(i.0);
        }
        Tm::Def(d, ls) => {
            out.u8(2);
            out.str(&names.def_name(d));
            levels(ts, ls, out);
        }
        Tm::Let(_, a, d, u) => {
            out.u8(3);
            then(&[a, d, u]);
        }
        Tm::The(a, u) => {
            out.u8(4);
            then(&[a, u]);
        }
        Tm::Type(l) => {
            out.u8(5);
            ts.with_level(l, |l| out.level(l));
        }
        Tm::Pi(_, a, b) => {
            out.u8(6);
            then(&[a, b]);
        }
        Tm::Lam(_, b) => {
            out.u8(7);
            then(&[b]);
        }
        Tm::App(f, u) => {
            out.u8(8);
            then(&[f, u]);
        }
        form @ (Tm::RecTy(fs) | Tm::Rec(fs)) => {
            out.u8(if matches!(form, Tm::RecTy(_)) { 9 } else { 10 });
            out.count(fs.len());
            for k in (0..fs.len()).rev() {
                let (f, a) = ts.field(fs, k);
                todo.extend([Todo::Node(a), Todo::Name(f)]);
            }
        }
        Tm::Proj(u, f) => {
            out.u8(11);
            todo.extend([Todo::Name(f), Todo::Node(u)]);
        }
        Tm::Meta(m) => {
            out.u8(12);
            out.u32(m.0);
        }
        form @ (Tm::DataTy(s, ls) | Tm::Elim(s, ls)) => {
            out.u8(if matches!(form, Tm::DataTy(..)) {
                13
            } else {
                14
            });
            out.str(&names.sort_name(s));
            levels(ts, ls, out);
        }
        Tm::Con(c, args) => {
            out.u8(15);
            let (sort, con) = names.con_key(c);
            out.str(&sort);
            out.str(&con);
            out.count(args.len());
            then(&ts.arg_vec(args));
        }
        Tm::RecordTy(r, ls) => {
            out.u8(16);
            out.str(&names.record_name(r));
            levels(ts, ls, out);
        }
        Tm::PathCon(c, ls) => {
            out.u8(17);
            let (sort, con) = names.con_key(c);
            out.str(&sort);
            out.str(&con);
            levels(ts, ls, out);
        }
        Tm::Lit(l) => {
            out.u8(52);
            ts.with_lit(l, |lit| {
                out.str(names.ext_name(lit.ext));
                out.bytes(&lit.bytes);
            });
        }
        Tm::CofSym(d) => {
            out.u8(53);
            out.str(&names.def_name(d));
        }
        cubical => {
            out.u8(cubical_tag(&cubical));
            let kids = ts.children(t);
            out.count(kids.len());
            then(&kids);
        }
    }
}

/// The tag of a cubical form: after it come the number of its direct children and their streams.
fn cubical_tag(t: &Tm) -> u8 {
    match t {
        Tm::IType => 20,
        Tm::I0 => 21,
        Tm::I1 => 22,
        Tm::CofType => 23,
        Tm::CofEq(..) => 24,
        Tm::CofAnd(..) => 25,
        Tm::CofOr(..) => 26,
        Tm::CofTop => 27,
        Tm::CofBot => 28,
        Tm::PrfType(_) => 29,
        Tm::Prf => 30,
        Tm::Bind(..) => 31,
        Tm::ILam(..) => 32,
        Tm::CLam(..) => 33,
        Tm::LamP(..) => 34,
        Tm::Ext(..) => 35,
        Tm::ExtLam(..) => 36,
        Tm::ExtApp(..) => 37,
        Tm::SubTy(..) => 38,
        Tm::InS(_) => 39,
        Tm::OutS(..) => 40,
        Tm::Sys(_) => 41,
        Tm::Coe(..) => 42,
        Tm::HCom(_) => 43,
        Tm::V(..) => 44,
        Tm::VIn(..) => 45,
        Tm::VProj(..) => 46,
        Tm::Box(_) => 47,
        Tm::Cap(_) => 48,
        Tm::FCoe(..) => 49,
        Tm::TCoe(_) => 50,
        Tm::ExtBody(..) => 51,
        Tm::Spec(_) => 54,
        plain => unreachable!("{plain:?} has a record of its own"),
    }
}
