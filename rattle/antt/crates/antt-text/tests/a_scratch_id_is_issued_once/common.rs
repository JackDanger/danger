// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the three parts share: how a refusal is caught and judged, and how terms are built and
//! read.

use antt_terms::Globals;
use antt_terms::data::ConSig;
use antt_terms::level::Level;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::Limits;
use antt_terms::syntax::{
    ArenaCapacity, Args, ConRef, DataId, DefId, Fields, LevelArgs, LevelId, Lit, Name, RecordId,
    ScratchRegion, SortRef, Terms, Tm, TmId,
};
use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap};
use std::fmt::{Debug, Write};
use std::hash::{Hash, Hasher};
use std::panic::{AssertUnwindSafe, catch_unwind};

// ------------------------------------------------------------------------------------ refusals

thread_local! {
    /// Whether this thread is inside a call that a test expects to panic.
    static A_REFUSAL_IS_EXPECTED: Cell<bool> = const { Cell::new(false) };
}

/// Keeps the panics these tests provoke on purpose out of the output (the walks provoke millions)
/// and leaves the report of every other panic as it is.
pub(crate) fn report_only_unexpected_panics() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| {
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            if !A_REFUSAL_IS_EXPECTED.get() {
                report(info);
            }
        }));
    });
}

/// What `call` returned, or what it panicked with.
pub(crate) fn outcome<R>(call: impl FnOnce() -> R) -> Result<R, Box<dyn Any + Send>> {
    report_only_unexpected_panics();
    let before = A_REFUSAL_IS_EXPECTED.replace(true);
    let outcome = catch_unwind(AssertUnwindSafe(call));
    A_REFUSAL_IS_EXPECTED.set(before);
    outcome
}

/// The message of a panic.
pub(crate) fn words(payload: &(dyn Any + Send)) -> String {
    (payload.downcast_ref::<String>().cloned())
        .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
}

/// Whether `said` is one of the term arena's own refusals of a handle that names nothing where it
/// was shown. One of Rust's own panics (an index out of bounds, a `RefCell` borrowed twice) is not.
/// Nor is a message that calls the caller's mistake a kernel bug.
pub(crate) fn says_the_handle_names_nothing(said: &str) -> bool {
    let phrases = [
        "SCRATCH handle",
        "scratch handle",
        "names nothing",
        "this arena sees",
        "not an OLDER term",
        "arena has not issued",
    ];
    phrases.iter().any(|p| said.contains(p)) && !said.contains("KERNEL BUG")
}

/// `call` must be refused in the arena's words, which come back. It fails the test if the call
/// returns, which is what a handle that silently names something else makes it do.
#[track_caller]
pub(crate) fn refused<R: Debug>(what: &str, call: impl FnOnce() -> R) -> String {
    match outcome(call) {
        Ok(answer) => panic!("{what}: this was not refused. It answered {answer:?}"),
        Err(payload) => {
            let said = words(&*payload);
            assert!(
                says_the_handle_names_nothing(&said),
                "{what}: refused, but not in words about the handle: {said}"
            );
            said
        }
    }
}

/// [`refused`], in words that contain `phrase`.
#[track_caller]
pub(crate) fn refused_saying<R: Debug>(phrase: &str, what: &str, call: impl FnOnce() -> R) {
    let said = refused(what, call);
    assert!(said.contains(phrase), "{what}: {said}");
}

/// [`refused`], for a READ of a scratch handle or a door given one: the words name the kind of
/// handle.
#[track_caller]
pub(crate) fn refused_as_scratch<R: Debug>(what: &str, call: impl FnOnce() -> R) {
    refused_saying("SCRATCH handle", what, call);
}

/// For a call whose answer is not the point.
pub(crate) fn ignore<T>(_: T) {}

// ------------------------------------------------------------------------------------ building

pub(crate) fn small_arena() -> Terms {
    Terms::with_capacity(ArenaCapacity {
        nodes: 1 << 18,
        runs: 1 << 18,
        interned: 1 << 10,
    })
    .expect("a small arena is reserved")
}

pub(crate) fn session() -> Globals {
    crate::judged::judged(Globals::with_limits(
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
            nodes: 1 << 20,
            runs: 1 << 20,
            interned: 1 << 10,
        }),
    ))
}

pub(crate) fn constant(ts: &Terms, n: u32) -> LevelId {
    ts.level(Level::constant(n))
}

/// `Type n`.
pub(crate) fn universe(ts: &Terms, n: u32) -> TmId {
    ts.add(Tm::Type(constant(ts, n)))
}

pub(crate) const SOME_CON: ConRef = ConRef {
    data: DataId(0),
    con: 0,
};
pub(crate) const SOME_SORT: SortRef = SortRef {
    data: DataId(0),
    sort: 0,
};

/// A form of node that names terms directly: its name, how many it names, and the node.
pub(crate) type Direct = (&'static str, usize, fn(Name, &[TmId]) -> Tm);
pub(crate) const DIRECT: &[Direct] = &[
    ("Let", 3, |x, k| Tm::Let(x, k[0], k[1], k[2])),
    ("The", 2, |_, k| Tm::The(k[0], k[1])),
    ("Pi", 2, |x, k| Tm::Pi(x, k[0], k[1])),
    ("Lam", 1, |x, k| Tm::Lam(x, k[0])),
    ("App", 2, |_, k| Tm::App(k[0], k[1])),
    ("Proj", 1, |x, k| Tm::Proj(k[0], x)),
    ("CofEq", 2, |_, k| Tm::CofEq(k[0], k[1])),
    ("CofAnd", 2, |_, k| Tm::CofAnd(k[0], k[1])),
    ("CofOr", 2, |_, k| Tm::CofOr(k[0], k[1])),
    ("PrfType", 1, |_, k| Tm::PrfType(k[0])),
    ("Bind", 1, |x, k| Tm::Bind(x, k[0])),
    ("ILam", 1, |x, k| Tm::ILam(x, k[0])),
    ("CLam", 1, |x, k| Tm::CLam(x, k[0])),
    ("LamP", 2, |_, k| Tm::LamP(k[0], k[1])),
    ("Ext", 1, |x, k| Tm::Ext(x, k[0])),
    ("ExtBody", 2, |_, k| Tm::ExtBody(k[0], k[1])),
    ("ExtLam", 1, |x, k| Tm::ExtLam(x, k[0])),
    ("SubTy", 3, |_, k| Tm::SubTy(k[0], k[1], k[2])),
    ("InS", 1, |_, k| Tm::InS(k[0])),
    ("OutS", 1, |_, k| Tm::OutS(k[0])),
    ("Coe", 4, |_, k| Tm::Coe(k[0], k[1], k[2], k[3])),
    ("FCoe", 4, |_, k| Tm::FCoe(k[0], k[1], k[2], k[3])),
    ("V", 4, |_, k| Tm::V(k[0], k[1], k[2], k[3])),
];

/// A form of node over a run of arguments: its name, a length the form accepts, and the node.
pub(crate) type OverArgs = (&'static str, usize, fn(Args) -> Tm);
pub(crate) const OVER_ARGS: &[OverArgs] = &[
    ("Con", 2, |r| Tm::Con(SOME_CON, r)),
    ("ExtApp", 2, Tm::ExtApp),
    ("Sys", 2, Tm::Sys),
    ("TCoe", 4, Tm::TCoe),
    ("Spec", 1, Tm::Spec),
    ("HCom", 4, Tm::HCom),
    ("VIn", 6, Tm::VIn),
    ("VProj", 5, Tm::VProj),
    ("Box", 7, Tm::Box),
    ("Cap", 4, Tm::Cap),
];

/// The forms over a run of fields, and those over a run of level arguments.
pub(crate) type Over<Run> = (&'static str, fn(Run) -> Tm);
pub(crate) const OVER_FIELDS: &[Over<Fields>] = &[("RecTy", Tm::RecTy), ("Rec", Tm::Rec)];
pub(crate) const OVER_LEVELS: &[Over<LevelArgs>] = &[
    ("Def", |r| Tm::Def(DefId(0), r)),
    ("DataTy", |r| Tm::DataTy(SOME_SORT, r)),
    ("Elim", |r| Tm::Elim(SOME_SORT, r)),
    ("PathCon", |r| Tm::PathCon(SOME_CON, r)),
    ("RecordTy", |r| Tm::RecordTy(RecordId(0), r)),
];

/// Which of the tables above a form is listed in. The match has no catch-all arm, so a form added
/// to `Tm` stops this file compiling until somebody has placed it here. Add it to its table too: a
/// form that is missing from its table is simply not tested. If it names a name, a level or an
/// item, add it to [`describe`] and [`meaning`] as well, whose matches end in a catch-all arm.
pub(crate) fn table_of(t: Tm) -> &'static str {
    match t {
        Tm::Var(_)
        | Tm::Meta(_)
        | Tm::Type(_)
        | Tm::Lit(_)
        | Tm::IType
        | Tm::I0
        | Tm::I1
        | Tm::CofType
        | Tm::CofTop
        | Tm::CofBot
        | Tm::CofSym(_)
        | Tm::Prf => "names no term and no run",
        Tm::Let(..)
        | Tm::The(..)
        | Tm::Pi(..)
        | Tm::Lam(..)
        | Tm::App(..)
        | Tm::Proj(..)
        | Tm::CofEq(..)
        | Tm::CofAnd(..)
        | Tm::CofOr(..)
        | Tm::PrfType(_)
        | Tm::Bind(..)
        | Tm::ILam(..)
        | Tm::CLam(..)
        | Tm::LamP(..)
        | Tm::Ext(..)
        | Tm::ExtBody(..)
        | Tm::ExtLam(..)
        | Tm::SubTy(..)
        | Tm::InS(_)
        | Tm::OutS(..)
        | Tm::Coe(..)
        | Tm::FCoe(..)
        | Tm::V(..) => "DIRECT",
        Tm::Con(..)
        | Tm::ExtApp(_)
        | Tm::Sys(_)
        | Tm::TCoe(_)
        | Tm::Spec(_)
        | Tm::HCom(_)
        | Tm::VIn(_)
        | Tm::VProj(_)
        | Tm::Box(_)
        | Tm::Cap(_) => "OVER_ARGS",
        Tm::RecTy(_) | Tm::Rec(_) => "OVER_FIELDS",
        Tm::Def(..) | Tm::DataTy(..) | Tm::Elim(..) | Tm::PathCon(..) | Tm::RecordTy(..) => {
            "OVER_LEVELS"
        }
    }
}

/// Writes what `node` says for itself as `ts` reads it, apart from the terms it names, and nothing
/// of how anything is numbered: its form, names as strings, levels and literals as values, items by
/// id.
pub(crate) fn describe(ts: &Terms, node: Tm, out: &mut String) {
    let form = format!("{node:?}");
    out.push_str(form.split('(').next().expect("a form's name"));
    let levels =
        |ls: LevelArgs| -> Vec<Level> { (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect() };
    let _ = match node {
        Tm::Var(i) => write!(out, " {}", i.0),
        Tm::Meta(m) => write!(out, " {}", m.0),
        Tm::Type(l) => write!(out, " {:?}", ts.get_level(l)),
        Tm::Lit(l) => write!(out, " {:?}", ts.get_lit(l)),
        Tm::Def(d, ls) => write!(out, " {} {:?}", d.0, levels(ls)),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => write!(out, " {s:?} {:?}", levels(ls)),
        Tm::PathCon(c, ls) => write!(out, " {c:?} {:?}", levels(ls)),
        Tm::RecordTy(r, ls) => write!(out, " {} {:?}", r.0, levels(ls)),
        Tm::Con(c, _) => write!(out, " {c:?}"),
        Tm::Let(x, ..)
        | Tm::Pi(x, ..)
        | Tm::Lam(x, _)
        | Tm::Proj(_, x)
        | Tm::Bind(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtLam(x, _)
        | Tm::ILam(x, _)
        | Tm::CLam(x, _) => write!(out, " {}", ts.name_str(x)),
        Tm::RecTy(fs) | Tm::Rec(fs) => {
            let names: Vec<_> = (0..fs.len())
                .map(|i| ts.name_str(ts.field(fs, i).0))
                .collect();
            write!(out, " {names:?}")
        }
        _ => Ok(()),
    };
}

/// What the terms under `roots` say, in full. A node met a second time is written as a reference to
/// its first visit, so that two renderings are equal only if the terms also share their subterms in
/// the same way.
pub(crate) fn rendering(ts: &Terms, roots: &[TmId]) -> String {
    fn go(ts: &Terms, t: TmId, seen: &mut HashMap<TmId, usize>, out: &mut String) {
        if let Some(first) = seen.get(&t) {
            let _ = write!(out, "^{first}");
            return;
        }
        seen.insert(t, seen.len());
        describe(ts, ts.get(t), out);
        out.push('(');
        for child in ts.children(t) {
            go(ts, child, seen, out);
            out.push(',');
        }
        out.push(')');
    }
    let (mut seen, mut out) = (HashMap::new(), String::new());
    for &root in roots {
        go(ts, root, &mut seen, &mut out);
        out.push(';');
    }
    out
}

/// A number for what the term under `t` says: the same for two terms that say the same, whatever
/// they share. It hashes what [`describe`] writes, without writing it: the walks ask for millions
/// of these. `known` holds the numbers of the terms met, so that a shared one is read once.
pub(crate) fn meaning(ts: &Terms, t: TmId, known: &mut HashMap<TmId, u64>) -> u64 {
    if let Some(&number) = known.get(&t) {
        return number;
    }
    let node = ts.get(t);
    let h = &mut std::hash::DefaultHasher::new();
    std::mem::discriminant(&node).hash(h);
    let levels = |ls: LevelArgs, h: &mut std::hash::DefaultHasher| {
        (0..ls.len()).for_each(|i| ts.level_arg(ls, i).hash(h));
    };
    match node {
        Tm::Var(i) => i.0.hash(h),
        Tm::Meta(m) => m.0.hash(h),
        Tm::Type(l) => ts.get_level(l).hash(h),
        Tm::Lit(l) => ts.get_lit(l).hash(h),
        Tm::Def(d, ls) => (d.hash(h), levels(ls, h)).1,
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => (s.hash(h), levels(ls, h)).1,
        Tm::PathCon(c, ls) => (c.hash(h), levels(ls, h)).1,
        Tm::RecordTy(r, ls) => (r.hash(h), levels(ls, h)).1,
        Tm::Con(c, _) => c.hash(h),
        Tm::Let(x, ..)
        | Tm::Pi(x, ..)
        | Tm::Lam(x, _)
        | Tm::Proj(_, x)
        | Tm::Bind(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtLam(x, _)
        | Tm::ILam(x, _)
        | Tm::CLam(x, _) => ts.name_str(x).hash(h),
        Tm::RecTy(fs) | Tm::Rec(fs) => {
            (0..fs.len()).for_each(|i| ts.name_str(ts.field(fs, i).0).hash(h));
        }
        _ => {}
    }
    for child in ts.children(t) {
        meaning(ts, child, known).hash(h);
    }
    let number = h.finish();
    known.insert(t, number);
    number
}

#[derive(Debug)]
pub(crate) struct LiteralsForTheseTests;
impl NativeExtension for LiteralsForTheseTests {
    fn name(&self) -> &'static str {
        "literals-for-these-tests"
    }
    fn summary(&self) -> &'static str {
        "gives these tests an extension to make a literal of; it is never enabled"
    }
}
pub(crate) static LITERALS: LiteralsForTheseTests = LiteralsForTheseTests;
pub(crate) static EXTENSIONS: [ExtensionRef; 1] = [&LITERALS];

/// A literal with the payload `bytes`. (The arena interns a literal without asking what it means.)
pub(crate) fn literal(bytes: &[u8]) -> Lit {
    let ext: ExtIx = (NativeRegistry::new(&EXTENSIONS).get(LITERALS.name()))
        .expect("the extension is registered")
        .0;
    Lit {
        ext,
        bytes: bytes.into(),
    }
}

/// A constructor with no fields, for a test to fill in.
pub(crate) fn constructor(name: &str) -> ConSig {
    ConSig {
        name: name.into(),
        fields: vec![],
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    }
}

/// Whether `t` is a scratch handle.
pub(crate) fn is_scratch(t: TmId) -> bool {
    t.index() >= antt_terms::syntax::SCRATCH
}

/// How a caller keeps part of what it built in `region`, through the public API alone. It seals the
/// region and adds a copy of every term of it that `held`'s handles reach: oldest first, which is
/// children first; a term or a run that is reached twice is copied once. It rewrites `held` and ends
/// the guard, and the rest goes with the region. Returns each term that was copied with its copy,
/// oldest first.
///
/// # Panics
/// In the arena's own words, before anything is sealed or copied, if a scratch handle that is given
/// or reached is not of the region. The guard ends all the same.
pub(crate) fn keep(ts: &Terms, region: ScratchRegion<'_>, held: &mut [TmId]) -> Vec<(TmId, TmId)> {
    // what is reached, by its place among the terms written in the region
    let (mut reached, mut stack) = (BTreeMap::new(), held.to_vec());
    while let Some(t) = stack.pop() {
        // (the arena says of a scratch handle that has no place there what is wrong with it)
        let place = |t| (ts.written_index(t)).unwrap_or_else(|| panic!("{:?}", ts.get(t)));
        if is_scratch(t) && reached.insert(place(t), t).is_none() {
            stack.extend(ts.children(t));
        }
    }
    region.seal();
    let mut copies: HashMap<TmId, TmId> = HashMap::new();
    let (mut arg_runs, mut field_runs, mut level_runs) =
        (HashMap::new(), HashMap::new(), HashMap::new());
    for &old in reached.values() {
        let tm = |t: TmId| if is_scratch(t) { copies[&t] } else { t };
        let mut a = |r: Args| match r.is_scratch() {
            true => *(arg_runs.entry(r))
                .or_insert_with(|| ts.args(&ts.arg_vec(r).into_iter().map(tm).collect::<Vec<_>>())),
            false => r,
        };
        let mut fs = |r: Fields| match r.is_scratch() {
            true => *field_runs.entry(r).or_insert_with(|| {
                let fields = (0..r.len()).map(|i| ts.field(r, i));
                ts.fields(&fields.map(|(x, t)| (x, tm(t))).collect::<Vec<_>>())
            }),
            false => r,
        };
        let mut ls = |r: LevelArgs| match r.is_scratch() {
            true => *level_runs.entry(r).or_insert_with(|| {
                ts.level_args(
                    &(0..r.len())
                        .map(|i| ts.level_arg_id(r, i))
                        .collect::<Vec<_>>(),
                )
            }),
            false => r,
        };
        let copy = match ts.get(old) {
            Tm::Def(d, r) => Tm::Def(d, ls(r)),
            Tm::DataTy(s, r) => Tm::DataTy(s, ls(r)),
            Tm::Elim(s, r) => Tm::Elim(s, ls(r)),
            Tm::PathCon(c, r) => Tm::PathCon(c, ls(r)),
            Tm::RecordTy(x, r) => Tm::RecordTy(x, ls(r)),
            Tm::RecTy(r) => Tm::RecTy(fs(r)),
            Tm::Rec(r) => Tm::Rec(fs(r)),
            Tm::Con(c, r) => Tm::Con(c, a(r)),
            Tm::ExtApp(r) => Tm::ExtApp(a(r)),
            Tm::Sys(r) => Tm::Sys(a(r)),
            Tm::TCoe(r) => Tm::TCoe(a(r)),
            Tm::Spec(r) => Tm::Spec(a(r)),
            Tm::HCom(r) => Tm::HCom(a(r)),
            Tm::VIn(r) => Tm::VIn(a(r)),
            Tm::VProj(r) => Tm::VProj(a(r)),
            Tm::Box(r) => Tm::Box(a(r)),
            Tm::Cap(r) => Tm::Cap(a(r)),
            Tm::Let(x, t, u, v) => Tm::Let(x, tm(t), tm(u), tm(v)),
            Tm::The(t, u) => Tm::The(tm(t), tm(u)),
            Tm::Pi(x, t, u) => Tm::Pi(x, tm(t), tm(u)),
            Tm::Lam(x, t) => Tm::Lam(x, tm(t)),
            Tm::App(t, u) => Tm::App(tm(t), tm(u)),
            Tm::Proj(t, f) => Tm::Proj(tm(t), f),
            Tm::CofEq(t, u) => Tm::CofEq(tm(t), tm(u)),
            Tm::CofAnd(t, u) => Tm::CofAnd(tm(t), tm(u)),
            Tm::CofOr(t, u) => Tm::CofOr(tm(t), tm(u)),
            Tm::LamP(t, u) => Tm::LamP(tm(t), tm(u)),
            Tm::PrfType(t) => Tm::PrfType(tm(t)),
            Tm::InS(t) => Tm::InS(tm(t)),
            Tm::Bind(x, t) => Tm::Bind(x, tm(t)),
            Tm::Ext(x, t) => Tm::Ext(x, tm(t)),
            Tm::ExtLam(x, t) => Tm::ExtLam(x, tm(t)),
            Tm::ILam(x, t) => Tm::ILam(x, tm(t)),
            Tm::CLam(x, t) => Tm::CLam(x, tm(t)),
            Tm::ExtBody(t, u) => Tm::ExtBody(tm(t), tm(u)),
            Tm::SubTy(t, u, v) => Tm::SubTy(tm(t), tm(u), tm(v)),
            Tm::OutS(t) => Tm::OutS(tm(t)),
            Tm::Coe(t, u, v, w) => Tm::Coe(tm(t), tm(u), tm(v), tm(w)),
            Tm::FCoe(t, u, v, w) => Tm::FCoe(tm(t), tm(u), tm(v), tm(w)),
            Tm::V(t, u, v, w) => Tm::V(tm(t), tm(u), tm(v), tm(w)),
            leaf => {
                assert_eq!(table_of(leaf), "names no term and no run");
                leaf
            }
        };
        copies.insert(old, ts.add(copy));
    }
    for t in held.iter_mut().filter(|t| is_scratch(**t)) {
        *t = copies[t];
    }
    reached
        .into_values()
        .map(|old| (old, copies[&old]))
        .collect()
}
