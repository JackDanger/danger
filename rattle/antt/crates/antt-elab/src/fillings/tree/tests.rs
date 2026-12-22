// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The writers of `tree.rs` held to the items' content hashes (`antt_text::digest`), and its digests to what the module says
//! of them.

use super::*;
use crate::project::{PROJECT_FILE, Project};
use crate::session::{
    CheckOptions, Checked, Status, Verdict, check_file_with, check_library, check_path,
};
use antt_terms::StackBudget;
use antt_terms::level::LevelParam;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::syntax::{
    ConRef, DataId, DefId, Ix, LevelId, Lit, MetaId, Name, RecordId, SortRef,
};
use antt_text::digest::Hashed as _;
use antt_text::digest::hash_term;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The kernel's stream of the term at `root` and its closing byte (`docs/export-format.md`, section 2):
/// each node's record where it is first reached, its children's streams at their places in it; a tree
/// met again as tag 0 and the ordinal of its first occurrence. `forms` takes the tags written.
fn stream(source: Source<'_>, root: TmId, out: &mut Vec<u8>, forms: &mut BTreeSet<u8>) {
    enum Todo {
        Bytes(Vec<u8>),
        Node(TmId),
    }
    let mut met: Map<TreeDigest, u32> = Map::new();
    let mut trees = Walk::over(source.ts, source.names, source.rename);
    let mut record = Parts::default();
    let mut todo = vec![Todo::Node(root)];
    while let Some(next) = todo.pop() {
        let t = match next {
            Todo::Bytes(b) => {
                out.extend(b);
                continue;
            }
            Todo::Node(t) => t,
        };
        let tree = trees.term(t);
        if let Some(ordinal) = met.get(&tree) {
            out.push(0);
            out.extend(ordinal.to_le_bytes());
            continue;
        }
        met.insert(
            tree,
            u32::try_from(met.len()).expect("fewer than 2³² nodes"),
        );
        record.clear();
        source.node(t, &mut record);
        forms.insert(record.bytes[0]);
        // (pushed in reverse, so that they are popped in order)
        let from = todo.len();
        record.in_order(|part| {
            todo.push(match part {
                Part::Bytes(b) => Todo::Bytes(b.to_vec()),
                Part::Term(k) => Todo::Node(k),
            })
        });
        todo[from..].reverse();
    }
    out.push(255);
}

/// SHA-256 of the message `write` writes, with each root's stream at its place: the content hash, if
/// the message and the records are the kernel's.
fn as_the_kernel(
    source: Source<'_>,
    forms: &mut BTreeSet<u8>,
    write: impl FnOnce(&mut Parts),
) -> Digest {
    let (mut m, mut bytes) = (Parts::default(), Vec::new());
    write(&mut m);
    m.in_order(|part| match part {
        Part::Bytes(b) => bytes.extend_from_slice(b),
        Part::Term(root) => stream(source, root, &mut bytes, forms),
    });
    Sha256::digest(&bytes)
}

/// antt's own directory.
fn antt() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// (Holes allowed, so that the fixtures with holes give definitions without a body, as those with axioms do.)
fn options(stack: StackBudget) -> CheckOptions {
    CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(stack)
    }
}

/// What the session holds, if the text was read to its end and each declaration was admitted, is an axiom or has
/// holes.
fn taken_whole(checked: Checked, whose: &str) -> Globals {
    assert!(checked.stopped.is_none(), "{whose}: stopped");
    for d in &checked.decls {
        let taken = matches!(
            d.status,
            Status::Admitted | Status::Axiom | Status::HasHoles
        );
        assert!(taken, "{whose}: {} is {:?}", d.name, d.status);
    }
    checked.globals
}

/// What the session of a text alone holds.
fn session(src: &str) -> Globals {
    let src = src.to_string();
    antt_terms::with_large_stack(move |stack| {
        taken_whole(check_file_with(&src, options(stack)), &src)
    })
}

/// What one session holds of the first library of the project file in `tree`, admitted in full.
fn library(tree: &str, stack: StackBudget) -> Globals {
    let project = Project::read(&antt().join(tree).join(PROJECT_FILE)).expect("a project file");
    let checked = check_library(&project, 0, options(stack)).expect("checked");
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    assert!(
        checked.unusable.is_empty()
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
        "{tree} is not admitted in full"
    );
    checked.globals
}

/// Every `.antt` file under `dir`, sorted.
fn texts_under(dir: &Path) -> Vec<PathBuf> {
    let (mut dirs, mut files) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(d).expect("a directory") {
            let p = e.expect("an entry").path();
            match p.is_dir() {
                true => dirs.push(p),
                false if p.extension().is_some_and(|x| x == "antt") => files.push(p),
                false => {}
            }
        }
    }
    files.sort();
    files
}

/// What has been held to the content hashes.
#[derive(Default, Debug)]
struct Pinned {
    definitions: usize,
    of_them_without_a_body: usize,
    data_declarations: usize,
    constructors_with_dimensions: usize,
    record_declarations: usize,
    /// the tags of the forms in them
    forms: BTreeSet<u8>,
}

impl Pinned {
    /// Every item of `g`: each message, read as `antt_text::digest` writes it, hashes to the item's content hash.
    fn take(&mut self, whose: &str, g: &Globals) {
        let source = Source {
            ts: g.terms(),
            names: g,
            rename: &unrenamed,
        };
        let forms = &mut self.forms;
        for d in g.defs().iter().flatten() {
            let interface = as_the_kernel(source, forms, |m| def_interface(d, m));
            let id = g.lookup(&d.name).expect("held");
            assert_eq!(
                Some(interface),
                g.iface_hash(id),
                "{whose}: {}'s interface",
                d.name
            );
            let body = as_the_kernel(source, forms, |m| def_body(d, m));
            assert_eq!(Some(body), g.body_hash(id), "{whose}: {}'s body", d.name);
            self.definitions += 1;
            self.of_them_without_a_body += usize::from(d.body.is_assumed());
        }
        for d in g.datas().iter().flatten() {
            let whole = as_the_kernel(source, forms, |m| data(d, m));
            assert_eq!(
                Some(whole),
                g.data_hash(d.id),
                "{whose}: data {}",
                d.sorts[0].name
            );
            self.data_declarations += 1;
            self.constructors_with_dimensions += d.cons.iter().filter(|c| c.dims > 0).count();
        }
        for r in g.records().iter().flatten() {
            let whole = as_the_kernel(source, forms, |m| record(g.terms(), r, m));
            assert_eq!(
                Some(whole),
                g.record_hash(r.id),
                "{whose}: record {}",
                r.name
            );
            self.record_declarations += 1;
        }
    }
}

/// This fails if a byte of a node's record or of an item's message is not the kernel's.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn every_item_of_the_accept_fixtures_and_of_lib_is_written_as_the_kernel_hashes_it() {
    let (fixtures, lib) = antt_terms::with_large_stack(|stack| {
        let (mut fixtures, mut lib) = (Pinned::default(), Pinned::default());
        let texts = texts_under(&antt().join("fixtures/surface/accept"));
        assert!(texts.len() > 300, "only {} accept fixtures", texts.len());
        // (one session at a time: each reserves much address space)
        for path in &texts {
            let src = std::fs::read_to_string(path).expect("readable");
            let whose = path.display().to_string();
            let g = taken_whole(check_path(path, &src, options(stack)), &whose);
            fixtures.take(&whose, &g);
        }
        lib.take("lib", &library("lib", stack));
        (fixtures, lib)
    });
    println!("the accept fixtures (each session's prelude counted anew): {fixtures:?}");
    println!("lib: {lib:?}");
    // (so that the test cannot come to hold nothing of a kind)
    assert!(
        fixtures.definitions > 10_000
            && fixtures.of_them_without_a_body > 10
            && fixtures.data_declarations > 300
            && fixtures.constructors_with_dimensions > 30
            && fixtures.record_declarations > 30,
        "{fixtures:?}"
    );
    assert!(
        lib.definitions > 300 && lib.data_declarations > 10 && lib.record_declarations > 0,
        "{lib:?}"
    );
}

/// The same over the three ported libraries, side by side, and [`copied_both_ways`] over them.
#[test]
#[ignore = "it elaborates the ported libraries"]
fn the_ported_libraries_are_written_as_the_kernel_hashes_them_and_sharing_does_not_count() {
    let ports = ["port/cubical", "port/collections", "port/seplogic"].map(|tree| {
        std::thread::spawn(move || {
            antt_terms::with_large_stack(move |stack| {
                let (g, mut pinned) = (library(tree, stack), Pinned::default());
                pinned.take(tree, &g);
                println!("{tree}: {pinned:?}");
                (pinned.definitions, copied_both_ways(tree, &g).0)
            })
        })
    });
    for port in ports {
        let (definitions, copied) = port.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        assert!(definitions > 700 && copied > 700, "{definitions}, {copied}");
    }
}

/// Names for references to items that do not exist: by number.
struct Numbered;

impl RefNames for Numbered {
    fn def_name(&self, d: DefId) -> Arc<str> {
        format!("d{}", d.0).into()
    }
    fn sort_name(&self, s: SortRef) -> Arc<str> {
        format!("s{}.{}", s.data.0, s.sort).into()
    }
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
        (
            format!("s{}", c.data.0).into(),
            format!("c{}", c.con).into(),
        )
    }
    fn record_name(&self, r: RecordId) -> Arc<str> {
        format!("r{}", r.0).into()
    }
    fn ext_name(&self, x: ExtIx) -> &'static str {
        TOYS[x.index()].name()
    }
}

/// An extension that only has a name, for literals to belong to.
#[derive(Debug)]
struct Toy(&'static str);

impl NativeExtension for Toy {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "for these tests"
    }
}

static TOYS: [ExtensionRef; 2] = [&Toy("one"), &Toy("two")];

fn toy(name: &str) -> ExtIx {
    NativeRegistry::new(&TOYS).get(name).expect("registered").0
}

fn literal(ts: &Terms, ext: &str, bytes: &[u8]) -> Tm {
    let ext = toy(ext);
    let bytes = bytes.into();
    Tm::Lit(ts.lit(Lit { ext, bytes }).0)
}

/// The variables of indices 0 to N − 1, each a node of its own.
fn vars<const N: usize>(ts: &Terms) -> [TmId; N] {
    std::array::from_fn(|i| ts.add(Tm::Var(Ix(i as u32))))
}

/// One term of each form, its children different variables. They are not well typed, and need not be:
/// an encoder reads one node at a time. (A form added to the kernel stops [`Copier::make`] from
/// compiling: add it there, here, and to the tags that the tests below expect.)
fn one_of_each_form(ts: &Terms) -> Vec<TmId> {
    let [a, b, c, d, e, f, g] = vars(ts);
    let (x, y) = (ts.name("x"), ts.name("y"));
    let levels = [Level::constant(1), Level::param(LevelParam(0), 2)].map(|l| ts.level(l));
    let ls = ts.level_args(&levels);
    let (data, fields) = (DataId(1), ts.fields(&[(x, a), (y, b)]));
    let (sort, con) = (SortRef { data, sort: 2 }, ConRef { data, con: 2 });
    let run = |kids: &[TmId]| ts.args(kids);
    let forms = [
        Tm::Var(Ix(7)),
        Tm::Def(DefId(1), ls),
        Tm::Let(x, a, b, c),
        Tm::The(a, b),
        Tm::Type(levels[1]),
        Tm::Pi(x, a, b),
        Tm::Lam(x, a),
        Tm::App(a, b),
        Tm::RecTy(fields),
        Tm::Rec(fields),
        Tm::Proj(a, x),
        Tm::Meta(MetaId(3)),
        Tm::DataTy(sort, ls),
        Tm::Con(con, run(&[a, b])),
        literal(ts, "one", &[1, 2, 3]),
        Tm::Elim(sort, ls),
        Tm::PathCon(con, ls),
        Tm::RecordTy(RecordId(1), ls),
        Tm::IType,
        Tm::I0,
        Tm::I1,
        Tm::CofType,
        Tm::CofEq(a, b),
        Tm::CofAnd(a, b),
        Tm::CofOr(a, b),
        Tm::CofTop,
        Tm::CofBot,
        Tm::PrfType(a),
        Tm::Prf,
        Tm::Bind(x, a),
        Tm::ILam(x, a),
        Tm::CLam(x, a),
        Tm::LamP(a, b),
        Tm::Ext(x, a),
        Tm::ExtBody(a, b),
        Tm::ExtLam(x, a),
        Tm::ExtApp(run(&[a, b, c])),
        Tm::SubTy(a, b, c),
        Tm::InS(a),
        Tm::OutS(a),
        Tm::Sys(run(&[a, b])),
        Tm::Coe(a, b, c, d),
        Tm::FCoe(a, b, c, d),
        Tm::TCoe(run(&[a, b, c, d, e])),
        Tm::Spec(run(&[a, b])),
        Tm::HCom(run(&[a, b, c, d, e, f])),
        Tm::V(a, b, c, d),
        Tm::VIn(run(&[a, b, c, d, e, f])),
        Tm::VProj(run(&[a, b, c, d, e])),
        Tm::Box(run(&[a, b, c, d, e, f, g])),
        Tm::Cap(run(&[a, b, c, d, e, f])),
    ];
    forms.map(|form| ts.add(form)).to_vec()
}

/// Makes nodes in an arena, sharing nothing, or all that can be shared: then equal nodes (binders'
/// names and all) are made once.
struct Copier<'a> {
    ts: &'a Terms,
    shared: Option<Shared>,
}

/// What a [`Copier`] that shares has made, by content. (Levels, names and literals the arena itself
/// keeps by content.)
#[derive(Default)]
struct Shared {
    nodes: Map<Tm, TmId>,
    args: Map<Vec<TmId>, Args>,
    fields: Map<Vec<(Name, TmId)>, Fields>,
    levels: Map<Vec<LevelId>, LevelArgs>,
    /// the copy of each node copied
    copies: Map<TmId, TmId>,
}

impl<'a> Copier<'a> {
    fn sharing_nothing(ts: &'a Terms) -> Copier<'a> {
        Copier { ts, shared: None }
    }

    fn sharing_all(ts: &'a Terms) -> Copier<'a> {
        let shared = Some(Shared::default());
        Copier { ts, shared }
    }

    fn args(&mut self, kids: &[TmId]) -> Args {
        let ts = self.ts;
        match &mut self.shared {
            Some(s) => *(s.args.entry(kids.to_vec())).or_insert_with(|| ts.args(kids)),
            None => ts.args(kids),
        }
    }

    fn fields(&mut self, like: Fields, kids: &[TmId]) -> Fields {
        let ts = self.ts;
        let fs: Vec<(Name, TmId)> = (kids.iter().enumerate())
            .map(|(k, &kid)| (ts.field(like, k).0, kid))
            .collect();
        match &mut self.shared {
            Some(s) => *(s.fields.entry(fs.clone())).or_insert_with(|| ts.fields(&fs)),
            None => ts.fields(&fs),
        }
    }

    fn levels(&mut self, like: LevelArgs) -> LevelArgs {
        let ts = self.ts;
        let ls: Vec<LevelId> = (0..like.len()).map(|k| ts.level_arg_id(like, k)).collect();
        match &mut self.shared {
            Some(s) => *(s.levels.entry(ls.clone())).or_insert_with(|| ts.level_args(&ls)),
            None => ts.level_args(&ls),
        }
    }

    /// A node of `like`'s form, carrying what `like` carries, with the children `kids`.
    fn make(&mut self, like: Tm, kids: &[TmId]) -> TmId {
        let mut rest = kids.iter().copied();
        let mut k = || rest.next().expect("as many children as the form takes");
        let node = match like {
            Tm::Var(_)
            | Tm::Type(_)
            | Tm::Meta(_)
            | Tm::Lit(_)
            | Tm::IType
            | Tm::I0
            | Tm::I1
            | Tm::CofType
            | Tm::CofTop
            | Tm::CofBot
            | Tm::CofSym(_)
            | Tm::Prf => like,
            Tm::Def(d, ls) => Tm::Def(d, self.levels(ls)),
            Tm::DataTy(s, ls) => Tm::DataTy(s, self.levels(ls)),
            Tm::Elim(s, ls) => Tm::Elim(s, self.levels(ls)),
            Tm::PathCon(c, ls) => Tm::PathCon(c, self.levels(ls)),
            Tm::RecordTy(r, ls) => Tm::RecordTy(r, self.levels(ls)),
            Tm::Let(x, ..) => Tm::Let(x, k(), k(), k()),
            Tm::The(..) => Tm::The(k(), k()),
            Tm::Pi(x, ..) => Tm::Pi(x, k(), k()),
            Tm::Lam(x, _) => Tm::Lam(x, k()),
            Tm::App(..) => Tm::App(k(), k()),
            Tm::RecTy(fs) => Tm::RecTy(self.fields(fs, kids)),
            Tm::Rec(fs) => Tm::Rec(self.fields(fs, kids)),
            Tm::Proj(_, f) => Tm::Proj(k(), f),
            Tm::Con(c, _) => Tm::Con(c, self.args(kids)),
            Tm::CofEq(..) => Tm::CofEq(k(), k()),
            Tm::CofAnd(..) => Tm::CofAnd(k(), k()),
            Tm::CofOr(..) => Tm::CofOr(k(), k()),
            Tm::PrfType(_) => Tm::PrfType(k()),
            Tm::Bind(x, _) => Tm::Bind(x, k()),
            Tm::ILam(x, _) => Tm::ILam(x, k()),
            Tm::CLam(x, _) => Tm::CLam(x, k()),
            Tm::LamP(..) => Tm::LamP(k(), k()),
            Tm::Ext(x, _) => Tm::Ext(x, k()),
            Tm::ExtBody(..) => Tm::ExtBody(k(), k()),
            Tm::ExtLam(x, _) => Tm::ExtLam(x, k()),
            Tm::ExtApp(_) => Tm::ExtApp(self.args(kids)),
            Tm::SubTy(..) => Tm::SubTy(k(), k(), k()),
            Tm::InS(_) => Tm::InS(k()),
            Tm::OutS(..) => Tm::OutS(k()),
            Tm::Sys(_) => Tm::Sys(self.args(kids)),
            Tm::Coe(..) => Tm::Coe(k(), k(), k(), k()),
            Tm::FCoe(..) => Tm::FCoe(k(), k(), k(), k()),
            Tm::TCoe(_) => Tm::TCoe(self.args(kids)),
            Tm::Spec(_) => Tm::Spec(self.args(kids)),
            Tm::HCom(_) => Tm::HCom(self.args(kids)),
            Tm::V(..) => Tm::V(k(), k(), k(), k()),
            Tm::VIn(_) => Tm::VIn(self.args(kids)),
            Tm::VProj(_) => Tm::VProj(self.args(kids)),
            Tm::Box(_) => Tm::Box(self.args(kids)),
            Tm::Cap(_) => Tm::Cap(self.args(kids)),
        };
        let ts = self.ts;
        match &mut self.shared {
            Some(s) => *s.nodes.entry(node).or_insert_with(|| ts.add(node)),
            None => ts.add(node),
        }
    }

    /// A copy of the term at `t`, no node of which is a node of `t`. It recurses as deep as the term, and
    /// one that shares nothing makes as many nodes as the tree has.
    fn copy(&mut self, t: TmId) -> TmId {
        if let Some(&copy) = self.shared.as_ref().and_then(|s| s.copies.get(&t)) {
            return copy;
        }
        let kids: Vec<TmId> = (self.ts.children(t).into_iter())
            .map(|k| self.copy(k))
            .collect();
        let copy = self.make(self.ts.get(t), &kids);
        if let Some(s) = &mut self.shared {
            s.copies.insert(t, copy);
        }
        copy
    }
}

/// How many nodes the term at `root` has as a tree (at most `u64::MAX`); `known` keeps each node's answer.
fn tree_size(ts: &Terms, root: TmId, known: &mut Map<TmId, u64>) -> u64 {
    let mut todo = vec![root];
    while let Some(&t) = todo.last() {
        let kids = ts.children(t);
        let before = todo.len();
        todo.extend(kids.iter().filter(|k| !known.contains_key(k)));
        if todo.len() == before {
            let size = kids.iter().fold(1u64, |n, k| n.saturating_add(known[k]));
            known.insert(t, size);
            todo.pop();
        }
    }
    known[&root]
}

/// How many nodes of the arena the term at `root` reaches.
fn nodes(ts: &Terms, root: TmId) -> u64 {
    let mut n = 0;
    ts.for_each_reachable(&[root], |_, _| n += 1);
    n
}

/// The tags of all the forms there are.
fn every_tag() -> impl Iterator<Item = u8> {
    (1..=17).chain(20..=52).chain([54])
}

/// Fails unless each of `terms`, read as the kernel reads it, hashes to the kernel's public hash of a
/// term. Gives the tags of the forms in them.
fn held_to_the_kernel(ts: &Terms, terms: &[TmId]) -> BTreeSet<u8> {
    let source = Source {
        ts,
        names: &Numbered,
        rename: &unrenamed,
    };
    let mut forms = BTreeSet::new();
    for &t in terms {
        let ours = as_the_kernel(source, &mut forms, |m| m.term(t));
        assert_eq!(ours, hash_term(ts, &Numbered, t), "{:?}", ts.get(t));
    }
    forms
}

/// Each alone, and all under one root twice over, so that each is also met as a back-reference. A form
/// that no text of the tests above holds is held to the kernel here alone.
#[test]
fn a_term_of_every_form_is_written_as_the_kernel_hashes_it() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let mut terms = one_of_each_form(ts);
    terms.push(ts.add(Tm::Sys(ts.args(&[&terms[..], &terms[..]].concat()))));
    assert!(held_to_the_kernel(ts, &terms).into_iter().eq(every_tag()));
}

/// Fails, naming the two, if two of `terms` have one digest, or if one is not written as the kernel
/// hashes it.
fn all_differ(ts: &Terms, terms: &[TmId]) {
    held_to_the_kernel(ts, terms);
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let mut met: BTreeMap<TreeDigest, usize> = BTreeMap::new();
    for (k, &t) in terms.iter().enumerate() {
        if let Some(j) = met.insert(walk.term(t), k) {
            let (one, other) = (ts.get(terms[j]), ts.get(t));
            panic!("one digest for two terms: number {j}, {one:?}, and number {k}, {other:?}");
        }
    }
}

/// Of each form: the term, the term with each child in turn replaced, and with each two neighboring
/// children exchanged. No two of all these have one digest.
#[test]
fn a_child_replaced_or_two_exchanged_move_the_digest() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let mut make = Copier::sharing_nothing(ts);
    let other = ts.add(Tm::Var(Ix(99)));
    let mut terms = one_of_each_form(ts);
    for t in terms.clone() {
        let (form, kids) = (ts.get(t), ts.children(t));
        for k in 0..kids.len() {
            let mut replaced = kids.clone();
            replaced[k] = other;
            terms.push(make.make(form, &replaced));
            if k + 1 < kids.len() {
                let mut exchanged = kids.clone();
                exchanged.swap(k, k + 1);
                terms.push(make.make(form, &exchanged));
            }
        }
    }
    assert!(terms.len() >= 190, "{}", terms.len());
    all_differ(ts, &terms);
}

/// Terms that differ in what a form carries besides children (an index, a level, a list of levels, a
/// reference, a field's name, a literal), in how many children it has, or in how they are nested.
#[test]
fn what_a_form_carries_moves_the_digest() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let [a, b] = vars(ts);
    let (x, y) = (ts.name("x"), ts.name("y"));
    let (alpha, beta) = (LevelParam(0), LevelParam(1));
    let levels = [
        Level::constant(0),
        Level::constant(1),
        Level::constant(256),
        Level::param(alpha, 0),
        Level::param(beta, 0),
        Level::param(alpha, 1),
        Level::param(alpha, 0).max(&Level::constant(1)),
        Level::param(alpha, 0).max(&Level::param(beta, 0)),
        Level::param(alpha, 1).max(&Level::param(beta, 0)),
        Level::param(alpha, 0).max(&Level::param(beta, 1)),
    ]
    .map(|l| ts.level(l));
    let [l0, l1] = [levels[0], levels[1]];
    // every list of levels that is told apart: each level alone, then by number and by order
    let mut lists: Vec<LevelArgs> = levels.iter().map(|&l| ts.level_args(&[l])).collect();
    for list in [&[][..], &[l0, l0], &[l0, l1], &[l1, l0], &[l0, l0, l0]] {
        lists.push(ts.level_args(list));
    }
    let none = ts.level_args(&[]);
    let sort = |data, sort| SortRef {
        data: DataId(data),
        sort,
    };
    let con = |data, con| ConRef {
        data: DataId(data),
        con,
    };
    let run = |kids: &[TmId]| ts.args(kids);
    let fields = |fs: &[(Name, TmId)]| ts.fields(fs);
    let mut forms: Vec<Tm> = Vec::new();
    for i in [0, 1, 256, u32::MAX] {
        forms.extend([Tm::Var(Ix(i)), Tm::Meta(MetaId(i))]);
    }
    forms.extend(levels.iter().map(|&l| Tm::Type(l)));
    for &ls in &lists {
        forms.extend([
            Tm::Def(DefId(0), ls),
            Tm::DataTy(sort(0, 0), ls),
            Tm::Elim(sort(0, 0), ls),
            Tm::PathCon(con(0, 0), ls),
            Tm::RecordTy(RecordId(0), ls),
        ]);
    }
    forms.extend([Tm::Def(DefId(1), none), Tm::RecordTy(RecordId(1), none)]);
    for (i, j) in [(0, 1), (1, 0), (1, 1)] {
        forms.extend([
            Tm::DataTy(sort(i, j), none),
            Tm::Elim(sort(i, j), none),
            Tm::PathCon(con(i, j), none),
            Tm::Con(con(i, j), run(&[])),
        ]);
    }
    for kids in [&[][..], &[a], &[b], &[a, a], &[a, b], &[a, a, a]] {
        forms.push(Tm::Con(con(0, 0), run(kids)));
    }
    for fs in [
        &[][..],
        &[(x, a)],
        &[(y, a)],
        &[(x, a), (x, a)],
        &[(x, a), (y, a)],
        &[(y, a), (x, a)],
        &[(x, a), (y, b)],
        &[(y, a), (x, b)],
    ] {
        forms.extend([Tm::RecTy(fields(fs)), Tm::Rec(fields(fs))]);
    }
    forms.extend([Tm::Proj(a, x), Tm::Proj(a, y)]);
    for bytes in [&[][..], &[0], &[1], &[0, 0], &[0, 1], &[1, 0]] {
        forms.extend(["one", "two"].map(|ext| literal(ts, ext, bytes)));
    }
    // the forms whose number of children varies, at two numbers
    let (four, six) = (run(&[a; 4]), run(&[a; 6]));
    forms.extend([
        Tm::Sys(run(&[])),
        Tm::Sys(four),
        Tm::Sys(six),
        Tm::HCom(four),
        Tm::HCom(six),
        Tm::Cap(four),
        Tm::Cap(six),
        Tm::TCoe(four),
        Tm::TCoe(six),
        Tm::Spec(four),
        Tm::Spec(six),
        Tm::ExtApp(four),
        Tm::ExtApp(six),
        Tm::Box(four),
        Tm::Box(run(&[a; 7])),
        Tm::VIn(six),
    ]);
    // (a b) a and a (b a)
    let (ab, ba) = (ts.add(Tm::App(a, b)), ts.add(Tm::App(b, a)));
    forms.extend([Tm::App(ab, a), Tm::App(a, ba)]);
    let terms: Vec<TmId> = forms.into_iter().map(|form| ts.add(form)).collect();
    assert!(terms.len() > 150, "{}", terms.len());
    all_differ(ts, &terms);
}

#[test]
fn a_binders_name_does_not_move_the_digest() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let [a, b, c] = vars(ts);
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let named = |x: Name| {
        [
            Tm::Let(x, a, b, c),
            Tm::Pi(x, a, b),
            Tm::Lam(x, a),
            Tm::Bind(x, a),
            Tm::ILam(x, a),
            Tm::CLam(x, a),
            Tm::Ext(x, a),
            Tm::ExtLam(x, a),
        ]
        .map(|form| ts.add(form))
    };
    for (one, other) in named(ts.name("x")).into_iter().zip(named(ts.name("y"))) {
        assert_eq!(walk.term(one), walk.term(other), "{:?}", ts.get(one));
    }
}

#[test]
fn the_renaming_is_of_definitions_and_of_nothing_else() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let none = ts.level_args(&[]);
    let [d1, d2] = [1, 2].map(|d| ts.add(Tm::Def(DefId(d), none)));
    let first: &Renaming<'_> = &|name| match name {
        "d1" => Cow::Borrowed("aux"),
        _ => Cow::Borrowed(name),
    };
    let second: &Renaming<'_> = &|name| match name {
        "d2" => Cow::Owned("aux".to_string()),
        _ => Cow::Borrowed(name),
    };
    let digest = |rename, t| Walk::over(ts, &Numbered, rename).term(t);
    assert_eq!(digest(first, d1), digest(second, d2));
    assert_ne!(digest(first, d2), digest(second, d2));
    assert_ne!(digest(&unrenamed, d1), digest(first, d1));
    assert_eq!(digest(&unrenamed, d2), digest(first, d2));
    // under a renaming that sends every name to one, only references to definitions read alike
    let one_name: &Renaming<'_> = &|_| Cow::Borrowed("one");
    assert_eq!(digest(one_name, d1), digest(one_name, d2));
    for t in one_of_each_form(ts) {
        if !matches!(ts.get(t), Tm::Def(..)) {
            assert_eq!(
                digest(one_name, t),
                digest(&unrenamed, t),
                "{:?}",
                ts.get(t)
            );
        }
    }
}

/// A term a million binders deep, on a test's small stack; and one of over 2²⁰⁰ nodes as a tree that is 201
/// nodes of the arena. A small one of that shape has the digest of its copy that shares nothing.
#[test]
fn depth_costs_no_stack_and_sharing_no_time() {
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let [leaf] = vars(ts);
    let x = ts.name("x");
    let deep = (0..1_000_000).fold(leaf, |t, _| ts.add(Tm::Lam(x, t)));
    walk.term(deep);
    let doubled = |n: usize| (0..n).fold(leaf, |t, _| ts.add(Tm::App(t, t)));
    walk.term(doubled(200));
    let small = doubled(10);
    let spread = Copier::sharing_nothing(ts).copy(small);
    assert_eq!((nodes(ts, small), nodes(ts, spread)), (11, 2047));
    assert_eq!(walk.term(small), walk.term(spread));
    hash_term(ts, &Numbered, deep);
    hash_term(ts, &Numbered, doubled(200));
    assert_eq!(
        hash_term(ts, &Numbered, small),
        hash_term(ts, &Numbered, spread)
    );
}

/// Every root of every item of `g` whose tree is not too large is copied so that nothing is shared and
/// so that all is: the three have one tree digest and one content hash. Gives how many were copied,
/// and of how many the first copy, and the second, has another number of nodes than the original.
fn copied_both_ways(whose: &str, g: &Globals) -> (usize, usize, usize) {
    /// (nodes as a tree)
    const TOO_LARGE: u64 = 20_000;
    let ts = g.terms();
    let mut m = Parts::default();
    for d in g.defs().iter().flatten() {
        def_interface(d, &mut m);
        def_body(d, &mut m);
    }
    g.datas().iter().flatten().for_each(|d| data(d, &mut m));
    g.records()
        .iter()
        .flatten()
        .for_each(|r| record(ts, r, &mut m));
    let started = std::time::Instant::now();
    let mut walk = Walk::new(g, &unrenamed);
    let digests: Vec<(TmId, TreeDigest)> = m.terms().map(|t| (t, walk.term(t))).collect();
    let (took, hashed) = (started.elapsed(), walk.known.len());
    let mut sizes = Map::new();
    let (mut copied, mut left_out, mut largest) = (0, 0, 0);
    let (mut spread_apart, mut packed_apart) = (0, 0);
    for &(root, digest) in &digests {
        let size = tree_size(ts, root, &mut sizes);
        largest = largest.max(size);
        if size > TOO_LARGE {
            left_out += 1;
            continue;
        }
        // (the copies go with the region, and so does the walk that knows their handles)
        let _region = ts.scratch();
        let mut walk = Walk::new(g, &unrenamed);
        let spread = Copier::sharing_nothing(ts).copy(root);
        let packed = Copier::sharing_all(ts).copy(root);
        assert_eq!(nodes(ts, spread), size, "{whose}: a copy shares something");
        assert!(nodes(ts, packed) <= nodes(ts, root), "{whose}");
        assert_eq!(walk.term(spread), digest, "{whose}");
        assert_eq!(walk.term(packed), digest, "{whose}");
        let kernels = hash_term(ts, g, root);
        assert_eq!(hash_term(ts, g, spread), kernels, "{whose}");
        assert_eq!(hash_term(ts, g, packed), kernels, "{whose}");
        spread_apart += usize::from(size != nodes(ts, root));
        packed_apart += usize::from(nodes(ts, packed) != nodes(ts, root));
        copied += 1;
    }
    println!(
        "{whose}: {} roots, {hashed} nodes hashed in {took:?}; {copied} roots copied both ways, \
         {left_out} left out as too large (the largest tree: {largest} nodes); {spread_apart} \
         share more than their copy that shares nothing and {packed_apart} less than the one that shares all",
        digests.len()
    );
    (copied, spread_apart, packed_apart)
}

#[test]
fn however_a_term_of_lib_shares_its_subterms_its_digest_is_the_same() {
    let (copied, spread_apart, packed_apart) =
        antt_terms::with_large_stack(|stack| copied_both_ways("lib", &library("lib", stack)));
    assert!(copied > 1000, "only {copied} roots copied");
    assert!(spread_apart > 0 && packed_apart > 0);
}

/// The digest of every item that `g` holds, by its kind and name (a definition's as renamed, a data
/// declaration's its first sort's).
fn items(g: &Globals, rename: &Renaming<'_>) -> BTreeMap<String, TreeDigest> {
    let mut walk = Walk::new(g, rename);
    let mut all = BTreeMap::new();
    for d in g.defs().iter().flatten() {
        all.insert(
            format!("definition {}", rename(&d.name)),
            walk.definition(d),
        );
    }
    for d in g.datas().iter().flatten() {
        all.insert(format!("data {}", d.sorts[0].name), walk.data(d));
    }
    for r in g.records().iter().flatten() {
        all.insert(format!("record {}", r.name), walk.record(r));
    }
    assert_eq!(
        all.len(),
        g.defs().len() + g.datas().len() + g.records().len()
    );
    all
}

const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data S : Type 0 where
  pt : S
  loop : (i : 𝕀) → S [ i = 0 ↦ pt | i = 1 ↦ pt ]

record R {ℓ} (A : Type ℓ) : Type ℓ where
  one : A
  two : A

abbrev f {ℓ} : (A : Type ℓ) → A → A → A
f A x y = x
";

/// `definition f` with the kernel's name for `f`, an item of a text that [`session`] checks.
fn whole(item: &str) -> String {
    let (kind, name) = item.split_once(' ').expect("a kind and a name");
    format!("{kind} {}", crate::tests::own(name))
}

/// It moves none of the other three's. A change of binders' names alone, or a declaration put before
/// them all, moves none at all.
#[test]
fn one_thing_changed_in_a_declaration_moves_its_digest_and_no_other() {
    let four = ["data ℕ", "data S", "record R", "definition f"];
    let base = items(&session(TEXT), &unrenamed);
    let changes: &[(&str, &str, &str)] = &[
        // a data declaration: a constructor's name, its type, the constructors' order, the universe
        ("data ℕ", "  zero : ℕ\n", "  naught : ℕ\n"),
        ("data ℕ", "suc : ℕ → ℕ", "suc : ℕ → ℕ → ℕ"),
        (
            "data ℕ",
            "  zero : ℕ\n  suc : ℕ → ℕ\n",
            "  suc : ℕ → ℕ\n  zero : ℕ\n",
        ),
        ("data ℕ", "data ℕ : Type 0", "data ℕ : Type 1"),
        // the faces: their order, their number
        (
            "data S",
            "i = 0 ↦ pt | i = 1 ↦ pt",
            "i = 1 ↦ pt | i = 0 ↦ pt",
        ),
        ("data S", "i = 0 ↦ pt | i = 1 ↦ pt", "i = 0 ↦ pt"),
        // a record: a field's name, its type, a parameter's name (which the content hash covers), the
        // universe, the fields' order
        ("record R", "  two : A\n", "  three : A\n"),
        ("record R", "  two : A\n", "  two : A → A\n"),
        (
            "record R",
            "(A : Type ℓ) : Type ℓ where\n  one : A\n  two : A",
            "(B : Type ℓ) : Type ℓ where\n  one : B\n  two : B",
        ),
        (
            "record R",
            "(A : Type ℓ) : Type ℓ where",
            "(A : Type ℓ) : Type (ℓ + 1) where",
        ),
        (
            "record R",
            "  one : A\n  two : A\n",
            "  two : A\n  one : A\n",
        ),
        // a definition: its level arity, its type, its body, whether it has one
        ("definition f", "f {ℓ} :", "f {ℓ ℓ'} :"),
        (
            "definition f",
            "(A : Type ℓ) → A → A → A\nf A x y = x",
            "(A : Type ℓ) → A → A → A → A\nf A x y = λ _. x",
        ),
        ("definition f", "f A x y = x", "f A x y = y"),
        ("definition f", "f A x y = x", "f A x y = ?"),
        // binders' names; a declaration before the others, which moves every id
        (
            "",
            "(A : Type ℓ) → A → A → A\nf A x y = x",
            "(B : Type ℓ) → B → B → B\nf C u v = u",
        ),
        (
            "",
            "data ℕ : Type 0",
            "data Before : Type 0 where\n  before : Before\n\ndata ℕ : Type 0",
        ),
    ];
    for &(moves, from, to) in changes {
        assert_eq!(TEXT.matches(from).count(), 1, "{from}");
        let changed = items(&session(&TEXT.replacen(from, to, 1)), &unrenamed);
        for item in four {
            let same = base[&whole(item)] == changed[&whole(item)];
            assert_eq!(same, item != moves, "{item}, with {to:?} for {from:?}");
        }
    }
}
