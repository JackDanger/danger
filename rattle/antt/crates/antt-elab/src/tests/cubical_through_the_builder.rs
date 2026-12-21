// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every cubical form of antt, built by a front end that is not antt's. It uses what is public, and the
//! tests' rig for records (`Entry::open_recording`). It reads a small language of its own and makes
//! declaration groups through the surface builder (`antt_elab::build`) and the session entry
//! (`antt_elab::session::entry`), as a host's reader does.
//!
//! The language is s-expressions. `Front::term` has one arm for each form of a term, and
//! `Front::member`, `Front::declaration` and `check_as` have those of the declarations: each is the
//! worked example of that form's builder call. The programs at the end use each arm once or more.
//! Their declarations must be ADMITTED by the kernel, but for the few that a test says must not be.
//!
//! What it shows: nothing cubical needs antt's parser. What it does not show: that the trees are
//! the ones antt's own scope checker would make of the same program (`build.rs`, beside
//! this file, holds the builder to that over the fixtures and the libraries).

use antt_elab::ast::{BinderKind, Derived, Fixity, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Case, Coe, Cof, Com, Dim, Face, Group, Hcom, LamBind,
    Let, LetBind, Level, Lhs, Module, Node, OpHead, Pat, PatHead, Tube, TuplePattern, Var,
    WhereFunction, mutual,
};
use antt_elab::cst::Assoc;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::names::{NameRef, NameTable, branded};
use antt_elab::project::{Library, Project};
use antt_elab::scope::GlobalKind;
use antt_elab::session::entry::{Built, Entry, ImportLine, ModuleRecords, Records};
use antt_elab::session::{
    BUILT_IN_AXIOMS, CheckOptions, DeclReport, MemoryModules, ModuleText, Modules, ProjectModules,
    Status,
};
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;
use std::collections::BTreeMap;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

/// An s-expression, with its place in the text.
#[derive(Debug)]
enum Sx {
    Atom(String, Span),
    List(Vec<Sx>, Span),
}

impl Sx {
    fn at(&self) -> Span {
        match self {
            Sx::Atom(_, at) | Sx::List(_, at) => *at,
        }
    }
    fn atom(&self) -> (&str, Span) {
        match self {
            Sx::Atom(a, at) => (a, *at),
            Sx::List(..) => panic!("a name was wanted: {self:?}"),
        }
    }
    fn list(&self) -> &[Sx] {
        match self {
            Sx::List(l, _) => l,
            Sx::Atom(..) => panic!("a list was wanted: {self:?}"),
        }
    }
}

fn read(src: &str) -> Vec<Sx> {
    let mut stack: Vec<(Vec<Sx>, usize)> = vec![(Vec::new(), 0)];
    let mut chars = src.char_indices().peekable();
    while let Some((k, c)) = chars.next() {
        match c {
            '(' => stack.push((Vec::new(), k)),
            ')' => {
                let (items, from) = stack.pop().expect("a ( for this )");
                let list = Sx::List(items, Span::new(from, k + 1));
                stack.last_mut().expect("a ( for this )").0.push(list);
            }
            ';' => while chars.next_if(|&(_, c)| c != '\n').is_some() {},
            c if c.is_whitespace() => {}
            _ => {
                let mut end = k + c.len_utf8();
                while let Some((j, d)) =
                    chars.next_if(|&(_, d)| !d.is_whitespace() && !"();".contains(d))
                {
                    end = j + d.len_utf8();
                }
                stack
                    .last_mut()
                    .unwrap()
                    .0
                    .push(Sx::Atom(src[k..end].into(), Span::new(k, end)));
            }
        }
    }
    assert_eq!(stack.len(), 1, "a ( is not closed");
    stack.pop().unwrap().0
}

/// What a name of the text denotes outside the locals.
#[derive(Clone)]
enum Denotes<'t> {
    /// a definition, a data type: admitted by an earlier group, or the prelude's
    Global(GlobalId),
    /// the admitted constructors of that name
    Cons(Vec<GlobalId>),
    /// declared by the group that is being built, at this occurrence
    Sibling(NameRef<'t>),
    /// a `where`-function of the clause that is being read, declared by this `NameRef`
    Where(NameRef<'t>),
}

struct Front<'s, 't> {
    names: NameTable<'s, 't>,
    table: BTreeMap<String, Denotes<'t>>,
    locals: Vec<(String, Var<'t>)>,
    /// the level parameters of the declaration being read, in order
    levels: Vec<String>,
    /// the first binder of each spelling in the declaration being read
    first: BTreeMap<String, Var<'t>>,
}

/// How this front end finds antt modules: the files of antt's own library, `lib/src`. (A front end brings its
/// own [`Modules`]; `antt_elab::session` has three: none, a project's, in memory.) It names them as their own `use` lines
/// do, behind the library's name: `std` is the root, `lib/src/Lib.antt`, and `std.Nat.Fin` is `lib/src/Nat/Fin.antt`.
struct Lib(std::path::PathBuf);

impl Lib {
    fn file(&self, module: &str) -> Option<std::path::PathBuf> {
        let below = match module {
            "std" => "Lib",
            _ => module.strip_prefix("std.")?,
        };
        Some(self.0.join(below.replace('.', "/")).with_extension("antt"))
    }
}

impl Modules for Lib {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
        let path = (self.file(name)).ok_or_else(|| format!("`{name}` is no module of `std`"))?;
        let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(ModuleText {
            name: name.into(),
            path: Some(path),
            library: None,
            src: src.into(),
            plugin: None,
        })
    }
    // (a module's children the session reads off the `mod` lines of the text handed over above)
}

impl<'t> Front<'_, 't> {
    /// `x` binds at its own place. `@x` binds again the occurrence that first bound an `x`.
    fn bind(&mut self, x: &Sx) -> Var<'t> {
        let (text, at) = x.atom();
        let (text, v) = match text.strip_prefix('@') {
            Some(x) => (x, self.first[x]),
            None => {
                let v =
                    Var::named(&mut self.names, &nm(text), at).unwrap_or_else(|e| panic!("{e}"));
                self.first.entry(text.into()).or_insert(v);
                (text, v)
            }
        };
        self.locals.push((text.into(), v));
        v
    }

    /// a number, or a level parameter by its place in the declaration's list; (+ ℓ n); (max ℓ ℓ')
    fn level(&self, g: &mut Group<'t>, l: &Sx) -> Level {
        if let Sx::List(parts, at) = l {
            let a = self.level(g, &parts[1]);
            return match parts[0].atom().0 {
                "+" => g.level_plus(a, parts[2].atom().0.parse().unwrap(), *at),
                "max" => {
                    let b = self.level(g, &parts[2]);
                    g.level_max(a, b, *at)
                }
                other => panic!("no level {other}"),
            };
        }
        let l = l.atom().0;
        match self.levels.iter().position(|p| p == l) {
            Some(k) => Level::param(k as u32),
            None => Level::num(l.parse().unwrap_or_else(|_| panic!("no level {l}"))),
        }
    }

    /// One part of the tuple pattern of a λ or a `let`. x: a name   _: no name   (tup p q …): a tuple inside it
    fn tuple_pattern(&mut self, g: &mut Group<'t>, p: &Sx) -> TuplePattern<'t> {
        match p {
            Sx::Atom(a, at) if a == "_" => TuplePattern::anon(
                Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
            ),
            Sx::Atom(..) => TuplePattern::name(self.bind(p)),
            Sx::List(l, at) => {
                let ps = l[1..].iter().map(|q| self.tuple_pattern(g, q)).collect();
                g.tuple_tuple(ps, *at)
            }
        }
    }

    /// Enter an export set: what each spelling denotes, constructors of one spelling together.
    fn enter(&mut self, entry: &Entry<'t>, exports: &antt_elab::scope::ModuleExports) {
        for i in &exports.names {
            let con = matches!(
                entry.global(i.global).map(|g| &g.kind),
                Some(GlobalKind::Con { .. })
            );
            match (con, self.table.get_mut(&i.spelling)) {
                (true, Some(Denotes::Cons(ids))) => ids.push(i.global),
                (true, _) => drop(
                    self.table
                        .insert(i.spelling.clone(), Denotes::Cons(vec![i.global])),
                ),
                (false, _) => drop(
                    self.table
                        .insert(i.spelling.clone(), Denotes::Global(i.global)),
                ),
            }
        }
        // a module that this one passes on: its names are written behind its own, `OrdCont.bind`
        for row in &exports.modules {
            for i in &row.table.names {
                let written = format!("{}.{}", row.spelling.characters(), i.spelling);
                self.table.insert(written, Denotes::Global(i.global));
            }
        }
    }

    fn local(&self, x: &str) -> Option<Var<'t>> {
        self.locals
            .iter()
            .rev()
            .find(|(y, _)| y == x)
            .map(|(_, v)| *v)
    }

    fn dim(&self, r: &Sx) -> Dim<'t> {
        match r.atom().0 {
            "0" => Dim::ZERO,
            "1" => Dim::ONE,
            i => Dim::var(self.local(i).unwrap_or_else(|| panic!("no dimension {i}"))),
        }
    }

    /// (= r s)  (and φ ψ)  (or φ ψ)  (all i φ)  and a cofibration variable
    fn cof(&mut self, g: &mut Group<'t>, c: &Sx) -> Cof<'t> {
        let at = c.at();
        let Sx::List(l, _) = c else {
            return Cof::var(self.local(c.atom().0).expect("a cofibration variable"));
        };
        match l[0].atom().0 {
            "=" => Cof::eq(self.dim(&l[1]), self.dim(&l[2])),
            "and" => {
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                g.cof_and(a, b, at)
            }
            "or" => {
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                g.cof_or(a, b, at)
            }
            "all" => {
                let depth = self.locals.len();
                let i = self.bind(&l[1]);
                let body = self.cof(g, &l[2]);
                self.locals.truncate(depth);
                g.cof_forall(i, body, at)
            }
            other => panic!("no cofibration {other}"),
        }
    }

    /// (φ u) …
    fn faces(&mut self, g: &mut Group<'t>, fs: &[Sx]) -> Vec<Face<'t>> {
        let mut out = Vec::new();
        for f in fs {
            let f = f.list();
            let cof = self.cof(g, &f[0]);
            let body = self.term(g, &f[1]);
            out.push(Face {
                cof,
                at: f[0].at(),
                body,
            });
        }
        out
    }

    /// (φ j u) …
    fn tubes(&mut self, g: &mut Group<'t>, ts: &[Sx]) -> Vec<Tube<'t>> {
        let mut out = Vec::new();
        for t in ts {
            let t = t.list();
            let cof = self.cof(g, &t[0]);
            let depth = self.locals.len();
            let dim = self.bind(&t[1]);
            let body = self.term(g, &t[2]);
            self.locals.truncate(depth);
            out.push(Tube {
                cof,
                at: t[0].at(),
                dim,
                body,
            });
        }
        out
    }

    /// (x A): explicit   (imp x A): implicit   (cof φ): a [φ] that binds nothing   (dom A): A →
    fn binders(&mut self, g: &mut Group<'t>, bs: &[Sx]) -> Vec<Bind<'t>> {
        let mut out = Vec::new();
        for b in bs {
            let l = b.list();
            out.push(match l[0].atom().0 {
                "cof" => {
                    let c = self.cof(g, &l[1]);
                    let ty = g.prf(c, l[1].at());
                    Bind::Domain {
                        kind: BinderKind::Cof,
                        ty,
                        marker: l[0].at(),
                    }
                }
                "dom" => {
                    let ty = self.term(g, &l[1]);
                    Bind::Domain {
                        kind: BinderKind::Explicit,
                        ty,
                        marker: l[0].at(),
                    }
                }
                "imp" => {
                    let ty = self.term(g, &l[2]);
                    Bind::Named {
                        name: self.bind(&l[1]),
                        kind: BinderKind::Implicit,
                        ty,
                    }
                }
                _ => {
                    let ty = self.term(g, &l[1]);
                    Bind::Named {
                        name: self.bind(&l[0]),
                        kind: BinderKind::Explicit,
                        ty,
                    }
                }
            });
        }
        out
    }

    /// (where h T e nested …): the where-function `h : T ; h = e`, with where-functions of its own.
    /// Each DECLARATION takes a `NameRef` of its own: built again under another clause, `h` is minted
    /// again, at the one written place. (`where-by-one-name` breaks that rule, by way of `declared`.)
    fn where_function(
        &mut self,
        builder: &mut Builder<'t>,
        levels: &[NameRef<'t>],
        w: &Sx,
        declared: &mut BTreeMap<String, NameRef<'t>>,
    ) -> WhereFunction<'t> {
        let w = w.list();
        let nested = w[4..].iter();
        let nested = nested.map(|n| self.where_function(builder, levels, n, declared));
        let nested: Vec<WhereFunction<'t>> = nested.collect();
        let (h, at) = w[1].atom();
        let mint = self
            .names
            .name(&nm(h), at)
            .unwrap_or_else(|e| panic!("{e}"));
        let own = match w[0].atom().0 {
            "where-by-one-name" => *declared.entry(h.into()).or_insert(mint),
            _ => mint,
        };
        let mut g = builder.group(levels, &[]);
        let (bound, ty) = (self.locals.len(), self.term(&mut g, &w[2]));
        let body = self.term(&mut g, &w[3]);
        self.locals.truncate(bound);
        g.clause(Lhs::Alias, body, nested, w[3].at());
        self.table.insert(h.into(), Denotes::Where(own));
        g.where_function(own, ty)
            .unwrap_or_else(|m| panic!("{h}: {m}"))
    }

    /// a pattern: a name binds; _ binds nothing; (c p …) matches a constructor; (tup p q …) a tuple;
    /// (ih x h), in a case of an `elim`, binds a recursive field and its induction hypothesis
    fn pat(&mut self, g: &mut Group<'t>, p: &Sx) -> Pat<'t> {
        match p {
            Sx::Atom(a, at) if a == "_" => {
                Pat::anon(Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")))
            }
            Sx::Atom(..) => Pat::var(self.bind(p)),
            Sx::List(l, at) if matches!(&l[0], Sx::Atom(w, _) if w == "tup") => {
                let ps = l[1..].iter().map(|q| self.pat(g, q)).collect();
                g.pat_tuple(ps, *at)
            }
            Sx::List(l, _) if matches!(&l[0], Sx::Atom(w, _) if w == "ih") => {
                let x = self.bind(&l[1]);
                Pat::hyp(x, self.bind(&l[2]))
            }
            Sx::List(l, _) => {
                let head = self.pat_head(l[0].atom().0);
                let pats = l[1..]
                    .iter()
                    .map(|q| ArgPat::explicit(self.pat(g, q)))
                    .collect();
                // (the place is where the constructor's name stands)
                g.pat_con(head, pats, l[0].at())
            }
        }
    }

    fn pat_head(&self, c: &str) -> PatHead<'t> {
        match self.table.get(c) {
            Some(Denotes::Cons(ids)) => PatHead::Con(ids.clone()),
            Some(Denotes::Sibling(n)) => PatHead::Sibling(*n),
            _ => panic!("no constructor {c}"),
        }
    }

    fn term(&mut self, g: &mut Group<'t>, t: &Sx) -> Node {
        let at = t.at();
        let l = match t {
            Sx::Atom(a, _) => {
                return match (
                    a.as_str(),
                    self.local(a),
                    self.table.get(a.as_str()).cloned(),
                ) {
                    (_, Some(x), _) => g.local(x, at),
                    ("I", ..) => g.interval(at),
                    ("F", ..) => g.cofibrations(at),
                    ("0", ..) => g.dim(Dim::ZERO, at),
                    ("1", ..) => g.dim(Dim::ONE, at),
                    // a hole with no name, and a term left for antt to find
                    ("?", ..) => g.hole(None, None, at),
                    ("_", ..) => g.placeholder(at),
                    (_, _, Some(Denotes::Global(id))) => g.global(id, at),
                    (_, _, Some(Denotes::Cons(ids))) => g.constructor_ref(ids, at),
                    (_, _, Some(Denotes::Sibling(n))) => g.sibling(n, at),
                    (_, _, Some(Denotes::Where(n))) => g.where_ref(n, at),
                    _ => panic!("{a} is not in scope"),
                };
            }
            Sx::List(l, _) => l,
        };
        let depth = self.locals.len();
        let head = match &l[0] {
            Sx::Atom(a, _) if self.local(a).is_none() => a.as_str(),
            _ => "",
        };
        let node = match head {
            "Type" => {
                let level = self.level(g, &l[1]);
                g.universe(level, at)
            }
            // (num 104): a number, read by the type expected. (A bare 0 or 1 is `Group::dim`'s.)
            "num" => g.numeral(l[1].atom().0, at),
            // (? x): a hole named x. (! e): a hole with contents, which antt tries and reports on
            "?" => {
                let (x, x_at) = l[1].atom();
                let x = self
                    .names
                    .name(&nm(x), x_at)
                    .unwrap_or_else(|e| panic!("{e}"));
                g.hole(Some(x), None, at)
            }
            "!" => {
                let contents = self.term(g, &l[1]);
                g.hole(None, Some(contents), at)
            }
            // (-> binder … B)
            "->" => {
                let binds = self.binders(g, &l[1..l.len() - 1]);
                let cod = self.term(g, &l[l.len() - 1]);
                g.pi(binds, cod, at)
            }
            // (fn x … body): one λ for terms, dimensions and cofibrations
            "fn" => {
                let binds = l[1..l.len() - 1]
                    .iter()
                    .map(|x| match x {
                        // (tup x y …): the components of a tuple   (: x A): λ (x : A)
                        Sx::List(t, _) if t[0].atom().0 == "tup" => LamBind::Tuple(
                            t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect(),
                        ),
                        Sx::List(t, _) if t[0].atom().0 == ":" => {
                            let ty = self.term(g, &t[2]);
                            let name = self.bind(&t[1]);
                            LamBind::Typed { name, ty }
                        }
                        // (imp x): the implicit argument named x, bound as x
                        Sx::List(imp, _) => {
                            assert_eq!(imp[0].atom().0, "imp");
                            let name = self.bind(&imp[1]);
                            let field = name.name().expect("a written name");
                            LamBind::Implicit { field, name }
                        }
                        Sx::Atom(a, at) if a == "_" => LamBind::Anon(
                            Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
                        ),
                        Sx::Atom(..) => LamBind::Name(self.bind(x)),
                    })
                    .collect();
                let body = self.term(g, &l[l.len() - 1]);
                g.lam(binds, body, at)
            }
            // (let x e b)   (let x T e b)   and (tup x y …) for x
            "let" => {
                let ty = (l.len() == 5).then(|| self.term(g, &l[2]));
                let value = self.term(g, &l[l.len() - 2]);
                let pat = match &l[1] {
                    Sx::List(t, _) => {
                        LetBind::Tuple(t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect())
                    }
                    x => LetBind::Name(self.bind(x)),
                };
                let body = self.term(g, &l[l.len() - 1]);
                let parts = Let {
                    pat,
                    ty,
                    value,
                    body,
                };
                g.let_(parts, at)
            }
            // (derived D no_confusion): a definition that antt derives for the data type D, `D.no_confusion`
            "derived" => {
                let Some(Denotes::Global(sort)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no {:?}", l[1]);
                };
                assert_eq!(l[2].atom().0, "no_confusion");
                g.derived(sort, Derived::NoConfusionFn, at)
            }
            // (op _+_ a b): an operator applied, once the front end has settled precedence; _+_ stands where its one name part does
            "op" => {
                let (f, f_at) = l[1].atom();
                let head = match (self.local(f), self.table.get(f).cloned()) {
                    (Some(x), _) => OpHead::Local(x),
                    (_, Some(Denotes::Global(id))) => OpHead::Global(id),
                    (_, Some(Denotes::Cons(ids))) => OpHead::Con(ids),
                    (_, Some(Denotes::Sibling(n))) => OpHead::Sibling(n),
                    (_, Some(Denotes::Where(n))) => OpHead::Where(n),
                    _ => panic!("{f} is not in scope"),
                };
                let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                g.op_app(head, vec![f_at], args, at)
            }
            // (ext (i j) A (φ u) …): the extension type; paths, lines and squares are these
            "ext" => {
                let dims = l[1].list().iter().map(|i| self.bind(i)).collect();
                let ty = self.term(g, &l[2]);
                let faces = self.faces(g, &l[3..]);
                g.ext(dims, ty, faces, at)
            }
            // (sub A (φ u) …)   (in_s e)   (out_s e)
            "sub" => {
                let ty = self.term(g, &l[1]);
                let faces = self.faces(g, &l[2..]);
                g.sub(ty, faces, at)
            }
            "in_s" => {
                let e = self.term(g, &l[1]);
                g.in_s(e, at)
            }
            "out_s" => {
                let e = self.term(g, &l[1]);
                g.out_s(e, at)
            }
            // (sys (φ u) …): a partial element
            "sys" => {
                let faces = self.faces(g, &l[1..]);
                g.sys(faces, at)
            }
            // (prf φ): [φ] as a type    (the-cof φ): a cofibration where a term stands
            "prf" => {
                let c = self.cof(g, &l[1]);
                g.prf(c, at)
            }
            "the-cof" => {
                let c = self.cof(g, &l[1]);
                g.cof(c, at)
            }
            // (coe r s i A a)
            "coe" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let body = self.term(g, &l[5]);
                let dim = self.bind(&l[3]);
                let line = self.term(g, &l[4]);
                g.coe(
                    Coe {
                        from,
                        to,
                        dim,
                        line,
                        body,
                    },
                    at,
                )
            }
            // (hcom r s cap (φ j u) …)
            "hcom" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let cap = self.term(g, &l[3]);
                let tubes = self.tubes(g, &l[4..]);
                g.hcom(
                    Hcom {
                        from,
                        to,
                        cap,
                        tubes,
                    },
                    at,
                )
            }
            // (com r s i A cap (φ j u) …)
            "com" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let cap = self.term(g, &l[5]);
                let tubes = self.tubes(g, &l[6..]);
                let dim = self.bind(&l[3]);
                let line = self.term(g, &l[4]);
                g.com(
                    Com {
                        from,
                        to,
                        dim,
                        line,
                        cap,
                        tubes,
                    },
                    at,
                )
            }
            // (V r A B e)   (vin r a b)   (vproj r v e)
            "V" => {
                let p = [1, 2, 3, 4].map(|k| self.term(g, &l[k]));
                g.v(p, at)
            }
            "vin" => {
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                g.vin(p, at)
            }
            "vproj" => {
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                g.vproj(p, at)
            }
            // (times binder … ): a × chain    (tuple a b …)    (proj k e)
            "times" => {
                let binds = self.binders(g, &l[1..]);
                g.times(binds, at)
            }
            "tuple" => {
                let es = l[1..].iter().map(|e| self.term(g, e)).collect();
                g.tuple(es, at)
            }
            "proj" => {
                let e = self.term(g, &l[2]);
                g.proj_n(e, l[1].atom().0.parse().unwrap(), at)
            }
            // (field f e): e .f, a field of a declared record, named by the f written here
            "field" => {
                let (f, f_at) = l[1].atom();
                let field = self
                    .names
                    .name(&nm(f), f_at)
                    .unwrap_or_else(|e| panic!("{e}"));
                let e = self.term(g, &l[2]);
                g.proj(e, field, at)
            }
            // (as-global c)   (op-global c a …): a front end's MISTAKE, a constructor named the way a
            // definition is, as a head and as an operator's head
            "as-global" | "op-global" => {
                let Some(Denotes::Cons(ids)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no constructor")
                };
                match head {
                    "as-global" => g.global(ids[0], at),
                    _ => {
                        let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                        g.op_app(OpHead::Global(ids[0]), vec![l[1].at()], args, at)
                    }
                }
            }
            // (tactic x k e …): a call of `x` by the shape numbered k, whatever `x` is and however many arguments follow
            "tactic" => {
                let Some(Denotes::Global(x)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no such name")
                };
                let shape = l[2].atom().0.parse().expect("a number");
                let args = l[3..].iter().map(|a| self.term(g, a)).collect();
                g.tactic(x, shape, l[1].at(), args, at)
            }
            // (record (f e) …): a literal of a declared record, each field by its name
            "record" => {
                let mut fields = Vec::new();
                for f in &l[1..] {
                    let f = f.list();
                    let (x, x_at) = f[0].atom();
                    let field = self
                        .names
                        .name(&nm(x), x_at)
                        .unwrap_or_else(|e| panic!("{e}"));
                    fields.push((field, self.term(g, &f[1])));
                }
                g.record_lit(fields, at)
            }
            // (rw e t)   (rw-back e t): rewrite the goal along a path, left to right and right to left
            "rw" | "rw-back" => {
                let args = vec![self.term(g, &l[1]), self.term(g, &l[2])];
                // (the tactic is the prelude's, found by its name like any other; of `rw`'s two shapes the second is `rw L t`)
                let (name, shape) = if head == "rw" {
                    ("rw", 1)
                } else {
                    ("rw⁻¹", 0)
                };
                let Some(Denotes::Global(tactic)) = self.table.get(name).cloned() else {
                    panic!("the prelude exports {name}")
                };
                g.tactic(tactic, shape, l[0].at(), args, at)
            }
            // (elim e (c x … body) …): a path constructor's case binds its dimensions like fields
            // (elim-with M e case …): with its motive   (cases case …): a function, with no scrutinee
            "elim" | "elim-with" | "cases" => {
                let motives = match head {
                    "elim-with" => vec![self.term(g, &l[1])],
                    _ => Vec::new(),
                };
                let first = match head {
                    "elim-with" => 3,
                    "elim" => 2,
                    _ => 1,
                };
                let scrut = (head != "cases").then(|| self.term(g, &l[first - 1]));
                let mut cases = Vec::new();
                for c in &l[first..] {
                    let c = c.list();
                    let inner = self.locals.len();
                    let con = self.pat_head(c[0].atom().0);
                    let pats = (c[1..c.len() - 1].iter())
                        .map(|p| ArgPat::explicit(self.pat(g, p)))
                        .collect();
                    let body = self.term(g, &c[c.len() - 1]);
                    self.locals.truncate(inner);
                    cases.push(Case {
                        con,
                        at: c[0].at(),
                        pats,
                        body,
                    });
                }
                g.elim(scrut, motives, cases, at)
            }
            // (f a b …): one application for functions and paths
            _ => {
                let mut f = self.term(g, &l[0]);
                for a in &l[1..] {
                    let arg = match a {
                        // (levels ℓ …): the level arguments
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "levels") => {
                            Argument::Levels(n[1..].iter().map(|l| self.level(g, l)).collect())
                        }
                        // (named x e): an implicit argument, by its name
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "named") => {
                            let (x, x_at) = n[1].atom();
                            let field = self
                                .names
                                .name(&nm(x), x_at)
                                .unwrap_or_else(|e| panic!("{e}"));
                            Argument::Named(field, self.term(g, &n[2]))
                        }
                        _ => Argument::Explicit(self.term(g, a)),
                    };
                    f = g.app(f, arg, Span::new(at.start as usize, a.at().end as usize));
                }
                f
            }
        };
        self.locals.truncate(depth);
        node
    }
}

/// What stands around a declaration: the level names and the blocks of the section that it is in, and how many
/// locals the section's parameters are.
struct Around<'m, 't> {
    levels: &'m [NameRef<'t>],
    blocks: Vec<&'m Module<'t>>,
    locals: usize,
}

impl<'t> Front<'_, 't> {
    /// The name that a declaration goes by, and its place: f, or (f ℓ …) with its level parameters. Under
    /// (private …), (infixl n …) and (unfolding (g …) …) it is the inner declaration's, and of a (mutual …) the
    /// first member's.
    fn declared_name<'d>(&self, d: &'d [Sx]) -> (&'d str, Span) {
        match d[0].atom().0 {
            "private" | "mutual" => self.declared_name(d[1].list()),
            "infixl" | "unfolding" => self.declared_name(d[2].list()),
            _ => match &d[1] {
                Sx::List(l, _) => l[0].atom(),
                a => a.atom(),
            },
        }
    }

    /// The declaration's name is minted, and from here on denotes a member of the group being built.
    fn declare(&mut self, d: &[Sx]) -> NameRef<'t> {
        let (name, at) = self.declared_name(d);
        let own = self
            .names
            .name(&nm(name), at)
            .unwrap_or_else(|e| panic!("{e}"));
        self.table.insert(name.into(), Denotes::Sibling(own));
        own
    }

    /// One group. (mutual declaration …): every member's name is declared before any member is built.
    fn declaration(
        &mut self,
        builder: &mut Builder<'t>,
        around: &Around<'_, 't>,
        d: &[Sx],
        cons: &mut Vec<String>,
    ) -> Built<'t> {
        if d[0].atom().0 != "mutual" {
            let own = self.declare(d);
            return self.member(builder, around, d, own, cons);
        }
        let owns: Vec<NameRef<'t>> = d[1..].iter().map(|m| self.declare(m.list())).collect();
        let members = (d[1..].iter().zip(owns))
            .map(|(m, own)| self.member(builder, around, m.list(), own, cons))
            .collect();
        mutual(around.levels, members, false)
            .unwrap_or_else(|m| panic!("a misuse of the builder: {m}"))
    }

    /// One declaration, whose name `own` is declared already: a group of its own, or a member of a `mutual`
    /// block. The names of a data type's constructors are added to `cons`.
    fn member(
        &mut self,
        builder: &mut Builder<'t>,
        around: &Around<'_, 't>,
        d: &[Sx],
        own: NameRef<'t>,
        cons: &mut Vec<String>,
    ) -> Built<'t> {
        // (private declaration)   (infixl n declaration)
        // (unfolding (g …) declaration): its body computes with the definitions g …. The lists in the programs below name
        // all that a body computes with, abbreviations too: a name that unfolds everywhere already is idle on such a list,
        // so a list holds whichever of its names a library makes abstract. (An abstract one must be `unfoldable` there.)
        let (private, fixity, unfolded, d) = match d[0].atom().0 {
            "private" => (true, None, &[][..], d[1].list()),
            "infixl" => {
                let level = d[1].atom().0.parse().unwrap();
                let assoc = Assoc::Left;
                (false, Some(Fixity { assoc, level }), &[][..], d[2].list())
            }
            "unfolding" => (false, None, d[1].list(), d[2].list()),
            _ => (false, None, &[][..], d),
        };
        let (name, name_at) = self.declared_name(d);
        // the section's level names, then its own
        let mut level_names: Vec<NameRef<'t>> = around.levels.to_vec();
        if let Sx::List(l, _) = &d[1] {
            for p in &l[1..] {
                let p = self.names.name(&nm(p.atom().0), p.at());
                level_names.push(p.unwrap_or_else(|e| panic!("{e}")));
            }
        }
        self.levels = level_names
            .iter()
            .map(|n| self.names.text(*n).to_string())
            .collect();
        let mut g = builder.group(&level_names, &around.blocks);
        if private {
            g.set_private();
        }
        if let Some(f) = fixity {
            g.fixity(own, f);
        }
        for name in unfolded {
            let (name, at) = name.atom();
            let Some(Denotes::Global(id)) = self.table.get(name) else {
                panic!("no definition {name}");
            };
            g.unfold(*id, at);
        }
        self.first.clear();
        let built = match d[0].atom().0 {
            // (def f T e)
            "def" => {
                let ty = self.term(&mut g, &d[2]);
                let body = self.term(&mut g, &d[3]);
                g.clause(Lhs::Alias, body, Vec::new(), d[3].at());
                g.function(own, ty)
            }
            // (fun f T ((p …) e) …): by clauses
            "fun" => {
                let ty = self.term(&mut g, &d[2]);
                for c in &d[3..] {
                    let cl = c.list();
                    let pats = (cl[0].list().iter())
                        .map(|p| ArgPat::explicit(self.pat(&mut g, p)))
                        .collect();
                    let body = self.term(&mut g, &cl[1]);
                    self.locals.truncate(around.locals);
                    g.clause(
                        Lhs::Patterns {
                            pats,
                            head_parts: vec![name_at],
                        },
                        body,
                        Vec::new(),
                        c.at(),
                    );
                }
                g.function(own, ty)
            }
            // (fn f (binder …) T ((p …) e) …): ONE parameter list, which is the signature's telescope. A clause
            // writes patterns for its LAST parameters only, and binds the others again from the same `Var`s.
            // (fn f (binder …) T (where h T' e' …) ((p …) e) …): one written where-function, built under each clause
            "fn" => {
                let binds = self.binders(&mut g, d[2].list());
                let named = |b: &Bind<'t>| match b {
                    Bind::Named { name, kind, .. } => Some((*name, *kind)),
                    _ => None,
                };
                let params: Vec<(Var<'t>, BinderKind)> = binds.iter().filter_map(named).collect();
                let cod = self.term(&mut g, &d[3]);
                let whole = Span::new(d[2].at().start as usize, d[3].at().end as usize);
                let ty = g.pi(binds, cod, whole);
                let helper = matches!(d[4].list()[0], Sx::Atom(..)).then_some(&d[4]);
                let mut declared = BTreeMap::from([(name.to_string(), own)]);
                for c in &d[4 + usize::from(helper.is_some())..] {
                    let cl = c.list();
                    let keep = params.len() - cl[0].list().len();
                    self.locals.truncate(around.locals + keep);
                    let by_name = params[..keep].iter().map(|(v, kind)| match kind {
                        BinderKind::Implicit => {
                            ArgPat::named(v.name().expect("a written name"), Pat::var(*v))
                        }
                        _ => ArgPat::explicit(Pat::var(*v)),
                    });
                    let mut pats: Vec<ArgPat<'t>> = by_name.collect();
                    for p in cl[0].list() {
                        pats.push(ArgPat::explicit(self.pat(&mut g, p)));
                    }
                    let wheres = helper
                        .map(|w| self.where_function(builder, &level_names, w, &mut declared));
                    let body = self.term(&mut g, &cl[1]);
                    let head_parts = vec![name_at];
                    let lhs = Lhs::Patterns { pats, head_parts };
                    g.clause(lhs, body, wheres.into_iter().collect(), c.at());
                }
                self.locals.truncate(around.locals);
                g.function(own, ty)
            }
            // (data D (binder …) T (c T) …): a path constructor's type ends in an (ext (i …) D face …): its
            // dimensions, its target and its boundary. (A Π over I into a (sub D …) is rejected.)
            "data" => {
                let params = self.binders(&mut g, d[2].list());
                let ty = self.term(&mut g, &d[3]);
                for c in &d[4..] {
                    let c = c.list();
                    let (cn, c_at) = c[0].atom();
                    let n = self
                        .names
                        .name(&nm(cn), c_at)
                        .unwrap_or_else(|e| panic!("{e}"));
                    let cty = self.term(&mut g, &c[1]);
                    g.constructor_decl(&[n], cty);
                    self.table.insert(cn.into(), Denotes::Sibling(n));
                    cons.push(cn.into());
                }
                self.locals.truncate(around.locals);
                g.data(own, params, ty)
            }
            // (record R (binder …) T (f T) …): each field is in scope in the types of the fields after it
            "record" => {
                let params = self.binders(&mut g, d[2].list());
                let ty = self.term(&mut g, &d[3]);
                for f in &d[4..] {
                    let f = f.list();
                    let fty = self.term(&mut g, &f[1]);
                    g.field_decl(self.bind(&f[0]), fty, None);
                }
                self.locals.truncate(around.locals);
                g.record(own, params, ty)
            }
            // (open x R e): the record value e, an R, is opened, and its field x brought
            "open" => {
                let Some(Denotes::Global(record)) = self.table.get(d[2].atom().0).cloned() else {
                    panic!("no {:?}", d[2]);
                };
                let value = self.term(&mut g, &d[3]);
                g.open_record(record, value, &[own.into()])
            }
            other => panic!("no declaration {other}"),
        };
        built.unwrap_or_else(|m| panic!("{name}: a misuse of the builder: {m}"))
    }
}

/// Read `src`, build and submit each declaration, and say how each fared: (name, status, errors).
fn check(src: &str) -> Vec<(String, Status, String)> {
    check_then(src, |_| ()).0
}

/// [`check_under`], and the definitions that the kernel then holds by their type alone.
fn check_with_holes(src: &str, allowed: bool) -> Under<Vec<String>> {
    check_under(src, allowed, |g| {
        let assumed = antt_elab::session::trust_but_for_idle_axioms(g).assumed;
        assumed.iter().map(|n| n.to_string()).collect()
    })
}

/// One item as the kernel holds it.
struct Held {
    /// whether the kernel checked it, or took it by its type alone or on trust
    admission: antt_terms::trust::Admission,
    /// The item's content hashes (SHA-256). A definition has two: of its type with the number of its level
    /// parameters, and of its body. A data type or a record has one, of its whole signature.
    digests: Vec<String>,
    /// a definition's type and body as the plain printer writes them
    text: Vec<String>,
}

/// Every item of a finished module's kernel session, the prelude's and the imports' too, by its
/// kernel name (a `mutual` block of data types is one item, under its first type's name).
fn held(g: &antt_terms::Globals) -> BTreeMap<String, Held> {
    let print = antt_text::print::Printer::of(g, antt_terms::StackBudget::UNLIMITED);
    let defs = g.defs().iter().flatten().map(|d| {
        let held = Held {
            admission: d.admission,
            digests: [g.lookup(&d.name).expect("held")]
                .into_iter()
                .flat_map(|id| [g.iface_hash(id), g.body_hash(id)])
                .map(|h| h.expect("held").to_hex())
                .collect(),
            text: ([d.ty].into_iter().chain(d.body.term()))
                .map(|t| print.term(&[], t))
                .collect(),
        };
        (d.name.to_string(), held)
    });
    let signature = |name: &str, admission, hash: antt_text::hash::Digest| {
        let held = Held {
            admission,
            digests: vec![hash.to_hex()],
            text: Vec::new(),
        };
        (name.to_string(), held)
    };
    let datas = (g.datas().iter().flatten()).map(|d| {
        signature(
            &d.sorts[0].name,
            d.admission,
            g.data_hash(d.id).expect("held"),
        )
    });
    let records = (g.records().iter().flatten())
        .map(|r| signature(&r.name, r.admission, g.record_hash(r.id).expect("held")));
    defs.chain(datas).chain(records).collect()
}

/// [`check`], and what `then` makes of the kernel session when the module is finished.
fn check_then<T: Send + 'static>(
    src: &str,
    then: fn(&antt_terms::Globals) -> T,
) -> (Vec<(String, Status, String)>, T) {
    let under = check_under(src, false, then);
    (under.fared, under.made)
}

/// What [`check_under`] gives back.
struct Under<T> {
    /// as [`check`] has it
    fared: Vec<(String, Status, String)>,
    /// each declaration's report as `Entry::submit` gave it
    at_once: Vec<DeclReport>,
    /// and as `Entry::finish` did
    at_the_end: Vec<DeclReport>,
    /// what `then` made of the kernel session
    made: T,
    /// the declarations whose groups were installed from a record and not elaborated
    installed: Vec<String>,
    /// each module's records, of an entry that records
    records: Vec<ModuleRecords>,
    /// what the text exports
    exports: Exports,
}

/// Each exported spelling with its fixity, by spelling. What is private is not among them.
type Exports = Vec<(String, Option<Fixity>)>;

fn exported(exports: &antt_elab::scope::ModuleExports) -> Exports {
    let open = exports.names.iter().filter(|i| i.public);
    let mut names: Vec<_> = open.map(|i| (i.spelling.clone(), i.fixity)).collect();
    names.sort_by(|a, b| a.0.cmp(&b.0));
    names
}

/// The name that a text's module goes by, and how the modules that it imports are found.
#[derive(Clone, Copy)]
struct Home {
    module: &'static str,
    modules: fn() -> Box<dyn Modules>,
}

/// antt's folder.
fn antt() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// antt's own library, found by this front end's own resolver. `Cubical` is no file of it.
const LIB: Home = Home {
    module: "Cubical",
    modules: || Box::new(Lib(antt().join("lib/src"))),
};

/// [`check_then`] with or without `CheckOptions::allow_holes`, and with the reports whole as well.
fn check_under<T: Send + 'static>(
    src: &str,
    allow_holes: bool,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    check_at(LIB, src, allow_holes, then)
}

/// [`check_under`] for a module of the name, and with the resolver, that `home` says.
fn check_at<T: Send + 'static>(
    home: Home,
    src: &str,
    allow_holes: bool,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    check_as(home, src, allow_holes, None, then)
}

/// [`check_at`]. With `earlier` the entry records: it is handed those packs ([`ModuleRecords::bytes`]), installs what it
/// can of them, unchecked, and gives its own packs back.
fn check_as<T: Send + 'static>(
    home: Home,
    src: &str,
    allow_holes: bool,
    earlier: Option<Vec<Vec<u8>>>,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    let src = src.to_string();
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes,
            ..CheckOptions::on(stack)
        };
        let text = read(&src);
        // (import M): the import lines go to Entry::open, with their places in this text
        let is_import = |d: &&Sx| d.list()[0].atom().0 == "import";
        let lines: Vec<ImportLine> = (text.iter().filter(is_import))
            .map(|d| ImportLine {
                module: d.list()[1].atom().0.into(),
                at: d.at(),
            })
            .collect();
        let mut modules = (home.modules)();
        branded(|brand| {
            let opened = match &earlier {
                None => Entry::open(home.module, &lines, &mut *modules, opts),
                Some(packs) => {
                    let records = Records {
                        earlier: &packs.iter().map(Vec::as_slice).collect::<Vec<_>>(),
                    };
                    Entry::open_recording(home.module, &lines, &mut *modules, opts, records)
                }
            };
            let mut entry = opened.expect("the entry opens");
            let mut builder = entry.builder();
            let mut front = Front {
                names: NameTable::new(&src, brand),
                table: BTreeMap::new(),
                locals: Vec::new(),
                levels: Vec::new(),
                first: BTreeMap::new(),
            };
            // the prelude's names and each import's, as any front end gets them
            let prelude = entry.prelude().clone();
            front.enter(&entry, &prelude);
            for line in &lines {
                let found = entry.import(&line.module).expect("a line names it").clone();
                front.enter(
                    &entry,
                    &found.unwrap_or_else(|why| panic!("{}: {why}", line.module)),
                );
            }
            let (mut out, mut whole, mut installed) = (Vec::new(), Vec::new(), Vec::new());
            for whole_d in text.iter().filter(|d| !is_import(d)) {
                let d = whole_d.list();
                // (module M): the declarations from here on are module M's
                if d[0].atom().0 == "module" {
                    let next = entry.next_module(d[1].atom().0);
                    next.unwrap_or_else(|why| panic!("{why}"));
                    continue;
                }
                let mut cons: Vec<String> = Vec::new();
                // (section (ℓ …) (binder …) declaration …): `mod _ {ℓ …} (binder …) where`. The header is a group of its
                // own, closed once; each declaration of the body is given the block, and the block's level names before its own
                let section = (d[0].atom().0 == "section").then(|| {
                    let levels: Vec<_> = (d[1].list().iter())
                        .map(|p| {
                            front
                                .names
                                .name(&nm(p.atom().0), p.at())
                                .unwrap_or_else(|e| panic!("{e}"))
                        })
                        .collect();
                    front.levels = levels
                        .iter()
                        .map(|n| front.names.text(*n).to_string())
                        .collect();
                    let mut header = builder.module_group(&levels);
                    let params = front.binders(&mut header, d[2].list());
                    let block = header.module_header(params, d[2].at());
                    (
                        levels,
                        block.unwrap_or_else(|m| panic!("a misuse of the builder: {m}")),
                    )
                });
                let around = Around {
                    levels: section.as_ref().map_or(&[], |(levels, _)| levels),
                    blocks: section.iter().map(|(_, block)| block).collect(),
                    locals: front.locals.len(),
                };
                let body = match &section {
                    Some(_) => &d[3..],
                    None => std::slice::from_ref(whole_d),
                };
                for d in body {
                    let d = d.list();
                    let name = front.declared_name(d).0.to_string();
                    let built = front.declaration(&mut builder, &around, d, &mut cons);
                    let done = entry.submit(&front.names, &built);
                    let refused = (done.refused.iter())
                        .map(|e| format!("the session refused the group: {e:?}"));
                    // what the group declared, for the groups after it
                    for (n, id) in &done.minted {
                        let text = front.names.text(*n).to_string();
                        let denotes = match cons.contains(&text) {
                            true => Denotes::Cons(vec![*id]),
                            false => Denotes::Global(*id),
                        };
                        front.table.insert(text, denotes);
                    }
                    assert!(
                        !done.reports.is_empty() || d[0].atom().0 == "open",
                        "{name}: every group here but an accepted `open` declares something, and is reported"
                    );
                    for r in done.reports {
                        if done.installed {
                            installed.push(r.name.clone());
                        }
                        // (the whole error, for its kind and marks, and then its words in one piece)
                        let errors = (r.errors.iter()).map(|e| format!("{e:?}\n{}", e.words()));
                        let errors: Vec<String> = errors.chain(refused.clone()).collect();
                        out.push((r.name.clone(), r.status, errors.join("\n")));
                        whole.push(r);
                    }
                }
                front.locals.clear();
            }
            let finished = entry.finish(&front.names);
            Under {
                fared: out,
                at_once: whole,
                made: then(&finished.globals),
                at_the_end: finished.report.decls,
                installed,
                records: finished.records,
                exports: exported(&finished.exports),
            }
        })
    })
}

fn admitted(src: &str) {
    let reports = check(src);
    assert!(!reports.is_empty());
    for (name, status, errors) in reports {
        assert_eq!(status, Status::Admitted, "{name}: {errors}");
    }
    from_records_as_fresh(LIB, src);
}

/// Asserts that `src`, which a plain entry admits whole, fares the same in an entry that records. One more run is
/// handed that run's packs. It must install every declaration, give the same packs back and leave items of the same digests.
fn from_records_as_fresh(home: Home, src: &str) {
    let digests = |held: &BTreeMap<String, Held>| -> Vec<(String, Vec<String>)> {
        let item = |(name, held): (&String, &Held)| (name.clone(), held.digests.clone());
        held.iter().map(item).collect()
    };
    let run = |earlier: &[ModuleRecords]| {
        let packs = earlier.iter().map(|m| m.bytes.clone().expect("a pack"));
        check_as(home, src, true, Some(packs.collect()), held)
    };
    let plain = check_at(home, src, false, held);
    let first = run(&[]);
    assert_eq!(first.fared, plain.fared);
    assert_eq!(moved(&first.made, &plain.made), [""; 0]);
    assert_eq!(first.installed, [""; 0]);
    let declared: Vec<&String> = first.fared.iter().map(|(name, ..)| name).collect();
    let second = run(&first.records);
    // (the kernel holds the text's own items on trust, where in the first run it checked them)
    let own = format!("{}.", home.module);
    let on_trust: Vec<&String> = (first.made.keys())
        .filter(|name| name.starts_with(&own))
        .collect();
    assert_eq!(
        moved(&second.made, &first.made).iter().collect::<Vec<_>>(),
        on_trust
    );
    assert_eq!(second.installed.iter().collect::<Vec<_>>(), declared);
    assert_eq!(second.fared, first.fared);
    assert!(digests(&second.made) == digests(&first.made));
    assert_eq!(second.records.len(), first.records.len());
    for (a, b) in second.records.iter().zip(&first.records) {
        // (an accepted `open` has no report: the counts tell of it)
        assert_eq!(
            (&a.module, a.dropped, a.made, a.installed),
            (&b.module, 0, 0, b.made)
        );
        assert!(a.bytes == b.bytes, "{}", a.module);
    }
}

const BASE: &str = "
(data Bool () (Type 0) (true Bool) (false Bool))
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))
(def Path (-> (A (Type 0)) (a A) (b A) (Type 0))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def refl (-> (A (Type 0)) (a A) (Path A a a)) (fn A a i a))
(def Path1 (-> (A (Type 1)) (a A) (b A) (Type 1))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
";

#[test]
fn the_interval_dimensions_and_extension_types() {
    admitted(&format!(
        "{BASE}
; a line with no boundary, a path, its ends by application, a square with a partial boundary
(def line (-> (A (Type 0)) (a A) (ext (i) A)) (fn A a i a))
(def at_zero (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) A) (fn A a b p (p 0)))
(def ends (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A (p 0) (p 1))) (fn A a b p i (p i)))
(def square (-> (A (Type 0)) (a A) (ext (i j) A ((= i 0) a) ((= j 1) a))) (fn A a i j a))
(def funext
  (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (h (-> (dom A) B))
      (e (-> (x A) (Path B (f x) (h x))))
      (Path (-> (dom A) B) f h))
  (fn A B f h e i x (e x i)))
; a function that takes a dimension
(def along (-> (A (Type 0)) (a A) (i I) A) (fn A a i a))
; not cubical, but arms of this front end: products, implicit arguments found and given by name
(def pair (times (dom Bool) (dom Nat)) (tuple true zero))
(def second Nat (proj 1 pair))
(def Sig (Type 1) (times (A (Type 0)) (dom A)))
(def sig Sig (tuple Bool true))
(def idi (-> (imp A (Type 0)) (a A) A) (fn a a))
(def found Bool (idi true))
(def given Bool (idi (named A Bool) true))
"
    ));
}

#[test]
fn cofibrations_partial_elements_and_subtypes() {
    admitted(&format!(
        "{BASE}
; [φ] → A: a partial element, by a system. A proof of φ is never written: no λ binds one, no argument gives one
(def partial (-> (i I) (cof (or (= i 0) (= i 1))) Bool) (fn i (sys ((= i 0) true) ((= i 1) false))))
; 𝔽 as a binder's type, a cofibration variable in a [φ]
(def constant (-> (p F) (cof p) Bool) (fn p true))
; each cofibration former, where a term stands: an argument for a (p : 𝔽)
(def face (-> (i I) (j I) (cof (or (and (= i 0) (= j 1)) (= i 1))) Bool)
  (fn i j (constant (the-cof (or (and (= i 0) (= j 1)) (= i 1))))))
(def every (-> (j I) (cof (all i (or (= i 0) (or (= i 1) (= j 0))))) Bool)
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
(def variable (-> (p F) (cof p) Bool) (fn p (constant (the-cof p))))
; ∀ computes: the formula above holds just where j = 0
(def every-computes (-> (j I) (cof (= j 0)) Bool)
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
; [φ] standing as a type in an unnamed domain
(def proof-domain (-> (i I) (dom (prf (= i 0))) Bool) (fn i true))
; A [φ ↦ u]: the elaborator puts in_s and out_s in where a subtype meets its base
(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i true))
(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s s))
"
    ));
    // WRITTEN, they are rejected, in antt's own text as through the builder: the formers are there,
    // the elaborator's rule is not. (When the rule is written, move these two among the admitted
    // programs above.)
    for written in [
        "(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i (in_s true)))",
        "(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s (out_s s)))",
    ] {
        let reports = check(&format!("{BASE}{written}"));
        let (name, status, errors) = reports.last().unwrap();
        assert_eq!(*status, Status::Rejected, "{name}");
        assert!(errors.contains("NotYetSupported"), "{name}: {errors}");
    }
}

#[test]
fn the_kan_operations() {
    admitted(&format!(
        "{BASE}
(def transport (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
  (fn A B p a (coe 0 1 i (p i) a)))
(def sym (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A b a))
  (fn A a b p i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a))))
(def trans (-> (A (Type 0)) (a A) (b A) (c A) (p (Path A a b)) (q (Path A b c)) (Path A a c))
  (fn A a b c p q i (hcom 0 1 (p i) ((= i 0) j a) ((= i 1) j (q j)))))
(def com-const (-> (A (Type 0)) (a A) (Path A a a))
  (fn A a i (com 0 1 k A a ((= i 0) j a) ((= i 1) j a))))
; com along a line that varies, alone and with a tube over the line
(def com-line (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
  (fn A B p a (com 0 1 k (p k) a)))
(def com-tube (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) (i I) B)
  (fn A B p a i (com 0 1 k (p k) a ((= i 0) j (coe 0 j m (p m) a)))))
; it computes: coe in a closed data type is the identity
(def computes (Path Bool (transport Bool Bool (fn i Bool) true) true) (refl Bool true))
; rw: rewrite the goal along a path
(def by-rw (-> (P (-> (dom Nat) (Type 0))) (m Nat) (n Nat) (e (Path Nat m n)) (x (P n)) (P m))
  (fn P m n e x (rw e x)))
(def by-rw-back (-> (P (-> (dom Nat) (Type 0))) (m Nat) (n Nat) (e (Path Nat m n)) (x (P m)) (P n))
  (fn P m n e x (rw-back e x)))
"
    ));
}

#[test]
fn higher_inductive_types() {
    admitted(&format!(
        "{BASE}
(data S1 () (Type 0)
  (base S1)
  (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
(def loop-path (Path S1 base base) (fn i (loop i)))
; elim: the path constructor's case binds its dimension
(def flip (-> (dom S1) S1)
  (fn x (elim x (base base) (loop i (hcom 0 1 base ((= i 0) j (loop j)) ((= i 1) j base))))))
; by clauses
(fun same (-> (dom S1) S1) (((base)) base) (((loop i)) (loop i)))
; propositional truncation: a recursive path constructor over a parameter
(data Trunc ((A (Type 0))) (Type 0)
  (inc (-> (dom A) (Trunc A)))
  (squash (-> (x (Trunc A)) (y (Trunc A)) (ext (i) (Trunc A) ((= i 0) x) ((= i 1) y)))))
(def squashed (-> (A (Type 0)) (x (Trunc A)) (y (Trunc A)) (Path (Trunc A) x y))
  (fn A x y i (squash x y i)))
; a recursive function on it by clauses: the path case calls itself on the ends
(fun map-trunc (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (dom (Trunc A)) (Trunc B))
  ((A B f (inc a)) (inc (f a)))
  ((A B f (squash x y i)) (squash (map-trunc A B f x) (map-trunc A B f y) i)))
; the prelude's own truncation, by its names
(def prelude-inc (-> (A (Type 0)) (a A) (∥◌∥₁ A)) (fn A a (∣◌∣₁ a)))
(def prelude-squash (-> (A (Type 0)) (IsProp (∥◌∥₁ A))) (fn A x y i (squash₁ x y i)))
"
    ));
}

#[test]
fn v_types_and_the_preludes_equivalences() {
    admitted(&format!(
        "{BASE}
; Equiv is the prelude's: a front end finds it in Entry::prelude()
(def V-line (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (i I) (Type 0))
  (fn A B e i (V i A B e)))
(def ua (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (Path1 (Type 0) A B))
  (fn A B e i (V i A B e)))
(def into (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (a A) (i I) (V i A B e))
  (fn A B e a i (vin i a ((proj 0 e) a))))
(def out-of (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (i I) (v (V i A B e)) B)
  (fn A B e i v (vproj i v e)))
"
    ));
}

/// Level parameters, and level arguments given outright: one path type for every universe.
#[test]
fn level_parameters() {
    admitted(
        "
(def (Path l) (-> (A (Type l)) (a A) (b A) (Type l)) (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def (refl l) (-> (A (Type l)) (a A) (Path (levels l) A a a)) (fn A a i a))
(data Unit () (Type 0) (tt Unit))
(def at_zero (Path (levels 0) Unit tt tt) (refl (levels 0) Unit tt))
(def at-one (Path (levels 1) (Type 0) Unit Unit) (refl (levels 1) (Type 0) Unit))
",
    );
}

/// antt's own library, imported. The path vocabulary, `◌≃◌` with its lemmas and univalence are
/// definitions of `lib`, not of the prelude, so a front end that wants them by name gives
/// `Entry::open` import lines and a resolver.
#[test]
fn the_librarys_paths_and_univalence_by_import() {
    admitted(
        "
(import std.Path) (import std.Equiv) (import std.Univalence)
(data Bool () (Type 0) (true Bool) (false Bool))
; operators are names like any other: ◌≡◌ a b, with its implicit A found
(def same (◌≡◌ true true) refl)
(def back (-> (a Bool) (b Bool) (p (◌≡◌ a b)) (◌≡◌ b a)) (fn a b p (sym p)))
(def both (-> (a Bool) (b Bool) (c Bool) (p (◌≡◌ a b)) (q (◌≡◌ b c)) (◌≡◌ a c)) (fn a b c p q (◌∙◌ p q)))
(def moved (-> (A (Type 0)) (B (Type 0)) (p (◌≡◌ A B)) (a A) B) (fn A B p a (transport p a)))
(def pointwise (-> (f (-> (dom Bool) Bool)) (h (-> (dom Bool) Bool)) (e (-> (x Bool) (◌≡◌ (f x) (h x)))) (◌≡◌ f h))
  (fn f h e (fun_ext e)))
; univalence, and that it computes at a closed type
(def by-ua (◌≡◌ Bool Bool) (ua (id_equiv Bool)))
(unfolding (transport) (def computes (◌≡◌ (transport by-ua true) true) refl))
",
    );
}

/// The ported separation logic, `port/seplogic` over `lib` and `port/collections`, as the port's own project file
/// declares the three. The text's module counts as one more module of the library `seplogic`, though
/// no file of that name is there: it imports as the port's files do, `seplogic.…` for the port's
/// modules, `std.…` and `collections.…` for its dependencies'.
const IN_THE_PORT: Home = Home {
    module: "Front.Logic",
    modules: || {
        let file = antt().join("port/seplogic/antt-project.json");
        let project = Project::read(&file).unwrap_or_else(|why| panic!("{why}"));
        let root = project.library("seplogic").expect("the file declares it");
        Box::new(ProjectModules::new(project, root))
    },
};

/// The resolver of a library `front`, which depends on the port's three libraries.
fn over_seplogic() -> ProjectModules {
    let file = antt().join("port/seplogic/antt-project.json");
    let mut project = Project::read(&file).unwrap_or_else(|why| panic!("{why}"));
    let root = project.libraries.len();
    let front = Library::of_files("front", "no-such-folder", (0..root).collect());
    project.libraries.push(front);
    ProjectModules::new(project, root)
}

/// The same port under a library of the front end's own, which holds no antt file and has no folder.
/// It is added to the project as data, and no file is written. The port is a dependency now, so
/// its modules are `seplogic.…`. Dependencies are strict: to import `std.…` itself
/// the front end's library declares `std` too.
const OVER_THE_PORT: Home = Home {
    module: "Front.Logic",
    modules: || Box::new(over_seplogic()),
};

/// How `text` fares in each of the two homes. Its `@SL.` stands for the port's `seplogic.`, the
/// whole name, which is read alike in either home. Every declaration must be admitted, but for one named `wrong`, which
/// must be rejected for a type that does not match.
fn over_the_port(text: &str) {
    let sl = "seplogic.";
    for home in [IN_THE_PORT, OVER_THE_PORT] {
        let fared = check_at(home, &text.replace("@SL.", sl), false, |_| ()).fared;
        assert!(fared.iter().any(|(name, ..)| name == "wrong"));
        assert!(fared.iter().any(|(name, ..)| name != "wrong"));
        for (name, status, errors) in fared {
            if name == "wrong" {
                assert_eq!(status, Status::Rejected, "{sl}: {name}");
                assert!(errors.contains("TypeMismatch"), "{sl}: {errors}");
            } else {
                assert_eq!(status, Status::Admitted, "{sl}: {name}: {errors}");
            }
        }
    }
}

/// The abstract interface of a logic of bunched implications. The statement is made of the
/// interface's projections, applied; the proof, of its laws.
#[test]
fn the_ported_bi_interface_by_import() {
    const COMMUTES: &str = "(-> (PROP (Type u)) (B (BiClass (levels u l) PROP)) (P PROP) (Q PROP)
      ((field Entails (field base B)) ((field and (field base B)) P Q) ((field and (field base B)) Q P)))";
    over_the_port(&format!(
        "
(import @SL.Bi.Class)
(def (and-commutes u l) {COMMUTES}
  (fn PROP B P Q (and_intro B (and_elim_r B) (and_elim_l B))))
; the first law gives P where Q is wanted
(def (wrong u l) {COMMUTES}
  (fn PROP B P Q (and_intro B (and_elim_l B) (and_elim_l B))))
"
    ));
}

/// Tree shares. The values on the right were worked out by hand from the port's clauses. The join of
/// `node (leaf true) (leaf false)` and `node (leaf false) (leaf true)` is
/// `node (leaf true) (leaf true)`, which `BinTree.reduce` collapses to `leaf true`. And the full share's
/// left part is the left half.
#[test]
fn the_ported_tree_shares_by_import() {
    over_the_port(
        "
(import @SL.Ra.TreeShare) (import std.Path) (import std.Bool)
; a lemma of the port, used
(def the-halves-join (◌≡◌ (sup left_half right_half) top)
  left_half-sup-right_half)
; the operations compute, where the definitions that they are made of are unfolded
(unfolding (sup left_half right_half BinTree.sup BinTree.reduce BinTree.mk ◌||◌)
  (def the-join-computes
    (Path BinTree (proj 0 (sup left_half right_half)) (leaf true)) refl))
(unfolding (left top left_half rel BinTree.rel BinTree.reduce BinTree.mk)
  (def the-split-computes
    (Path BinTree (proj 0 (left top)) (node (leaf true) (leaf false))) refl))
(unfolding (sup left_half right_half BinTree.sup BinTree.reduce BinTree.mk ◌||◌)
  (def wrong
    (Path BinTree (proj 0 (sup left_half right_half)) (leaf false)) refl))
",
    );
}

/// The monad of predicate transformers: its left unit law computes at a postcondition, and `pure`
/// satisfies the frame rule's hypothesis at the model's assertions, over any partial commutative
/// semigroup.
#[test]
fn the_ported_predicate_transformers_by_import() {
    over_the_port(
        "
(import @SL.Sem.Wpt) (import @SL.Ra.Pcs) (import @SL.Bi.Basic) (import std.Path)
(import @SL.Sem.Wpt.Frameable)
(unfolding (OrdCont.bind OrdCont.pure)
  (def (the-unit-law-computes u v k)
    (-> (L (Type u)) (le (-> (dom L) (dom L) (Type k))) (A (Type v)) (a A) (Q (-> (dom A) L))
        (Path L ((field apply (OrdCont.bind le (OrdCont.pure le a) (fn x (OrdCont.pure le x)))) Q) (Q a)))
    (fn L le A a Q refl)))
(def (pure-frames l v)
  (-> (M (Type l)) (S (Pcs M)) (A (Type v)) (a A)
      (Frameable S (OrdCont.pure (fn P Q (Entails P Q)) a)))
  (fn M S A a (pure S a)))
; a postcondition where a value is wanted
(def (wrong u v k)
  (-> (L (Type u)) (le (-> (dom L) (dom L) (Type k))) (A (Type v)) (a A) (Q (-> (dom A) L))
      (Path L ((field apply (OrdCont.pure le Q)) Q) (Q a)))
  (fn L le A a Q refl))
",
    );
}

/// A library of the front end's own over the port and over antt's own library, which is named `std`: here
/// that library's modules are `std.Identity`, `std.Path` and so on. Rattle's own unit is named `std` too.
/// The text's first module is `std.Prelude`, which is none of antt's: no module of the text can have the
/// name of one that the import lines load.
const OVER_THE_PORT_AND_THE_LIBRARY: Home = Home {
    module: "std.Prelude",
    modules: || Box::new(over_seplogic()),
};

/// A module that mentions nothing of what [`SHARES`] imports. Its equality is `Id` at `Type 0` alone.
const NOTHING_IMPORTED: &str = "
(def ◌==◌ (-> (imp A (Type 0)) (dom A) (dom A) (Type 0)) (fn (imp A) a b (Id A a b)))
(data Two () (Type 0) (one Two) (two Two))
(def one-is-one (◌==◌ one one) refl)
";

/// Two laws of the port's tree shares, stated by the inductive `Id`. The port proves them as paths, which
/// `std.Identity`'s `path_to_id` takes. One import line for each module whose names are mentioned.
const SHARES: &str = "
(import seplogic.Ra.TreeShare) (import collections.Part) (import std.Identity)
(module std.Theories.Share)
; every positive tree share is the composite of its left and right parts
(def left_op_right
  (-> (q PosShare)
      (Id (Part PosShare)
          (PosShare.op (PosShare.left q) (PosShare.right q)) (some q)))
  (fn q (path_to_id (PosShare.left_op_right q))))
; the full share composes with no share
(def full-op
  (-> (q PosShare) (Id (Part PosShare) (PosShare.op full_share q) none))
  (fn q (path_to_id (full_share-op q))))
(module refs.main)
(def at-the-full-share
  (Id _ (PosShare.op (PosShare.left full_share) (PosShare.right full_share)) (some full_share))
  (left_op_right full_share))
; the left part twice
(def wrong
  (-> (q PosShare)
      (Id (Part PosShare)
          (PosShare.op (PosShare.left q) (PosShare.left q)) (some q)))
  (fn q (path_to_id (PosShare.left_op_right q))))
; the type of partial shares lies in Type 1, and ◌==◌ is for Type 0
(def wrong-universe
  (-> (q PosShare)
      (◌==◌ (PosShare.op (PosShare.left q) (PosShare.right q)) (some q)))
  (fn q (path_to_id (PosShare.left_op_right q))))
; the first law in Type 0: the composite is defined, and its value is q
(def the-composite-is-defined
  (-> (q PosShare)
      (times (h (Dom (PosShare.op (PosShare.left q) (PosShare.right q))))
             (dom (◌==◌ (get (PosShare.op (PosShare.left q) (PosShare.right q)) h) q))))
  (fn q (tuple (proj 0 (PosShare.mem_left_op_right q)) (path_to_id (proj 1 (PosShare.mem_left_op_right q))))))
";

/// The entry is opened the way Rattle opens its own: it records, installs on the caller's grant, allows
/// holes, and holds several modules, named as Rattle names a file's module. But it has import lines, and
/// Rattle's has none.
#[test]
fn the_ported_tree_share_laws_by_the_inductive_identity_fresh_and_from_records() {
    let run = |text: &str, earlier: &[ModuleRecords]| {
        let packs = earlier.iter().map(|m| m.bytes.clone().expect("a pack"));
        let home = OVER_THE_PORT_AND_THE_LIBRARY;
        let under = check_as(home, text, true, Some(packs.collect()), |g| {
            // (the imported modules of the ports hold declarations that rest on the built-in axioms)
            let mut trust = antt_elab::session::trust_but_for_idle_axioms(g);
            (trust.assumed).retain(|name| !BUILT_IN_AXIOMS.contains(&&**name));
            (trust, held(g))
        });
        assert!(under.records.iter().all(|m| m.dropped == 0));
        under
    };
    // The two runs fared alike, gave the same packs, and left the same items in the kernel.
    type Run = Under<(antt_terms::globals::TrustReport, BTreeMap<String, Held>)>;
    let alike = |a: &Run, b: &Run| {
        assert_eq!(a.fared, b.fared);
        assert_eq!(a.records.len(), b.records.len());
        for (a, b) in a.records.iter().zip(&b.records) {
            assert_eq!(a.module, b.module);
            assert!(a.bytes == b.bytes, "{}", a.module);
        }
        let digests = |r: &Run| -> Vec<(String, Vec<String>)> {
            let item = |(name, held): (&String, &Held)| (name.clone(), held.digests.clone());
            r.made.1.iter().map(item).collect()
        };
        assert!(digests(a) == digests(b));
    };
    let whole = format!("{NOTHING_IMPORTED}{SHARES}");

    let first = run(&whole, &[]);
    let mut admitted = Vec::new();
    for (name, status, errors) in &first.fared {
        let why = match name.as_str() {
            "wrong" => "TypeMismatch",
            "wrong-universe" => {
                "must be a type in `Type 0`, but the one found for it is in `Type 1`"
            }
            _ => {
                assert_eq!(*status, Status::Admitted, "{name}: {errors}");
                admitted.push(name.clone());
                continue;
            }
        };
        assert_eq!(*status, Status::Rejected, "{name}");
        assert!(errors.contains(why), "{name}: {errors}");
    }
    assert_eq!(admitted.len() + 2, first.fared.len());
    assert_eq!(first.installed, [""; 0]);
    assert!(crate::session::kernel::is_clean(&first.made.0));
    let modules: Vec<&str> = first.records.iter().map(|m| m.module.as_str()).collect();
    assert_eq!(modules, ["std.Prelude", "std.Theories.Share", "refs.main"]);

    // Handed the first run's packs, a run installs all that was admitted.
    let second = run(&whole, &first.records);
    assert_eq!(second.installed, admitted);
    alike(&second, &first);
    // On trust is what was installed. What was imported the kernel checked, in this run too.
    let own =
        |item: &std::sync::Arc<str>| modules.iter().any(|m| item.starts_with(&format!("{m}.")));
    let trust = &second.made.0;
    assert!(!trust.on_trust.is_empty() && trust.on_trust.iter().all(own));
    assert!(trust.assumed.is_empty());

    // A pack made under no import line serves under these.
    let alone = run(NOTHING_IMPORTED, &[]);
    let third = run(&whole, &alone.records);
    assert_eq!(third.installed, ["◌==◌", "Two", "one-is-one"]);
    alike(&third, &first);
}

/// What a front end reaches with NO cubical former at all:
/// here names, universes, application, λ, Π, data and clauses. The prelude's `IsProp A` unfolds to
/// a function into a path type, and the ordinary λ, checked against a path type, binds a
/// dimension; a dimension variable is mentioned like any local. No `0` or `1`, no path type of
/// one's own, no Kan operation.
#[test]
fn what_plain_lambda_and_application_reach() {
    admitted(
        "
(data Unit () (Type 0) (tt Unit))
(def constant-path (-> (A (Type 0)) (h (IsProp A)) (IsProp A)) (fn A h x y i (h x y i)))
; (a clause cannot take the path's dimension as a pattern: it is bound on the right)
(fun unit-is-prop (IsProp Unit) (((tt) (tt)) (fn i tt)))
",
    );
}

/// A constructor is named by its candidate set, a path constructor too. Named the way a definition
/// is, it is the front end's mistake, and the session says so. (It does not reach the elaborator,
/// which would blame antt.)
#[test]
fn a_constructor_named_the_way_a_definition_is_is_refused_by_the_session() {
    for wrong in [
        "(def wrong S1 (as-global base))",
        "(def wrong (Path S1 base base) (fn i ((as-global loop) i)))",
        "(def wrong (-> (A (Type 0)) (a A) (∥◌∥₁ A)) (fn A a (op-global ∣◌∣₁ a)))",
    ] {
        let reports = check(&format!(
            "{BASE}
(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
{wrong}"
        ));
        let (name, status, errors) = reports.last().unwrap();
        assert_eq!(
            (name.as_str(), *status),
            ("wrong", Status::Rejected),
            "{errors}"
        );
        assert!(errors.contains("the session refused the group"), "{errors}");
        assert!(
            errors.contains("is a constructor, and is named here the way a definition is"),
            "{errors}"
        );
        assert!(!errors.contains("Internal"), "{errors}");
    }
}

/// A tactic is no term, and a call names a tactic, one of its shapes, and as many arguments as the shape takes. Anything else
/// is the front end's mistake, and the session says so.
#[test]
fn a_tactic_misused_is_refused_by_the_session() {
    for (wrong, said) in [
        (
            "(def wrong Nat rw)",
            "`rw` is a tactic, and is named here the way a definition is",
        ),
        (
            "(def wrong Nat (tactic Nat 0 zero zero))",
            "`Nat` is called as a tactic (`Group::tactic`), but it is not one",
        ),
        (
            "(def wrong Nat (tactic rw 3 zero zero))",
            "a call of the tactic `rw` names its shape number 3, counted from 0, and has 2 argument(s); the tactic has 3 shape(s)",
        ),
        (
            "(def wrong Nat (tactic rw 1 zero))",
            "a call of the tactic `rw` names its shape number 1, counted from 0, and has 1 argument(s)",
        ),
    ] {
        let reports = check(&format!("{BASE}\n{wrong}"));
        let (name, status, errors) = reports.last().unwrap();
        assert_eq!(
            (name.as_str(), *status),
            ("wrong", Status::Rejected),
            "{errors}"
        );
        assert!(errors.contains("the session refused the group"), "{errors}");
        assert!(errors.contains(said), "{errors}");
        assert!(!errors.contains("Internal"), "{errors}");
    }
}

/// A numeral that a front end builds with `Group::numeral` is a number wherever it stands, `0` and
/// `1` too. It is read by the type expected, and refused wherever a dimension is expected, where
/// the node of `Group::dim` is taken.
#[test]
fn a_numeral_is_a_number_wherever_it_stands() {
    const S1: &str =
        "(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
(def along (-> (i I) Nat) (fn i zero))";
    admitted(&format!(
        "{BASE}
(def none (Path Nat zero (num 0)) (refl Nat zero))
(def one (Path Nat (suc zero) (num 1)) (refl Nat (suc zero)))
(def two (Path Nat (suc (suc zero)) (num 2)) (refl Nat (suc (suc zero))))
; leading zeros mean nothing
(def none-at-length (Path Nat zero (num 000)) (refl Nat zero))
(def one-at-length (Path Nat (suc zero) (num 001)) (refl Nat (suc zero)))
; the node of `Group::dim` is the number too, where a term is checked against a type
(def either (Path Nat (num 1) 1) (refl Nat 1))"
    ));
    for place in [
        "(def here (-> (p (Path Nat zero zero)) Nat) (fn p (p END)))",
        "(def here Nat (along END))",
        "(def here S1 (loop END))",
        "(def here (-> (n Nat) Nat) (fn n (coe END 1 i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (coe 0 END i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (hcom END 1 n)))",
        "(def here (-> (n Nat) Nat) (fn n (hcom 0 END n)))",
        "(def here (-> (n Nat) Nat) (fn n (com END 1 i Nat n)))",
        "(def here (-> (n Nat) Nat) (fn n (com 0 END i Nat n)))",
        "(def here (-> (A (Type 0)) (B (Type 0)) (e (Equiv A B)) (Type 0)) (fn A B e (V END A B e)))",
    ] {
        for end in ["0", "1"] {
            // (`V 1 A B e` is refused with either node: its first type stands under a face that cannot hold)
            if !(place.contains("(V END") && end == "1") {
                admitted(&format!("{BASE}{S1}{}", place.replace("END", end)));
            }
            let number = place.replace("END", &format!("(num {end})"));
            let reports = check(&format!("{BASE}{S1}{number}"));
            let (name, status, errors) = reports.last().unwrap();
            assert_eq!(
                (name.as_str(), *status),
                ("here", Status::Rejected),
                "{number}: {errors}"
            );
            let words = format!("is expected here, and this `{end}` is a number");
            assert!(
                errors.contains("TypeMismatch") && errors.contains(&words),
                "{number}: {errors}"
            );
        }
    }
    // where the node must say its own type, it cannot, and the words are the numeral's
    let reports = check(&format!("{BASE}(def here (num 0) zero)"));
    let (_, status, errors) = reports.last().unwrap();
    assert_eq!(*status, Status::Rejected, "{errors}");
    assert!(
        errors.contains("CannotInfer") && errors.contains("a numeral takes its meaning"),
        "{errors}"
    );
}

/// The MECHANISM by which a fact is carried from one representation of the numbers to another.
/// The two types here are both unary, with the constructors renamed, so
/// it is no change of representation: for that see
/// `laws_carried_from_unary_to_binary_numbers_by_import`. The steps: the maps by clauses,
/// their round trips by induction, `lib`'s `Iso` by a record literal, `iso_to_path` for the path
/// between the types, and `subst` to carry a fact about the one (that it is a set, which
/// `hlevel` proves) to the other. A value carried over computes.
#[test]
fn a_fact_carried_along_an_isomorphism_of_two_types_of_numbers() {
    admitted(
        "
(import std.Path) (import std.Equiv) (import std.Univalence)
(data N () (Type 0) (z N) (s (-> (dom N) N)))
(def N-is-set (IsSet N) (tactic hlevel 1))
(data M () (Type 0) (o M) (t (-> (dom M) M)))
(fun to (-> (dom N) M) (((z)) o) (((s n)) (t (to n))))
(fun from (-> (dom M) N) (((o)) z) (((t m)) (s (from m))))
(fun to-from (-> (m M) (◌≡◌ (to (from m)) m)) (((o)) refl) (((t m)) (ap t (to-from m))))
(fun from-to (-> (n N) (◌≡◌ (from (to n)) n)) (((z)) refl) (((s n)) (ap s (from-to n))))
(def iso (Iso N M) (record (fun to) (inv from) (rinv to-from) (linv from-to)))
(def same-type (◌≡◌ N M) (iso_to_path iso))
; the fact, carried
(def M-is-set (IsSet M) (subst IsSet same-type N-is-set))
; a value, carried: it computes to its image under the map
(unfolding (transport) (def two-carried (◌≡◌ (transport same-type (s (s z))) (t (t o))) refl))
",
    );
}

/// A real change of representation, by import: `lib`'s `Binary` has the numbers in bijective base 2,
/// the path `ℕ≡Bin`, addition and its laws carried along it from the unary numbers, and a fast
/// addition on the digits that inherits them. A front end names them like anything else of `lib`:
/// here a law of each addition used at two numerals, a sum computed by each, and one more fact
/// carried across, that the type is a set.
#[test]
fn laws_carried_from_unary_to_binary_numbers_by_import() {
    admitted(
        "
(import std.Path) (import std.Nat) (import std.Binary)
(def five Bin (b1 (b2 b0)))
(def nine Bin (b1 (b2 (b1 b0))))
; 5 + 9 = 9 + 5, from the law that was proved for the unary numbers only
(def commutes (◌≡◌ (◌+ᵇ◌ five nine) (◌+ᵇ◌ nine five)) (+ᵇ_comm five nine))
(def fast-commutes (◌≡◌ (◌+ᶠ◌ five nine) (◌+ᶠ◌ nine five)) (+ᶠ_comm five nine))
; 5 + 9 = 14, by computation, through the unary numbers and on the digits
(unfolding (◌+ᵇ◌ add_along double from_ℕᵇ sucᵇ to_ℕᵇ ℕ≅Bin ◌+◌)
  (def fourteen (◌≡◌ (◌+ᵇ◌ five nine) (b2 (b2 (b2 b0)))) refl))
(unfolding (sucᵇ) (def fast-fourteen (◌≡◌ (◌+ᶠ◌ five nine) (b2 (b2 (b2 b0)))) refl))
; that the unary numbers are a set, carried to the binary ones
(def Bin-set (IsSet Bin) (subst IsSet ℕ≡Bin ℕ_set))
",
    );
}

/// Function extensionality for the INDUCTIVE identity type, `Id`, in which a host's theories may state
/// their equations: across `lib`'s bridge, `id_to_path` and `path_to_id`, with `fun_ext` between. The
/// statement names nothing cubical; only the proof does. (The proof is a formal coercion in `Id`
/// and never `refl`. A `J` or a match on it is not stuck: antt's eliminator computes on it, by a
/// coercion in the motive; `fixtures/accept/indexed-families/CanonicityThroughId.core.antt`.)
#[test]
fn function_extensionality_for_the_inductive_identity_type() {
    admitted(
        "
(import std.Path) (import std.Identity)
(def id_fun_ext
  (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (h (-> (dom A) B))
      (e (-> (x A) (Id B (f x) (h x))))
      (Id (-> (dom A) B) f h))
  (fn A B f h e (path_to_id (fun_ext (fn x (id_to_path (e x)))))))
",
    );
}

const WITH_HOLES: &str = "
; a path to fill: the goal has a context, a type and a boundary
(def half (-> (b Bool) (Path Bool b b)) (fn b i (? rest)))
; mentions it, and has no hole of its own
(def uses (Path Bool true true) (half true))
; rests on it at one remove, and does not mention it
(def further (Path Bool true true) uses)
; rests on nothing with a hole
(def apart Bool true)
";

/// A hole is a node like any other (`Group::hole`), and what it leaves is in its declaration's
/// report. Here one stands under a dimension, where a path's two ends bound what may fill it. The
/// context, the type and the boundary come back as TEXT, in antt's own syntax: a front end that
/// shows them shows antt's spelling of its user's terms. The hole's name and place are the front
/// end's own.
///
/// A name that the module declares comes back as it is written inside the module, `Bool`, as for a
/// module written in antt's own text.
#[test]
fn a_hole_comes_back_as_a_goal_with_its_context_its_type_and_its_boundary() {
    let src = format!("{BASE}{WITH_HOLES}");
    let reports = check_with_holes(&src, false).at_once;
    let half = reports.iter().find(|r| r.name == "half").expect("reported");
    assert_eq!(half.status, Status::HasHoles, "{:?}", half.errors);
    let [goal] = &half.goals[..] else {
        panic!("one hole, one goal: {:?}", half.goals);
    };
    assert_eq!(goal.id, "half/?0");
    assert_eq!(goal.name.as_deref(), Some("rest"));
    assert_eq!(
        &src[goal.span.start as usize..goal.span.end as usize],
        "(? rest)"
    );
    let context: Vec<(&str, Option<&str>)> = (goal.context.iter())
        .map(|e| (&*e.name, e.ty.as_ref().map(|t| &*t.glued)))
        .collect();
    assert_eq!(context, [("b", Some("Bool")), ("i", Some("𝕀"))]);
    assert_eq!(goal.goal.as_ref().map(|t| &*t.glued), Some("Bool"));
    let boundary: Vec<(&str, Option<&str>)> = (goal.boundary.iter())
        .map(|f| (&*f.face, f.term.as_ref().map(|t| &*t.glued)))
        .collect();
    assert_eq!(boundary, [("i = 0", Some("b")), ("i = 1", Some("b"))]);
}

/// What a hole does to the declarations after it. Without `CheckOptions::allow_holes` nothing of
/// a declaration with a hole reaches the kernel, and whoever mentions it is not checked. With the
/// option it stands by its type alone, as an assumption, and its users are checked against that.
/// It stands so only if its type is whole and its holes are all that is
/// undetermined: see `CheckOptions::allow_holes`, and the test after the next.
///
/// Three things then say so: the report of the declaration itself, the report of each that rests
/// on it, at whatever remove, and the kernel's own list. So a report that names no hole is of a
/// declaration under which none stands. The reports of `Entry::submit` say it at once.
#[test]
fn under_allow_holes_a_definition_with_a_hole_stands_by_its_type_and_is_listed() {
    let src = format!("{BASE}{WITH_HOLES}");
    let of = |reports: &[DeclReport], name: &str| {
        let r = reports.iter().find(|r| r.name == name).expect("reported");
        (r.status, r.assumed, r.depends_on_holes.clone())
    };
    let told = |allowed: bool| {
        let told = check_with_holes(&src, allowed);
        let of = |name| of(&told.at_the_end, name);
        let four = [of("half"), of("uses"), of("further"), of("apart")];
        (four, told.made)
    };
    let none = Vec::<String>::new;
    let ([half, uses, further, apart], assumed) = told(false);
    assert_eq!(half, (Status::HasHoles, false, none()));
    assert_eq!(uses, (Status::Skipped, false, none()));
    assert_eq!(further, (Status::Skipped, false, none()));
    assert_eq!(apart, (Status::Admitted, false, none()));
    assert_eq!(assumed, none());
    let ([half, uses, further, apart], assumed) = told(true);
    assert_eq!(half, (Status::HasHoles, true, none()));
    assert_eq!(uses, (Status::Admitted, false, vec!["half".to_string()]));
    assert_eq!(further, (Status::Admitted, false, vec!["half".to_string()]));
    assert_eq!(apart, (Status::Admitted, false, none()));
    assert_eq!(assumed, ["Cubical.half"]);
    let told = check_with_holes(&src, true);
    for name in ["half", "uses", "further", "apart"] {
        assert_eq!(
            of(&told.at_once, name),
            of(&told.at_the_end, name),
            "{name}"
        );
    }
}

/// A hole with contents: antt tries them against the type and each face, and says whether they
/// fit. The declaration has a hole either way.
#[test]
fn the_contents_of_a_hole_are_tried_against_its_type_and_its_boundary() {
    let tried = |contents: &str| {
        let src = format!("{BASE}(def half (-> (b Bool) (Path Bool b b)) (fn b i (! {contents})))");
        let reports = check_with_holes(&src, false).at_once;
        let half = reports.last().expect("reported");
        assert_eq!(half.status, Status::HasHoles, "{:?}", half.errors);
        let probe = half.goals[0].probe.clone().expect("a hole with contents");
        (probe.fits, probe.refusal.map(|r| r.kind))
    };
    assert_eq!(tried("b"), (true, None));
    // of the right type, and not the path's ends
    assert_eq!(
        tried("true"),
        (false, Some(ElabErrorKind::BoundaryMismatch))
    );
    assert_eq!(
        tried("zero"),
        (false, Some(ElabErrorKind::ConstructorOfWrongType))
    );
}

/// An `open` admits nothing, and the front end builds the opened value again at each use. antt's
/// own text takes only a name and projections there; the builder takes any node. A hole in it is
/// reported under the first opened name, so that no module with a hole in it reads as whole.
#[test]
fn a_hole_in_the_value_that_an_open_opens_is_reported() {
    let src = "(record R () (Type 0) (x (Unit (levels 0))))(def u R (record (x (tt (levels 0)))))(open x R (! u))";
    for allowed in [false, true] {
        let told = check_with_holes(src, allowed);
        let x = told.at_the_end.last().expect("reported");
        assert_eq!((x.name.as_str(), x.status), ("x", Status::HasHoles));
        assert_eq!((x.goals.len(), x.assumed), (1, false), "{:?}", x.goals);
        assert!(told.made.is_empty(), "nothing is assumed: {:?}", told.made);
    }
}

/// A refusal that spells out what to write instead spells it in antt's syntax, and sets none of
/// the front end's own text into it. Here a face mentions a dimension bound outside the type.
#[test]
fn a_remedy_in_antts_syntax_holds_none_of_the_front_ends_text() {
    let fared = check(&format!(
        "{BASE}
(def outer (-> (A (Type 0)) (a A) (k I) (Type 0))
  (fn A a k (ext (i) (-> (dom Bool) A) ((= k 0) (fn x a)))))
"
    ));
    let (_, status, errors) = fared.last().expect("reported");
    assert_eq!(*status, Status::Rejected);
    assert!(errors.contains("ExtBoundaryScope"), "{errors}");
    // the family as antt prints it, the face's value left open
    assert!(errors.contains("[ k = 0 ↦ … ]"), "{errors}");
    assert!(errors.contains("Bool → A"), "{errors}");
    for theirs in ["(-> (dom Bool) A)", "(= k 0)", "(fn x a)"] {
        assert!(!errors.contains(theirs), "{theirs}: {errors}");
    }
}

/// Where a TYPE stands, a hole is a goal, and a definition with one in its signature is not admitted, with the option
/// too. A `_` there is a blank and no goal. A definition WHOSE VALUE is a type may have a hole for it, and is admitted by its signature.
#[test]
fn a_hole_where_a_type_stands_is_a_goal_and_is_never_admitted() {
    let src = format!(
        "{BASE}
(def signature ? true)
(def codomain (-> (b Bool) ?) (fn b b))
(def domain (-> (x _) Bool) (fn x true))
(def value (Type 0) ?)
(def at-it value ?)
"
    );
    let reports = check_with_holes(&src, true).at_the_end;
    let of = |name: &str| reports.iter().find(|r| r.name == name).expect("reported");
    for name in ["signature", "codomain"] {
        let r = of(name);
        assert_eq!((r.status, r.assumed), (Status::HasHoles, false), "{name}");
        assert!(r.errors.is_empty(), "{name}: {:?}", r.errors);
        assert_eq!(r.goals.len(), 1, "{name}");
    }
    // (a blank that nothing decides)
    let r = of("domain");
    assert_eq!(r.status, Status::Unsolved);
    assert!(r.goals.is_empty() && !r.assumed);
    for name in ["value", "at-it"] {
        let r = of(name);
        assert_eq!((r.status, r.assumed), (Status::HasHoles, true), "{name}");
        assert_eq!(r.goals.len(), 1, "{name}");
    }
    assert_eq!(of("at-it").depends_on_holes, ["value"]);
}

/// `a == b` from its two ends alone. `Group::ext` wants the type: a `_` there is a blank, which the ends do not
/// decide, so the definition is not admitted. A definition with the type as an implicit argument finds it, as
/// `lib`'s `◌≡◌` does (which has a level parameter too). It is one definition, and needs no import.
#[test]
fn a_path_type_from_its_two_ends_alone() {
    let fared = check(&format!(
        "{BASE}
(def closed (ext (i) _ ((= i 0) true) ((= i 1) true)) (fn i true))
(def open (-> (b Bool) (ext (i) _ ((= i 0) b) ((= i 1) b))) (fn b i b))
"
    ));
    for (name, status, _) in &fared[fared.len() - 2..] {
        assert_eq!(*status, Status::Unsolved, "{name}");
    }
    admitted(&format!(
        "{BASE}
(def Eq (-> (imp A (Type 0)) (a A) (b A) (Type 0))
  (fn (imp A) a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def closed (Eq true true) (fn i true))
(def open (-> (b Bool) (Eq b b)) (fn b i b))
(def pointwise (-> (f (-> (dom Bool) Nat)) (h (-> (dom Bool) Nat)) (e (-> (x Bool) (Eq (f x) (h x)))) (Eq f h))
  (fn f h e i x (e x i)))
"
    ));
}

/// What the kernel holds for a module written in antt's own syntax, and what the module exports: an
/// entry that declares nothing imports it. Kernel names begin with the module's name, so to be
/// compared with a module that was built it has to bear that module's name.
fn held_of_antt_text(
    module: &'static str,
    text: &'static str,
) -> (BTreeMap<String, Held>, Exports) {
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let mut modules = MemoryModules([(module.into(), text.into())].into_iter().collect());
        let line = ImportLine {
            module: module.into(),
            at: Span::new(0, module.len()),
        };
        let (exports, finished) = branded(|brand| {
            let entry =
                Entry::open("Importer", &[line], &mut modules, opts).expect("the entry opens");
            let found = entry.import(module).expect("a line names it").as_ref();
            let exports = exported(found.expect("the module is loaded"));
            // (the importer's whole text is the module's name, where the import line points)
            (exports, entry.finish(&NameTable::new(module, brand)))
        });
        for m in &finished.imported {
            assert!(m.stopped.is_none(), "{}: {:?}", m.name, m.stopped);
            for d in &m.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        }
        (held(&finished.globals), exports)
    })
}

/// The first program of the test below, in antt's own syntax.
const IN_ANTT: &str = "
data Nat : Type 0 where
  zero : Nat
  suc : Nat → Nat

data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev Path : (A : Type 0) (a : A) (b : A) → Type 0
Path = λ A a b. (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev sym : (A : Type 0) (a : A) (b : A) (p : Path A a b) → Path A b a
sym = λ A a b p i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

abbrev two : Nat
two = suc (suc zero)

abbrev four : Nat
four = double two
";

/// The names of the items that two sessions do not hold alike.
fn moved(a: &BTreeMap<String, Held>, b: &BTreeMap<String, Held>) -> Vec<String> {
    let alike = |n: &String| match (a.get(n), b.get(n)) {
        (Some(x), Some(y)) => x.admission == y.admission && x.digests == y.digests,
        _ => false,
    };
    let names: std::collections::BTreeSet<&String> = a.keys().chain(b.keys()).collect();
    (names.into_iter().filter(|n| !alike(n)).cloned()).collect()
}

/// Whether two texts put the same items into the kernel can be asked of the kernel.
/// `Finished::globals` is the kernel session, and each item in it carries the digests the kernel took
/// when it admitted the item. They leave out places and the names of bound variables (but not of a
/// record's parameters), and name other items by name.
///
/// Equal digests under equal names mean equal terms. A digest that differs shows less: the two
/// terms may still read the same. It is of the term as elaborated, so the order of faces shows in
/// it, and so does which subterms are shared, which writing out an argument that antt would have
/// found can change (docs/export-format.md, "What a digest identifies"). Two builds of antt may
/// elaborate one text differently: compare runs of one build.
///
/// In no digest: which binders are implicit, what an implicit binder is called (`{x = e}` goes by
/// that), what is private, fixities. So equal digests do not show that text which uses these items
/// afterward elaborates the same.
#[test]
fn what_the_kernel_holds_can_be_compared_between_two_texts() {
    let one = "
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))
(data S1 () (Type 0) (base S1) (loop (ext (i) S1 ((= i 0) base) ((= i 1) base))))
(def Path (-> (A (Type 0)) (a A) (b A) (Type 0)) (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def sym (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A b a))
  (fn A a b p i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a))))
(fun double (-> (dom Nat) Nat) (((zero)) zero) (((suc n)) (suc (suc (double n)))))
(def two Nat (suc (suc zero)))
(def four Nat (double two))
";
    // the same program laid out and ordered otherwise, with a comment and other names for what is bound
    let again = "
(data Nat () (Type 0)
  (zero Nat)
  (suc (-> (dom Nat) Nat)))
(data S1 () (Type 0) (base S1) (loop (ext (k) S1 ((= k 0) base) ((= k 1) base))))
; the type of paths
(def Path (-> (X (Type 0)) (x X) (y X) (Type 0)) (fn X x y (ext (k) X ((= k 0) x) ((= k 1) y))))
(def sym (-> (X (Type 0)) (x X) (y X) (q (Path X x y)) (Path X y x))
  (fn X x y q k (hcom 0 1 x ((= k 0) l (q l)) ((= k 1) l x))))
(def two Nat (suc (suc zero)))
(fun double (-> (dom Nat) Nat)
  (((zero)) zero)
  (((suc m)) (suc (suc (double m)))))
(def four Nat (double two))
";
    let other = one.replace("(def two Nat (suc (suc zero)))", "(def two Nat (suc zero))");
    let hold = |src: &str| {
        let (reports, held) = check_then(src, held);
        for (name, status, errors) in reports {
            assert_eq!(status, Status::Admitted, "{name}: {errors}");
        }
        held
    };
    let (one, again, other) = (hold(one), hold(again), hold(&other));
    assert_eq!(moved(&one, &again), [""; 0]);
    // Nor does anything move for the program in antt's own syntax, read by antt's parser. So a front
    // end can ask whether what it built is what the antt text of it would give.
    assert_eq!(
        moved(&one, &held_of_antt_text("Cubical", IN_ANTT).0),
        [""; 0]
    );
    // The printed text does keep the names of bound variables.
    assert_ne!(one["Cubical.sym"].text, again["Cubical.sym"].text);

    // One body changed: here its digest moves, alone. `four` mentions `two` by name and keeps its
    // own, so a comparison has to cover every item.
    assert_eq!(moved(&one, &other), ["Cubical.two"]);
    assert_eq!(
        one["Cubical.two"].digests[0],
        other["Cubical.two"].digests[0]
    );
}

/// `BASE`'s `Bool` and `Nat`, in this front end's language and in antt's.
const NUMBERS: [&str; 2] = [
    "(data Bool () (Type 0) (true Bool) (false Bool))
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))",
    "pub data Bool : Type 0 where
  true : Bool
  false : Bool

pub data Nat : Type 0 where
  zero : Nat
  suc : Nat → Nat
",
];

/// Asserts that `built`, after [`NUMBERS`], is admitted and exports what `in_antt` does, the same program in antt's
/// syntax. Returns the names of the kernel's items that differ between the two.
fn held_otherwise_than(built: &str, in_antt: &str) -> Vec<String> {
    let here = check_under(&format!("{}{built}", NUMBERS[0]), false, held);
    for (name, status, errors) in here.fared {
        assert_eq!(status, Status::Admitted, "{name}: {errors}");
    }
    let in_antt: &'static str = format!("{}{in_antt}", NUMBERS[1]).leak();
    let (there, exports) = held_of_antt_text("Cubical", in_antt);
    assert_eq!(here.exports, exports);
    moved(&here.made, &there)
}

/// A language whose functions have ONE parameter list, `fn id(A: Type 0, a: A) -> A = a`, needs no second
/// occurrence of `A` and `a`: the signature binds each written name, and every clause binds it again.
#[test]
fn one_parameter_list_is_bound_by_the_signature_and_again_by_each_clause() {
    let built = "
(fn id ((A (Type 0)) (a A)) A (() a))
(fn dep ((A (Type 0)) (B (-> (dom A) (Type 0))) (a A) (b (B a))) (B a) (() b))
(fn implicit ((imp A (Type 0)) (a A)) A (() a))
(fn partial ((i I) (cof (= i 0)) (n Nat)) Nat (() n))
(fn sum ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc m)) (sum (suc acc) m)))
(fn half ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc (zero))) acc) (((suc (suc m))) (half (suc acc) m)))
(fn down ((n Nat)) Nat (((zero)) zero) (((suc @n)) (down n)))
(fn apart ((k Nat) (n Nat)) Nat (((zero)) (elim k (zero zero) (suc p p))) (((suc m)) (apart k m)))
";
    let in_antt = "
abbrev pub id : (A : Type 0) (a : A) → A
id A a = a

abbrev pub dep : (A : Type 0) (B : A → Type 0) (a : A) (b : B a) → B a
dep A B a b = b

abbrev pub implicit : {A : Type 0} (a : A) → A
implicit {A} a = a

abbrev pub partial : (i : 𝕀) → [ i = 0 ] → (n : Nat) → Nat
partial i n = n

abbrev pub sum : (acc : Nat) (n : Nat) → Nat
sum acc zero = acc
sum acc (suc m) = sum (suc acc) m

abbrev pub half : (acc : Nat) (n : Nat) → Nat
half acc zero = acc
half acc (suc zero) = acc
half acc (suc (suc m)) = half (suc acc) m

abbrev pub down : (n : Nat) → Nat
down zero = zero
down (suc n) = down n

abbrev pub apart : (k : Nat) (n : Nat) → Nat
apart k zero = elim k [ zero ↦ zero | suc p ↦ p ]
apart k (suc m) = apart k m
";
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    // (the comparison can fail: here the text returns the other variable)
    let (built, in_antt) = (
        "(fn k ((a Nat) (b Nat)) Nat (() a))",
        "\nabbrev pub k : (a : Nat) (b : Nat) → Nat\nk a b = b\n",
    );
    assert_eq!(held_otherwise_than(built, in_antt), ["Cubical.k"]);
    // it computes: 1 + 2 is 3 and not 2
    let reports = check(&format!(
        "{BASE}
(fn sum ((acc Nat) (n Nat)) Nat (((zero)) acc) (((suc m)) (sum (suc acc) m)))
(def three (Path Nat (sum (suc zero) (suc (suc zero))) (suc (suc (suc zero)))) (refl Nat (suc (suc (suc zero)))))
(def wrong (Path Nat (sum (suc zero) (suc (suc zero))) (suc (suc zero))) (refl Nat (suc (suc zero))))"
    ));
    for (name, status, errors) in reports {
        let wanted = if name == "wrong" {
            Status::Rejected
        } else {
            Status::Admitted
        };
        assert_eq!(status, wanted, "{name}: {errors}");
    }
}

/// One occurrence may bind twice wherever neither binder stands in the other's scope: two cases of
/// an `elim`, a type's binders and its λ's, two tubes.
#[test]
fn an_occurrence_bound_again_beside_its_own_scope_elaborates_as_two_occurrences_do() {
    let built = "
(data T () (Type 0) (l (-> (dom Nat) T)) (r (-> (dom Nat) T)))
(def cases (-> (t T) Nat) (fn t (elim t (l m m) (r @m (suc m)))))
(def elims (-> (n Nat) (b Bool) Nat)
  (fn n b (elim b (true (elim n (zero zero) (suc m m))) (false (elim n (zero zero) (suc @m (suc m)))))))
(def path (-> (A (Type 0)) (a A) (ext (i) A ((= i 0) a) ((= i 1) a))) (fn @A @a @i a))
(def tubes (-> (A (Type 0)) (a A) (i I) A) (fn A a i (hcom 0 1 a ((= i 0) j a) ((= i 1) @j a))))
";
    let in_antt = "
pub data T : Type 0 where
  l : Nat → T
  r : Nat → T

abbrev pub cases : (t : T) → Nat
cases = λ t. elim t [ l m ↦ m | r m ↦ suc m ]

abbrev pub elims : (n : Nat) (b : Bool) → Nat
elims = λ n b. elim b [ true ↦ elim n [ zero ↦ zero | suc m ↦ m ] | false ↦ elim n [ zero ↦ zero | suc m ↦ suc m ] ]

abbrev pub path : (A : Type 0) (a : A) → (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ a ]
path = λ A a i. a

abbrev pub tubes : (A : Type 0) (a : A) (i : 𝕀) → A
tubes = λ A a i. hcom 0 1 a [ i = 0 ↦ j. a | i = 1 ↦ j. a ]
";
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
}

/// A goal stands at its `?` and lists the names as they are written; an error in a parameter's type
/// stands in the parameter list.
#[test]
fn under_one_parameter_list_a_goal_and_an_error_stand_in_the_written_text() {
    let src = format!(
        "{}(fn k ((A (Type 0)) (a A)) (-> (b A) A) (() (fn b ?)))",
        NUMBERS[0]
    );
    let under = check_with_holes(&src, false);
    let goal = &under.at_once.last().expect("k").goals[0];
    let context: Vec<&str> = goal.context.iter().map(|e| &*e.name).collect();
    assert_eq!(context, ["A", "a", "b"]);
    assert_eq!(&src[goal.span.start as usize..goal.span.end as usize], "?");
    let src = format!("{}(fn bad ((A Nat) (a A)) A (() a))", NUMBERS[0]);
    let under = check_with_holes(&src, false);
    let error = &under.at_once.last().expect("bad").errors[0];
    assert_eq!(error.kind, ElabErrorKind::ExpectedType);
    assert_eq!(error.span.start as usize, src.find("(a A)").unwrap() + 3);
}

/// Inside its own binder's scope an occurrence may not bind again: the session refuses the group.
#[test]
fn an_occurrence_bound_again_in_its_own_scope_is_refused_by_the_session() {
    for within in [
        "(def f (-> (dom Nat) (dom Nat) Nat) (fn x (fn @x x)))",
        "(fn f ((n Nat)) (-> (dom Nat) Nat) (() (fn @n n)))",
        "(fn f ((n Nat) (m Nat)) Nat ((@n @n) n))",
        "(fn f ((n Nat)) Nat (where go (-> (dom Nat) Nat) (fn @n n)) (() (go n)))",
    ] {
        let reports = check(&format!("{}{within}", NUMBERS[0]));
        let (name, status, errors) = reports.last().expect("f");
        assert_eq!(
            (name.as_str(), *status),
            ("f", Status::Rejected),
            "{within}"
        );
        assert!(
            errors.contains("the session refused the group"),
            "{within}: {errors}"
        );
        assert!(
            errors.contains("a binder twice, the second time inside the scope of the first"),
            "{within}: {errors}"
        );
    }
}

/// One written where-function of a function that becomes several clauses is built under each of
/// them. Its binders may be the same; its DECLARED name is minted anew for each, at the one place.
#[test]
fn one_written_where_function_under_several_clauses() {
    let built = "
(fn f ((n Nat) (j Nat) (k Nat)) Nat (where go (-> (dom Nat) Nat) (fn x k)) (((zero) @j @k) (go j)) (((suc m) @j @k) (go j)))";
    let in_antt = "
abbrev pub f : (n : Nat) (j : Nat) (k : Nat) → Nat
f zero j k = go j
  where
    go : Nat → Nat
    go = λ x. k
f (suc m) j k = go j
  where
    go : Nat → Nat
    go = λ x. k
";
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    // a hole in it is a goal for each clause, both at the one written `?`
    let holed = format!("{}{}", NUMBERS[0], built.replace("(fn x k)", "(fn x ?)"));
    let under = check_with_holes(&holed, false);
    let goals = under.at_once.last().expect("f").goals.iter();
    let names = |g: &antt_elab::report::Goal| -> Vec<String> {
        g.context.iter().map(|e| e.name.clone()).collect()
    };
    let contexts: Vec<Vec<String>> = goals.map(names).collect();
    assert_eq!(contexts, [vec!["j", "k", "x"], vec!["m", "j", "k", "x"]]);
    let by_one_name = built.replace("(where ", "(where-by-one-name ");
    let reports = check(&format!("{}{by_one_name}", NUMBERS[0]));
    let (_, status, errors) = reports.last().expect("f");
    assert_eq!(*status, Status::Rejected);
    assert!(
        errors.contains("one `NameRef` declares the `where`-function `go` more than once"),
        "{errors}"
    );
}

/// Which of two binders of one spelling the body can write is the one bound last, wherever their
/// names stand in the text.
#[test]
fn a_goal_marks_the_inner_of_two_binders_of_one_spelling_wherever_they_are_written() {
    let context = |decl: &str| -> Vec<(String, bool)> {
        let under = check_with_holes(&format!("{}{decl}", NUMBERS[0]), false);
        let report = under.at_once.last().expect("the declaration");
        assert_eq!(
            report.status,
            Status::HasHoles,
            "{decl}: {:?}",
            report.errors
        );
        let entries = report.goals[0].context.iter();
        entries.map(|e| (e.name.clone(), e.in_scope)).collect()
    };
    let of = |names: &[(&str, bool)]| -> Vec<(String, bool)> {
        names.iter().map(|(n, s)| (n.to_string(), *s)).collect()
    };
    // f (suc m) m = ?: the arm's m is bound first, and is written after the parameter's place in the list
    let one_list = "(fn f ((n Nat) (m Nat)) Nat (((zero) @m) m) (((suc m) @m) ?))";
    assert_eq!(context(one_list), of(&[("m'", false), ("m", true)]));
    // the same with each name at a place of its own, in the order of the patterns
    let two_lists = "(fun f (-> (n Nat) (m Nat) Nat) (((zero) m) m) (((suc m) m) ?))";
    assert_eq!(context(two_lists), context(one_list));
    // other spellings: both can be written
    let apart = "(fn f ((n Nat) (k Nat)) Nat (((zero) @k) k) (((suc m) @k) ?))";
    assert_eq!(context(apart), of(&[("m", true), ("k", true)]));
    // the body's λ binds again the y inside x's type, which is written before the parameter y
    let earlier = "(fn f ((x (-> (y Nat) Nat)) (y Nat)) (-> (dom Nat) Nat) (() (fn @y ?)))";
    assert_eq!(
        context(earlier),
        of(&[("x", true), ("y'", false), ("y", true)])
    );
}

/// The rule on declared names holds at any depth: here `go` is minted anew for each clause, and the
/// `h` under it is not.
#[test]
fn a_where_function_under_a_where_function_needs_a_name_of_its_own_too() {
    let built = "
(fn f ((n Nat) (k Nat)) Nat
  (where go (-> (dom Nat) Nat) (fn x (h x)) (where h (-> (dom Nat) Nat) (fn y k)))
  (((zero) @k) (go k)) (((suc m) @k) (go m)))";
    let in_antt = "
abbrev pub f : (n : Nat) (k : Nat) → Nat
f zero k = go k
  where
    go : Nat → Nat
    go = λ x. h x
      where
        h : Nat → Nat
        h = λ y. k
f (suc m) k = go m
  where
    go : Nat → Nat
    go = λ x. h x
      where
        h : Nat → Nat
        h = λ y. k
";
    assert_eq!(held_otherwise_than(built, in_antt), [""; 0]);
    let by_one_name = built.replace("(where h ", "(where-by-one-name h ");
    let reports = check(&format!("{}{by_one_name}", NUMBERS[0]));
    let (_, status, errors) = reports.last().expect("f");
    assert_eq!(*status, Status::Rejected);
    let words = "one `NameRef` declares the `where`-function `h` more than once";
    assert!(errors.contains(words), "{errors}");
}

/// Nor may it have the `NameRef` of the function that it stands under, though it may have its name.
#[test]
fn a_where_function_is_not_declared_by_its_parents_name() {
    let built = "(fn f ((k Nat)) Nat (where f (-> (dom Nat) Nat) (fn x k)) ((@k) (f k)))";
    let last = |text: &str| check(&format!("{}{text}", NUMBERS[0])).pop().expect("f");
    assert_eq!(last(built).1, Status::Admitted);
    let (_, status, errors) = last(&built.replace("(where ", "(where-by-one-name "));
    assert_eq!(status, Status::Rejected);
    let words = "one `NameRef` declares `f` and a `where`-function in its group";
    assert!(errors.contains(words), "{errors}");
}

/// Path types and their first lemmas over every universe, with function extensionality and univalence, in this front
/// end's language and in antt's. The bodies are those of `lib/src/Path.antt` and `lib/src/Univalence.antt`. Unlike
/// there, each binder has a name and a type of its own, each clause names every implicit argument, and `ua` is over
/// the prelude's `Equiv`, not over the library's `◌≃◌`.
const OVER_PATHS: [&str; 2] = [
    "
(infixl 4 (fn (◌≡◌ l) ((imp A (Type l)) (a A) (b A)) (Type l) (() (ext (i) A ((= i 0) a) ((= i 1) b)))))
(fn (PathP l) ((A (-> (dom I) (Type l))) (a (A 0)) (b (A 1))) (Type l) (() (ext (i) (A i) ((= i 0) a) ((= i 1) b))))
(fn (refl' l) ((imp A (Type l)) (imp a A)) (op ◌≡◌ a a) (() (fn _ a)))
(fn (sym l) ((imp A (Type l)) (imp a A) (imp b A) (p (op ◌≡◌ a b))) (op ◌≡◌ b a)
  (() (fn i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a)))))
(fn (fun_ext l l') ((imp A (Type l)) (imp B (-> (dom A) (Type l'))) (imp f (-> (x A) (B x))) (imp g (-> (x A) (B x)))
                   (h (-> (x A) (op ◌≡◌ (f x) (g x)))))
  (op ◌≡◌ f g)
  (() (fn i x (h x i))))
(fn (Σ_path l l') ((imp A (Type l)) (imp B (-> (dom A) (Type l')))
                  (imp u (times (x A) (dom (B x)))) (imp v (times (x A) (dom (B x))))
                  (p (op ◌≡◌ (proj 0 u) (proj 0 v))) (q (PathP (fn i (B (p i))) (proj 1 u) (proj 1 v))))
  (op ◌≡◌ u v)
  (() (fn i (tuple (p i) (q i)))))
(fn (transport l) ((imp A (Type l)) (imp B (Type l)) (p (op ◌≡◌ A B)) (a A)) B (() (coe 0 1 i (p i) a)))
(fn (ua l) ((imp A (Type l)) (imp B (Type l)) (e (Equiv A B))) (op ◌≡◌ A B) (() (fn i (V i A B e))))
(fn (ua-β l) ((imp A (Type l)) (imp B (Type l)) (e (Equiv A B)) (a A))
  (op ◌≡◌ (transport (ua e) a) ((proj 0 e) a))
  (() (fn j (coe j 1 k B ((proj 0 e) a)))))
",
    "
infixl 4 ◌≡◌
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} (a : A) (b : A) → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev pub PathP {ℓ} : (A : 𝕀 → Type ℓ) (a : A 0) (b : A 1) → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev pub refl' {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl' {A = A} {a = a} = λ _. a

abbrev pub sym {ℓ} : {A : Type ℓ} {a : A} {b : A} (p : a ≡ b) → b ≡ a
sym {A = A} {a = a} {b = b} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev pub fun_ext {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} {f : (x : A) → B x} {g : (x : A) → B x} (h : (x : A) → f x ≡ g x) → f ≡ g
fun_ext {A = A} {B = B} {f = f} {g = g} h = λ i x. h x i

abbrev pub Σ_path {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} {u : (x : A) × B x} {v : (x : A) × B x}
    (p : u.0 ≡ v.0) (q : PathP (λ i. B (p i)) u.1 v.1) → u ≡ v
Σ_path {A = A} {B = B} {u = u} {v = v} p q = λ i. (p i , q i)

abbrev pub transport {ℓ} : {A : Type ℓ} {B : Type ℓ} (p : A ≡ B) (a : A) → B
transport {A = A} {B = B} p a = coe 0 1 (i. p i) a

abbrev pub ua {ℓ} : {A : Type ℓ} {B : Type ℓ} (e : Equiv A B) → A ≡ B
ua {A = A} {B = B} e = λ i. V i A B e

abbrev pub ua-β {ℓ} : {A : Type ℓ} {B : Type ℓ} (e : Equiv A B) (a : A) → transport (ua e) a ≡ e.0 a
ua-β {A = A} {B = B} e a = λ j. coe j 1 (k. B) (e.0 a)
",
];

#[test]
fn function_extensionality_and_univalence_over_paths_in_every_universe() {
    assert_eq!(held_otherwise_than(OVER_PATHS[0], OVER_PATHS[1]), [""; 0]);
    admitted(OVER_PATHS[0]);
}

/// Forms of a declaration and of a term that are not cubical, in this front end's language and in antt's.
const THE_REST: [&str; 2] = [
    "
; levels: a successor, a maximum
(def (U l) (Type (+ l 1)) (Type l))
(record (Pair l l') ((A (Type l)) (B (-> (dom A) (Type l')))) (Type (max l l')) (fst A) (snd (B fst)))
(def a_pair (Pair Bool (fn _ Nat)) (record (fst true) (snd zero)))
(def its-first Bool (field fst a_pair))
; the record value is opened: a use of an opened name is the projection, built at the use
(open fst Pair a_pair)
(def opened Bool (field fst a_pair))
; what antt derives for a data type
(def suc-injective (-> (m Nat) (n Nat) (e (Id Nat (suc m) (suc n))) (Id Nat m n))
  (fn m n e ((derived Nat no_confusion) (levels 0) (Id Nat m n) (suc m) (suc n) e (fn e₁ α e₁))))
; a mutual block of data types, and one of functions over them
(mutual
  (data Tree () (Type 0) (node (-> (dom Forest) Tree)))
  (data Forest () (Type 0) (fnil Forest) (fcons (-> (dom Tree) (dom Forest) Forest))))
(mutual
  (fun size (-> (dom Tree) Nat) (((node f)) (suc (sizes f))))
  (fun sizes (-> (dom Forest) Nat) (((fnil)) zero) (((fcons t f)) (suc (sizes f)))))
; an indexed family, and an elim over it, its motive given, that names an induction hypothesis
(data Vec ((A (Type 0))) (-> (dom Nat) (Type 0))
  (vnil (Vec A zero))
  (vcons (-> (n Nat) (dom A) (dom (Vec A n)) (Vec A (suc n)))))
(def length (-> (A (Type 0)) (n Nat) (v (Vec A n)) Nat)
  (fn A n v (elim-with (fn _ _ Nat) v (vnil zero) (vcons m a (ih t h) (suc h)))))
; an elim with no motive, and one that is a function
(def same (-> (n Nat) Nat) (fn n (elim n (zero zero) (suc (ih m h) (suc h)))))
(def pred (-> (dom Nat) Nat) (cases (zero zero) (suc n n)))
; a section: its parameters are given outside it. In it: a level of a declaration's own, a where-function, a mutual block
(section (l) ((A (Type l)) (a A))
  (def const-a A a)
  (def (pair-a l') (-> (B (Type l')) (dom B) (times (dom A) (dom B))) (fn B b (tuple const-a b)))
  (fn (twice-a l') ((B (Type l')) (n Nat)) A (where h (-> (dom Nat) A) (fn m a)) (() (h n)))
  (mutual
    (data T () (Type l) (tn (-> (dom A) (dom Fo) T)))
    (data Fo () (Type l) (fn0 Fo) (fc (-> (dom T) (dom Fo) Fo)))))
(def outside Bool (const-a Bool true))
; let, with and without a type; tuple patterns in a λ, a let and a clause; a typed λ
(def let-typed Nat (let x Nat zero (suc x)))
(def let-bare Nat (let x zero (suc x)))
(def swap (-> (dom (times (dom Bool) (dom Nat))) (times (dom Nat) (dom Bool))) (fn (tup x y) (tuple y x)))
(def swap-let (-> (p (times (dom Bool) (dom Nat))) (times (dom Nat) (dom Bool))) (fn p (let (tup x y) p (tuple y x))))
(def inner (-> (dom (times (dom Bool) (dom (times (dom Nat) (dom Nat))))) Nat) (fn (tup _ (tup m _)) m))
(fun first (-> (dom (times (dom Bool) (dom Nat))) Bool) (((tup b _)) b))
(def typed (-> (dom Nat) Nat) (fn (: n Nat) n))
; private, a fixity, an operator applied
(private (def hidden Nat zero))
(infixl 6 (fun ◌+◌ (-> (dom Nat) (dom Nat) Nat) (((zero) n) n) (((suc m) n) (suc (op ◌+◌ m n)))))
(def three Nat (op ◌+◌ (suc hidden) (suc (suc zero))))
",
    "
abbrev pub U {ℓ} : Type (ℓ + 1)
U = Type ℓ

pub record Pair {ℓ ℓ'} (A : Type ℓ) (B : A → Type ℓ') : Type (ℓ ⊔ ℓ') where
  pub fst : A
  pub snd : B fst

abbrev pub a_pair : Pair Bool (λ _. Nat)
a_pair = record { fst = true; snd = zero }

abbrev pub its-first : Bool
its-first = a_pair.fst

open a_pair use fst

abbrev pub opened : Bool
opened = fst

abbrev pub suc-injective : (m : Nat) (n : Nat) (e : Id Nat (suc m) (suc n)) → Id Nat m n
suc-injective = λ m n e. Nat.no_confusion {0} (Id Nat m n) (suc m) (suc n) e (λ e₁ α. e₁)

mutual
  pub data Tree : Type 0 where
    node : Forest → Tree
  pub data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest

abbrev mutual
  pub size : Tree → Nat
  size (node f) = suc (sizes f)
  pub sizes : Forest → Nat
  sizes fnil = zero
  sizes (fcons t f) = suc (sizes f)

pub data Vec (A : Type 0) : Nat → Type 0 where
  vnil : Vec A zero
  vcons : (n : Nat) → A → Vec A n → Vec A (suc n)

abbrev pub length : (A : Type 0) (n : Nat) (v : Vec A n) → Nat
length = λ A n v. elim v as (λ _ _. Nat) [ vnil ↦ zero | vcons m a (t → h) ↦ suc h ]

abbrev pub same : (n : Nat) → Nat
same = λ n. elim n [ zero ↦ zero | suc (m → h) ↦ suc h ]

abbrev pub pred : Nat → Nat
pred = elim [ zero ↦ zero | suc n ↦ n ]

mod _ {ℓ} (A : Type ℓ) (a : A) where
  abbrev pub const-a : A
  const-a = a

  abbrev pub pair-a {ℓ'} : (B : Type ℓ') → B → A × B
  pair-a = λ B b. (const-a , b)

  abbrev pub twice-a {ℓ'} : (B : Type ℓ') (n : Nat) → A
  twice-a B n = h n
    where
      h : Nat → A
      h = λ m. a

  mutual
    pub data T : Type ℓ where
      tn : A → Fo → T
    pub data Fo : Type ℓ where
      fn0 : Fo
      fc : T → Fo → Fo

abbrev pub outside : Bool
outside = const-a Bool true

abbrev pub let-typed : Nat
let-typed = let x : Nat = zero in suc x

abbrev pub let-bare : Nat
let-bare = let x = zero in suc x

abbrev pub swap : Bool × Nat → Nat × Bool
swap = λ (x , y). (y , x)

abbrev pub swap-let : (p : Bool × Nat) → Nat × Bool
swap-let = λ p. let (x , y) = p in (y , x)

abbrev pub inner : Bool × (Nat × Nat) → Nat
inner = λ (_ , (m , _)). m

abbrev pub first : Bool × Nat → Bool
first (b , _) = b

abbrev pub typed : Nat → Nat
typed = λ (n : Nat). n

abbrev hidden : Nat
hidden = zero

infixl 6 ◌+◌
abbrev pub ◌+◌ : Nat → Nat → Nat
zero + n = n
suc m + n = suc (m + n)

abbrev pub three : Nat
three = suc hidden + suc (suc zero)
",
];

#[test]
fn the_other_forms_of_a_declaration_and_of_a_term() {
    assert_eq!(held_otherwise_than(THE_REST[0], THE_REST[1]), [""; 0]);
    admitted(&format!("{}{}", NUMBERS[0], THE_REST[0]));
}
