// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scope-checking tests (spec §3): names to binders and globals, operators and
//! left-hand sides through their declared fixities, patterns, the resolution table — driven by
//! a fake session that admits every group by handing out fresh global ids.

use crate::ast::*;
use crate::parse_file;
use crate::scope::*;
use crate::token::TokIx;
use antt_text::atoms::Unmarked;

/// Admits everything: a function becomes a `Def`, a data declaration a `Sort` and its
/// constructors, a record a `Record` and its fields. The same walk as `session.rs`'s syntactic
/// admitter, kept separate as the scope checker's own oracle (these tests also import names,
/// which the session does not do yet). The clause compiler's tests drive it too.
pub(super) struct FakeSession {
    pub(super) file: FileId,
}

thread_local! {
    /// What [`FakeSession`] says of the `open` line that it was offered last: for each name the last field so labeled.
    static FIELDS_OPENED: std::cell::RefCell<Option<FieldsOpened>> = const { std::cell::RefCell::new(None) };
    /// The tokens of the text that was scoped last, with those that the scope check made: the labels of `r.f`.
    static LAST_SCOPED: std::cell::RefCell<Option<crate::token::Tokens>> = const { std::cell::RefCell::new(None) };
}

impl Admit for FakeSession {
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        FIELDS_OPENED.take()
    }

    fn admit(
        &mut self,
        s: Toks<'_>,
        globals: &mut GlobalTable,
        g: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        if let ScopedKind::Open { names, .. } = &g.kind {
            let field = |n: &OpenedName| {
                let at = (globals.entries.iter()).rposition(|e| {
                    matches!(e.kind, GlobalKind::Field { .. }) && e.name == s.text(n.field)
                });
                let row = at.map(|at| GlobalId(at as u32));
                let labels = Vec::new();
                FieldOpened {
                    row,
                    labels,
                    fixity: None,
                }
            };
            FIELDS_OPENED.set(Some(names.iter().map(field).collect()));
        }
        let mut out = Vec::new();
        let file = self.file;
        let mut add = |tok: TokIx, kind: GlobalKind, globals: &mut GlobalTable| {
            let e = GlobalEntry {
                name: s.text(tok).to_string(),
                kind,
                site: Site {
                    file,
                    span: s.span(tok),
                },
            };
            let id = globals.push(e);
            out.push((tok, id));
            id
        };
        fn walk(
            g: &Scoped,
            add: &mut dyn FnMut(TokIx, GlobalKind, &mut GlobalTable) -> GlobalId,
            globals: &mut GlobalTable,
        ) {
            match &g.kind {
                ScopedKind::Function { name, .. } => {
                    add(*name, GlobalKind::Def, globals);
                }
                ScopedKind::Data(d) => {
                    let sort = add(d.name, GlobalKind::Sort, globals);
                    for c in &d.cons {
                        for &n in &c.names {
                            add(n, GlobalKind::Con { sort }, globals);
                        }
                    }
                }
                ScopedKind::Record(r) => {
                    let rec = add(r.name, GlobalKind::Record, globals);
                    for (k, (f, _)) in r.fields.iter().enumerate() {
                        add(
                            *f,
                            GlobalKind::Field {
                                record: rec,
                                index: k as u32,
                                fixity: r.field_fixities[k],
                                public: r.field_public[k],
                                opened: r.opened(k),
                            },
                            globals,
                        );
                    }
                }
                ScopedKind::Mutual(ms) => {
                    for m in ms {
                        walk(m, add, globals);
                    }
                }
                ScopedKind::Ruleset { name, .. } => {
                    add(*name, GlobalKind::Set, globals);
                }
                ScopedKind::Open { defines, .. } => {
                    if let Some(name) = defines {
                        add(*name, GlobalKind::Def, globals);
                    }
                }
            }
        }
        walk(g, &mut add, globals);
        Ok(out)
    }
}

pub(super) fn scope(src: &str) -> Result<(Vec<Scoped>, Vec<Resolution>, GlobalTable), String> {
    let (toks, cst) =
        parse_file(src, antt_terms::StackBudget::UNLIMITED).map_err(|e| e.render(src))?;
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    let groups = s
        .file(&cst.file, &mut sess)
        .map_err(|e| format!("{}: {}", e.span.start, e.message.finding()))?;
    // a group's scope error no longer stops the file; for these tests the first one recorded is
    // the file's error all the same
    if let Some(e) = s.errors.first() {
        return Err(format!("{}: {}", e.span.start, e.message.finding()));
    }
    let res = s.finish();
    LAST_SCOPED.set(Some(toks));
    Ok((groups, res, globals))
}

fn scope_err(src: &str) -> String {
    match scope(src) {
        Err(e) => e,
        Ok(_) => panic!("expected a scope error for:\n{src}"),
    }
}

/// Every scope error the file's groups recorded, in order (the file goes on after each).
fn scope_errs(src: &str) -> Vec<String> {
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    if let Err(e) = s.file(&cst.file, &mut sess) {
        return vec![e.message.finding()];
    }
    s.errors.iter().map(|e| e.message.finding()).collect()
}

/// What a dotted name is told that may be meant for a module's whole path and leads nowhere. In a text that the loader has looked through
/// ([`Scoper::with_mentioned`]): that no module is found by the path, and how such a path is made; of the file's own module, that no such name is declared
/// above. In any other text, the older advice: a `use` line has to name the module; and there the own module's path is not read.
/// After `unfold` and on an `unfolding` line the first kind of text gets the same advice, and the other kind none: nothing was fetched for it.
#[test]
fn a_path_that_leads_nowhere_is_told_by_whether_the_loader_has_looked() {
    let told = |scanned: bool, src: &str| {
        let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let mut globals = GlobalTable::default();
        let stack = antt_terms::StackBudget::UNLIMITED;
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack).named("lib.Own");
        if scanned {
            s = s.with_mentioned(Vec::new());
        }
        let mut sess = FakeSession { file: FileId(0) };
        s.file(&cst.file, &mut sess).expect("the file goes on");
        s.errors[0].message.clone()
    };
    // (the clause on a whole path, as data: in the finding of a term's name, or as an entry behind the refusal of a name on a line)
    use crate::matter::scope::{Finding, FurtherOfADottedName, WholePath};
    use crate::matter::{Added, Matter};
    let clause = |message: &crate::message::Message| -> Option<WholePath> {
        let Some(Matter::Scope(finding)) = message.matter() else {
            panic!("no matter: {message}")
        };
        match (&**finding, message.added()) {
            (Finding::NothingBeforeTheDotIsInScope { what }, []) => match &what.further {
                FurtherOfADottedName::MayBeAWholePath { path } => Some((**path).clone()),
                other => panic!("{other:?}"),
            },
            (Finding::NotInScope { .. }, [Added::OfAWholePath { path }]) => Some((**path).clone()),
            (Finding::NotInScope { .. }, []) => None,
            other => panic!("{other:?}"),
        }
    };
    let spelled = |item: &crate::matter::NamedItem| item.spelled().to_string();
    match clause(&told(true, "t : Type 1\nt = lib.Nope.x\n")) {
        Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope"),
        other => panic!("{other:?}"),
    }
    for (src, is_hidden) in [
        (
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n",
            false,
        ),
        (
            "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n",
            true,
        ),
    ] {
        match clause(&told(false, src)) {
            Some(WholePath::OfTheModuleAtHand { item, hidden }) => {
                assert_eq!((&*spelled(&item), hidden), ("it", is_hidden), "{src}")
            }
            other => panic!("{src}: {other:?}"),
        }
    }
    // (the branch where something else of that name hides the item: no other test spells it whole)
    assert!(
        told(false, "it : Type 1\nit = Type 0\n\nt : Type 1 → Type 1\nt it = lib.Own.it\n")
            .to_string()
            .ends_with("this module's own path cannot stand in a term: `it` is declared in this module, but here another `it` hides it (a variable, a `where`-bound function or a name that an `open` line brings): give that one another name, and write `it`"),
    );
    // (the line's own name is free; it is taken; it is also the path's first name)
    for (src, whole, line_as, last, taken, first_is_last) in [
        (
            "t : Type 1\nt = lib.Nope.x\n",
            "lib.Nope",
            None,
            "Nope",
            false,
            false,
        ),
        (
            "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n",
            "lib.Nope",
            Some("X"),
            "Nope",
            true,
            false,
        ),
        (
            "t : Type 1\nt = lib.lib.x\n",
            "lib.lib",
            None,
            "lib",
            false,
            true,
        ),
    ] {
        match clause(&told(false, src)) {
            Some(WholePath::WantsALine {
                path,
                item,
                add,
                last_name,
                last_name_is_taken,
                first_name_is_the_last,
            }) => {
                assert_eq!(
                    (&*spelled(&path), &*spelled(&item), &*spelled(&last_name)),
                    (whole, "x", last),
                    "{src}"
                );
                assert_eq!(
                    (&*add.module, add.renamed.as_deref()),
                    (whole, line_as),
                    "{src}"
                );
                assert_eq!(
                    (last_name_is_taken, first_name_is_the_last),
                    (taken, first_is_last),
                    "{src}"
                );
            }
            other => panic!("{src}: {other:?}"),
        }
    }
    assert!(
        told(false, "Nope : Type 1\nNope = Type 0\n\nt : Type 1\nt = lib.Nope.x\n")
            .to_string()
            .ends_with("names the module; `Nope` means something else here, so choose a name that is free here, say `X`: add `use lib.Nope as X`, and write `X.x` or the path as it stands"),
    );
    assert!(
        told(false, "t : Type 1\nt = lib.lib.x\n")
            .to_string()
            .ends_with("names the module: add `use lib.lib`, and write `lib.x`"),
    );
    for src in [
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
    ] {
        match clause(&told(true, src)) {
            Some(WholePath::OfNoModule { path }) => assert_eq!(spelled(&path), "lib.Nope", "{src}"),
            other => panic!("{src}: {other:?}"),
        }
        assert_eq!(clause(&told(false, src)), None, "{src}");
    }
    let told = |scanned: bool, src: &str| told(scanned, src).to_string();
    let found = "`lib.Nope.x`: no module, record or data type `lib.Nope` is in scope; ";
    assert_eq!(
        told(true, "t : Type 1\nt = lib.Nope.x\n"),
        format!(
            "{found}no module is found by the path `lib.Nope`: a path begins with a `mod` child of this module, with a module that a `use` line brings, or with the name of this file's library or of a library that it declares as a dependency, and goes down by `mod` lines"
        )
    );
    assert!(
        told(
            true,
            "t : Type 1\nt = lib.Own.later\n\nlater : Type 1\nlater = Type 0\n"
        )
        .starts_with("`lib.Own.later`: no `later` is declared above this line in this module"),
    );
    assert!(
        told(
            false,
            "it : Type 1\nit = Type 0\n\nt : Type 1\nt = lib.Own.it\n"
        )
        .ends_with("this module's own path cannot stand in a term: `it` is declared in this module: write `it`"),
    );
    assert!(
        told(false, "t : Type 1\nt = lib.Nope.x\n")
            .ends_with("only if a `use` line of this file names the module: add `use lib.Nope`, and write `Nope.x` or the path as it stands"),
    );
    for src in [
        "t : Type 1\nt = unfold lib.Nope.x in Type 0\n",
        "t : Type 1\nunfolding lib.Nope.x\nt = Type 0\n",
    ] {
        assert!(
            told(true, src).starts_with(
                "`lib.Nope.x` is not in scope; no module is found by the path `lib.Nope`: "
            ),
            "{src}"
        );
        assert_eq!(told(false, src), "`lib.Nope.x` is not in scope", "{src}");
    }
}

/// Which tree a file's own whole path makes. Where a `mod _` block that is still open declares the item, it is the head that means the
/// item as other modules see it, shown `^f` here. Anywhere else the place shares no block with the item, and the tree is the bare name's, `f`. A `ruleset` takes
/// nothing of its blocks. A projection function or a derived definition goes by the block of its record or data type; a point constructor takes nothing of the blocks.
#[test]
fn an_own_path_makes_the_bare_names_tree_where_no_open_block_declares_the_item() {
    let src = "top : Type 1\ntop = Type 0\n\n\
               at-the-top : Type 1\nat-the-top = lib.Own.top\n\n\
               mod _ (A : Type 0) where\n\
               \x20 f : Type 1\n  f = Type 0\n\n\
               \x20 ruleset S = (f)\n\n\
               \x20 of-the-file : Type 1\n  of-the-file = lib.Own.top\n\n\
               \x20 in-its-block : Type 0 → Type 1\n  in-its-block = lib.Own.f\n\n\
               \x20 ruleset T = (lib.Own.S)\n\n\
               \x20 data N : Type 0 where\n    z : N\n\n\
               \x20 record R : Type 0 where\n    p : A\n\n\
               \x20 derived-in-its-block : Type 1\n  derived-in-its-block = lib.Own.N.no_confusion\n\n\
               \x20 projection-in-its-block : Type 1\n  projection-in-its-block = lib.Own.R.p\n\n\
               \x20 constructor-in-its-block : Type 1\n  constructor-in-its-block = lib.Own.N.z\n\n\
               \x20 mod _ (B : Type 0) where\n    g : Type 1\n    g = Type 0\n\n\
               \x20   of-the-outer : Type 0 → Type 1\n    of-the-outer = lib.Own.f\n\n\
               \x20 of-the-closed-inner : Type 0 → Type 0 → Type 1\n  of-the-closed-inner = lib.Own.g\n\n\
               after-its-block : Type 0 → Type 1\nafter-its-block = lib.Own.f\n\n\
               derived-after-its-block : Type 1\nderived-after-its-block = lib.Own.N.no_confusion\n\n\
               projection-after-its-block : Type 1\nprojection-after-its-block = lib.Own.R.p\n\n\
               mod _ (C : Type 0) where\n  in-another-block : Type 0 → Type 1\n  in-another-block = lib.Own.f\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let stack = antt_terms::StackBudget::UNLIMITED;
    let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
        .named("lib.Own")
        .with_mentioned(Vec::new());
    let mut sess = FakeSession { file: FileId(0) };
    let groups = s.file(&cst.file, &mut sess).expect("the file goes on");
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.to_string()).collect();
    assert_eq!(errors, Vec::<String>::new());
    drop(s);
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let body = |name: &str| {
        let g = fun(&groups, name, &txt);
        show(&globals, src, &g.ast, clauses_of(g)[0].body)
    };
    for (name, tree) in [
        ("at-the-top", "top"),
        ("of-the-file", "top"),
        ("in-its-block", "^f"),
        ("of-the-outer", "^f"),
        ("of-the-closed-inner", "^g"),
        ("after-its-block", "f"),
        ("in-another-block", "f"),
        ("derived-in-its-block", "^N.NoConfusionFn"),
        ("projection-in-its-block", "^p"),
        ("constructor-in-its-block", "z"),
        ("derived-after-its-block", "N.NoConfusionFn"),
        ("projection-after-its-block", "p"),
    ] {
        assert_eq!(body(name), tree, "{name}");
    }
    // (the entry of the set `T`, inside the block that declares `S`)
    let set = (groups.iter())
        .find(|g| matches!(&g.kind, ScopedKind::Ruleset { name, .. } if txt(*name) == "T"))
        .expect("the set");
    let heads: Vec<&Head> = (0..set.ast.len() as u32)
        .filter_map(|k| match set.ast.get(TmRef(k)) {
            Tm::Head(h) => Some(h),
            _ => None,
        })
        .collect();
    assert!(matches!(heads[..], [Head::Global(..)]), "{heads:?}");
}

/// A reading that goes on ([`Scoper::reading_on`]) lists every dotted name that it reads as a path ([`Scoper::paths`]) with no module's table at
/// hand. So a path whose module is still to be fetched hides none of the paths behind it, wherever it stands: in a term, on an
/// `unfolding` line, at the head of a pattern, on an `open` line. What is no path is not listed. The one exception here: a probe's contents are
/// left at the first refusal, as the check that elaborates leaves them.
#[test]
fn a_reading_that_goes_on_lists_every_path_with_no_table_at_hand() {
    let paths = |src: &str| -> Vec<String> {
        let stack = antt_terms::StackBudget::UNLIMITED;
        let (toks, cst) = parse_file(src, stack).expect("parses");
        let mut globals = GlobalTable::default();
        let mut s = Scoper::new(src, &toks, &cst, FileId(0), &mut globals, stack)
            .named("lib.Own")
            .with_mentioned(Vec::new())
            .reading_on();
        s.file(&cst.file, &mut NamesOnly::new(FileId(0)))
            .expect("the file goes on");
        let written = |p: PathRead| match p.rooted {
            true => format!("package.{}", p.names),
            false => p.names,
        };
        // (each once, at its first reading: an `open` line that is refused is walked once more when its names are entered)
        let mut listed: Vec<String> = Vec::new();
        for path in s.paths().into_iter().map(written) {
            if !listed.contains(&path) {
                listed.push(path);
            }
        }
        listed
    };
    for (what, src, listed) in [
        (
            "a term",
            "t : lib.A.T\nt = lib.B.f lib.C.x (lib.D.g nope lib.E.y)\n",
            &["lib.A.T", "lib.B.f", "lib.C.x", "lib.D.g", "lib.E.y"][..],
        ),
        (
            "binders, a let and a where block",
            "t : (x : lib.A.T) → lib.B.U\nt = λ x. let y = lib.C.c in g lib.D.d\n  where\n    g : lib.E.V\n    g = lib.F.e\n",
            &[
                "lib.A.T", "lib.B.U", "lib.E.V", "lib.F.e", "lib.C.c", "lib.D.d",
            ],
        ),
        (
            "an unfolding line, and the body below it",
            "h : Type 1\nunfolding lib.X.DD.p lib.Y.q\nh = unfold lib.Z.r in lib.D.y\n",
            &["lib.X.DD.p", "lib.Y.q", "lib.Z.r", "lib.D.y"],
        ),
        (
            "the head of a pattern, and the clauses below it",
            "f : lib.A.T → Type 1\nf (lib.B.c x) = lib.C.g x\nf lib.B.d = lib.E.y\n",
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.y"],
        ),
        (
            "an open line, and what uses its names",
            "open lib.P.r use f\n\nt : Type 1\nt = lib.Q.g f\n",
            &["lib.P.r", "lib.Q.g"],
        ),
        (
            "a data type, a record and a mutual block",
            "data D : lib.A.T where\n  c : lib.B.U → D\n\nrecord R : Type 1 where\n  f : lib.C.V\n\nmutual\n  a : lib.E.W\n  a = b lib.F.x\n  b : Type 1\n  b = lib.G.y\n",
            &[
                "lib.A.T", "lib.B.U", "lib.C.V", "lib.E.W", "lib.F.x", "lib.G.y",
            ],
        ),
        (
            "what is refused in a pattern is a plain name",
            "f : Type 1 → Type 1\nf a__b = lib.A.x\n",
            &["lib.A.x"],
        ),
        (
            "the cases of an elim",
            "f : lib.A.T → Type 1\nf = λ x. elim x [ lib.B.c y ↦ lib.C.g y | lib.B.d ↦ lib.E.z ]\n",
            &["lib.A.T", "lib.B.c", "lib.C.g", "lib.B.d", "lib.E.z"],
        ),
        (
            "a mutual block with a line of its own, of which nothing is resolved",
            "unfoldable abbrev mutual\n  unfolding lib.Y.q\n  a : lib.A.T\n  a = lib.B.x\n",
            &["lib.Y.q", "lib.A.T", "lib.B.x"],
        ),
        (
            "behind the keyword",
            "t : Type 1 → Type 1\nt lib = package.lib.A.x\n",
            &["package.lib.A.x"],
        ),
        (
            "under a nearer binding of its first name a dotted name is no path",
            "data own : Type 0 where\n  c : own\n\nt : Type 1 → Type 1\nt lib = lib.f own.c\n",
            &[],
        ),
        (
            "a probe's contents, up to the first refusal, which here is that of the first path: the second is listed once the first has its table",
            "t : Type 1\nt = {! lib.A.x lib.B.y !}\n\nu : Type 1\nu = lib.C.z\n",
            &["lib.A.x", "lib.C.z"],
        ),
    ] {
        assert_eq!(paths(src), listed, "{what}:\n{src}");
    }
}

/// Over a whole file the walks over the operator index are charged a bounded number of steps per byte,
/// and there are walks besides the first and the last, but far fewer than sequences. Each text makes
/// one thing that a walk visits many or long, so a charge that is lost shows as too many walks.
#[test]
fn the_walks_over_the_operator_index_are_paid_for_by_what_is_read() {
    let n = 2_000;
    let head = "data N : Type 0 where\n  z : N\n\n";
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let declared = each(&|k| {
        format!(
            "infixl 20 ◌o{k}◌\nabbrev ◌o{k}◌ : N → N → N\n◌o{k}◌ = λ x y. x\n\nabbrev u{k} : N\nu{k} = z o{k} z\n\n"
        )
    });
    let sharing = each(&|k| format!("abbrev ◌o◌a{k}_ : N → N → N → N\n◌o◌a{k}_ = λ x y w. x\n\n"));
    let nested = each(&|k| format!("λ ◌a{k}_. z ("));
    let records = each(&|k| format!("record R{k} : Type 1 where\n  f : Type 0\n\n"));
    let group = each(&|k| format!("  g{k} : N\n  g{k} = z\n"));
    let sequences = each(&|_| "(λ ◌b◌. z) ".to_string());
    let uses = format!("abbrev f : N\nf = z {sequences}\n");
    let (long, many) = ("a".repeat(10 * n), "◌a".repeat(n / 10));
    for (what, src) in [
        ("operators declared", format!("{head}{declared}")),
        ("operators that share a part", format!("{head}{sharing}")),
        (
            "operator-named binders nested",
            format!("{head}abbrev f : N\nf = {nested}z{}\n", ")".repeat(n)),
        ),
        ("names of a block", records),
        ("members of a group", format!("{head}mutual\n{group}")),
        ("imports", format!("{head}{uses}")),
        (
            "binders with no name",
            format!(
                "{head}abbrev f : N\nf = λ {}. z {sequences}\n",
                "_ ".repeat(10 * n)
            ),
        ),
        (
            "a long name part",
            format!("{head}abbrev _{long}_ : N\n_{long}_ = z\n\n{uses}"),
        ),
        (
            "many name parts",
            format!("{head}{many}_ : N\n{many}_ = z\n\n{uses}"),
        ),
    ] {
        antt_terms::with_large_stack(move |_| {
            let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
            let mut globals = GlobalTable::default();
            let site = Site {
                file: FileId(9),
                span: crate::span::Span::at(0),
            };
            let imported = globals.push(GlobalEntry {
                name: "i".into(),
                kind: GlobalKind::Def,
                site,
            });
            let mut s = Scoper::new(
                &src,
                &toks,
                &cst,
                FileId(0),
                &mut globals,
                antt_terms::StackBudget::UNLIMITED,
            );
            for k in 0..if what == "imports" { 10 * n } else { 0 } {
                s.import(Import {
                    own: Default::default(),
                    passes: Default::default(),
                    spelling: format!("i{k}"),
                    global: imported,
                    fixity: None,
                    public: true,
                    unfold: true,
                });
            }
            s.file(&cst.file, &mut FakeSession { file: FileId(0) })
                .expect("scopes");
            assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
            // (Each walk except the last two is paid for by the items read after it, and an item is at
            // least a byte. A walk costs a few steps per byte of the names in scope, except the name
            // of many parts, charged its length once per part, and the imports, which are no text.)
            let unpaid = match what {
                "many name parts" => (n as u64 / 10 + 8) * (n as u64 / 40 + 8),
                "imports" => 4 * 10 * n as u64,
                _ => 4 * src.len() as u64,
            };
            let bound = OPS_CHECK_SHARE * src.len() as u64 + 2 * unpaid;
            let walks = 3..=toks.len() as u64 / 32;
            assert!(
                s.ops_walked_in_all <= bound && walks.contains(&s.ops_walks),
                "{what}: {} walks were charged {} steps, over a text of {} tokens and {} bytes",
                s.ops_walks,
                s.ops_walked_in_all,
                toks.len(),
                src.len()
            );
        });
    }
}

/// Scope a small text, whose end runs a walk. Then plant each round of `rounds` and run the check as
/// where a sequence of no items begins: nothing was read since the walk, so only the per-spelling
/// check runs. If `to_the_end`, then scope an empty file, which ends with a walk.
fn after_a_file(rounds: &[&[OpsFault]], to_the_end: bool) {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let mut sess = FakeSession { file: FileId(0) };
    s.file(&cst.file, &mut sess).expect("scopes");
    let walks = s.ops_walks;
    for round in rounds {
        round.iter().for_each(|what| s.plant(*what));
        s.check_ops_as_at_a_sequence(0);
        assert_eq!(
            s.ops_walks, walks,
            "nothing was read since the walk at the file's end"
        );
    }
    if to_the_end {
        s.file(&[], &mut sess).expect("scopes");
    }
}

/// What `look` panics with.
fn the_panic_of(look: impl FnOnce() + std::panic::UnwindSafe) -> String {
    let caught = std::panic::catch_unwind(look).expect_err("a panic");
    *caught.downcast::<String>().expect("a message")
}

const AT_ITS_SPELLING: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`, after `◌⊕◌⊖◌` was bound or went out of scope";
const BY_THE_LAST_WALK: &str = "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check at the end of the file";

/// Reported bindings pass the checks, whether they come, go, shadow or are shadowed.
#[test]
fn reported_operators_pass_the_checks() {
    use OpsFault::*;
    after_a_file(
        &[
            &[LocalBinds],
            &[LocalBinds, LocalBinds],
            &[LocalLeaves],
            &[BlockBinds],
            &[LocalLeaves, LocalLeaves],
        ],
        true,
    );
}

/// The per-spelling check catches an index that wrongly says the operator is bound or unbound, also
/// after the spelling has passed one check.
#[test]
fn an_operator_that_the_index_forgets_or_invents_is_caught_at_its_spelling() {
    use OpsFault::*;
    for rounds in [
        &[&[BlockBinds][..], &[IndexForgets]][..],
        &[&[IndexInvents]],
    ] {
        let words = the_panic_of(|| after_a_file(rounds, false));
        assert_eq!(words, AT_ITS_SPELLING);
    }
}

/// The per-spelling check catches an index that has the operator's innermost local in the wrong slot.
#[test]
fn an_operator_whose_local_the_index_has_in_another_slot_is_caught_at_its_spelling() {
    use OpsFault::*;
    let words = the_panic_of(|| after_a_file(&[&[LocalBinds, LocalBinds, AnotherSlot]], false));
    assert_eq!(words, AT_ITS_SPELLING);
}

/// After an event that enters the spelling into the part maps, the per-spelling check looks into each
/// list that should hold it, and the one that should not; after one that takes it out, into each again.
#[test]
fn an_operator_that_the_part_maps_have_wrong_is_caught_at_its_spelling() {
    use OpsFault::*;
    use OpsKey::*;
    for key in [FirstPart, LastPart, Role, Skeleton] {
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Unlisted(key)]], false));
        assert_eq!(words, AT_ITS_SPELLING, "bound and not listed, {key:?}");
        let words =
            the_panic_of(|| after_a_file(&[&[LocalBinds], &[LocalLeaves, Listed(key)]], false));
        assert_eq!(words, AT_ITS_SPELLING, "listed and not bound, {key:?}");
    }
    let words = the_panic_of(|| after_a_file(&[&[BlockBinds, Listed(OtherRole)]], false));
    assert_eq!(words, AT_ITS_SPELLING);
}

/// A drift that no event reports is missed by the per-spelling check and caught by the walk at the
/// file's end: a lost binding, a list that lacks the spelling, and a list that holds it and should not.
#[test]
fn a_drift_that_no_event_tells_of_is_caught_at_the_end_of_the_file() {
    use OpsFault::*;
    for fault in [
        IndexForgetsUntold,
        Unlisted(OpsKey::LastPart),
        Listed(OpsKey::OtherRole),
    ] {
        let words = the_panic_of(|| after_a_file(&[&[BlockBinds], &[fault]], true));
        assert_eq!(words, BY_THE_LAST_WALK);
    }
}

/// A drift that no event reports is also caught by the next walk that the items read pay for, where a
/// sequence begins.
#[test]
fn a_drift_that_no_event_tells_of_is_caught_by_the_next_walk_that_is_paid_for() {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    s.plant(OpsFault::BlockBinds);
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
        .expect("scopes");
    let walks = s.ops_walks;
    s.plant(OpsFault::IndexForgetsUntold);
    s.check_ops_as_at_a_sequence(0);
    assert_eq!(
        s.ops_walks, walks,
        "nothing was read since the walk at the file's end"
    );
    let words = the_panic_of(std::panic::AssertUnwindSafe(|| {
        s.check_ops_as_at_a_sequence(1_000)
    }));
    assert_eq!(
        words,
        "antt's list of operators in scope disagrees with the names in scope about `◌⊕◌⊖◌`; found by the full check before an expression"
    );
}

/// A scope checker's first walk waits until the items read cover a step for each imported name: a short
/// term under many imports, such as one another front end hands in, is read without a walk.
#[test]
fn the_first_walk_waits_until_what_is_read_covers_the_imports() {
    let src = "abbrev a : Type 1\na = Type 0\n";
    let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let site = Site {
        file: FileId(9),
        span: crate::span::Span::at(0),
    };
    let imported = globals.push(GlobalEntry {
        name: "i".into(),
        kind: GlobalKind::Def,
        site,
    });
    let mut s = Scoper::new(
        src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    let imports = 1_000 * OPS_CHECK_SHARE as usize;
    for k in 0..imports {
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: format!("i{k}"),
            global: imported,
            fixity: None,
            public: true,
            unfold: true,
        });
    }
    s.check_ops_as_at_a_sequence(999);
    assert_eq!(s.ops_walks, 0, "too little was read");
    s.check_ops_as_at_a_sequence(1);
    assert_eq!(s.ops_walks, 1);
}

/// An operator that a layer binds and never reported is caught by a walk.
#[test]
fn an_operator_that_a_layer_does_not_report_is_caught_at_the_end_of_the_file() {
    let words = the_panic_of(|| after_a_file(&[&[OpsFault::LayerDoesNotReport]], true));
    assert_eq!(
        words,
        "antt's list of operators in scope is missing `◌⊗◌`, which is in scope; found by the full check at the end of the file"
    );
}

/// Two imports of one spelling that are not both constructors leave it ambiguous: it is no operator,
/// by the index and by the scope alike, so its name part is read as a name, which nothing binds.
#[test]
fn an_ambiguous_import_is_no_operator() {
    let src = format!("{NAT}abbrev f : ℕ → ℕ\nf x = x ⊕ x\n");
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let site = Site {
        file: FileId(9),
        span: crate::span::Span::at(0),
    };
    let two = [(); 2].map(|()| {
        globals.push(GlobalEntry {
            name: "◌⊕◌".into(),
            kind: GlobalKind::Def,
            site,
        })
    });
    let mut s = Scoper::new(
        &src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    for global in two {
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "◌⊕◌".into(),
            global,
            fixity: None,
            public: true,
            unfold: true,
        });
    }
    s.file(&cst.file, &mut FakeSession { file: FileId(0) })
        .expect("scopes");
    let errors: Vec<String> = s.errors.iter().map(|e| e.message.finding()).collect();
    assert!(
        matches!(&errors[..], [one] if one.contains("`⊕`")),
        "{errors:?}"
    );
}

/// An operator applied resolves to the binding that its name has written plainly at the same place,
/// whichever layer binds it, and in the pairs below when one binding shadows another. Each text puts
/// `x ⊕ x` beside `◌⊕◌ x x`; an imported `◌⊕◌` is in scope in all, and only the first uses it.
#[test]
fn an_operator_applied_denotes_what_its_spelling_denotes_as_a_name() {
    use crate::span::Span;
    let both = "x ⊕ x + ◌⊕◌ x x";
    let declared = "infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ = λ a b. a\n";
    let record = "record R : Type 0 where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n";
    let in_block = format!("  infixl 7 ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n");
    for (what, text) in [
        ("an import", format!("abbrev f : ℕ → ℕ\nf x = {both}\n")),
        (
            "a block's",
            format!("{declared}abbrev f : ℕ → ℕ\nf x = {both}\n"),
        ),
        (
            "a pending member",
            format!("infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = {both}\n"),
        ),
        (
            "a module parameter",
            format!("mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
        ),
        (
            "a parameter over a block's",
            format!("{declared}mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n{in_block}"),
        ),
        (
            "a where block's over a block's",
            format!(
                "{declared}abbrev f : ℕ → ℕ\nf x = {both} where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  ◌⊕◌ = λ a b. b\n"
            ),
        ),
        (
            "a where block's pending member over a block's",
            format!(
                "{declared}abbrev f : ℕ → ℕ\nf x = x where\n  infixl 7 ◌⊕◌\n  ◌⊕◌ : ℕ → ℕ → ℕ\n  zero ⊕ x = x\n  suc y ⊕ x = {both}\n"
            ),
        ),
        (
            "an opened field",
            format!(
                "{record}mod _ (M : R) where\n  open M use ◌⊕◌\n  abbrev f : ℕ → ℕ\n  f x = {both}\n"
            ),
        ),
    ] {
        let src = format!("{NAT}{text}");
        let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let mut globals = GlobalTable::default();
        let imported = globals.push(GlobalEntry {
            name: "◌⊕◌".into(),
            kind: GlobalKind::Def,
            site: Site {
                file: FileId(9),
                span: Span::at(0),
            },
        });
        let mut s = Scoper::new(
            &src,
            &toks,
            &cst,
            FileId(0),
            &mut globals,
            antt_terms::StackBudget::UNLIMITED,
        );
        s.import(Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: "◌⊕◌".into(),
            global: imported,
            fixity: Some(Fixity {
                assoc: crate::cst::Assoc::Left,
                level: 7,
            }),
            public: true,
            unfold: true,
        });
        (s.file(&cst.file, &mut FakeSession { file: FileId(0) }))
            .unwrap_or_else(|e| panic!("{what}: {}", e.message.finding()));
        assert!(s.errors.is_empty(), "{what}: {:?}", s.errors.first());
        let res = s.finish();
        let at = src.rfind(both).expect("the two uses");
        let sites = |from: usize, len: usize| -> Vec<Site> {
            (res.iter()
                .filter(|r| r.occurrence == Span::new(from, from + len)))
            .map(|r| r.site)
            .collect()
        };
        let part = sites(at + "x ".len(), "⊕".len());
        let name = sites(at + "x ⊕ x + ".len(), "◌⊕◌".len());
        assert!(
            !part.is_empty() && part == name,
            "{what}: the part {part:?}, the name {name:?}"
        );
        assert_eq!(part[0].file == FileId(9), what == "an import", "{what}");
    }
}

/// A local comes before a pending member: inside the definition of `◌⊕◌`, a λ binder of that name is
/// what `x ⊕ x` under it means, and such a binder can have no fixity.
#[test]
fn a_local_operator_shadows_the_pending_member_of_its_name() {
    let e = scope_err(&format!(
        "{NAT}infixl 7 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ x = x\nsuc y ⊕ x = (λ ◌⊕◌. (x ⊕ x)) y\n"
    ));
    assert!(
        e.contains("`◌⊕◌` is used as an operator but no fixity for it is in scope"),
        "{e}"
    );
}

/// A word that is a name and a part of an operator is refused where the text could be read either way, and only there (spec §2.4, R1).
#[test]
fn a_part_that_is_a_name_too_is_refused_where_either_could_be_meant() {
    let ite = "abbrev then : ℕ\nthen = zero\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ = λ a b c. a\n";
    let used = "abbrev t : ℕ\nt = if zero then zero else zero\n";
    let op = |name: &str| format!("infix 0 {name}\nabbrev {name} : ℕ → ℕ → ℕ\n{name} = λ a b. a\n");
    let cons = "infix 9 big◌\ninfixr 5 ◌⊕◌\ndata D : Type 0 where\n  big◌ : ℕ → D\n  big : ℕ → D\n  ◌⊕◌ : ℕ → D → D\n  ⊕ : D\nabbrev f : D → ℕ\n";
    for (text, refused) in [
        (format!("{ite}{used}"), false),
        (format!("{ite}{}{used}", op("if◌else◌")), true),
        (format!("{ite}{}{used}", op("◌else◌")), false),
        (
            format!(
                "{ite}{}infix 0 if◌\nabbrev if◌ : ℕ → ℕ\nif◌ = λ a. a\n{used}",
                op("◌else◌")
            ),
            true,
        ),
        (format!("{cons}f (big n) = n\n"), true),
        (format!("{cons}f (n ⊕ d) = n\n"), false),
        (format!("{cons}f (n ⊕ big m) = n\n"), true),
        (format!("{cons}f (zero ⊕ d) = zero\n"), true),
        // (the prelude's `tr`)
        (
            "infix 9 tr◌\nabbrev tr◌ : ℕ → ℕ\ntr◌ n = n\nabbrev t : ℕ\nt = tr zero\n".to_string(),
            false,
        ),
    ] {
        let said = scope(&format!("{NAT}{text}")).err();
        let so = (said.as_ref()).is_some_and(|e| e.contains("is both a name and a part"));
        assert_eq!((said.is_some(), so), (refused, refused), "{text}{said:?}");
    }
}

/// A Σ binder that is named like an operator binds the operator behind it, as it binds the plain name. Before it the declared one is meant.
#[test]
fn a_sigma_binder_rebinds_an_operator_applied_behind_it() {
    use crate::span::Span;
    let declared = "abbrev ⌈◌⌉ : ℕ → ℕ\n⌈◌⌉ = λ a. a\n";
    let src = format!(
        "{NAT}{declared}abbrev T : ℕ → Type 0\nT x = ⌈ x ⌉ × (⌈◌⌉ : ℕ → ℕ) × ⌈ x ⌉ + ⌈◌⌉ x\n"
    );
    let (_, res, _) = scope(&src).unwrap();
    let site_of = |from: usize, len: usize| -> Vec<usize> {
        (res.iter()
            .filter(|r| r.occurrence == Span::new(from, from + len)))
        .map(|r| r.site.span.start as usize)
        .collect()
    };
    let binder = src.rfind("(⌈◌⌉ :").expect("the binder") + 1;
    let signature = src.find(" ⌈◌⌉ :").expect("the declaration") + 1;
    let before = src.rfind("⌈ x ⌉ ×").expect("the use before the binder");
    let behind = src.rfind("⌈ x ⌉ +").expect("the use behind it");
    let plain = src.rfind("⌈◌⌉ x").expect("the plain name");
    assert_eq!(site_of(before, "⌈".len()), [signature]);
    assert_eq!(site_of(behind, "⌈".len()), [binder]);
    assert_eq!(site_of(plain, "⌈◌⌉".len()), [binder]);
}

/// A module's exports are in the order of their spellings however they are given, those of one
/// spelling as they were given; and `named` finds all of a spelling and nothing else: also the first
/// and the last, a spelling that is a prefix of another, and none.
#[test]
fn exports_are_found_by_their_spelling_however_they_were_given() {
    let import = |(spelling, id): &(&str, u32)| Import {
        own: Default::default(),
        passes: Default::default(),
        spelling: spelling.to_string(),
        global: GlobalId(*id),
        fixity: None,
        public: true,
        unfold: true,
    };
    let given = [
        ("m", 4),
        ("a", 9),
        ("z", 0),
        ("mm", 2),
        ("m", 1),
        ("b", 7),
        ("m", 3),
    ];
    let mut set = Exports::new(given[..5].iter().map(import).collect());
    given[5..].iter().for_each(|i| set.insert(import(i)));
    let all: Vec<(&str, u32)> = (set.iter().map(|i| (i.spelling.as_str(), i.global.0))).collect();
    let in_order = [
        ("a", 9),
        ("b", 7),
        ("m", 4),
        ("m", 1),
        ("m", 3),
        ("mm", 2),
        ("z", 0),
    ];
    assert_eq!(all, in_order);
    for spelling in ["a", "b", "m", "mm", "z", "", "l", "n", "zz"] {
        let found: Vec<u32> = set.named(spelling).iter().map(|i| i.global.0).collect();
        let filtered: Vec<u32> = (in_order.iter().filter(|(s, _)| *s == spelling))
            .map(|(_, id)| *id)
            .collect();
        assert_eq!(found, filtered, "{spelling}");
    }
}

/// Written escaped, a name is declared, bound and used whatever it spells (§2.1): a reserved word, the
/// start of a comment, a name with a part that is none. It is the name it spells: the bare spelling, where the
/// lexer reads that as a name, means the same.
#[test]
fn an_escaped_name_is_declared_bound_and_used() {
    for name in ["in", "λ", "--x", "count_0", "kind_held_as", "a__b", "open_"] {
        let n = format!("«{name}»");
        // (the forms of the test below, which refuses the last four written bare)
        for src in [
            format!(
                "abbrev pub {n} : Type 1\n{n} = Type 0\nabbrev pub «use» : Type 1\n«use» = {n}\n"
            ),
            format!("pub data {n} : Type 0 where\nabbrev pub «use» : Type 1\n«use» = {n} → {n}\n"),
            format!("pub data D : Type 0 where\n  {n} : D\nabbrev pub «use» : D\n«use» = {n}\n"),
            format!("record {n} : Type 0 where\n"),
            format!(
                "pub record R : Type 1 where\n  pub {n} : Type 0\nabbrev pub «use» : R → Type 0\n«use» r = r.{n}\n"
            ),
            format!("abbrev f : Type 1\nf = {n} where\n  {n} : Type 1\n  {n} = Type 0\n"),
            format!("abbrev f {{{n}}} : Type ({n} + 1)\nf = Type {n}\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {n}. {n}\n"),
            format!("abbrev f : ({n} : Type 0) → {n} → {n}\nf a b = b\n"),
            format!("abbrev f : Type 1\nf = let {n} = Type 0 in {n}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {n} = {n}\n"),
            format!("data D ({n} : Type 0) : Type 0 where\n  c : {n} → D {n}\n"),
            format!("mod _ ({n} : Type 0) where\n  abbrev f : Type 0\n  f = {n}\n"),
            format!(
                "abbrev f : {{{n} : Type 0}} → {n} → {n}\nf x = x\nabbrev g : Type 0 → Type 0\ng A = f {{{n} = Type 0}} A\n"
            ),
        ] {
            assert_eq!(scope_errs(&src), [""; 0], "{src}");
        }
    }
    // one atom, two ways to write it
    // (a bare word with a hole that is no operator's name is read as the atom of its characters)
    for (declared, used) in [("count_0", "count_0"), ("«x»", "x"), ("x", "«x»")] {
        let src = format!(
            "abbrev pub {declared} : Type 1\n{declared} = Type 0\nabbrev pub «use» : Type 1\n«use» = {used}\n"
        );
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
    }
    assert!(
        scope_err("abbrev «x» : Type 1\n«x» = Type 0\nabbrev x : Type 1\nx = Type 0\n")
            .contains("already declared")
    );
}

/// A name is a sequence of atoms and holes, and `« »` makes one atom of what stands inside.
#[test]
fn an_escape_makes_one_atom() {
    let n = "data N : Type 0 where\n  z : N\n";
    // `max_len` is one atom. It has no parts, so the words `max` and `len` stay free, under every kind of binder and under a declaration.
    // The control: `max◌len`, two atoms around a hole, takes them.
    let taken = "`max` is a name part of an operator in scope and cannot be bound here; rename it";
    for text in [
        "abbrev f : N → N → N\nf = λ B. λ max. max\n",
        "abbrev f : N → N → N\nf B max = max\n",
        "abbrev f : (B : N) → (max : N) → N\nf a b = b\n",
        "abbrev f : {B : N} → {max : N} → N\nf = z\n",
        "abbrev f : N\nf = let B = z in let max = z in max\n",
        "abbrev f : Type 0\nf = (B : N) × (max : N) × N\n",
        "data D (B : N) (max : N) : Type 0 where\n",
        "record R (B : N) (max : N) : Type 0 where\n",
        "mod _ (B : N) (max : N) where\n  abbrev f : N\n  f = max\n",
        "abbrev B : N → N\nB = λ a. a\nabbrev f : N → N\nf = λ max. max\n",
    ] {
        let with = |binder: &str| format!("{n}{}", text.replace('B', binder));
        assert_eq!(scope_errs(&with("max_len")), [""; 0], "{text}");
        assert_eq!(scope_errs(&with("max◌len")), [taken], "{text}");
    }
    // It is another name than `max◌len`: each is written as it was bound, and both can be declared.
    let used = |binder: &str, body: &str| format!("{n}abbrev f : N → N\nf = λ {binder}. {body}\n");
    assert_eq!(scope_errs(&used("max_len", "max_len")), [""; 0]);
    assert_eq!(scope_errs(&used("max◌len", "max◌len")), [""; 0]);
    // (what each is then asked: `a_name_that_is_not_in_scope_is_asked_whether_a_near_one_was_meant`)
    assert_eq!(
        scope_errs(&used("max_len", "max◌len")),
        ["`max◌len` is not in scope"]
    );
    assert_eq!(
        scope_errs(&used("max◌len", "max_len")),
        ["`max_len` is not in scope"]
    );
    let both = format!("{n}abbrev a_b : N\na_b = z\nabbrev a◌b : N → N\na◌b x = x\n");
    assert_eq!(scope_errs(&both), [""; 0]);
    // `a + b` is `◌+◌ a b`, and is not `_+_ a b`.
    let plus = format!("{n}infixl 6 ◌+◌\nabbrev ◌+◌ : N → N → N\na + b = a\n");
    let under = |body: &str| format!("{plus}abbrev u : N\nu = {body}\n");
    assert_eq!(scope_errs(&under("◌+◌ z z")), [""; 0]);
    let old = "is not in scope: an operator's argument places are written `◌`, as in";
    assert_eq!(
        scope_errs(&under("_+_ z z")),
        [format!("`_+_` {old} `◌+◌`")]
    );
    assert_eq!(scope_errs(&under("(_+ z) z")), [format!("`_+` {old} `◌+`")]);
    assert_eq!(
        scope_errs(&under("(λ _⊕_. z ⊕ z) z")),
        [format!("`⊕` {old} `◌⊕◌`")]
    );
    assert_eq!(
        scope_errs(&under("(λ max_len_. len) z")),
        ["`len` is not in scope"]
    );
    let list = format!("{n}data L : Type 0 where\n  _::_ : N → L → L\nabbrev u : L → N\n");
    for pattern in ["x :: xs", "_ :: xs", "x :: y :: xs"] {
        let said = scope_errs(&format!("{list}u ({pattern}) = z\n"));
        assert_eq!(said, [format!("`::` {old} `◌::◌`")], "{pattern}");
    }
    for (sides, why) in [
        (":: (one x)", "no constructor `one`"),
        (":: x x", "bound twice"),
    ] {
        let said = scope_err(&format!("{list}u {sides} = z\n"));
        assert!(said.contains(why), "{said}");
    }
    let field = format!("{n}record M : Type 0 where\n  _·_ : N → N → Type 0\n  law : z · z\n");
    assert_eq!(scope_errs(&field), [format!("`·` {old} `◌·◌`")]);
    let clause = scope_err(&format!("{n}abbrev _⊕_ : N → N → N\na ⊕ b = a\n"));
    assert!(clause.contains("written `◌`: `◌⊕◌`"), "{clause}");
    assert_eq!(scope_errs(&under("(λ _+_. z + z) z")), [""; 0]);
    assert_eq!(scope_errs(&under("(λ _+. _+) z")), [""; 0]);
    // An atom is a part of an operator's name like any other: `◌_+_◌ a b` and `a _+_ b` are one thing.
    let odd = format!("{n}infixl 6 ◌_+_◌\nabbrev ◌_+_◌ : N → N → N\na _+_ b = a\n");
    for body in ["z _+_ z", "◌_+_◌ z z", "z _+_ z _+_ z", "(◌_+_ z) z"] {
        let src = format!("{odd}abbrev u : N\nu = {body}\n");
        assert_eq!(scope_errs(&src), [""; 0], "{src}");
    }
    assert_eq!(
        scope_errs(&format!("{odd}abbrev u : N → N\nu = λ _+_. z\n")),
        ["`_+_` is a name part of an operator in scope and cannot be bound here; rename it"]
    );
    // Not a reserved word: its marks are dropped, as of any atom, and `◌in◌` is no operator's name.
    assert!(
        scope_err(&format!("{n}abbrev ◌«in»◌ : N → N → N\n◌«in»◌ a b = a\n"))
            .contains("has the part `in`, which is a reserved word")
    );
    // The marks are a way of writing: `«+»` and `+` are one atom, as a part, in the operator's name and at a binder.
    assert_eq!(scope_errs(&under("z «+» z")), [""; 0]);
    assert_eq!(scope_errs(&under("◌«+»◌ z z")), [""; 0]);
    assert!(
        scope_err(&format!("{plus}abbrev u : N → N\nu = λ «+». z\n"))
            .contains("is a name part of an operator in scope")
    );
    // A name that is spelled like a part and was declared before the operator is written in parentheses, and the refusal says so.
    let hidden = |used: &str| {
        format!("abbrev + : Type 1\n+ = Type 0\n{plus}abbrev u : Type 1\nu = {used}\n")
    };
    let hint = "an operand is missing before `+` (here `+` is read as part of an operator; to use the name `+` that is in scope, write `(+)`)";
    assert_eq!(scope_errs(&hidden("(+)")), [""; 0]);
    assert_eq!(scope_errs(&hidden("+")), [hint]);
    assert_eq!(scope_errs(&hidden("«+»")), [hint]);
    let at_the_end = hint.replace("before `+`", "at the end");
    assert_eq!(scope_errs(&hidden("z +")), [at_the_end]);
    // (likewise a name that an `open` line gave)
    let opened = |used: &str| {
        format!(
            "{plus}record R : Type 0 where\n  one : N\nmod _ (r : R) where\n  open r use one as +\n  abbrev u : N\n  u = {used}\n"
        )
    };
    assert_eq!(scope_errs(&opened("+")), [hint]);
    assert_eq!(scope_errs(&opened("(+)")), [""; 0]);
    // (nothing else in scope has that spelling: no note)
    assert_eq!(
        scope_errs(&under("+")),
        ["an operand is missing before `+`"]
    );
    // An atom that is written bare is a name, in a name with an escape too.
    for (name, why) in [
        ("«x»◌0", "has the part `0`, which is a numeral"),
        ("«x»◌in", "has the part `in`, which is a reserved word"),
    ] {
        let e = scope_err(&format!("abbrev {name} : Type 1\n{name} = Type 0\n"));
        assert!(e.contains(why), "{name}: {e}");
    }
    // A module's name has no hole.
    let report = crate::session::check_file(
        "use Prim.Axiom as ◌+◌\n",
        antt_terms::StackBudget::UNLIMITED,
    );
    let said = report.stopped.expect("it is refused");
    assert!(said.words().contains("cannot stand in a module's name"));
    // A fixity line names an operator, and an atom is none.
    assert!(
        scope_err(&format!("{n}infixl 6 _+_\nabbrev _+_ : N\n_+_ = z\n"))
            .contains("is not an operator name")
    );
}

/// In a name antt's own text declares or binds, each part between `_` places is itself a name. The
/// refusal is the scope checker's, at the part, for the declaration it stands in; the file goes on.
#[test]
fn every_part_of_a_declared_or_bound_name_is_itself_a_name() {
    const RULE: &str = "in a name `◌` marks an argument place and each part between those places \
                        must itself be a name";
    let e = scope_err("abbrev ◌do◌ : Type 0 → Type 0 → Type 0\n◌do◌ a b = a\n");
    assert_eq!(
        e,
        format!(
            "10: the name `◌do◌` has the part `do`, which is a reserved word (it opens a `do` block); \
             {RULE}: rename it"
        )
    );
    // the place is the part's, in bytes, also after multi-byte characters
    assert!(scope_err("abbrev ∷∷◌do : Type 1\n∷∷◌do = Type 0\n").starts_with("16: "));
    for (name, part, what) in [
        ("◌↦◌", "↦", "a reserved word"),
        ("[◌]", "[", "a reserved word"),
        ("◌≃[◌]◌", "]", "a reserved word"),
        ("open◌", "open", "a reserved word"),
        ("x◌1", "1", "a numeral"),
        ("◌?a◌", "?a", "a hole"),
        ("and◌elim◌left", "elim", "a reserved word"),
    ] {
        let refusal = format!("the name `{name}` has the part `{part}`, which is {what}; {RULE}: ");
        // every place that declares or binds: a function, a data type, a constructor, a record, a
        // field, a `where` function, a level parameter; a λ's, a Π's, a `let`'s and a pattern's
        // variable, a data and a module parameter
        for src in [
            format!("abbrev {name} : Type 1\n{name} = Type 0\n"),
            format!("data {name} : Type 0 where\n"),
            format!("data D : Type 0 where\n  {name} : D\n"),
            format!("record {name} : Type 0 where\n"),
            format!("record R : Type 1 where\n  {name} : Type 0\n"),
            format!("abbrev f : Type 1\nf = g where\n  {name} : Type 1\n  {name} = Type 0\n"),
            format!("abbrev f {{{name}}} : Type 1\nf = Type 0\n"),
            format!("abbrev f : Type 0 → Type 0\nf = λ {name}. {name}\n"),
            format!("abbrev f : ({name} : Type 0) → Type 0\nf a = a\n"),
            format!("abbrev f : Type 1\nf = let {name} = Type 0 in {name}\n"),
            format!("abbrev f : Type 0 → Type 0\nf {name} = {name}\n"),
            format!("data D ({name} : Type 0) : Type 0 where\n"),
            format!("mod _ ({name} : Type 0) where\n  abbrev f : Type 1\n  f = Type 0\n"),
        ] {
            let errs = scope_errs(&src);
            assert!(
                errs.first().is_some_and(|e| e.starts_with(&refusal)),
                "{src}\n{errs:?}"
            );
        }
    }
    // one declaration is refused, not the file: what stands below is read
    let errs = scope_errs("abbrev h◌1 : Type 1\nh◌1 = Type 0\nabbrev ok : Type 1\nok = nope\n");
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(errs[1].contains("`nope` is not in scope"), "{errs:?}");
    // a use of such a name that nothing declares is not in scope, like any other
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = count◌0\n"),
        ["`count◌0` is not in scope"]
    );
    // punctuation glued to a placeholder is more often a missing space
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = _]\n"),
        [
            "`_]` is not in scope: it was read as one name; to write `]` itself beside a `_`, put a space between them"
        ]
    );
    // but beside a word it is part of a name
    assert_eq!(
        scope_errs("abbrev f : Type 1\nf = ×_prop\n"),
        ["`×_prop` is not in scope"]
    );
    // a name that is no constructor, applied in a pattern
    let data = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev d : N → N\nd n = n\n\n";
    for (clause, why) in [
        ("f (succ m) = z", "no constructor `succ` is in scope"),
        (
            "f (d m) = z",
            "`d` is not a constructor, nor declared `pattern abbrev`",
        ),
        (
            "f n = elim n [ z ↦ z | succ m ↦ z ]",
            "no constructor `succ` is in scope",
        ),
        (
            "f n = elim n [ z ↦ z | d m ↦ z ]",
            "`d` is not a constructor, nor declared `pattern abbrev`",
        ),
    ] {
        let (head, more) = match why.contains("succ") {
            true => ("succ", ""),
            false => ("d", "; a constructor that it hides is written `T.c`"),
        };
        assert_eq!(
            scope_errs(&format!("{data}abbrev f : N → N\n{clause}\n")),
            [format!(
                "`{head}` is applied to arguments in a pattern, but {why} (a pattern is made of constructors, variables and `_`){more}"
            )],
            "{clause}"
        );
    }
    // (an operator nothing is known of: the head is what the refusal speaks of)
    assert_eq!(
        scope_errs(&format!("{data}abbrev f : N → N\nf (x ∷ xs) = z\n")),
        [
            "`x` is applied to arguments in a pattern, but no constructor `x` is in scope (a pattern is made of constructors, variables and `_`)"
        ]
    );
    // an operator in scope run together with names in scope: what to write
    let run_together = |body: &str| {
        scope_errs(&format!(
            "infixl 6 ◌+◌\nabbrev ◌+◌ : Type 0 → Type 0 → Type 0\n◌+◌ a b = a\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
        ))
        .join(" / ")
    };
    for (body, name, write) in [
        ("n+n", "n+n", "n + n"),
        ("n +n", "+n", "+ n"),
        ("n+ n", "n+", "n +"),
    ] {
        assert_eq!(
            run_together(body),
            format!(
                "`{name}` is not in scope: it was read as one name; if the `+` in it belongs to the operator in scope, write `{write}`"
            )
        );
    }
    assert!(
        run_together("n+n+1")
            .ends_with("if the signs in it are the operators in scope, write `n + n + 1`")
    );
    // (a near name is advised instead)
    let near = run_together("let n+n+0 = n in n+n+1");
    assert_eq!(near, "`n+n+1` is not in scope");
    assert_eq!(run_together("n++n"), "`n++n` is not in scope");
    // (a dash between two declared names is a lemma's name; beside a variable it may be the operator)
    let dashed = |body: &str| {
        scope_errs(&format!(
            "infixl 6 ◌-◌\nabbrev ◌-◌ : Type 0 → Type 0 → Type 0\n◌-◌ a b = a\n\nabbrev one : Type 1\none = Type 0\n\nabbrev f : Type 0 → Type 0\nf n = {body}\n"
        ))
        .join(" / ")
    };
    assert_eq!(dashed("one-one"), "`one-one` is not in scope");
    assert!(!dashed("f-one").contains("f - one"));
    assert!(dashed("n-one").ends_with("write `n - one`"));
    // the core text format's notation for an abstraction over dimensions, pasted into a source file: what to write
    assert_eq!(
        run_together("⟨i⟩ n"),
        "`⟨i⟩` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes an abstraction over dimensions; in a source file they are `λ i. t` and `λ i j. t`"
    );
    assert!(
        run_together("⟨i j⟩ n").starts_with(
            "`⟨i` is not in scope: `⟨i⟩ t` and `⟨i j⟩ t` are how antt's core text format writes"
        ),
        "{}",
        run_together("⟨i j⟩ n")
    );
    // (an operator in scope that begins so comes first)
    assert_eq!(
        scope_errs("infix 4 ⟨◌⟩◌\nabbrev ⟨◌⟩◌ : Type 0 → Type 0 → Type 0\n⟨ a ⟩ b = a\n\nabbrev f : Type 0 → Type 0\nf n = ⟨n ⟩ n\n")
            .join(" / "),
        "`⟨n` is not in scope: it was read as one name; if the `⟨` in it belongs to the operator in scope, write `⟨ n`"
    );
    // the printer's name for a `where`-bound function, pasted back from a goal
    let lifted = |body: &str| {
        let src = format!(
            "abbrev f : Type 0 → Type 0\nf n = go n where\n  go : Type 0 → Type 0\n  go m = m\n\nabbrev g : Type 0 → Type 0\ng n = {body}\n"
        );
        let report = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let errors = (report.decls.iter().flat_map(|d| d.errors.iter())).chain(&report.stopped);
        errors.map(|e| e.words()).collect::<Vec<_>>().join(" / ")
    };
    let said = lifted("f.@where.go.@where.h n");
    assert!(
        said.starts_with("a name such as `f.@where.g` is how antt shows `g` of the `where` block"),
        "{said}"
    );
    // (`where` behind a dot is a name like `in`)
    assert_eq!(
        lifted("n.where.go").replace("where", "in"),
        lifted("n.in.go")
    );
    // (not where what stands beside the operator is itself unknown)
    assert_eq!(run_together("n+m"), "`n+m` is not in scope");
    assert_eq!(run_together("add-comm"), "`add-comm` is not in scope");
    // a file that does not parse never reaches the scope checker: the syntax error names the
    // nearest such name before it, a likely cause, in the refusal's words
    for (src, at, name) in [
        ("k = λ_. zero\n", "1:5", "`λ_` is one name"),
        (
            "k n = elim n [ z ↦ z | s m ↦ _]\nj = z\n",
            "1:30",
            "`_]` is one name",
        ),
        (
            "k n = elim n [ z ↦ z | s m ↦ _]\n",
            "1:30",
            "`_]` is one name",
        ),
        (
            "infixr 2 ◌↦◌\n◌↦◌ : Type 0 → Type 0 → Type 0\nA ↦ B = A\n",
            "2:1",
            "the name `◌↦◌` has the part",
        ),
    ] {
        let e = parse_file(src, antt_terms::StackBudget::UNLIMITED).expect_err("does not parse");
        assert!(
            e.message
                .finding()
                .contains(&format!(" (note: at {at}, {name}")),
            "{src}\n{}",
            e.message.finding()
        );
    }
    let e = parse_file("k = λ. zero\n", antt_terms::StackBudget::UNLIMITED).expect_err("no parse");
    assert!(
        !e.message.finding().contains("has the part"),
        "{}",
        e.message.finding()
    );
    // a fixity line (an import's bare names: tests/modules.rs)
    assert!(scope_err("infixl 5 ◌0◌\n").contains("has the part `0`, which is a numeral"));
    // the refused name is no operator, so its parts stay ordinary words: one error
    let errs = scope_errs(&format!(
        "{NAT}abbrev h◌1 : ℕ\nh◌1 = zero\nabbrev k : ℕ → ℕ\nk h = suc h\n"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
}

/// A signature's level parameters are in scope in its clauses; writing one again on the left of
/// `=` is refused, and the refusal says that they need not be written there.
#[test]
fn a_level_parameter_repeated_on_a_clauses_left_is_told_it_is_in_scope_already() {
    let errs = scope_errs(&format!(
        "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL {{ℓ}} x = x\n"
    ));
    assert_eq!(
        errs,
        vec![
            "`ℓ` is a level parameter here, in scope already: nothing binds it again (a clause does not repeat its signature's level parameters on the left of `=`), and a term variable needs another name"
                .to_string()
        ]
    );
    // (in scope in the clause's body, with nothing written on the left)
    assert!(
        scope_errs(&format!(
            "{NAT}abbrev idL {{ℓ}} : {{A : Type ℓ}} → A → A\nidL x = x\nabbrev useL {{ℓ}} : {{A : Type ℓ}} → A → A\nuseL x = idL {{ℓ}} x\n"
        ))
        .is_empty()
    );
}

/// A name that the signature binds and the clause does not: the message says that a signature's names do not
/// reach the clauses, and what to write.
#[test]
fn a_name_the_signature_binds_is_said_to_be_that() {
    let braces = "`A` is not in scope: `idw`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, `idw {A = A} … = …`";
    // in a `where` helper's signature, and in the body
    for text in [
        "abbrev idw {ℓ} : {A : Type ℓ} → A → A\nidw a = go a\n  where\n    go : A → A\n    go x = x\n",
        "abbrev idw {ℓ} : {A : Type ℓ} → A → Type ℓ\nidw a = A\n",
    ] {
        assert_eq!(scope_errs(text), [braces], "{text}");
    }
    // an explicit argument; one behind an arrow; the nearest function's signature is the one named
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev ex : ℕ → (n : ℕ) → ℕ\nex k m = n\n")),
        [
            "`n` is not in scope: `ex`'s signature binds it, but a signature's names do not reach the clauses; use what the left of the clause writes for that argument"
        ]
    );
    // an implicit behind an explicit argument is bound at its place (before it, it is refused later)
    for signature in [
        "(n : ℕ) → {B : Type 0} → B → Type 0",
        "ℕ → {B : Type 0} → B → Type 0",
    ] {
        assert_eq!(
            scope_errs(&format!("{NAT}abbrev ar : {signature}\nar n b = B\n")),
            [
                "`B` is not in scope: `ar`'s signature binds it, but a signature's names do not reach the clauses; bind it on the left of the clause, at its place among the arguments, `ar … {B = B} … = …`"
            ]
        );
        assert!(
            scope_errs(&format!(
                "{NAT}abbrev ar : {signature}\nar n {{B = B}} b = B\n"
            ))
            .is_empty()
        );
    }
    // of two binders of one name the later, which shadows the other
    let twice = scope_errs(&format!(
        "{NAT}abbrev tw : (A : ℕ) → {{A : Type 0}} → A → Type 0\ntw n a = A\n"
    ));
    assert!(twice[0].ends_with("`tw … {A = A} … = …`"), "{twice:?}");
    // an operator is shown by its whole name, as its clause then has to be written
    let operator = "infixl 6 ◌⊕◌\nabbrev ◌⊕◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n";
    let between = scope_errs(&format!("{operator}a ⊕ b = A\n"));
    assert!(between[0].ends_with("`◌⊕◌ {A = A} … = …`"), "{between:?}");
    assert!(scope_errs(&format!("{operator}◌⊕◌ {{A = A}} a b = A\n")).is_empty());
    let nested = scope_errs(&format!(
        "{NAT}abbrev out : (n : ℕ) → ℕ\nout k = go k\n  where\n    go : (n : ℕ) → ℕ\n    go m = n\n"
    ));
    assert!(
        nested[0].starts_with("`n` is not in scope: `go`'s signature binds it"),
        "{nested:?}"
    );
    // bound on the left it is in scope; another name keeps the plain message; so does a name that only
    // a binder further in binds
    assert!(
        scope_errs("abbrev ok {ℓ} : {A : Type ℓ} → A → A\nok {A = A} a = go a\n  where\n    go : A → A\n    go x = x\n")
            .is_empty()
    );
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev no : (n : ℕ) → ℕ\nno k = zzz\n")),
        ["`zzz` is not in scope"]
    );
    assert_eq!(
        scope_errs(&format!("{NAT}abbrev in' : ((n : ℕ) → ℕ) → ℕ\nin' f = n\n")),
        ["`n` is not in scope"]
    );
    // after the function's clauses its signature is forgotten
    assert_eq!(
        scope_errs(&format!(
            "{NAT}abbrev one : (n : ℕ) → ℕ\none k = k\nabbrev two : ℕ\ntwo = n\n"
        )),
        ["`n` is not in scope"]
    );
}

#[test]
fn a_where_helper_naming_its_own_function_says_why_it_is_out_of_scope() {
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tF n)\n"
    ));
    assert!(
        errs[0].starts_with("`tF` is not in scope inside its own `where` block: a `where`-bound function is lifted out of the clause as a definition of its own over the clause's variables, so it cannot use `tF`"),
        "{errs:?}"
    );
    // an operator used infix in its own where block is named by the operator; a nested where
    // block still names the outer function; any other unbound name there keeps the plain message
    let errs = scope_errs(&format!(
        "{NAT}infixl 6 ◌⊕◌\nabbrev ◌⊕◌ : ℕ → ℕ → ℕ\nzero ⊕ m = m\nsuc n ⊕ m = h zero\n  where\n    h : ℕ → ℕ\n    h k = suc (n ⊕ k)\n"
    ));
    assert!(
        errs[0].starts_with(
            "`⊕` is a name part of `◌⊕◌`, which is not in scope inside its own `where` block"
        ),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = k m\n      where\n        k : ℕ → ℕ\n        k j = suc (tF n)\n"
    ));
    assert!(
        errs[0].starts_with("`tF` is not in scope inside its own `where` block"),
        "{errs:?}"
    );
    // the other functions of a `mutual` block are hidden with it
    let errs = scope_errs(&format!(
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = h zero\n    where\n      h : ℕ → ℕ\n      h m = sF f\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
    ));
    assert!(
        errs[0].starts_with(
            "`sF` is not in scope inside a `where` block of a function of its `mutual` block"
        ),
        "{errs:?}"
    );
    // … and, hidden, are members all the same: a helper does not take the name of one
    let errs = scope_errs(&format!(
        "{NAT}mutual\n  data T : Type 0 where\n    t : F → T\n  data F : Type 0 where\n    nil : F\n    cons : T → F → F\nabbrev mutual\n  sT : T → ℕ\n  sT (t f) = sF f\n    where\n      sF : F → ℕ\n      sF x = zero\n  sF : F → ℕ\n  sF nil = zero\n  sF (cons x f) = sT x\n"
    ));
    assert!(
        errs[0].starts_with("`sF` is already a member of the group being defined"),
        "{errs:?}"
    );
    // … nor, however deep, the name of a function it stands under
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = go n\n  where\n    go : ℕ → ℕ\n    go x = f x\n      where\n        f : ℕ → ℕ\n        f y = y\n"
    ));
    assert!(
        errs[0].starts_with("`f` is a function this `where` block stands under"),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev tF : ℕ → ℕ\ntF zero = zero\ntF (suc n) = h zero\n  where\n    h : ℕ → ℕ\n    h m = suc (tG n)\n"
    ));
    assert_eq!(errs[0], "`tG` is not in scope", "{errs:?}");
}

#[test]
fn a_clause_apart_from_its_signature_is_named_at_both_ends() {
    // `f`'s signature, then `g`'s whole declaration, then `f`'s clause: `f`'s error says where
    // its clauses went and `g`'s says whose clause it took in (the stray clause is grouped with
    // `g`, so `g` is rejected too)
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nf x = g (g x)\n"
    ));
    assert_eq!(errs.len(), 2, "{errs:?}");
    assert!(
        errs[0].starts_with("`f`'s clauses stand apart from this signature, after `g`'s declaration: a definition's clauses go directly below its signature — move those declarations above it"),
        "{}",
        errs[0]
    );
    assert!(
        errs[1].starts_with("this is a clause of `f`, standing among `g`'s"),
        "{}",
        errs[1]
    );
    // an operator-form clause taken in by `g`'s group: the resolved head is named
    let errs = scope_errs(&format!(
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nabbrev g : ℕ → ℕ\ng x = suc x\nx ⊛ y = y\n"
    ));
    assert!(
        errs[1].starts_with("this is a clause of `◌⊛◌`, standing among `g`'s"),
        "{errs:?}"
    );
    // operator form at both ends, and a data declaration in between (no group takes the clause in)
    let errs = scope_errs(&format!(
        "{NAT}infixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\ndata D : Type 0 where\n  d : D\nx ⊛ y = y\n"
    ));
    assert!(
        errs[0].starts_with(
            "`◌⊛◌`'s clauses stand apart from this signature, after `D`'s declaration"
        ),
        "{errs:?}"
    );
    assert!(
        errs[1].starts_with("this is a clause of `◌⊛◌`, whose signature stands further up"),
        "{errs:?}"
    );
    // the function's own name stands first and the side reads as another operator's application: it may be that operator's clause, or
    // one of its name parts was meant as a variable. The refusal says both
    const IF_A_VARIABLE: &str = " was meant as a variable, rename it: a name part of ";
    for (clause, part) in [
        ("u ! = zero", "`!`"),
        ("u x ! = x", "`!`"),
        ("u ! + x = x", "`+`"),
    ] {
        let errs = scope_errs(&format!(
            "{NAT}infixl 20 ◌!\nabbrev ◌! : ℕ → ℕ\nn ! = n\nabbrev u : ℕ → ℕ → ℕ\n{clause}\n"
        ));
        let operator = if part == "`+`" { "`◌+◌`" } else { "`◌!`" };
        assert!(
            errs.iter().any(|e| {
                e.starts_with(&format!(
                    "this is a clause of {operator}, standing among `u`'s"
                )) && e.ends_with(&format!(
                    ". If {part}{IF_A_VARIABLE}{operator} cannot be bound here"
                ))
            }),
            "{clause}: {errs:?}"
        );
    }
    // (an operator that is no finished definition of the file: a sibling of a `mutual` block)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌!\nmutual\n  ◌! : ℕ → ℕ\n  n ! = n\n  u : ℕ → ℕ → ℕ\n  u ! = zero\n"
    ));
    assert!(
        errs.iter().any(|e| {
            e.starts_with("this clause follows the signature of `u` but does not define it")
                && e.ends_with(&format!(
                    ": the left side reads as an operator's application. If `!`{IF_A_VARIABLE}an operator in scope cannot be bound here"
                ))
        }),
        "{errs:?}"
    );
    // (each part of a mixfix operator is named)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌⁇◌‼\nabbrev ◌⁇◌‼ : ℕ → ℕ → ℕ\nn ⁇ m ‼ = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ = x\n"
    ));
    assert!(
        errs.iter()
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼`"))),
        "{errs:?}"
    );
    // (and each spelling once)
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 ◌⁇◌‼◌⁇◌\nabbrev ◌⁇◌‼◌⁇◌ : ℕ → ℕ → ℕ → ℕ → ℕ\nn ⁇ m ‼ k ⁇ l = n\nabbrev u : ℕ → ℕ\nu ⁇ x ‼ y ⁇ z = x\n"
    ));
    assert!(
        errs.iter()
            .any(|e| e.contains(&format!(". If `⁇` or `‼`{IF_A_VARIABLE}`◌⁇◌‼◌⁇◌`"))),
        "{errs:?}"
    );
    // where the part that is read is the function's own name, no variable is in question
    let errs = scope_errs(&format!(
        "{NAT}infixl 20 u◌\nabbrev u◌ : ℕ → ℕ\nu n = n\nabbrev u : ℕ → ℕ\nu x = x\n"
    ));
    assert!(
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        "{errs:?}"
    );
    // nor is the sentence added where the operator is a constructor: most often such a side is a pattern that lacks its parentheses
    let errs = scope_errs(&format!(
        "{NAT}{LIST}abbrev len : List ℕ → ℕ\nlen x ∷ xs = zero\n"
    ));
    assert!(
        !errs.is_empty() && !errs.iter().any(|e| e.contains(IF_A_VARIABLE)),
        "{errs:?}"
    );
    // with nothing of `f`'s further down, the plain message stands — also when a later operator's
    // clause merely uses `f` as a pattern variable, and when a second signature of `f` follows
    assert!(
        scope_err(&format!("{NAT}abbrev f : ℕ → ℕ\nabbrev g : ℕ\ng = zero\n"))
            .contains("`f` is declared but not defined")
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ\ninfixl 7 ◌⊛◌\nabbrev ◌⊛◌ : ℕ → ℕ → ℕ\nf ⊛ y = y\n"
    ));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(
        errs[0].contains("`f` is declared but not defined"),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}abbrev f : ℕ\nabbrev g : ℕ\ng = zero\nabbrev f : ℕ\nf = zero\n"
    ));
    assert!(
        errs[0].contains("`f` is declared but not defined"),
        "{errs:?}"
    );
    // a first item that is a constructor names no function: the plain message
    let errs = scope_errs(&format!("{NAT}abbrev g : ℕ → ℕ\ng x = suc x\nzero y = y\n"));
    assert!(
        errs[0].contains("this clause follows the signature of `g` but does not define it"),
        "{errs:?}"
    );
}

/// For every use of a local in `src`'s groups, the span of the node that holds it and its de
/// Bruijn index, counted by the cache key's walk (`incr/key.rs`). A use holds its binder's id and
/// no index; these tests' hand-written `#k` say which binder each variable must resolve to, and go
/// on saying it. They now check the walk's count too (with the ten pinned keys of
/// `tests/entry.rs`): a string passes only if the scope checker chose the right binder and the
/// walk has the right binders in force, in the right order, between the use and it.
pub(super) fn indices_of(src: &str) -> crate::hash::Map<(u32, u32, u32), u32> {
    let Ok((groups, _, g)) = scope(src) else {
        return Default::default();
    };
    indices_of_groups(src, &groups, &g)
}

/// [`indices_of`] for groups already scoped (a text that needs imports to scope), whose tokens are [`LAST_SCOPED`].
fn indices_of_groups(
    src: &str,
    groups: &[Scoped],
    g: &GlobalTable,
) -> crate::hash::Map<(u32, u32, u32), u32> {
    let toks = LAST_SCOPED.take().expect("a text was scoped");
    let name_of = |id: GlobalId| -> std::sync::Arc<str> { g.get(id).name.as_str().into() };
    let mut out = crate::hash::Map::new();
    for gr in groups {
        for (at, id, k) in crate::incr::key::GroupKey::indices(Toks::new(src, &toks), &name_of, gr)
        {
            if let Some(old) =
                out.insert((at.start, at.end, id.place().expect("a written binder")), k)
            {
                assert_eq!(
                    old, k,
                    "two uses of one binder in one node at different distances"
                );
            }
        }
    }
    out
}

/// Print a term: locals as `#k`, globals and siblings by name, operator applications bracketed.
fn show(g: &GlobalTable, src: &str, ast: &Ast, t: TmRef) -> String {
    show_with(g, src, ast, t, &indices_of(src))
}

fn show_with(
    g: &GlobalTable,
    src: &str,
    ast: &Ast,
    t: TmRef,
    ix: &crate::hash::Map<(u32, u32, u32), u32>,
) -> String {
    let show = |g: &GlobalTable, src: &str, ast: &Ast, t: TmRef| show_with(g, src, ast, t, ix);
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let at = ast.span(t);
    let head = |h: &Head| match h {
        Head::Local(id) => ix
            .get(&(at.start, at.end, id.place().expect("a written binder")))
            .map_or("#?".to_string(), |k| format!("#{k}")),
        Head::Global(id, _) => g.get(*id).name.clone(),
        Head::FromOutside(id) => format!("^{}", g.get(*id).name),
        Head::Con(cs) => g.get(cs[0]).name.to_string(),
        Head::Sibling(t) => format!("~{}", toks.text(src, *t)),
        Head::Where(t) => format!("W{}", toks.text(src, *t)),
        Head::Hole {
            contents: Some(_), ..
        } => "{!…!}".into(),
        Head::Hole { .. } => "?".into(),
        Head::Placeholder => "_".into(),
        Head::Derived(it) => {
            let mark = if it.from_outside { "^" } else { "" };
            format!("{mark}{}.{:?}", g.get(it.sort).name, it.which)
        }
        Head::Opened { k } => format!("opened#{k}"),
        Head::ProjOf { of, field } => {
            format!("({} {})", show(g, src, ast, *of), toks.text(src, *field))
        }
    };
    match ast.get(t) {
        Tm::Head(h) => head(h),
        Tm::App(f, Arg::Explicit(a)) => {
            format!("({} {})", show(g, src, ast, *f), show(g, src, ast, *a))
        }
        Tm::App(f, Arg::Named(_, a)) => {
            format!("({} {{={}}})", show(g, src, ast, *f), show(g, src, ast, *a))
        }
        Tm::App(f, Arg::Levels(ls)) => format!("({} {{{}}})", show(g, src, ast, *f), ls.len()),
        Tm::OpApp { op, args, .. } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| a.map_or("□".into(), |a| show(g, src, ast, a)))
                .collect();
            format!("[{} {}]", head(op), args.join(" "))
        }
        Tm::Proj(e, _) => format!("{}.f", show(g, src, ast, *e)),
        Tm::ProjN(e, k, _) => format!("{}.{k}", show(g, src, ast, *e)),
        Tm::Lam(bs, b) => format!("(λ{} {})", bs.len(), show(g, src, ast, *b)),
        Tm::Pi(bs, c) => {
            let ds: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            format!("(Π {} {})", ds.join(" "), show(g, src, ast, *c))
        }
        Tm::Ext(dims, a, fs) => format!(
            "(Ext {} {} {}faces)",
            dims.len(),
            show(g, src, ast, *a),
            fs.len()
        ),
        Tm::Sub(a, fs) => format!("(Sub {} {}faces)", show(g, src, ast, *a), fs.len()),
        Tm::Times(bs) => {
            let cs: Vec<String> = bs.iter().map(|b| show(g, src, ast, b.ty)).collect();
            format!("(× {})", cs.join(" "))
        }
        Tm::Type(Level::Num(n)) => format!("Type{n}"),
        Tm::Type(Level::Param(k)) => format!("Typeℓ{k}"),
        Tm::Type(_) => "Type…".into(),
        Tm::I => "𝕀".into(),
        Tm::Dim(Dim::Zero) => "0".into(),
        Tm::Dim(Dim::One) => "1".into(),
        Tm::Elim { cases, .. } => format!("(elim {}cases)", cases.len()),
        Tm::Hcom { .. } => "(hcom…)".into(),
        Tm::Coe { .. } => "(coe…)".into(),
        other => format!("{other:?}"),
    }
}

fn fun<'g>(groups: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> &'g Scoped {
    fn find<'g>(gs: &'g [Scoped], name: &str, txt: &dyn Fn(TokIx) -> String) -> Option<&'g Scoped> {
        for g in gs {
            match &g.kind {
                ScopedKind::Function { name: n, .. } if txt(*n) == name => return Some(g),
                ScopedKind::Mutual(ms) => {
                    if let Some(g) = find(ms, name, txt) {
                        return Some(g);
                    }
                }
                _ => {}
            }
        }
        None
    }
    find(groups, name, txt).unwrap_or_else(|| panic!("no function {name}"))
}

fn clauses_of(g: &Scoped) -> &[Clause] {
    let ScopedKind::Function { clauses, .. } = &g.kind else {
        panic!("not a function")
    };
    clauses
}

fn npats(c: &Clause) -> usize {
    match &c.lhs {
        ClauseLhs::Alias => 0,
        ClauseLhs::Patterns { pats, .. } => pats.len(),
    }
}

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n";
const LIST: &str = "infixr 5 ◌∷◌ ◌++◌\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\nabbrev ◌++◌ : {A : Type 0} → List A → List A → List A\n[] ++ ys = ys\n(x ∷ xs) ++ ys = x ∷ (xs ++ ys)\n";

#[test]
fn locals_globals_and_operators() {
    let src = format!(
        "{NAT}\nabbrev double : ℕ → ℕ\ndouble x = x + x\n\nabbrev twice : (ℕ → ℕ) → ℕ → ℕ\ntwice f = λ x. f (f x)\n"
    );
    let (groups, res, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let plus = fun(&groups, "◌+◌", &txt);
    let ScopedKind::Function { clauses, ty, .. } = &plus.kind else {
        unreachable!()
    };
    assert_eq!(show(&g, &src, &plus.ast, *ty), "(Π ℕ (Π ℕ ℕ))");
    // operator-form left sides: one pattern per hole, constructor patterns recognized
    assert_eq!((npats(&clauses[0]), npats(&clauses[1])), (2, 2));
    let ClauseLhs::Patterns { pats, .. } = &clauses[1].lhs else {
        panic!()
    };
    assert!(
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { pats, .. }) if pats.len() == 1),
        "{:?}",
        pats[0]
    );
    assert_eq!(show(&g, &src, &plus.ast, clauses[0].body), "#0"); // n
    assert_eq!(
        show(&g, &src, &plus.ast, clauses[1].body),
        "(suc [~◌+◌ #1 #0])"
    );
    assert_eq!(plus.fixities.len(), 1);
    let double = fun(&groups, "double", &txt);
    assert_eq!(
        show(&g, &src, &double.ast, clauses_of(double)[0].body),
        "[◌+◌ #0 #0]"
    );
    let twice = fun(&groups, "twice", &txt);
    assert_eq!(
        show(&g, &src, &twice.ast, clauses_of(twice)[0].body),
        "(λ1 (#1 (#1 #0)))"
    );
    // resolution table: sorted, every `+` part recorded against _+_'s signature name
    assert!(
        res.windows(2)
            .all(|w| w[0].occurrence.start <= w[1].occurrence.start)
    );
    let plus_site = g
        .entries
        .iter()
        .find(|e| e.name == "◌+◌")
        .unwrap()
        .site
        .span;
    let parts = res
        .iter()
        .filter(|r| r.kind == ResKind::OperatorPart && r.site.span == plus_site)
        .count();
    assert_eq!(parts, 4); // two clause heads, two uses (clause 2's body, double's body)
    // declaration sites are rows too
    assert!(
        res.iter()
            .any(|r| r.kind == ResKind::Sort && r.occurrence == r.site.span)
    );
    assert!(res.iter().any(
        |r| r.kind == ResKind::Def && r.occurrence.start == src.find("double").unwrap() as u32
    ));
}

#[test]
fn infix_constructor_patterns() {
    let src = format!(
        "{NAT}{LIST}\nabbrev length : {{A : Type 0}} → List A → ℕ\nlength = elim [ [] ↦ zero | _ ∷ (_ → n) ↦ suc n ]\n\nabbrev heads : {{A : Type 0}} → List (List A) → List A\nheads ((x ∷ _) ∷ (xs → r)) = x ∷ r\nheads _ = []\n"
    );
    let (groups, _, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let app = fun(&groups, "◌++◌", &txt);
    let cl = clauses_of(app);
    assert_eq!((npats(&cl[0]), npats(&cl[1])), (2, 2));
    let ClauseLhs::Patterns { pats, .. } = &cl[1].lhs else {
        panic!()
    };
    assert!(
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { con: PatHead::Con(_), pats, .. }) if pats.len() == 2),
        "{:?}",
        pats[0]
    );
    assert_eq!(
        show(&g, &src, &app.ast, cl[1].body),
        "[◌∷◌ #2 [~◌++◌ #1 #0]]"
    );
    let length = fun(&groups, "length", &txt);
    let Tm::Elim { cases, .. } = length.ast.get(clauses_of(length)[0].body) else {
        panic!()
    };
    assert_eq!(cases.len(), 2);
    assert!(
        matches!(
            cases[1].pats.as_slice(),
            [
                ArgPat::Explicit(Pat::Anon(_)),
                ArgPat::Explicit(Pat::Hyp(..))
            ]
        ),
        "{:?}",
        cases[1].pats
    );
    let heads = fun(&groups, "heads", &txt);
    let ClauseLhs::Patterns { pats, .. } = &clauses_of(heads)[0].lhs else {
        panic!()
    };
    let ArgPat::Explicit(Pat::Con { pats: inner, .. }) = &pats[0] else {
        panic!("{:?}", pats[0])
    };
    assert!(matches!(
        inner.as_slice(),
        [
            ArgPat::Explicit(Pat::Con { .. }),
            ArgPat::Explicit(Pat::Hyp(..))
        ]
    ));
    assert_eq!(
        show(&g, &src, &heads.ast, clauses_of(heads)[0].body),
        "[◌∷◌ #3 #0]"
    ); // x _ xs r
}

#[test]
fn pi_sigma_and_cubical_binders() {
    let src = "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev P : (i j : 𝕀) → A [ i = 0 ↦ ? | j = 1 ↦ ? ]\nP = ?\nabbrev S : (a : A) × (b : A) × B a\nS = ?\nabbrev T : (y : A) → (x : (a : A) × B a) → B y\nT = ?\nabbrev N : A × (A × A)\nN = ?\nabbrev h : (i : 𝕀) → A\nh = λ i. hcom 0 1 ? [ i = 0 ↦ j. ? | ∀ k. k = i ↦ j. ? ]\n";
    let (groups, _, g) = scope(src).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let ty = |name: &str| {
        let f = fun(&groups, name, &txt);
        let ScopedKind::Function { ty, .. } = &f.kind else {
            unreachable!()
        };
        show(&g, src, &f.ast, *ty)
    };
    assert_eq!(ty("P"), "(Ext 2 A 2faces)");
    assert_eq!(ty("S"), "(× A A (B #1))");
    // a Σ binder's name is gone after the binder's type: B y is #1, not #2
    assert_eq!(ty("T"), "(Π A (Π (× A (B #0)) (B #1)))");
    // × does not flatten through parentheses
    assert_eq!(ty("N"), "(× A (× A A))");
    // …and is an error where something of the sequence follows its body
    let e = scope_err(
        "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\ninfixr 1 ◌⊎◌\nabbrev ◌⊎◌ : Type 0 → Type 0 → Type 0\n◌⊎◌ = ?\nabbrev k : (x : A) × B x ⊎ B x\nk = ?\n",
    );
    assert!(e.contains("parenthesize the Σ type"), "{e}");
    let e = scope_err(
        "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev f : (p : (x : A) × B x) → B x\nf = ?\n",
    );
    assert!(e.contains("`x` is not in scope"), "{e}");
}

#[test]
fn mutual_blocks_and_path_constructors() {
    let src = format!(
        "{NAT}\nmutual\n  data Even : Type 0 where\n    ezero : Even\n    esuc : Odd → Even\n  data Odd : Type 0 where\n    osuc : Even → Odd\n\nabbrev mutual\n  ev : ℕ → ℕ\n  ev zero = zero\n  ev (suc n) = od n\n  od : ℕ → ℕ\n  od zero = zero\n  od (suc n) = ev n\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n"
    );
    let (groups, _, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let ev = fun(&groups, "ev", &txt);
    assert_eq!(show(&g, &src, &ev.ast, clauses_of(ev)[1].body), "(~od #0)");
    let od = fun(&groups, "od", &txt);
    assert_eq!(show(&g, &src, &od.ast, clauses_of(od)[1].body), "(~ev #0)");
    // Odd's constructor sees Even as a sibling; loop's boundary sees base
    let ScopedKind::Mutual(ms) = &groups[2].kind else {
        panic!("{:?}", groups[2].kind)
    };
    let ScopedKind::Data(odd) = &ms[1].kind else {
        panic!()
    };
    assert_eq!(show(&g, &src, &ms[1].ast, odd.cons[0].ty), "(Π ~Even ~Odd)");
    let ScopedKind::Data(s1) = &groups[4].kind else {
        panic!("{:?}", groups[4].kind)
    };
    assert_eq!(
        show(&g, &src, &groups[4].ast, s1.cons[1].ty),
        "(Ext 1 ~S¹ 2faces)"
    );
}

/// `open t use …` at the scope checker (docs/surface-syntax.md §2.2 "record", open): an
/// opened atom is the projection from the opened value rebuilt at the use's depth, an opened
/// operator application heads `Head::ProjOf` over the same — also when a `×` binder earlier in
/// the sequence makes the application's depth smaller than the sequence's final one —, and
/// `open` in `mutual` is refused without stopping the file. A value that is more than a name is scoped before the `open`'s own names
/// are bound, so it cannot mention them. (`pub open` is the parser's to refuse: tests/parse.rs,
/// `open_declarations`.)
#[test]
fn open_of_a_record_value() {
    let src = format!(
        "{NAT}\nrecord R : Type 0 where\n  infixl 7 ◌·◌\n  u : ℕ\n  ◌·◌ : ℕ → ℕ → ℕ\n\nmod _ (M N : R) where\n  open N use ◌·◌, u as e\n  abbrev f : ℕ → ℕ\n  f x = x · e\n  abbrev T : Type 0\n  T = e · e × (b : ℕ) × ℕ\n"
    );
    let (groups, _, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    // the group holds the whole list: each field's name, and the name that the field gets
    let listed = groups.iter().find_map(|g| match &g.kind {
        ScopedKind::Open { names, .. } => {
            Some((names.iter().map(|n| (txt(n.field), txt(n.name)))).collect::<Vec<_>>())
        }
        _ => None,
    });
    let pair = |field: &str, name: &str| (field.to_string(), name.to_string());
    assert_eq!(listed, Some(vec![pair("◌·◌", "◌·◌"), pair("u", "e")]));
    // under x (index 0) the value N is #1; the atom `e` is N .u
    let f = fun(&groups, "f", &txt);
    assert_eq!(
        show(&g, &src, &f.ast, clauses_of(f)[0].body),
        "[(#1 ◌·◌) #0 #1.f]"
    );
    // before the binder b the value N is #0 (M is #1): the application's own depth, not the end's
    let t = fun(&groups, "T", &txt);
    assert!(
        show(&g, &src, &t.ast, clauses_of(t)[0].body).starts_with("(× [(#0 ◌·◌) #0.f #0.f]"),
        "{}",
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
    );
    let errs = scope_errs(&format!(
        "{NAT}\npub record R : Type 0 where\n  pub u : ℕ\n\nmutual\n  open M use u as v\n  w : ℕ\n  w = zero\n\nlast : ℕ\nlast = nowhere\n"
    ));
    assert!(
        errs.iter()
            .any(|e| e.contains("an `open` cannot stand in a `mutual` block")),
        "{errs:?}"
    );
    assert!(
        errs.iter().any(|e| e.contains("`nowhere` is not in scope")),
        "{errs:?}"
    );
    let errs = scope_errs(&format!(
        "{NAT}\nrecord Ops : Type 0 where\n  op : ℕ → ℕ → ℕ\n\nabbrev mk : (ℕ → ℕ → ℕ) → Ops\nmk f = record {{ op = f }}\n\nmod _ (m : ℕ → ℕ → ℕ) where\n  open mk ◌⋆◌ use op as ◌⋆◌\n\n  abbrev keep : ℕ → ℕ → ℕ\n  keep = m\n\nlast : ℕ\nlast = nowhere\n"
    ));
    assert!(
        errs.iter().any(|e| e.contains("`◌⋆◌` is not in scope")),
        "{errs:?}"
    );
    assert!(
        errs.iter().any(|e| e.contains("`nowhere` is not in scope")),
        "{errs:?}"
    );
}

#[test]
fn where_blocks_modules_records() {
    let src = format!(
        "{NAT}\nmod _ (A : Type 0) (a : A) where\n  infixl 7 ◌·◌\n  abbrev pub ◌·◌ : A → A → A\n  x · y = a\n  abbrev pub const : ℕ → A\n  const n = go n where\n    go : ℕ → A\n    go zero = a · a\n    go (suc k) = go k\n\ntwice : (A : Type 0) → A → A\ntwice A v = v · v\n\npub record R : Type 0 where\n  infix 4 ◌≈◌\n  pub fst : ℕ\n  pub ◌≈◌ : ℕ → ℕ → Type 0\n  pub law : fst ≈ fst\n\nabbrev pub proj : R → ℕ\nproj r = r.fst + R.fst r\n"
    );
    let (groups, res, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    let c = fun(&groups, "const", &txt);
    assert_eq!(c.modules.len(), 1);
    assert_eq!(c.modules[0].1.len(), 2);
    let cl = clauses_of(c);
    assert_eq!(show(&g, &src, &c.ast, cl[0].body), "(Wgo #0)");
    assert_eq!(cl[0].where_.len(), 1);
    let go = &cl[0].where_[0];
    let gcl = clauses_of(go);
    assert_eq!(show(&g, &src, &go.ast, gcl[0].body), "[◌·◌ #1 #1]"); // a under n
    assert_eq!(show(&g, &src, &go.ast, gcl[1].body), "(~go #0)");
    // the module's fixity travels out with _·_
    let u = fun(&groups, "twice", &txt);
    assert_eq!(show(&g, &src, &u.ast, clauses_of(u)[0].body), "[◌·◌ #0 #0]");
    // a field-block fixity is in force for the later fields
    let ScopedKind::Record(r) = &groups[5].kind else {
        panic!("{:?}", groups[5].kind)
    };
    assert_eq!(show(&g, &src, &groups[5].ast, r.fields[2].1), "[#0 #1 #1]");
    let p = fun(&groups, "proj", &txt);
    assert_eq!(
        show(&g, &src, &p.ast, clauses_of(p)[0].body),
        "[◌+◌ #0.f (fst #0)]"
    );
    assert!(res.iter().any(|r| r.kind == ResKind::Field));
}

/// `Tm::for_each_ref` and `Tm::map_refs` name the same references in the same order, node by
/// node, and as many as the node holds (counted off its `Debug` text) — `Ast::children` walks
/// by the first and `Ast::graft` shifts by the second.
fn assert_ref_tables_agree(ast: &Ast) {
    for i in 0..ast.len() {
        let tm = ast.get(TmRef(i as u32));
        let mut seen = Vec::new();
        tm.for_each_ref(&mut |r| seen.push(r));
        let mut rebuilt = Vec::new();
        tm.clone().map_refs(&mut |r| rebuilt.push(*r));
        assert_eq!(seen, rebuilt, "node {i}: {tm:?}");
        // and both against the node itself: every reference it holds, however nested
        assert_eq!(
            seen.len(),
            format!("{tm:?}").matches("TmRef(").count(),
            "node {i}: {tm:?}"
        );
    }
}

/// A `mod _` telescope is scoped once, at the header, and every group of the block gets a
/// copy: a declaration inside the block spelled like a name the telescope used (here the block's
/// own constructor `zero`, which shares the name with ℕ's from there on; an imported or Prim name
/// shadowed by a definition works the same) leaves the telescope of later groups as the header
/// read it.
#[test]
fn module_telescope_is_scoped_at_its_header() {
    let src = format!(
        "{NAT}\nabbrev IsZ : ℕ → Type 0\nIsZ n = ℕ\n\nmod _ (p : IsZ zero) (q : IsZ (suc zero)) where\n  abbrev early : ℕ\n  early = zero\n  data D : Type 0 where\n    zero : D\n  abbrev late : D\n  late = zero\n  mod _ (r : D) where\n    abbrev inner : D\n    inner = zero\n"
    );
    let (groups, _, g) = scope(&src).unwrap();
    let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(&src, t).to_string();
    // the constructor set `zero` resolves to in a telescope type `IsZ zero` / `IsZ (suc zero)`
    let zeros = |gr: &Scoped, k: usize| -> Vec<GlobalId> {
        let ty = gr.modules[0].1[k].ty;
        let Tm::App(_, Arg::Explicit(z)) = gr.ast.get(ty) else {
            panic!("{}", show(&g, &src, &gr.ast, ty))
        };
        let mut z = *z;
        // (suc zero): one application deeper
        if let Tm::App(_, Arg::Explicit(zz)) = gr.ast.get(z) {
            z = *zz;
        }
        let Tm::Head(Head::Con(cs)) = gr.ast.get(z) else {
            panic!("{}", show(&g, &src, &gr.ast, z))
        };
        cs.clone()
    };
    let (early, late, inner) = (
        fun(&groups, "early", &txt),
        fun(&groups, "late", &txt),
        fun(&groups, "inner", &txt),
    );
    let nat_zero = zeros(early, 0);
    assert_eq!(nat_zero.len(), 1);
    for gr in [early, late, inner] {
        assert_eq!(gr.modules[0].1.len(), 2);
        assert_eq!(show(&g, &src, &gr.ast, gr.modules[0].1[0].ty), "(IsZ zero)");
        // ℕ's `zero` alone — before and after `data D` declared its own
        assert_eq!(
            zeros(gr, 0),
            nat_zero,
            "p's type in {:?}",
            gr.declared_names()
        );
        assert_eq!(
            zeros(gr, 1),
            nat_zero,
            "q's type in {:?}",
            gr.declared_names()
        );
        assert_ref_tables_agree(&gr.ast);
    }
    // whereas a USE after the declaration resolves as the body goes: `late = zero` names both
    let ScopedKind::Function { clauses, .. } = &late.kind else {
        unreachable!()
    };
    let Tm::Head(Head::Con(cs)) = late.ast.get(clauses[0].body) else {
        panic!("{}", show(&g, &src, &late.ast, clauses[0].body))
    };
    assert!(cs.len() == 2 && cs.starts_with(&nat_zero), "{cs:?}");
    // the inner block's telescope is read at ITS header, after `data D`: `D` resolves
    assert_eq!(inner.modules.len(), 2);
    assert_eq!(show(&g, &src, &inner.ast, inner.modules[1].1[0].ty), "D");
}

/// To list the operators for a group of a `mod _` block ([`Scoped::opened`]), the scope checker searches the block's parameters once for each one that
/// it lists, and never for another: a search for every parameter would cost the square of their number for each group. The comparisons are
/// counted (`Scoper::places_compared`), not timed, so every machine gives the same verdict. Nothing else that is done with the block is counted.
#[test]
fn a_group_searches_for_the_place_of_a_parameter_only_if_it_lists_it() {
    const GROUPS: usize = 20;
    const PARAMS: usize = 100;
    /// How many parameters the groups compared in their searches, in a block of `PARAMS` parameters and, if `and_an_operator`, one more that is an operator.
    fn compared(and_an_operator: bool) -> u64 {
        let names: Vec<String> = (0..PARAMS).map(|k| format!("a{k}")).collect();
        let (operator, fixity) = match and_an_operator {
            true => (" (◌·◌ : Type 0)", "  infixl 7 ◌·◌\n"),
            false => ("", ""),
        };
        let names = names.join(" ");
        let mut src = format!("mod _ ({names} : Type 0){operator} where\n{fixity}");
        for g in 0..GROUPS {
            src += &format!("  g{g} : Type 1\n  g{g} = Type 0\n");
        }
        let stack = antt_terms::StackBudget::UNLIMITED;
        let (toks, cst) = parse_file(&src, stack).expect("parses");
        let mut globals = GlobalTable::default();
        // (without this the file's operators are never gathered, and no parameter is listed)
        let mut s =
            Scoper::new(&src, &toks, &cst, FileId(0), &mut globals, stack).telling_what_it_brings();
        let groups = s
            .file(&cst.file, &mut FakeSession { file: FileId(0) })
            .expect("scopes");
        assert!(s.errors.is_empty(), "{:?}", s.errors.first());
        assert_eq!(groups.len(), GROUPS);
        let listed = match and_an_operator {
            true => vec![OpenedFrom::Parameter(PARAMS as u32)],
            false => Vec::new(),
        };
        for g in &groups {
            let heads: Vec<OpenedFrom> = g.opened.iter().map(|o| o.head.clone()).collect();
            assert_eq!(heads, listed);
        }
        s.places_compared.get()
    }
    assert_eq!(
        compared(false),
        0,
        "{GROUPS} groups in a block of {PARAMS} parameters, none of them an operator, list no parameter, so they should compare none"
    );
    let (found, a_search_each) = (compared(true), (GROUPS * (PARAMS + 1)) as u64);
    assert!(
        (1..=a_search_each).contains(&found),
        "{GROUPS} groups in a block of {PARAMS} parameters and then an operator compared {found} parameters in all to find the operator's place: \
         0 means the search is not counted, and over {a_search_each} means more than one full search for each group"
    );
}

/// Inside `mod _ (Γ)`, a binder that will share a kernel telescope with Γ — an inner block's
/// parameter, a data or record declaration's parameter, a record field — may not repeat one of
/// Γ's names, as a declaration of the block may not (s3 (4)); ordinary Π/λ/pattern binders may.
#[test]
fn binders_beside_module_parameters_are_fresh() {
    let pre = format!(
        "{NAT}\nmod _ (A : Type 0) (op : A → A → A) where\n  abbrev twice : A → A\n  twice x = op x x\n"
    );
    for (tail, what) in [
        (
            "  mod _ (op : A → A) where\n    abbrev thrice : A → A\n    thrice x = op x\n",
            "this inner block's parameter",
        ),
        (
            "  mod _ {A : Type 0} (y : A) where\n    abbrev k : A\n    k = y\n",
            "this inner block's parameter",
        ),
        (
            "  data D (op : ℕ) : Type 0 where\n    d : D\n",
            "this data declaration's parameter",
        ),
        (
            "  record R (A : Type 0) : Type 1 where\n    el : A\n",
            "this record's parameter",
        ),
        (
            "  record M : Type 0 where\n    op : A → A → A\n",
            "this record's field",
        ),
    ] {
        let e = scope_err(&format!("{pre}{tail}"));
        assert!(
            e.contains("is a parameter of an enclosing `mod _` block") && e.contains(what),
            "{tail}: {e}"
        );
    }
    // re-binding an OPERATOR parameter with a fixity line for it in the inner block (plain, private,
    // among a data declaration's constructors) is refused at the inner header — never with the
    // fixity line's "a parameter's fixity is declared in the block that binds it"
    let opre = format!(
        "{NAT}\nmod _ (A : Type 0) (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : A → A\n  sq x = x · x\n  mod _ (◌·◌ : A → A → A) where\n"
    );
    for fx in [
        "    infixr 6 ◌·◌\n",
        "    infixr 6 ◌·◌\n",
        "    data T : Type 0 where\n      infixr 6 ◌·◌\n      t : T\n",
    ] {
        let e = scope_err(&format!(
            "{opre}{fx}    cube : A → A\n    cube x = x · x · x\n"
        ));
        assert!(
            e.contains("is a parameter of an enclosing `mod _` block")
                && !e.contains("this fixity names"),
            "{fx}: {e}"
        );
    }
    // a `where`-bound helper named like an operator parameter, with a fixity line for it: the
    // name is refused, not the fixity
    let e = scope_err(&format!(
        "{NAT}\nmod _ (A : Type 0) (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev f : A → A\n  f x = x · x where\n    infixr 6 ◌·◌\n    ◌·◌ : A → A → A\n    a · b = b\n"
    ));
    assert!(
        e.contains("a `where`-bound function needs a fresh name")
            && !e.contains("this fixity names"),
        "{e}"
    );
    // a record field named like the record's OWN parameter: refused likewise (one telescope)
    let e = scope_err(&format!(
        "{NAT}\nrecord R (x : ℕ) : Type 0 where\n  x : ℕ\n"
    ));
    assert!(e.contains("is a parameter of this record"), "{e}");
    // a Π binder, a λ binder and a pattern variable of that name are fine (they stand in no
    // declared telescope beside Γ), as is the same name in a SIBLING block after this one
    let ok = format!(
        "{pre}  f : (op : A → A) → A → A\n  f g x = g x\n  h : A → A\n  h = λ op. op\n  p : A → A\n  p A = A\n\nmod _ (op : ℕ) where\n  q : ℕ\n  q = op\n"
    );
    scope(&ok).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn operator_named_binders() {
    let src = "abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : (x : A) → A → A\n  sq x = λ y. x · y\n";
    let (groups, _, g) = scope(src).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let sq = fun(&groups, "sq", &txt);
    // _·_ is #2 under x and y
    assert_eq!(
        show(&g, src, &sq.ast, clauses_of(sq)[0].body),
        "(λ1 [#2 #1 #0])"
    );
}

/// §2.4: the λ or `let` that ends a sequence is an operand like a parenthesized one, whatever the
/// level of the operator before it; what follows it in the text is its own body's.
#[test]
fn a_lambda_that_ends_a_sequence_is_an_operand() {
    let pre = format!(
        "{NAT}\ninfixl 1 ◌>>=◌\nabbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= f = f m\n\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : ℕ → ℕ → (ℕ → ℕ) → ℕ\nif◌then◌else◌ c t e = t\n\ninfix 8 -◌\nabbrev -◌ : (ℕ → ℕ) → ℕ\n-◌ f = zero\n"
    );
    let body = |line: &str| {
        let src = format!("{pre}\nabbrev t : ℕ → ℕ\nt m = {line}\n");
        let (groups, _, g) = scope(&src).unwrap_or_else(|e| panic!("{e}\n--- in: {line}"));
        let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let txt = |t: TokIx| toks.text(&src, t).to_string();
        let t = fun(&groups, "t", &txt);
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
    };
    // with and without the parentheses: one tree
    for (bare, parenthesized, tree) in [
        (
            "m >>= λ a. a + a >>= λ b. b",
            "m >>= (λ a. a + a >>= (λ b. b))",
            "[◌>>=◌ #0 (λ1 [◌>>=◌ [◌+◌ #0 #0] (λ1 #0)])]",
        ),
        ("suc λ a. a", "suc (λ a. a)", "(suc (λ1 #0))"),
        ("◌>>=◌ m λ a. a", "◌>>=◌ m (λ a. a)", "((◌>>=◌ #0) (λ1 #0))"),
        // a tighter operator before it, which a looser PREFIX operator there could not follow
        ("m + λ a. a", "m + (λ a. a)", "[◌+◌ #0 (λ1 #0)]"),
        (
            "m + m >>= λ a. a",
            "m + m >>= (λ a. a)",
            "[◌>>=◌ [◌+◌ #0 #0] (λ1 #0)]",
        ),
        ("- λ a. a", "- (λ a. a)", "[-◌ (λ1 #0)]"),
        (
            "λ a (b : ℕ) c. a",
            "λ a. (λ (b : ℕ). λ c. a)",
            "(λ1 (λ1 (λ1 #2)))",
        ),
        (
            "if m then m else λ a. a",
            "if m then m else (λ a. a)",
            "[if◌then◌else◌ #0 #0 (λ1 #0)]",
        ),
    ] {
        assert_eq!(body(bare), body(parenthesized), "{bare}");
        assert_eq!(body(bare), tree, "{bare}");
    }
    // (a `let` is shown with its token numbers, which the parentheses shift)
    let t = body("m >>= let k = m in λ a. k");
    assert!(t.starts_with("[◌>>=◌ #0 Let {"), "{t}");
    // a later name part is the body's, where no operator is open: refused, as R1 has it
    let e = scope_err(&format!(
        "{pre}\nabbrev t : ℕ → ℕ\nt m = if λ a. a then m else m\n"
    ));
    assert!(
        e.contains("name part")
            && e.contains("reaches as far right as it can, so parenthesize the λ"),
        "{e}"
    );
    // inside a pattern's parentheses it is no pattern
    let e = scope_err(&format!("{pre}\nabbrev t : ℕ → ℕ\nt (suc λ a. a) = zero\n"));
    assert!(e.contains("this is not a pattern"), "{e}");
}

/// §2.3 "`do`": a nested action is lifted through what binds and assumes nothing, and is refused everywhere else, at its own brackets. (What it stands for where
/// it is lifted: fixtures/surface/accept/core/DoNestedAction.antt, by `refl`. This file's `show` knows written binders alone.)
#[test]
fn a_nested_action_is_refused_wherever_it_cannot_be_lifted_from() {
    const OPS: &str = "abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\nabbrev ◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\nshut : ℕ\nshut = zero\n";
    for body in [
        // outside any block
        "suc (← m)",
        "(← m)",
        // under what binds
        "do suc (λ a. (← m))",
        "do suc λ a. (← m)",
        "do suc (let a = m in (← m))",
        "do suc ((a : ℕ) → (← m))",
        "do suc ({a : ℕ} → (← m))",
        "do suc ((a : ℕ) × (← m))",
        "do suc (record { a : (← m) })",
        "do suc (elim m [ zero ↦ (← m) | suc a ↦ a ])",
        "do suc (elim m as (λ a. (← m)) [ zero ↦ m | suc a ↦ a ])",
        "do suc (coe 0 1 (i. (← m)) m)",
        "do suc (hcom 0 1 m [ i = 0 ↦ j. (← m) ])",
        // under what assumes
        "do suc [ i = 0 ↦ (← m) ]",
        "do suc ([ i = 0 ] → (← m))",
        "do suc (unfold shut in (← m))",
        // under an arrow that binds nothing, and then under something that binds or assumes
        "do suc (ℕ → λ a. (← m))",
        "do suc (ℕ → (a : ℕ) → (← m))",
        "do suc (ℕ → [ i = 0 ] → (← m))",
        "do suc ((a : ℕ) → ℕ → (← m))",
        "do suc (ℕ → {a : ℕ} → (← m))",
        "do suc ([ i = 0 ] → ℕ → (← m))",
        "do suc (([ i = 0 ]) → (← m))",
        "do suc ((a : ℕ) × (ℕ → (← m)))",
        // in a case or a motive of an `elim` whose scrutinee holds one too
        "do suc (elim (← m) [ zero ↦ (← m) | suc a ↦ a ])",
        "do suc (elim (← m) as (λ a. (← m)) [ zero ↦ m | suc a ↦ a ])",
        "do suc (elim [ zero ↦ (← m) | suc a ↦ a ])",
        // as another keyword's argument
        "do suc (coe 0 1 (j. ℕ) (← m))",
        // (Also refused in a hole `{! … !}`, where the refusal is the probe's and stops nothing, and in a tactic's call: tests/rw_list.rs.)
        // in the type of a `let` statement
        "do\n    let a : (← m) = m\n    a",
    ] {
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        let e = scope_err(&src);
        let told = match body.starts_with("do") {
            true => "a nested action `(← t)` runs just before the statement",
            false => "`(← e)` is no term here",
        };
        assert!(e.contains(told), "{body}: {e}");
        let at = src.rfind("(← m)").unwrap();
        assert!(e.starts_with(&format!("{at}:")), "{body}: {e}");
    }
    // An arrow that binds nothing is lifted through, from both sides. A block right of one lifts its own.
    for body in [
        "do suc (ℕ → (← m))",
        "do suc ((← m) → ℕ)",
        "do suc ((← m) → ℕ → suc (← m))",
        "do suc ((ℕ → (← m)) → (← m))",
        "do ℕ → (← m)",
        "do suc (ℕ → do suc (← m))",
        // so is the scrutinee of an `elim`
        "do suc (elim (← m) [ zero ↦ m | suc a ↦ a ])",
        "do elim (suc (← m)) as (λ a. ℕ) [ zero ↦ m | suc a ↦ a ]",
        "do suc (ℕ → elim (← m) [ zero ↦ m | suc a ↦ a ])",
        // … and an action after an `elim` in one sequence is lifted as one before it is
        "do elim (← m) as (λ a. ℕ → ℕ) [ zero ↦ suc | suc a ↦ suc ] (← m)",
    ] {
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        scope(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    // in a pattern, in words that say how a name `←` is written there
    let e = scope_err(&format!("{NAT}\n{OPS}\nabbrev t : ℕ → ℕ\nt (← m) = zero\n"));
    assert!(
        e.contains("this is not a pattern") && e.contains("`«←»`"),
        "{e}"
    );
    // `(← m)` can also be read as applying the name `←`. Where that names anything, the text is refused as ambiguous, in a statement and outside one, so
    // that nothing changes its meaning in silence; escaped it is the name.
    for (named, body) in [
        ("abbrev ← : ℕ → ℕ\n← n = n\n", "do suc (← m)"),
        ("abbrev ← : ℕ → ℕ\n← n = n\n", "suc (← m)"),
        (
            "infix 4 ◌←◌\nabbrev ◌←◌ : ℕ → ℕ → ℕ\na ← b = a\n",
            "do suc (← m)",
        ),
        ("", "(λ «←». do suc (← m)) suc"),
    ] {
        let text =
            |body: &str| format!("{NAT}\n{OPS}{named}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        let e = scope_err(&text(body));
        assert!(
            e.contains("`←` is also a name in scope here"),
            "{body}: {e}"
        );
        if !named.contains("◌←◌") {
            let escaped = body.replace("(← m)", "(«←» m)");
            scope(&text(&escaped)).unwrap_or_else(|e| panic!("{escaped}: {e}"));
        }
    }
    // what could only be the name stays the name: alone in brackets, in a formula, before a projection
    for body in [
        "(λ «←». (←)) m",
        "(λ («←» : 𝕀). [ (← = 0) ↦ m ]) i",
        "(λ («←» : 𝕀). [ (← = 0 ∧ i = 1) ↦ m ]) i",
        "(λ «←». ←.0) (m, m)",
    ] {
        let src = format!("{NAT}\n{OPS}\nabbrev t : ℕ → 𝕀 → ℕ\nt m i = {body}\n");
        scope(&src).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    // it asks for `◌>>=◌`, at its own brackets
    let src = format!("{NAT}\nabbrev t : ℕ → ℕ\nt m = do suc (← m)\n");
    let e = scope_err(&src);
    assert!(
        e.contains("a nested action `(← e)` stands for `e >>= λ x. …` before its statement, and no `◌>>=◌` is in scope where this block stands"),
        "{e}"
    );
    assert!(
        e.starts_with(&format!("{}:", src.find("(← m)").unwrap())),
        "{e}"
    );
}

/// §2.3 "`do`": the sugar is gone after scope checking, and what it leaves is the tree of the text that
/// it stands for.
#[test]
fn do_is_sugar_for_the_two_names_in_scope_where_the_block_stands() {
    // (no fixity: the sugar applies the names, it writes no operator)
    const BIND: &str = "abbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\n◌>>=◌ m f = f m\n";
    const THEN: &str = "abbrev ◌>>◌ : ℕ → ℕ → ℕ\n◌>>◌ m n = n\n";
    let text = |pre: &str, body: &str| format!("{NAT}\n{pre}\nabbrev t : ℕ → ℕ\nt m = {body}\n");
    let body = |pre: &str, body: &str| {
        let src = text(pre, body);
        let (groups, _, g) = scope(&src).unwrap_or_else(|e| panic!("{e}\n--- in: {body}"));
        let (toks, _) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let txt = |t: TokIx| toks.text(&src, t).to_string();
        let t = fun(&groups, "t", &txt);
        show(&g, &src, &t.ast, clauses_of(t)[0].body)
    };
    let both = format!("{BIND}{THEN}");
    for (sugar, plain, tree) in [
        (
            "do\n    x ← m\n    suc x\n    y ← x + m\n    y + x",
            "◌>>=◌ m (λ x. ◌>>◌ (suc x) (◌>>=◌ (x + m) (λ y. y + x)))",
            "((◌>>=◌ #0) (λ1 ((◌>>◌ (suc #0)) ((◌>>=◌ [◌+◌ #0 #1]) (λ1 [◌+◌ #0 #1])))))",
        ),
        ("do m", "m", "#0"),
        (
            "do\n    _ ← m\n    m",
            "◌>>=◌ m (λ _. m)",
            "((◌>>=◌ #0) (λ1 #1))",
        ),
        (
            "suc do\n    (x : ℕ) ← m\n    x",
            "suc (◌>>=◌ m (λ (x : ℕ). x))",
            "(suc ((◌>>=◌ #0) (λ1 #0)))",
        ),
        // a right side does not see what its own statement binds
        (
            "do\n    m ← suc m\n    m",
            "◌>>=◌ (suc m) (λ m. m)",
            "((◌>>=◌ (suc #0)) (λ1 #0))",
        ),
        // a block inside a block
        (
            "do\n    x ← do\n      y ← m\n      y\n    x",
            "◌>>=◌ (◌>>=◌ m (λ y. y)) (λ x. x)",
            "((◌>>=◌ ((◌>>=◌ #0) (λ1 #0))) (λ1 #0))",
        ),
        // on one line: a `;` is a new line, and an inner block takes the rest
        (
            "do x ← m ; suc x ; y ← x + m ; y + x",
            "◌>>=◌ m (λ x. ◌>>◌ (suc x) (◌>>=◌ (x + m) (λ y. y + x)))",
            "((◌>>=◌ #0) (λ1 ((◌>>◌ (suc #0)) ((◌>>=◌ [◌+◌ #0 #1]) (λ1 [◌+◌ #0 #1])))))",
        ),
        (
            "do x ← m ; suc do y ← x ; y + x",
            "◌>>=◌ m (λ x. suc (◌>>=◌ x (λ y. y + x)))",
            "((◌>>=◌ #0) (λ1 (suc ((◌>>=◌ #0) (λ1 [◌+◌ #0 #1])))))",
        ),
    ] {
        assert_eq!(body(&both, sugar), tree, "{sugar}");
        assert_eq!(body(&both, plain), tree, "{plain}");
    }
    let t = body(&both, "do\n    let k = suc m\n    x ← k\n    x");
    assert!(t.starts_with("Let {"), "{t}");
    // whatever is in scope WHERE THE BLOCK STANDS: a variable around it…
    assert_eq!(
        body(&both, "(λ ◌>>=◌. do\n    x ← m\n    x) m"),
        "((λ1 ((#0 #1) (λ1 #0))) #0)"
    );
    // …and no binder of a statement of its own
    assert_eq!(
        body(&both, "do\n    ◌>>=◌ ← m\n    y ← m\n    y"),
        "((◌>>=◌ #0) (λ1 ((◌>>=◌ #1) (λ1 #0))))"
    );
    // a name is asked for only by a statement that needs it, and the refusal stands at that statement
    assert_eq!(body(BIND, "do\n    x ← m\n    x"), "((◌>>=◌ #0) (λ1 #0))");
    assert_eq!(body(THEN, "do\n    m\n    m"), "((◌>>◌ #0) #0)");
    assert_eq!(body("", "do m"), "#0");
    let src = text(BIND, "do\n    x ← m\n    suc x\n    x");
    let e = scope_err(&src);
    assert!(
        e.contains("no `◌>>◌` is in scope where this block stands"),
        "{e}"
    );
    assert!(
        e.starts_with(&format!("{}:", src.find("suc x\n").unwrap())),
        "{e}"
    );
    let src = text(THEN, "do\n    m\n    x ← m\n    x");
    let e = scope_err(&src);
    assert!(
        e.contains("no `◌>>=◌` is in scope where this block stands"),
        "{e}"
    );
    assert!(
        e.starts_with(&format!("{}:", src.find("x ← m").unwrap())),
        "{e}"
    );
    // the editor's table: `←` stands for `◌>>=◌`; `◌>>◌` has no token and no row
    let src = text(&both, "do\n    x ← m\n    suc x\n    x");
    let (_, res, g) = scope(&src).unwrap();
    let site = |name: &str| g.entries.iter().find(|e| e.name == name).unwrap().site.span;
    let arrow = src.find('←').unwrap() as u32;
    assert!(
        (res.iter()).any(|r| r.occurrence.start == arrow && r.site.span == site("◌>>=◌")),
        "{res:?}"
    );
    assert_eq!(
        (res.iter())
            .filter(|r| r.site.span == site("◌>>◌") && r.occurrence != r.site.span)
            .count(),
        1, // its own clause's head
        "{res:?}"
    );
    // a pattern holds none
    let e = scope_err(&text(&both, "m").replace("t m =", "t (suc do m) ="));
    assert!(e.contains("this is not a pattern"), "{e}");
    // a constructor's name on the left would read as a match, which it is not
    let e = scope_err(&text(&both, "do\n    zero ← m\n    m"));
    assert!(e.contains("the left side of `←` only binds names"), "{e}");
    // one `←` binds a name once
    let e = scope_err(&text(&both, "do\n    (x , x) ← m\n    x"));
    assert!(e.contains("bound twice in one `←`"), "{e}");
}

#[test]
fn errors() {
    assert!(scope_err("abbrev f : A\nf = ?").contains("`A` is not in scope"));
    let nat = |more: &str| scope_err(&format!("{NAT}\n{more}"));
    // R1 and its escape
    assert!(
        nat("abbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ c t e = t\nabbrev g : ℕ → ℕ\ng then = zero\n")
            .contains("name part")
    );
    // …a parenthesized single name is the identifier even when an operator makes it a name part
    let ok = scope(&format!(
        "{NAT}\nabbrev if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ\nif◌then◌else◌ c t e = t\nabbrev then : ℕ\nthen = zero\nabbrev g : ℕ\ng = (then)\n"
    ));
    assert!(ok.is_ok(), "{}", ok.err().unwrap_or_default());
    // linearity in clauses and cases
    let e = nat("abbrev k : ℕ → ℕ → ℕ\nk x x = x\n");
    assert!(e.contains("bound twice"), "{e}");
    assert!(
        nat(
            "data P : Type 0 where\n  pair : ℕ → ℕ → P\nabbrev fst : P → ℕ\nfst = elim [ pair x x ↦ x ]\n"
        )
        .contains("bound twice")
    );
    // an operator used infix with no fixity: the message says where one could be declared — a
    // declared name by a declaration, a module parameter in its block, a λ-bound name nowhere
    let e = nat("abbrev ◌⊕◌ : ℕ → ℕ → ℕ\n◌⊕◌ a b = a\nabbrev q : ℕ\nq = zero ⊕ zero\n");
    assert!(
        e.contains("no fixity") && e.contains("declare one where it is declared (`infixl 20 ◌⊕◌`"),
        "{e}"
    );
    let e = nat("mod _ (◌⊕◌ : ℕ → ℕ → ℕ) where\n  abbrev q : ℕ\n  q = zero ⊕ zero\n");
    assert!(e.contains("declare one in its `mod _` block"), "{e}");
    // (a name that an `open` line brought: in that line's block; with such a line the text is accepted)
    let opened = |fixity: &str| {
        format!(
            "mod _ (m : record {{ ◌⊕◌ : ℕ → ℕ → ℕ }}) where\n{fixity}  open m use ◌⊕◌\n\n  abbrev q : ℕ\n  q = zero ⊕ zero\n"
        )
    };
    let e = nat(&opened(""));
    assert!(
        e.contains("an `open` or `use` line brought it without one: declare one among the declarations of that line's block (`infixl 20 ◌⊕◌`"),
        "{e}"
    );
    let ok = scope(&format!("{NAT}\n{}", opened("  infixl 20 ◌⊕◌\n")));
    assert!(ok.is_ok(), "{}", ok.err().unwrap_or_default());
    let e = nat("abbrev q : (ℕ → ℕ → ℕ) → ℕ\nq = λ ◌⊕◌. zero ⊕ zero\n");
    assert!(e.contains("this name is bound by another binder"), "{e}");
    let e =
        nat("record M (◌⊗◌ : ℕ → ℕ → ℕ) : Type 1 where\n  P : ℕ → Type 0\n  e : P (zero ⊗ zero)\n");
    assert!(e.contains("this name is bound by another binder"), "{e}");
    let e = nat(
        "record S : Type 1 where\n  P : ℕ → Type 0\n  ◌⊗◌ : ℕ → ℕ → ℕ\n  e : P (zero ⊗ zero)\n",
    );
    assert!(e.contains("declare one among the record's fields"), "{e}");
    // a clause that does not define the signature's function
    let e = nat("abbrev foo : ℕ\nbar = zero\n");
    assert!(e.contains("does not define it"), "{e}");
    // a signature with no definition
    assert!(nat("abbrev foo : ℕ\ndata Q : Type 0 where\n").contains("declared but not defined"));
    // where: forward reference and self reference in own signature are not in scope
    assert!(
        nat(
            "abbrev f : ℕ → ℕ\nf n = p n where\n  p : ℕ → ℕ\n  p k = q k\n  q : ℕ → ℕ\n  q k = k\n"
        )
        .contains("`q` is not in scope")
    );
    // the enclosing function is hidden from its where block (D10)
    assert!(
        nat("abbrev f : ℕ → ℕ\nf n = g n where\n  g : ℕ → ℕ\n  g k = f k\n")
            .contains("`f` is not in scope")
    );
    // module names clash with the enclosing block
    assert!(
        nat("mod _ (A : Type 0) where\n  abbrev zero : A → A\n  zero v = v\n")
            .contains("already declared")
    );
    // level parameters: duplicates and shadowing
    assert!(scope_err("abbrev f {ℓ ℓ} : Type ℓ\nf = ?\n").contains("already in scope"));
    // a level that nothing binds
    assert!(
        scope_err("abbrev f : Type κ\nf = ?\n").contains("`κ` is not a level parameter in scope")
    );
    // an operator with no operand after it
    assert!(
        scope_err("data N : Type 0 where\n  z : N\ninfixl 6 ◌+◌\nabbrev ◌+◌ : N → N → N\na + b = a\nabbrev u : N → N\nu = (z +)\n")
            .contains("an operand is missing at the end")
    );
    // a fixity naming nothing
    assert!(nat("infixl 6 ◌⊛◌\n").contains("not declared in this block"));
    // a loose prefix operator under a tighter one
    assert!(
        nat("infix 5 ¬◌\nabbrev ¬◌ : ℕ → ℕ\n¬◌ n = n\nabbrev t : ℕ\nt = zero + ¬ zero\n")
            .contains("parenthesize")
    );
    // a numeral in a pattern
    for n in ["0", "1", "2"] {
        let src = format!("abbrev f : ℕ → ℕ\nf {n} = zero\n");
        assert!(nat(&src).contains("cannot stand in a pattern"), "{n}");
    }
    // implicit by position reads as a level
    assert!(scope_err("abbrev idn : {A : Type 0} → A → A\nidn {A} a = a\nabbrev z : {B : Type 0} → B → B\nz {B} b = idn {B} b\n").contains("given by name"));
}

/// The surface page's §1.1–1.6 examples (committed as `tests/fmt/page-*.antt`) scope-check when
/// run in dependency order with the few library names they assume imported. Missing names are
/// discovered from the "not in scope" errors and imported as plain definitions (operator names
/// with a fixity from the table below), so that an edit to the page cannot silently fall out of
/// the scope checker's language.
#[test]
fn the_surface_page_scopes() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fmt");
    let read = |n: &str| std::fs::read_to_string(dir.join(n)).unwrap();
    // the page's order; §1.1–1.5 use §1.6's path vocabulary, which is imported until it is met
    let src = [
        read("page-1-1-nat.antt"),
        read("page-1-2-list.antt"),
        read("page-1-3-vec.antt"),
        read("page-1-4-hits.antt"),
        read("page-1-5-records.antt"),
        read("page-1-6-cubical.antt"),
    ]
    .join("\n");
    let fixities: crate::hash::TextMap<&str, Fixity> = [
        (
            "◌≡◌",
            Fixity {
                assoc: crate::cst::Assoc::Non,
                level: 4,
            },
        ),
        (
            "◌∙◌",
            Fixity {
                assoc: crate::cst::Assoc::Right,
                level: 30,
            },
        ),
        (
            "◌⊎◌",
            Fixity {
                assoc: crate::cst::Assoc::Right,
                level: 1,
            },
        ),
        (
            "◌≃◌",
            Fixity {
                assoc: crate::cst::Assoc::Non,
                level: 1,
            },
        ),
    ]
    .into_iter()
    .collect();
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{}", e.render(&src)));
    let mut imported: Vec<String> = Vec::new();
    for _ in 0..40 {
        let mut globals = GlobalTable::default();
        let prelude: Vec<GlobalId> = imported
            .iter()
            .map(|n| {
                globals.push(GlobalEntry {
                    name: n.clone(),
                    kind: GlobalKind::Def,
                    site: Site {
                        file: FileId(9),
                        span: crate::span::Span::at(0),
                    },
                })
            })
            .collect();
        let mut s = Scoper::new(
            &src,
            &toks,
            &cst,
            FileId(0),
            &mut globals,
            antt_terms::StackBudget::UNLIMITED,
        );
        for (n, g) in imported.iter().zip(&prelude) {
            s.import(Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: n.clone(),
                global: *g,
                fixity: fixities.get(n.as_str()).copied(),
                public: true,
                unfold: true,
            });
        }
        let mut sess = FakeSession { file: FileId(0) };
        let result = s.file(&cst.file, &mut sess);
        // a group's scope error no longer stops the file; for this loop the first recorded one is
        // the file's error (it names the next missing library name)
        let result = match (result, s.errors.first().cloned()) {
            (Ok(_), Some(e)) => Err(e),
            (r, _) => r,
        };
        drop(s);
        match result {
            Ok(groups) => {
                assert!(groups.len() > 40, "{} groups", groups.len());
                // every arena of the page: `Tm::map_refs` visits exactly what `for_each_ref`
                // does, in order (the two tables `Ast::children` and `Ast::graft` rely on)
                for gr in &groups {
                    assert_ref_tables_agree(&gr.ast);
                }
                // pin a few trees from the page: a field operator under binders, a Σ body
                let txt = |t: TokIx| toks.text(&src, t).to_string();
                let monoid = groups
                    .iter()
                    .find(|g| matches!(&g.kind, ScopedKind::Record(r) if txt(r.name) == "Monoid"))
                    .unwrap();
                let ScopedKind::Record(r) = &monoid.kind else {
                    unreachable!()
                };
                let assoc = r.fields.iter().find(|(n, _)| txt(*n) == "assoc").unwrap().1;
                // under A, ε, _·_, x, y, z: _·_ is #3, x y z are #2 #1 #0
                LAST_SCOPED.set(Some(toks.clone()));
                let ix = indices_of_groups(&src, &groups, &globals);
                assert_eq!(
                    show_with(&globals, &src, &monoid.ast, assoc, &ix),
                    "(Π #2 #2 #2 [◌≡◌ [#3 [#3 #2 #1] #0] [#3 #2 [#3 #1 #0]]])"
                );
                let fiber = fun(&groups, "Fiber", &txt);
                assert_eq!(
                    show_with(&globals, &src, &fiber.ast, clauses_of(fiber)[0].body, &ix),
                    "(× #2 [◌≡◌ (#2 #0) #1])"
                );
                // the names the page assumes: a short, known list
                imported.sort();
                assert_eq!(
                    imported,
                    [
                        "+-assoc",
                        "IsSet",
                        "V",
                        "ap",
                        "inl",
                        "inr",
                        "isoToEquiv",
                        "refl",
                        "set-spoke",
                        "sym",
                        "◌∙◌",
                        "◌≡◌",
                        "◌⊎◌"
                    ]
                    .map(String::from),
                    "{imported:?}"
                );
                return;
            }
            Err(e) => {
                let msg = e.message.finding();
                let name = msg
                    .strip_prefix("`")
                    .and_then(|m| m.split_once("` is not in scope"))
                    .map(|(n, _)| n.to_string());
                // a bare part of a known library operator means the operator is what is missing
                let name = name.map(|n| {
                    if fixities.contains_key(format!("◌{n}◌").as_str()) {
                        format!("◌{n}◌")
                    } else {
                        n
                    }
                });
                match name {
                    Some(n) if !imported.contains(&n) => imported.push(n),
                    _ => {
                        let lm = crate::span::LineMap::new(&src);
                        let (l, c) = lm.line_col(&src, e.span.start);
                        panic!("{l}:{c}: {msg}\n(imported so far: {imported:?})");
                    }
                }
            }
        }
    }
    panic!("too many missing names: {imported:?}");
}

#[test]
fn review_regressions_scope() {
    // a local operator (module parameter) used after a Σ binder in the same sequence
    let src = "abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) (e : A) where\n  infixl 7 ◌·◌\n  infix 4 ◌≈◌\n  abbrev ◌≈◌ : A → A → Type 0\n  ◌≈◌ = ?\n  abbrev T : Type 0\n  T = (x : A) × x · e ≈ x\n";
    let (groups, _, g) = scope(src).unwrap();
    let (toks, _) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(src, t).to_string();
    let t = fun(&groups, "T", &txt);
    assert_eq!(
        show(&g, src, &t.ast, clauses_of(t)[0].body),
        "(× A [◌≈◌ [#2 #0 #1] #0])"
    );
    // `_` in a binder group takes a slot and has a name token
    let src2 = "abbrev A : Type 0\nA = ?\nabbrev B : A → Type 0\nB = ?\nabbrev k : (a : A) (_ : A) → B a\nk = ?\n";
    let (groups, _, g) = scope(src2).unwrap();
    let (toks, _) = parse_file(src2, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(src2, t).to_string();
    let k = fun(&groups, "k", &txt);
    let ScopedKind::Function { ty, .. } = &k.kind else {
        unreachable!()
    };
    assert_eq!(show(&g, src2, &k.ast, *ty), "(Π A A (B #1))");
    let Tm::Pi(bs, _) = k.ast.get(*ty) else {
        panic!()
    };
    assert!(bs[1].name.is_some());
    // a where block inside a mutual member sees the block's sorts and constructors, not its other functions (D10)
    let member = |body: &str| {
        format!(
            "{NAT}\nabbrev mutual\n  data T : Type 0 where\n    c : T\n    d : T → T\n  f : T → ℕ\n  f x = go x where\n    go : T → ℕ\n    go c = zero\n    go (d t) = {body}\n  h : T → ℕ\n  h t = zero\n"
        )
    };
    assert!(scope(&member("go (d t)")).is_ok());
    let refused = scope(&member("h t")).expect_err("hidden");
    assert!(
        refused.contains(
            "`h` is not in scope inside a `where` block of a function of its `mutual` block"
        ),
        "{refused}"
    );
    // imported constructors are pattern heads
    let nat = |more: &str| scope_err(&format!("{NAT}\n{more}"));
    // where names that a local or the enclosing function would shadow
    assert!(nat("abbrev f : ℕ → ℕ\nf x = x where\n  x : ℕ\n  x = zero\n").contains("fresh name"));
    assert!(
        nat("mod _ (p : ℕ) where\n  abbrev f : ℕ → ℕ\n  f x = p where\n    p : ℕ\n    p = zero\n")
            .contains("fresh name")
    );
    assert!(
        nat("abbrev f : ℕ → ℕ\nf x = f zero where\n  f : ℕ → ℕ\n  f y = y\n")
            .contains("stands under")
    );
    // a hypothesis pattern as a function argument
    assert!(nat("abbrev f : ℕ → ℕ\nf (n → h) = h\n").contains("directly under a constructor"));
    // a `use` line inside mutual (the parser's refusal)
    assert!(
        nat("abbrev mutual\n  use Foo\n  pub g : ℕ\n  g = zero\n")
            .contains("a `use` line stands at the top of its file")
    );
    // a later data's constructors are visible to an earlier member of the mutual block
    assert!(
        scope(&format!(
            "{NAT}\nabbrev mutual\n  f : T → T\n  f c = c\n  data T : Type 0 where\n    c : T\n"
        ))
        .is_ok()
    );
    // a module body may not redeclare an enclosing block's name (checked at the declaration)
    assert!(
        nat("abbrev F : Type 0\nF = ℕ\nmod _ (A : Type 0) where\n  abbrev F : Type 0\n  F = A\n")
            .contains("already declared")
    );
    // a fixity naming a module parameter is fine and dies with the module
    assert!(scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  abbrev sq : A → A\n  sq x = x · x\nabbrev z : A\nz = ?\n").is_ok());
    // …declared in the block that binds the parameter, not in one inside it (from where it
    // would neither reach the rest of the outer block consistently nor die with the inner one)
    let e = scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  mod _ (u : A) where\n    infixl 7 ◌·◌\n    abbrev sq : A\n    sq = u · u\n").err().unwrap_or_default();
    assert!(
        e.contains("a parameter of an enclosing `mod _` block"),
        "{e}"
    );
    assert!(scope("abbrev A : Type 0\nA = ?\nmod _ (◌·◌ : A → A → A) where\n  infixl 7 ◌·◌\n  mod _ (u : A) where\n    abbrev sq : A\n    sq = u · u\n").is_ok());
    // (i : 𝕀) → (A [sys]) parenthesized stays a Π over a subtype
    let src4 = "abbrev A : Type 0\nA = ?\nabbrev P : (i : 𝕀) → (A [ i = 0 ↦ ? ])\nP = ?\n";
    let (groups, _, g) = scope(src4).unwrap();
    let (toks, _) = parse_file(src4, antt_terms::StackBudget::UNLIMITED).unwrap();
    let txt = |t: TokIx| toks.text(src4, t).to_string();
    let p = fun(&groups, "P", &txt);
    let ScopedKind::Function { ty, .. } = &p.kind else {
        unreachable!()
    };
    assert_eq!(show(&g, src4, &p.ast, *ty), "(Π 𝕀 (Sub A 1faces))");
}

/// A spelling that a session's imports leave ambiguous, one of them a constructor, is an error in a
/// pattern as in a term. With no constructor among them the pattern binds a variable in every
/// reading. No `use` line can bring this about: two different things under one
/// name are refused there.
#[test]
fn an_ambiguous_spelling_that_may_be_a_constructor_binds_no_pattern_variable() {
    let scoped = |a_constructor: bool, src: &str| -> Result<(), String> {
        let (toks, cst) = parse_file(src, antt_terms::StackBudget::UNLIMITED).unwrap();
        let mut globals = GlobalTable::default();
        let mut push = |name: &str, kind: GlobalKind| {
            globals.push(GlobalEntry {
                name: name.into(),
                kind,
                site: Site {
                    file: FileId(9),
                    span: crate::span::Span::at(0),
                },
            })
        };
        let sort = push("M", GlobalKind::Sort);
        let one = push(
            "c",
            match a_constructor {
                true => GlobalKind::Con { sort },
                false => GlobalKind::Def,
            },
        );
        let mut s = Scoper::new(
            src,
            &toks,
            &cst,
            FileId(0),
            &mut globals,
            antt_terms::StackBudget::UNLIMITED,
        );
        for global in [one, sort] {
            s.import(Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: "t".into(),
                global,
                fixity: None,
                public: true,
                unfold: true,
            });
        }
        let filed = s.file(&cst.file, &mut FakeSession { file: FileId(0) });
        // (a group's scope error does not stop the file: it is recorded)
        match (filed, s.errors.first()) {
            (Err(e), _) => Err(e.message.finding()),
            (Ok(_), Some(e)) => Err(e.message.finding()),
            (Ok(_), None) => Ok(()),
        }
    };
    let clause = "abbrev f : Type 0 → Type 0\nf t = t\n";
    // (so too where a name can only be bound; the text is only scoped, with no prelude, so no `×`)
    let tuple = "abbrev f : Type 0\nf = λ (t , y). y\n";
    for src in [clause, tuple] {
        let m = scoped(true, src).expect_err(src);
        assert!(m.contains("`t` is ambiguous"), "{src}: {m}");
    }
    assert_eq!(scoped(false, clause), Ok(()));
}

#[test]
fn imported_constructors() {
    let src = format!("{NAT}\nabbrev f : ℕ → ℕ\nf z = z\nf (s n) = n\n");
    let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).unwrap();
    let mut globals = GlobalTable::default();
    let sort = globals.push(GlobalEntry {
        name: "M".into(),
        kind: GlobalKind::Sort,
        site: Site {
            file: FileId(9),
            span: crate::span::Span::at(0),
        },
    });
    let z = globals.push(GlobalEntry {
        name: "z".into(),
        kind: GlobalKind::Con { sort },
        site: Site {
            file: FileId(9),
            span: crate::span::Span::at(0),
        },
    });
    let s_ = globals.push(GlobalEntry {
        name: "s".into(),
        kind: GlobalKind::Con { sort },
        site: Site {
            file: FileId(9),
            span: crate::span::Span::at(0),
        },
    });
    let mut s = Scoper::new(
        &src,
        &toks,
        &cst,
        FileId(0),
        &mut globals,
        antt_terms::StackBudget::UNLIMITED,
    );
    s.import(Import {
        own: Default::default(),
        passes: Default::default(),
        spelling: "z".into(),
        global: z,
        fixity: None,
        public: true,
        unfold: true,
    });
    s.import(Import {
        own: Default::default(),
        passes: Default::default(),
        spelling: "s".into(),
        global: s_,
        fixity: None,
        public: true,
        unfold: true,
    });
    let mut sess = FakeSession { file: FileId(0) };
    let groups = s
        .file(&cst.file, &mut sess)
        .unwrap_or_else(|e| panic!("{}", e.message.finding()));
    let f = groups.iter().find(|g| matches!(&g.kind, ScopedKind::Function { name, .. } if toks.text(&src, *name) == "f")).unwrap();
    let cl = clauses_of(f);
    let ClauseLhs::Patterns { pats, .. } = &cl[0].lhs else {
        panic!()
    };
    assert!(
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { .. })),
        "{:?}",
        pats[0]
    );
    let ClauseLhs::Patterns { pats, .. } = &cl[1].lhs else {
        panic!()
    };
    assert!(
        matches!(&pats[0], ArgPat::Explicit(Pat::Con { pats, .. }) if pats.len() == 1),
        "{:?}",
        pats[0]
    );
}

/// A tactic's name in a clause's PATTERN binds afresh, like any name that is no constructor's, also with patterns after it.
#[test]
fn a_tactics_name_is_a_pattern_variable() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev f : ℕ → ℕ → ℕ → ℕ\nf rw x y = rw\n";
    assert_eq!(scope_errs(src), [""; 0]);
}

/// The first name part of a closed operator, written where a variable was meant — in a clause
/// pattern or as an argument — leaves that operator's argument place empty, or the operator unfinished.
#[test]
fn a_variable_spelled_like_a_first_name_part_is_told_how_to_be_written() {
    let errs = scope_errs(&format!(
        "{NAT}abbrev σ◌run : ℕ\nσ◌run = zero\nabbrev k : ℕ → ℕ\nk σ = suc zero\nabbrev u : ℕ\nu = suc σ\n\
         abbrev k2 : ℕ → ℕ → ℕ\nk2 σ n = n\nabbrev u2 : ℕ\nu2 = suc σ + zero\n"
    ));
    assert_eq!(
        errs,
        [
            "an operand is missing here: `σ` is the first name part of `σ◌run`, which wants one \
             before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
            "an operand is missing here: `σ` is the first name part of `σ◌run`, which wants one \
             before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
            "expected `run` to continue `σ◌run` begun here; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
            "an operand is missing before `+`: `σ` is the first name part of `σ◌run`, which wants \
             one before `run`; if a variable `σ` was meant, write `(σ)` for an existing one, or give a new one another name",
        ]
    );
}

/// An arrow inside a closed operator's hole: the parser cuts the text at the arrow before the operators are resolved, so the operator never meets its
/// closing part. The refusal says that the operator cannot hold a bare arrow, and what to write; in parentheses the function type is read. Where the
/// text just ends, or something else follows, the refusal is as ever.
#[test]
fn an_arrow_that_cuts_a_closed_operator_short_is_named() {
    let pre = format!("{NAT}abbrev ⌜◌⌝ : Type 0 → Type 0\n⌜ A ⌝ = A\n");
    let arrow = " (`⌜◌⌝` cannot hold a bare `→`: put the arrow and its two sides in parentheses)";
    let errs = scope_errs(&format!("{pre}abbrev t : Type 0\nt = ⌜ ℕ → ℕ ⌝\n"));
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(
        errs[0].starts_with("expected `⌝` to continue `⌜◌⌝` begun here")
            && errs[0].ends_with(arrow),
        "{errs:?}"
    );
    assert_eq!(
        scope_errs(&format!("{pre}abbrev t : Type 0\nt = ⌜ (ℕ → ℕ) ⌝\n")),
        [""; 0]
    );
    // (the text just ends; and a parenthesis ends it, with an arrow only after that)
    for body in ["⌜ ℕ", "(⌜ ℕ) → ℕ"] {
        let errs = scope_errs(&format!("{pre}abbrev t : Type 0\nt = {body}\n"));
        assert_eq!(errs.len(), 1, "{body}: {errs:?}");
        assert!(
            errs[0].starts_with("expected `⌝` to continue `⌜◌⌝` begun here")
                && !errs[0].contains("→"),
            "{body}: {errs:?}"
        );
    }
}

/// A name that is not in scope is asked whether the one name at hand that is near was meant. The guess is advice: what was found is
/// the same with it and without. The rows: a binder; a definition of the file's, otherwise joined; a constructor; a sibling, one edit away; an atom that holds a
/// `_`, otherwise joined. And what gets nothing: two that are as near as each other; nothing near; a short name; an operator; and a spelling of which
/// antt has something surer to say (a habit from another language; a declaration further down). A name of the same characters, otherwise cut into
/// atoms and holes, is offered however short it is, with a word on the marks.
#[test]
fn a_name_that_is_not_in_scope_is_asked_whether_a_near_one_was_meant() {
    let pre = format!(
        "{NAT}abbrev le-trans : ℕ\nle-trans = zero\nabbrev cast-left : ℕ\ncast-left = zero\nabbrev cost-left : ℕ\ncost-left = zero\n\
         abbrev if◌then : ℕ → ℕ\nif n then = n\nabbrev suc-le : ℕ\nsuc-le = zero\n"
    );
    let said = |declaration: &str| {
        let src = format!("{pre}{declaration}");
        let (toks, cst) = parse_file(&src, antt_terms::StackBudget::UNLIMITED).expect("parses");
        let mut globals = GlobalTable::default();
        let stack = antt_terms::StackBudget::UNLIMITED;
        let mut s = Scoper::new(&src, &toks, &cst, FileId(0), &mut globals, stack);
        let mut sess = FakeSession { file: FileId(0) };
        s.file(&cst.file, &mut sess).expect("the file goes on");
        assert_eq!(s.errors.len(), 1, "{declaration}");
        (
            s.errors[0].message.finding(),
            s.errors[0].message.to_string(),
        )
    };
    for (declaration, name, guess) in [
        (
            "abbrev t : ℕ → ℕ\nt counter = countre\n",
            "countre",
            Some("counter"),
        ),
        ("abbrev t : ℕ\nt = leTrans\n", "leTrans", Some("le-trans")),
        ("abbrev t : ℕ\nt = zreo\n", "zreo", Some("zero")),
        ("abbrev t : ℕ\nt = cist-left\n", "cist-left", None),
        (
            "abbrev t : ℕ\nt = nothing-like-it\n",
            "nothing-like-it",
            None,
        ),
        ("abbrev t : ℕ → ℕ\nt xs = xz\n", "xz", None),
        ("abbrev t : ℕ\nt = ifThen\n", "ifThen", None),
        ("abbrev t : ℕ\nt = suc-lt\n", "suc-lt", Some("suc-le")),
        (
            "abbrev t : ℕ → ℕ\nt pick_k = pickK\n",
            "pickK",
            Some("pick_k"),
        ),
        // (antt's display tells a variable by a suffix from the very name that means something else at the place: the name without the suffix is no guess)
        ("abbrev t : ℕ\nt = zero'\n", "zero'", None),
        ("abbrev t : ℕ\nt = le-trans3\n", "le-trans3", None),
        // (the other way round it is one)
        (
            "abbrev t : ℕ → ℕ\nt counter' = counter\n",
            "counter",
            Some("counter'"),
        ),
        // (a base that itself ends in a digit: `suc-le103` may be the display's `suc-le10` with the suffix 3)
        (
            "abbrev suc-le10 : ℕ\nsuc-le10 = zero\nabbrev t : ℕ\nt = suc-le103\n",
            "suc-le103",
            None,
        ),
        // (an explicit argument of the signature is written by the clause: nothing is said of a goal)
        ("abbrev t : (n : ℕ) → ℕ\nt m = n'\n", "n'", None),
        ("abbrev t : (n : ℕ) → ℕ\nt n = n'\n", "n'", None),
        ("abbrev t : ℕ → ℕ\nt n' = n''\n", "n''", None),
        ("abbrev t : ℕ → ℕ\nt pick_k = pick_k'\n", "pick_k'", None),
    ] {
        let found = format!("`{name}` is not in scope");
        let whole = match guess {
            Some(guess) => format!("{found}; did you mean `{guess}`?"),
            None => found.clone(),
        };
        assert_eq!(said(declaration), (found, whole), "{declaration}");
    }
    // A name that a goal may have shown: the signature binds it in braces, without the display's suffix. It is said with an "if", in each of the
    // suffix's forms. (That the group to write is read: `tests::modules`, `a_variable_out_of_scope_keeps_off_whatever_its_spelling_means_at_the_hole`.)
    for (binder, written) in [
        ("n", "n'"),
        ("n", "n''"),
        ("n", "n3"),
        ("n10", "n103"),
        ("pick_k", "pick_k'"),
    ] {
        let found = format!("`{written}` is not in scope");
        let whole = format!(
            "{found}; if it is from a goal, it may be the `{binder}` that `t`'s signature binds, shown so because `{binder}` means something else there: bind it on the left of the clause, `t {{{binder} = {written}}} … = …`; or it is one that a pattern or a λ passes over: name it there"
        );
        let declaration = format!("abbrev t : {{{binder} : ℕ}} → ℕ\nt = λ {binder}. {written}\n");
        assert_eq!(said(&declaration), (found, whole), "{written}");
    }
    // Where the plain name means nothing else, or the clause writes the argument, a goal's suffix tells another variable from it. An outer function's argument gives way to an
    // inner one's. Of two variables so named the nearer is to get another name. Of two binders of one signature nothing is said.
    let another = "; if it is from a goal, it is not the `n` that `t`'s signature binds, but one that a pattern or a λ passes over; name it there, in place of its `_` or by its label, as in `{n = n'}`";
    let outer = "; if it is from a goal, it may be the `n` that `t`'s signature binds, shown so because `n` means something else there: bind it on the left of the clause, `t {n = n'} … = …`; or it is one that a pattern or a λ passes over: name it there";
    for (declaration, advice) in [
        ("{n : ℕ} → ℕ\nt = n'", another),
        (
            "{n : ℕ} → ℕ → ℕ\nt zero = n\n  where\n    n : ℕ\n    n = zero\nt (suc m) = n'",
            outer,
        ),
        ("{n : ℕ} → ℕ\nt {n} = n'", another),
        (
            "{n : ℕ} → ℕ\nt = u\n  where\n    u : {n : ℕ} → ℕ\n    u = n'",
            outer,
        ),
        (
            "{n : ℕ} → ℕ\nt {n} = λ n. n'",
            "; if it is from a goal, it may be an outer `n` that a nearer one hides: bind the one at 20:11 under another name, then read the goal again",
        ),
        ("{n : ℕ} → ℕ → {n : ℕ} → ℕ\nt m = n'", ""),
        ("{n : ℕ} → ℕ → ((n : ℕ) → ℕ)\nt m _ = n'", ""),
    ] {
        let (found, whole) = said(&format!("abbrev t : {declaration}\n"));
        assert_eq!(whole, format!("{found}{advice}"), "{declaration}");
    }
    let (_, whole) = said("abbrev t : {n : ℕ} → ℕ\nt {n = m} = n\n");
    let writes = "use what the left of the clause writes for that argument";
    assert!(whole.ends_with(writes), "{whole}");
    let (_, whole) = said("abbrev t : {n : ℕ} → ℕ\nt {n = _} = n\n");
    assert!(whole.ends_with("`t {n = n} … = …`"), "{whole}");
    // (what is surer comes first: the file declares the name further down)
    let (found, whole) = said("abbrev t : {h : ℕ} → ℕ\nt = h3\nabbrev h3 : ℕ\nh3 = zero\n");
    assert!(
        found.contains("the file declares it further down"),
        "{found}"
    );
    assert_eq!(found, whole);
    // (written bare, with Lean's joint)
    let (_, whole) = said("abbrev t : ℕ\nt = le_trans\n");
    assert!(whole.ends_with("; did you mean `le-trans`?"), "{whole}");
    // (the same characters, with a hole for a `_` or the other way round)
    for (binder, written, guess) in [
        (
            "pick_k",
            "pick◌k",
            "`pick_k`? A `◌` marks an argument place, so `pick◌k` is another name",
        ),
        (
            "max◌len",
            "max_len",
            "`max◌len`? An argument place is written `◌`: a `_` in a name marks nothing",
        ),
    ] {
        let found = format!("`{written}` is not in scope");
        let whole = format!("{found}; did you mean {guess}");
        let declaration = format!("abbrev t : ℕ → ℕ\nt = λ {binder}. {written}\n");
        assert_eq!(said(&declaration), (found, whole), "{written}");
    }
    // (each has a near name at hand, which would be offered if nothing surer were said: `prop`, `latter`)
    for declaration in [
        "abbrev prop : ℕ\nprop = zero\nabbrev t : ℕ\nt = Prop\n",
        "abbrev latter : ℕ\nlatter = zero\nabbrev t : ℕ\nt = later\nabbrev later : ℕ\nlater = zero\n",
    ] {
        assert!(
            !said(declaration).1.contains("did you mean"),
            "{declaration}"
        );
    }
}

/// `Ast::mentions` walks a term shared between two places once. A chain of sixty tuples, each
/// holding the one before it twice, has two to the power of sixty paths over sixty-one nodes: the
/// walk must report the pending sibling at the bottom of the chain once, and must finish.
#[test]
fn mentions_walks_a_shared_term_once() {
    use crate::span::Span;
    let mut ast = Ast::default();
    let sibling = TokIx(7);
    let mut prev = ast.push(Span::new(3, 4), Tm::Head(Head::Sibling(sibling)));
    for k in 0..60 {
        prev = ast.push(Span::new(0, 5 + k), Tm::Tuple(vec![prev, prev]));
    }
    // (this one first: it collects nothing, so a walk that takes every path spins at constant
    // memory and the test is seen to hang, where the next call would exhaust memory)
    assert!(
        ast.mentions(&[prev], &[TokIx(8)]).is_empty(),
        "another name is not mentioned"
    );
    assert_eq!(
        ast.mentions(&[prev], &[sibling]),
        [(Span::new(3, 4), sibling)]
    );
}

/// Each way of asking a table leaves its own mark on the list ([`Asked`]), under the table's module and view, and no other.
#[test]
fn each_way_of_asking_a_table_leaves_its_mark() {
    let table = |module: &str, whole: bool| ModuleExports {
        taken_at: Default::default(),
        block_in: 0,
        takes: Default::default(),
        module: module.into(),
        whole,
        file: FileId(0),
        names: Default::default(),
        modules: Default::default(),
        hidden: Default::default(),
        sealed: Default::default(),
        namespaces: Default::default(),
        beside_a_child: Vec::new(),
        syntax: Vec::new(),
        identity: String::new(),
        reach: Default::default(),
    };
    // what `ask` leaves of the `pub` view of a module `M`. (`None`: nothing at all of `M`.)
    let left_by = |ask: &dyn Fn(&Asked, &ModuleExports)| {
        let (asked, t) = (Asked::default(), table("M", false));
        ask(&asked, &t);
        let mut all = asked.taken();
        assert!(all.keys().all(|module| module == "M"), "{all:?}");
        all.remove("M").map(|[public, whole]| {
            assert_eq!(whole, AskedOfView::default());
            public
        })
    };
    let spelling = |s: &str| AskedOfView {
        spellings: [s.to_string()].into(),
        ..Default::default()
    };
    assert_eq!(left_by(&|a, t| _ = a.named(t, "x")), Some(spelling("x")));
    assert_eq!(
        left_by(&|a, t| _ = a.module_named(t, &Unmarked::of("x"))),
        Some(spelling("x"))
    );
    assert_eq!(
        left_by(&|a, t| _ = a.if_hidden(t, "x")),
        Some(AskedOfView {
            asked_if_left_out: ["x".to_string()].into(),
            ..spelling("x")
        })
    );
    let row = Import::lent(&super::nm("x"), GlobalId(0), None);
    assert_eq!(
        left_by(&|a, t| _ = a.is_namespace(t, &row)),
        Some(spelling("x"))
    );
    let alone = AskedOfView {
        walked: true,
        ..Default::default()
    };
    let walked = AskedOfView {
        went_on: true,
        ..alone.clone()
    };
    assert_eq!(left_by(&|a, t| _ = a.all_of(t)), Some(walked.clone()));
    assert_eq!(left_by(&|a, t| _ = a.has_names(t, false)), Some(alone));
    let dropped = left_by(&|a, t| _ = a.has_syntax(t, "x", true));
    assert_eq!(dropped, Some(walked.clone()));
    let qualifies = AskedOfView {
        qualifies: true,
        ..Default::default()
    };
    assert_eq!(
        left_by(&|a, t| _ = a.behind_a_qualifier(t)),
        Some(qualifies)
    );
    // what is asked for the unfolding help's lists is not written down, and what is asked afterward is
    let for_the_help = |a: &Asked, t: &ModuleExports| {
        a.for_what_only_a_refusal_tells(|| {
            a.named(t, "x");
            a.all_of(t);
        })
    };
    assert_eq!(left_by(&for_the_help), None);
    let then_asked = |a: &Asked, t: &ModuleExports| {
        for_the_help(a, t);
        a.named(t, "y");
    };
    assert_eq!(left_by(&then_asked), Some(spelling("y")));
    // the two views of one module are kept apart
    let asked = Asked::default();
    asked.named(&table("M", false), "x");
    asked.named(&table("M", true), "y");
    assert_eq!(
        asked.taken().remove("M"),
        Some([spelling("x"), spelling("y")])
    );
    // any question put to a table that has syntax counts as going through it
    let asked = Asked::default();
    asked.named(
        &ModuleExports {
            syntax: vec!["⟦◌⟧".into()],
            ..table("P", false)
        },
        "x",
    );
    let [public, _] = asked.taken().remove("P").expect("it was asked");
    assert!(public.walked);
    // the list is empty once it has been taken
    assert!(asked.taken().is_empty());
}

/// Every way of looking at the session's table of globals through [`Looks`] leaves its mark, found or not, and the three doors that are to leave
/// none leave none. A marking that is dropped fails here.
#[test]
fn each_way_of_looking_at_the_table_of_globals_leaves_its_mark() {
    let mut table = GlobalTable::default();
    let mut row = |name: &str, kind: GlobalKind| {
        table.push(GlobalEntry {
            name: name.into(),
            kind,
            site: Site {
                file: FileId(7),
                span: crate::span::Span::new(0, 1),
            },
        })
    };
    let field = |record, index| GlobalKind::Field {
        record,
        index,
        fixity: None,
        public: true,
        opened: None,
    };
    let r = row("R", GlobalKind::Record);
    let (a, b) = (row("a", field(r, 0)), row("b", field(r, 1)));
    let other = row("S", GlobalKind::Record);
    let others = row("a", field(other, 0));
    let t = row("T", GlobalKind::Sort);
    let c = row("c", GlobalKind::Con { sort: t });
    let plain = row("d", GlobalKind::Def);
    // the rows that `look` marks
    let left_by = |look: &dyn Fn(Looks<'_>)| {
        let marks = LookedAt::default();
        look(Looks::new(&table, &marks));
        marks.rows()
    };
    let rows = |rows: &[GlobalId]| rows.to_vec();
    assert_eq!(left_by(&|l| assert_eq!(l.get(c).name, "c")), rows(&[c]));
    assert_eq!(left_by(&|l| assert!(l.row(c).is_some())), rows(&[c]));
    assert_eq!(left_by(&|l| assert!(l.whole_row(c).is_some())), rows(&[c]));
    // (what is no row leaves nothing: there is nothing that a read could be of)
    let none = GlobalId(1000);
    assert_eq!(left_by(&|l| assert!(l.row(none).is_none())), rows(&[]));
    assert_eq!(
        left_by(&|l| assert!(l.whole_row(none).is_none())),
        rows(&[])
    );
    // a question about what lies inside an item marks what it finds, or else the item
    assert_eq!(
        left_by(&|l| assert_eq!(l.field_of(r, "b"), Some(b))),
        rows(&[b])
    );
    assert_eq!(
        left_by(&|l| assert_eq!(l.field_of(r, "z"), None)),
        rows(&[r])
    );
    assert_eq!(
        left_by(&|l| assert_eq!(l.field_of(other, "a"), Some(others))),
        rows(&[others])
    );
    assert_eq!(
        left_by(&|l| assert_eq!(l.fields_of(r), [a, b])),
        rows(&[r, a, b])
    );
    assert_eq!(
        left_by(&|l| assert_eq!(l.con_of(t, "c"), Some(c))),
        rows(&[c])
    );
    assert_eq!(left_by(&|l| assert_eq!(l.con_of(t, "z"), None)), rows(&[t]));
    // (an id that is no row has nothing inside it, and leaves nothing)
    assert_eq!(
        left_by(&|l| assert_eq!(l.field_of(none, "a"), None)),
        rows(&[])
    );
    assert_eq!(left_by(&|l| assert_eq!(l.fields_of(none), [])), rows(&[]));
    assert_eq!(
        left_by(&|l| assert_eq!(l.con_of(none, "c"), None)),
        rows(&[])
    );
    assert_eq!(left_by(&|l| assert!(!l.is_namespace(none))), rows(&[]));
    for (g, is_one) in [(r, true), (t, true), (plain, false)] {
        assert_eq!(
            left_by(&|l| assert_eq!(l.is_namespace(g), is_one)),
            rows(&[g])
        );
    }
    // the three doors that leave no mark
    assert_eq!(left_by(&|l| assert_eq!(l.file_of(c), FileId(7))), rows(&[]));
    let said = |l: Looks<'_>| {
        let said = l.as_its_table_says();
        assert_eq!((said.name(c), said.data_type_of(c)), ("c", Some(t)));
        assert_eq!(said.data_type_of(plain), None);
        assert!(said.has_members(t) && !said.has_members(plain));
    };
    assert_eq!(left_by(&said), rows(&[]));
    assert_eq!(
        left_by(&|l| _ = l.for_words_and_the_editor().get(c)),
        rows(&[])
    );
    // marks come out in the order of the ids, whatever the order of the looks, and each once
    let twice = |l: Looks<'_>| {
        for g in [plain, r, c, r] {
            l.get(g);
        }
    };
    assert_eq!(left_by(&twice), rows(&[r, c, plain]));
    // looks for what may be printed count once something is, also in a list that took them in; and they stand in for no other look
    let (marks, above) = (LookedAt::default(), LookedAt::default());
    let looks = Looks::new(&table, &marks);
    marks.for_what_is_printed(|| looks.again(r, &[a, b]));
    marks.for_what_is_printed(|| looks.again(t, &[c]));
    assert_eq!(marks.rows(), []);
    looks.again(t, &[c]);
    assert_eq!(marks.rows(), [t, c]);
    above.absorb(&marks);
    above.something_is_printed();
    assert_eq!(above.rows(), [r, a, b, t, c]);
    // (an id past the first word of bits)
    let mut long = GlobalTable::default();
    for k in 0..130 {
        long.push(GlobalEntry {
            name: format!("x{k}"),
            kind: GlobalKind::Def,
            site: Site {
                file: FileId(7),
                span: crate::span::Span::new(0, 1),
            },
        });
    }
    let marks = LookedAt::default();
    for k in [129, 0, 64, 63] {
        Looks::new(&long, &marks).get(GlobalId(k));
    }
    assert_eq!(marks.rows(), [0, 63, 64, 129].map(GlobalId));
    // one list takes in another's
    let more = LookedAt::default();
    Looks::new(&long, &more).get(GlobalId(5));
    marks.absorb(&more);
    assert_eq!(marks.rows(), [0, 5, 63, 64, 129].map(GlobalId));
}

/// What a plug-in asks the scope checker of a row ([`crate::plugin::Scope::global`]) is marked.
#[test]
fn what_a_plugin_asks_of_a_row_is_marked() {
    let (toks, cst) = parse_file("", antt_terms::StackBudget::UNLIMITED).expect("parses");
    let mut globals = GlobalTable::default();
    let row = globals.push(GlobalEntry {
        name: "d".into(),
        kind: GlobalKind::Def,
        site: Site {
            file: FileId(7),
            span: crate::span::Span::new(0, 1),
        },
    });
    let stack = antt_terms::StackBudget::UNLIMITED;
    let s = Scoper::new("", &toks, &cst, FileId(0), &mut globals, stack);
    assert_eq!(s.looked_at().rows(), []);
    assert!(s.syntax_global(GlobalId(1000)).is_none());
    assert_eq!(s.looked_at().rows(), []);
    assert_eq!(s.syntax_global(row).map(|e| e.name.as_str()), Some("d"));
    assert_eq!(s.looked_at().rows(), [row]);
}

/// After each of many `enter` calls, [`NamedTables`]'s lookup by module answers as a walk of the whole map does. The names
/// are few enough that they recur, for the same module and for another.
#[test]
fn what_named_tables_keep_is_what_a_walk_of_the_map_finds() {
    let table = |module: &str| {
        std::sync::Arc::new(ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: module.into(),
            whole: false,
            file: FileId(0),
            names: Default::default(),
            modules: Default::default(),
            hidden: Default::default(),
            sealed: Default::default(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        })
    };
    let mut state = 1u32;
    let mut below = |n: u32| {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (state >> 16) % n
    };
    let segments = ["a", "b", "ab"];
    let name = |below: &mut dyn FnMut(u32) -> u32| {
        let n = 1 + below(3);
        let parts: Vec<&str> = (0..n).map(|_| segments[below(3) as usize]).collect();
        parts.join(".")
    };
    let modules = ["M0", "M1", "M2", "M3", "M4", "M5"];
    let mut named = NamedTables::default();
    let (mut again, mut moved) = (0, 0);
    for _ in 0..2_000 {
        let (key, module) = (name(&mut below), modules[below(6) as usize]);
        let key = Unmarked::of(&key);
        match named.get(&key) {
            Some(was) if was.module == module => again += 1,
            Some(_) => moved += 1,
            None => {}
        }
        named.enter(&key, table(module));
        for module in modules {
            let walked = named.sorted().find(|(_, e)| e.module == module);
            let kept = named.of_module(module);
            assert_eq!(
                kept.map(|(k, e)| (k, e.module.as_str())),
                walked.map(|(k, e)| (k, e.module.as_str())),
                "{module}"
            );
        }
    }
    assert!(again > 0 && moved > 0, "again={again} moved={moved}");
}
