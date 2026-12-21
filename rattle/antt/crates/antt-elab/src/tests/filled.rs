// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The incremental oracle's edits, made under a plug-in that FILLS the fixture's modules.
//!
//! `tests/edits.rs` makes those edits under a host that drives an entry, and holds a check from the groups' records to one from none. It
//! says what it leaves out: a built module's CHECKED FILE. That is held here. A plug-in serves the modules of the oracle's `incr`
//! fixture as built modules ([`crate::plugin::BuiltModule`]): its `fill` has antt's own scope checker read the module's text, and builds
//! each group that the surface builder can express again through it, at tickets. The tree is checked by [`check_modules`].
//!
//! For each edit the tree is checked COLD, over an empty cache folder, and WARM, over a copy of the folder as it was before the edit. The
//! two must agree in each module's verdict, what stopped it, the reports of what is not admitted, the handles of its tickets, the
//! kernel's items, and the bytes of the checked files that they leave. One difference is allowed: the warm folder may keep the old
//! file of a module that the edit broke. Then come:
//! - a run whose caller wants nothing of the session, which leaves unopened what it can: other code judges those files;
//! - a run over what the warm run left, which must take every file that can be taken;
//! - a run with the edit undone, which must take the old files again;
//! - a run over the warm run's record packs alone, with the checked files removed.
//!
//! With no edit every file is taken. No warm run fills a module only to write the file that was there. No run may meet a fault of antt's
//! own. Eight controls plant a fault each and see it found ([`Plant`]).
//!
//! **The plug-in asks for its imports' tables in two ways.** In the one it takes the table of every stated import
//! ([`Filling::imports`]). In the other it takes a table only of a module that the text cites ([`Filling::import`]), does not read the `use`
//! lines of which the text uses nothing, and states, beside the imports that its lines name, what it reaches through them
//! ([`ONLY_WHERE_CITED`]). Of an import for which a module has only such a line, no hash of the table then stands in the module's file:
//! of that import the file is held to what antt itself read for the line. One module is given such lines with plain names, as data, so
//! that reads by name are all that its file is held to ([`BY_A_PLAIN_NAME`]).
//!
//! **The gate runs a sample:** of each kind of edit the first, and every twentieth after it, in both ways; and every edit of a module that
//! another holds by a `use` line alone. No gate runs the whole set. It is for a run by hand after a change to the cache, the loader or
//! what a checked file holds: `cargo test -p antt-elab --lib -- --ignored tests::filled`. (Three of its four tests took 11 minutes together
//! on a quiet box, and 24 on a busy one.) That command also runs the two samples that a landing's gate leaves out.
//!
//! # What it does not hold
//! - **The edited module's own file.** A built module's text is here the module's whole source, so that file always falls to the hash of
//!   the text. What is judged by its reads is the files of the modules that IMPORT the edited one.
//! - **A plug-in's own reads by name.** What this plug-in itself takes of an import is the whole table, to hand it to the scope checker. A
//!   plug-in that asks by name ([`Filling::named`]) has its files held to the rows that it read, which is finer, and where a look that
//!   goes unrecorded would be a stale yes. Only `tests/plugin_looks.rs` holds that. (The reads by name that are
//!   held here are antt's own, for a `use` line.)
//! - A change of [`crate::plugin::PluginModule::identity`] with no change of the text; a plug-in's syntax and tactics. `tests/identity.rs` holds
//!   those over a small tree of its own. No edit is made there, and none of the three is met here.
//! - No control spoils a pack as it is written out. The one for the packs puts old ones in their place.
//! - The three modules that name a module by a whole path alone ([`BY_PATH_ALONE`]); a project file; any tree but the fixture.

use super::build::AtTickets;
use crate::ast::GlobalId;
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
};
use crate::scope::{
    Admit, FileId, GlobalKind, GlobalTable, ScopeError, Scoped, ScopedKind, Scoper, Toks,
};
use crate::session::entry::{Built, ImportLine, UseLine};
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
};
use crate::span::Span;
use crate::token::TokIx;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

/// The fixture's library.
const ROOT: &str = "incr";

/// A module of the tree as the plug-in serves it.
#[derive(Clone)]
struct Served {
    text: String,
    /// what is stated of it as data, if the plug-in fills it; `None`: it is served as a text
    built: Option<(Vec<ImportLine>, Vec<UseLine>)>,
    /// what its `mod` lines say
    children: Vec<Child>,
    /// The lines of the text on which a `use` line stands of which the text uses nothing, as ranges of bytes; and the stated imports, as
    /// written, that the text cites: some line that begins with one brings a name that is used ([`ONLY_WHERE_CITED`]).
    idle: Vec<std::ops::Range<usize>>,
    cited: Vec<String>,
}

/// Serves the modules of a tree. It fills a module by having antt's own scope checker read the module's text, and building each
/// group that the surface builder can express again through it, placed as `how` says.
struct Fills {
    modules: BTreeMap<String, Served>,
    how: AtTickets,
    /// the handle under which it asks for its first ticket
    first_handle: u32,
    /// [`ONLY_WHERE_CITED`]
    only_where_cited: bool,
    /// whether it states a mark for each module that it fills
    marks: bool,
    stands_below: bool,
}

/// antt's scope checker as the front end of a filling: `tests/entry.rs`'s `Driver`, over a [`Filling`].
struct Filler<'a, 'e, 't, 's> {
    m: &'a mut Filling<'e, 't>,
    /// The text's tokens as a table, twice: under the brand that `tests/build.rs` builds by, and under the filling's. The two are
    /// asked for the same tickets in the same order.
    names: &'a NameTable<'s, 'static>,
    lent: &'a NameTable<'s, 't>,
    builder: crate::build::Builder<'static>,
    blocks: super::build::Blocks,
    fields_opened: Option<crate::scope::FieldsOpened>,
}

impl Admit for Filler<'_, '_, '_, '_> {
    fn admit(
        &mut self,
        tk: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // (a token that the scope checker has made since is copied into both tables, and gets the same number there)
        for own in [self.names.toks().tokens(), self.lent.toks().tokens()] {
            own.grow_as(tk.tokens());
        }
        // (a host can declare a name again: `f-again` goes in as `f`)
        let mut renamed = group.clone();
        let mut again = None;
        if let ScopedKind::Function { name, .. } = &mut renamed.kind
            && let Some(first) = tk.text(*name).strip_suffix("-again")
        {
            let first = (0..name.0).map(TokIx).find(|t| tk.text(*t) == first);
            again = Some((*name, first.expect("it is declared above")));
            *name = again.expect("just set").1;
        }
        let group = &renamed;
        let built: Built<'static> = match super::build::expressible(group) {
            false => Built::from_scoper(group.clone(), self.m.entry().identity()),
            true => {
                super::build::rebuild(&mut self.builder, &mut self.blocks, self.names, group, None)
                    .unwrap_or_else(|m| panic!("the builder refused a group: {m}"))
            }
        };
        let built = match MENTIONS_AND_DROPS.get() {
            None => built,
            Some((module, name)) => {
                let found = self.m.named(module, &super::nm(name));
                let dropped = found.first().expect("the import has the name").global;
                let mut group = built.scoped().clone();
                let at = group.ast.span(crate::ast::TmRef(0));
                let head = crate::ast::Tm::Head(crate::ast::Head::global(dropped));
                group.ast.push(at, head);
                Built::from_builder(group, Some(self.m.entry().identity().clone()))
            }
        };
        let built = built.of_any_table();
        let out = match (&group.kind, AHEAD.get()) {
            (ScopedKind::Function { .. }, but @ 1..) if !group.ast.len().is_multiple_of(but) => {
                self.m.submit_ahead(self.lent, &built)
            }
            _ => {
                let out = self.m.submit(self.lent, &built);
                self.fields_opened = out.fields_opened;
                crate::session::entry::Minted {
                    minted: out.minted,
                    generated: out.generated,
                    refused: out.refused,
                }
            }
        };
        assert!(out.refused.is_none(), "{:?}", out.refused);
        *globals = self.m.entry().scope_table().clone();
        let generated = out.generated.into_iter().map(|(n, g)| (n.tok(), g));
        let written = |tok| again.filter(|it| it.1 == tok).map_or(tok, |it| it.0);
        Ok((out.minted.into_iter().map(|(n, g)| (written(n.tok()), g)))
            .chain(generated)
            .collect())
    }

    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
        self.fields_opened.take()
    }

    fn unscoped(
        &mut self,
        _tk: Toks<'_>,
        globals: &mut GlobalTable,
        _file: FileId,
        _group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        use crate::session::entry::{Declared, DeclaredKind};
        let declared: Vec<Declared<'_>> = (names.iter())
            .map(|(t, kind, _)| Declared {
                name: self.lent.of_token(*t),
                kind: match kind {
                    GlobalKind::Sort => DeclaredKind::Sort,
                    GlobalKind::Record => DeclaredKind::Record,
                    GlobalKind::Con { .. } => DeclaredKind::Con,
                    _ => DeclaredKind::Def,
                },
                private: false,
                fixity: None,
            })
            .collect();
        let out = self.m.submit_refused(self.lent, &declared, err.clone());
        *globals = self.m.entry().scope_table().clone();
        out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
    }
}

impl Plugin for Fills {
    fn mark(&self, name: &str) -> Option<String> {
        let served = (self.modules.get(name)).filter(|m| self.marks && m.built.is_some())?;
        Some(crate::artifact::sha256(served.text.as_bytes()))
    }
    fn stands_below(&self) -> bool {
        self.stands_below
    }
    fn root(&self) -> &str {
        ROOT
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        Some(self.modules.get(name)?.children.clone())
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let served = self.modules.get(name).ok_or(format!("no module {name}"))?;
        let written = |at: Span| crate::plugin::StatedAt::Written {
            stretch: 0,
            bytes: at.start..at.end,
        };
        Ok(PluginModule {
            built: served.built.clone().map(|(imports, uses)| BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    served.text.clone(),
                    crate::span::Handle(0),
                )],
                // (each line stands where the text has it)
                imports: (imports.into_iter())
                    .map(|line| crate::plugin::BuiltImport {
                        module: line.module,
                        at: written(line.at),
                    })
                    .collect(),
                uses: (uses.into_iter())
                    .map(|line| crate::plugin::BuiltUse {
                        applied: Default::default(),
                        path: line.path,
                        rename: line.rename,
                        public: line.public,
                        unfoldable: line.unfoldable,
                        at: written(line.at),
                        form: line.form,
                    })
                    .collect(),
                ..BuiltModule::default()
            }),
            syntax: Vec::new(),
            identity: self.mark(name).unwrap_or_default(),
            keeps_its_imports: false,
        })
    }
    fn build<'t>(
        &self,
        at: &Bracket<'_>,
        _: &mut Scope<'_, '_, 't>,
    ) -> Result<crate::build::Node, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "no syntax"))
    }
    fn fill<'t>(
        &self,
        module: &str,
        mut m: Filling<'_, 't>,
        _: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        // (Where it takes a table only of a module that it cites, it does not read the `use` lines of which the text uses nothing: they
        // are blanked, so that every place stays where it is. antt has them all the same, as data: [`BuiltModule::uses`].)
        let served = &self.modules[module];
        if let Some(file) = REMOVES_AT_A_FILL.take() {
            std::fs::remove_file(file).expect("it is there");
        }
        let mut blanked = m.written(0).to_string();
        for line in served.idle.iter().filter(|_| self.only_where_cited) {
            blanked.replace_range(line.clone(), &" ".repeat(line.len()));
        }
        let src = &*blanked;
        let raw = crate::token::lex(src).expect("it lexed when it was served");
        let toks = crate::layout::layout(src, raw).expect("and was laid out");
        let cst = crate::parse::parse(src, &toks, m.stack()).expect("and parsed");
        let mut names: NameTable<'_, 'static> = NameTable::from_toks(Toks::new(src, &toks));
        let mut lent: NameTable<'_, 't> = NameTable::from_toks(Toks::new(src, &toks));
        lent.gives_back_to(&Default::default());
        // (tickets enough for every place of the text, the least last)
        let most = 8 * toks.toks.len() as u32 + 8;
        let mut free: Vec<Span> = (0..most)
            .map(|k| {
                let (a, b) = (
                    names.place(crate::span::Handle(self.first_handle + k)),
                    lent.place(crate::span::Handle(self.first_handle + k)),
                );
                assert_eq!(a, b);
                a
            })
            .collect();
        free.reverse();
        let one = free.pop().expect("there are eight");
        super::build::TICKETS.set(Some(super::build::Pool {
            how: self.how,
            free,
            one,
            given: Default::default(),
            kept: 0,
            in_a_block: false,
            moved: 0,
        }));
        let prelude = std::sync::Arc::new(m.prelude().clone());
        let tables: Vec<_> = match self.only_where_cited {
            false => (m.imports().iter())
                .map(|(line, found)| (line.module.clone(), found.clone()))
                .collect(),
            true => (served.cited.iter())
                .map(|module| (module.clone(), m.import(module).expect("stated").clone()))
                .collect(),
        };
        let available: crate::scope::Available = (tables.into_iter())
            .chain([(
                crate::session::PRIM_MODULE_NAME.to_string(),
                Ok(std::sync::Arc::clone(&prelude)),
            )])
            .collect();
        let mut table = m.entry().scope_table().clone();
        let builder = crate::build::Builder::nth(m.stack(), 0, m.entry().identity().clone());
        let mut filler = Filler {
            m: &mut m,
            names: &names,
            lent: &lent,
            builder,
            blocks: Default::default(),
            fields_opened: None,
        };
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let mut scoper = Scoper::new(src, &toks, &cst, FileId(0), &mut table, unlimited)
            .with_modules(std::sync::Arc::new(available))
            .named(module);
        for i in &prelude.names {
            scoper.import(i.clone());
        }
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        let read = scoper.file(&cst.file, &mut filler);
        super::build::TICKETS.take();
        let (is_asked, seen) = (crate::session::ahead::HELPERS.get().is_some(), &m);
        let rows = || {
            (0..)
                .map(GlobalId)
                .take_while(|g| is_asked && m.global(*g).is_some())
        };
        let asks = |g: GlobalId| std::panic::AssertUnwindSafe(move || seen.is_admitted(g));
        let untold = rows().filter(|g| std::panic::catch_unwind(asks(*g)).is_err());
        ASKED_TOO_EARLY.set(ASKED_TOO_EARLY.get() + untold.count());
        m.settle(&lent);
        // By hand, as a host declares: nothing of it stands in the text.
        if BY_HAND_IN.get() == Some(module) {
            use crate::build::Lhs;
            let rows: Vec<(crate::ast::GlobalId, String)> = (0..1 << 16)
                .chain(
                    (0..16u32)
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                )
                .map(crate::ast::GlobalId)
                .filter_map(|g| Some((g, m.global(g)?.name.to_string())))
                .collect();
            let id = |n: &str| rows.iter().rfind(|(_, row)| row == n).expect(n).0;
            let (n_id, hole) = (id("N"), id("hN"));
            let t1 = lent.place(crate::span::Handle(self.first_handle + most + 1));
            let t2 = lent.place(crate::span::Handle(self.first_handle + most + 2));
            let t3 = lent.place(crate::span::Handle(self.first_handle + most + 3));
            let t4 = lent.place(crate::span::Handle(self.first_handle + most + 4));
            // a helper by a generated name, at a ticket
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t1);
            let body = g.global(hole, t1);
            g.clause(Lhs::Alias, body, Vec::new(), t1);
            let helper = lent
                .generated(&super::nm("h"), "this test", t1)
                .expect("generated");
            let built = g.function(helper, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let helper = out.generated[0].1;
            // the hint itself as a given name beside it, which rests on no hole
            let t0 = lent.place(crate::span::Handle(self.first_handle + most + 11));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t0);
            let body = g.global(id("idle"), t0);
            g.clause(Lhs::Alias, body, Vec::new(), t0);
            let beside = lent.given(&super::nm("h"), "this test", t0).expect("given");
            let built = g.function(beside, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a plain name over it, given, at a ticket
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t2);
            let body = g.global(helper, t2);
            g.clause(Lhs::Alias, body, Vec::new(), t2);
            let top = lent
                .given(&super::nm("top"), "this test", t2)
                .expect("given");
            let built = g.function(top, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a given name at a range of no width, in the text
            let z = Span::new(3, 3);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, z);
            let body = g.global(hole, z);
            g.clause(Lhs::Alias, body, Vec::new(), z);
            let gz = lent.given(&super::nm("gz"), "this test", z).expect("given");
            let built = g.function(gz, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a generated name at a range with a width
            let w = Span::new(0, 3);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, w);
            let body = g.global(hole, w);
            g.clause(Lhs::Alias, body, Vec::new(), w);
            let gw = lent
                .generated(&super::nm("gw"), "this test", w)
                .expect("generated");
            let built = g.function(gw, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // a second helper, at a ticket, whose row rests on a hole of the module's own: a hole in a generated declaration
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t3);
            let body = g.hole(None, None, t4);
            g.clause(Lhs::Alias, body, Vec::new(), t3);
            let gh = lent
                .generated(&super::nm("gh"), "this test", t3)
                .expect("generated");
            let built = g.function(gh, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // two declarations at one ticket: what rests on a hole, then what has one
            let t5 = lent.place(crate::span::Handle(self.first_handle + most + 5));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t5);
            let body = g.global(hole, t5);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            let s1 = lent
                .given(&super::nm("s1"), "this test", t5)
                .expect("given");
            let built = g.function(s1, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, t5);
            let body = g.hole(None, None, t5);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            let s2 = lent
                .given(&super::nm("s2"), "this test", t5)
                .expect("given");
            let built = g.function(s2, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // The other way round: what is the given name's own stands behind the generated name too. A given function on no hole whose `where` function, which it does
            // not call, rests on one; beside it a generated function of that hint on none.
            let [u1, u2, u3, u4, u5] = [12, 13, 14, 15, 16]
                .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
            let mut w = m.builder().group(&[], &[]);
            let ty = w.global(n_id, u2);
            let body = w.global(hole, u2);
            w.clause(Lhs::Alias, body, Vec::new(), u2);
            let g2 = lent
                .given(&super::nm("g2"), "this test", u2)
                .expect("given");
            let uncalled = w.where_function(g2, ty).expect("where");
            let mut g = m.builder().group(&[], &[]);
            let ty = g.global(n_id, u1);
            let body = g.global(id("idle"), u1);
            g.clause(Lhs::Alias, body, vec![uncalled], u1);
            let name = lent
                .given(&super::nm("h2"), "this test", u1)
                .expect("given");
            let built = g.function(name, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            // And a given abstract function on a hole; beside it a generated one on none.
            let mut g = m.builder().group(&[], &[]);
            g.set_abstract();
            let ty = g.global(n_id, u4);
            let body = g.global(hole, u4);
            g.clause(Lhs::Alias, body, Vec::new(), u4);
            let name = lent
                .given(&super::nm("h3"), "this test", u4)
                .expect("given");
            let built = g.function(name, ty).expect("built");
            let out = m.submit(&lent, &built);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            for (hint, at) in [("h2", u3), ("h3", u5)] {
                let mut g = m.builder().group(&[], &[]);
                let ty = g.global(n_id, at);
                let body = g.global(id("idle"), at);
                g.clause(Lhs::Alias, body, Vec::new(), at);
                let name = lent
                    .generated(&super::nm(hint), "this test", at)
                    .expect("generated");
                let built = g.function(name, ty).expect("built");
                let out = m.submit(&lent, &built);
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
            // a data type, each name at a ticket of its own
            {
                let [a, b, c] = [6, 7, 8]
                    .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
                let mut g = m.builder().group(&[], &[]);
                let wd = lent.given(&super::nm("Wd"), "this test", a).expect("given");
                let wc = lent.given(&super::nm("wc"), "this test", b).expect("given");
                let dom = g.global(id("hT"), c);
                let cod = g.sibling(wd, c);
                let arrow = g.pi(
                    vec![crate::build::Bind::Domain {
                        kind: crate::ast::BinderKind::Explicit,
                        ty: dom,
                        marker: c,
                    }],
                    cod,
                    c,
                );
                g.constructor_decl(&[wc], arrow);
                let t0 = g.universe(crate::build::Level::num(0), a);
                let built = g.data(wd, Vec::new(), t0).expect("built");
                let out = m.submit(&lent, &built);
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
        }
        (read.map(|_| ())).map_err(|e| Refusal::new(e.span, e.message.finding()))
    }
}

/// The texts of the tree that the plug-in does not fill. A path begins with the library's name. A root of the session may be plain, as a project's resolver has it
/// ([`crate::session::Modules::resolve`]).
struct OfTheLibrary(MemoryModules);

impl crate::session::Modules for OfTheLibrary {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
        crate::project::check_module_name(import)?;
        let whole = import == ROOT || import.starts_with(&format!("{ROOT}."));
        match whole || crate::session::is_builtin_module(import) {
            true => Ok(import.to_string()),
            false if from.is_none() => Ok(format!("{ROOT}.{import}")),
            false => Err(format!(
                "not found: `{import}` begins with no library's name"
            )),
        }
    }
    fn names_are_fixed(&self) -> bool {
        true
    }
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
        self.0.read(name)
    }
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
        self.0.children_given(name)
    }
}

/// The whole name of the module at `path` of the fixture.
fn name_of(path: &Path) -> String {
    let src = super::edits::fixture().join("src");
    let below = path
        .strip_prefix(src)
        .expect("under src")
        .with_extension("");
    let below: Vec<_> = below.iter().map(|p| p.to_str().expect("a name")).collect();
    match below[..] {
        ["Lib"] => ROOT.to_string(),
        _ => format!("{ROOT}.{}", below.join(".")),
    }
}

/// The module `name`, whose file in the fixture is `path`, with the text `text`, as the plug-in is to serve it. A text that does not
/// parse is served as a text: a host builds nothing from such a one.
fn served(
    name: &str,
    path: &Path,
    text: String,
    as_text: bool,
    stack: antt_terms::StackBudget,
) -> Served {
    let parsed = (crate::token::lex(&text).ok())
        .and_then(|raw| crate::layout::layout(&text, raw).ok())
        .and_then(|toks| Some((crate::parse::parse(&text, &toks, stack).ok()?, toks)));
    let Some((cst, toks)) = parsed else {
        let (built, children) = (None, Vec::new());
        return Served {
            text,
            built,
            children,
            idle: Vec::new(),
            cited: Vec::new(),
        };
    };
    let word = |t: TokIx| toks.text(&text, t).to_string();
    let children = (cst.mods().into_iter())
        .map(|(name, public)| Child {
            name: word(name),
            public,
        })
        .collect();
    let built = (!as_text).then(|| {
        let (_, mut modules) =
            crate::session::resolver_for(path, stack).expect("a module of the tree");
        let named =
            crate::session::named_by_the_use_lines(&text, &toks, &cst, name, &mut *modules, stack);
        let mut imports: Vec<ImportLine> = (named.into_iter())
            .map(|line| ImportLine {
                module: line.written,
                at: line.at,
            })
            .filter(|l| l.module != crate::session::PRIM_MODULE_NAME)
            .collect();
        let mut uses: Vec<UseLine> = (cst.uses().iter())
            .map(|leaf| UseLine {
                applied: Default::default(),
                path: leaf.whole(&text, &toks),
                rename: leaf.alias.map(|alias| super::nm(&word(alias))),
                public: leaf.public,
                unfoldable: leaf.unfoldable,
                at: toks.span(leaf.path),
                form: None,
            })
            .collect();
        // ([`BY_A_PLAIN_NAME`]: lines that stand in no text)
        let (holder, held, names) = BY_A_PLAIN_NAME;
        if name == holder {
            let at = Span::new(0, 1);
            imports.push(ImportLine {
                module: held.to_string(),
                at,
            });
            uses.extend(names.map(|brought| UseLine {
                applied: Default::default(),
                path: format!("{held}.{brought}"),
                rename: Some(super::nm(&format!("Idle{brought}"))),
                public: false,
                unfoldable: false,
                at,
                form: None,
            }));
        }
        (imports, uses)
    });
    // What the text uses of its `use` lines, by its words alone. A leaf is used if, on a line with no leaf, some token is the name that the
    // leaf brings, or a part of it if it is an operator's, or begins with the name and a dot. (Should this take a used leaf for an unused
    // one, a name of the text is not in scope, and the check with no edit fails.)
    let line_of = |at: usize| {
        let from = text[..at].rfind('\n').map_or(0, |n| n + 1);
        from..text[at..].find('\n').map_or(text.len(), |n| at + n)
    };
    let leaves = cst.uses();
    let on_a_use_line = |at: usize| {
        (leaves.iter()).any(|leaf| line_of(toks.span(leaf.path).start as usize).contains(&at))
    };
    let words: Vec<&str> = (0..toks.toks.len() as u32)
        .map(TokIx)
        .filter(|t| !on_a_use_line(toks.span(*t).start as usize))
        .map(|t| toks.text(&text, t))
        .collect();
    let used = |leaf: &crate::cst::UseLeaf| {
        let brought = word(leaf.alias.unwrap_or(leaf.path));
        let brought = brought.rsplit('.').next().unwrap_or_default().to_string();
        let parts: Vec<&str> = brought
            .split(antt_text::atoms::HOLE)
            .filter(|p| !p.is_empty())
            .collect();
        let behind = format!("{brought}.");
        (words.iter()).any(|w| *w == brought || parts.contains(w) || w.starts_with(&behind))
    };
    let mut idle: Vec<std::ops::Range<usize>> = (leaves.iter())
        .map(|leaf| line_of(toks.span(leaf.path).start as usize))
        .collect();
    idle.dedup();
    idle.retain(|line| {
        let here =
            |leaf: &&crate::cst::UseLeaf| line.contains(&(toks.span(leaf.path).start as usize));
        !leaves.iter().filter(here).any(used)
    });
    let stated = built
        .iter()
        .flat_map(|(imports, _): &(Vec<ImportLine>, _)| imports);
    let cited = (stated.map(|line| line.module.clone()))
        .filter(|module| {
            let begins = |leaf: &&crate::cst::UseLeaf| {
                let whole = leaf.whole(&text, &toks);
                whole == *module || whole.starts_with(&format!("{module}."))
            };
            leaves.iter().filter(begins).any(used)
        })
        .collect();
    Served {
        text,
        built,
        children,
        idle,
        cited,
    }
}

/// A module of the fixture that is given, as data, `use` lines for another, of which it uses nothing: the module, the other as a line
/// writes it, and the names that the lines bring. Neither has an import in its text. The names are plain ones, of no member, so all that
/// antt reads for the lines is what the other's table says of a spelling. Where the plug-in takes a table only of what it cites, the
/// module's file is held, as to the other, to those reads, and to the other's having a file. [`a_share_of_the_edits`] reads the file to
/// see that. (The fixture's own idle line that matters names a member, for which antt reads a row too.)
const BY_A_PLAIN_NAME: (&str, &str, [&str; 2]) = ("incr.DerivA", "incr.Twins", ["L", "R"]);

/// `modules`, where each module that is filled states, beside the imports that its `use` lines name, the modules that it reaches through
/// them. It cites none of those, and has no line for them. (Only children of the library's root: whether a module further down may be
/// named hangs on the `pub` of `mod` lines.)
fn stating_all_that_they_reach(modules: &BTreeMap<String, Served>) -> BTreeMap<String, Served> {
    let stated = |name: &str| -> Vec<String> {
        let built = modules.get(name).and_then(|m| m.built.as_ref());
        built.map_or(Vec::new(), |(imports, _)| {
            imports.iter().map(|l| l.module.clone()).collect()
        })
    };
    let mut out = modules.clone();
    for (name, m) in &mut out {
        let Some((imports, _)) = &mut m.built else {
            continue;
        };
        let (mut reached, mut to_do) = (Vec::<String>::new(), stated(name));
        while let Some(written) = to_do.pop() {
            if !reached.contains(&written) {
                to_do.extend(stated(&written));
                reached.push(written);
            }
        }
        reached.sort();
        for module in reached {
            let below_the_root = module.strip_prefix(ROOT).and_then(|m| m.strip_prefix('.'));
            let top =
                below_the_root.is_some_and(|m| !m.contains('.')) && modules.contains_key(&module);
            if top && !imports.iter().any(|l| l.module == module) {
                let at = Span::new(0, 1);
                imports.push(ImportLine { module, at });
            }
        }
    }
    out
}

fn check(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    cache: Option<&Path>,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
) -> LibraryChecked {
    let (mut resolve, roots, opts) = session_over(modules, how, cache, session_wanted, stack);
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
}

/// A check of each third module, over `below`, from which the others' files are taken. `stand`: [`Plugin::stands_below`].
fn check_a_third(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    (cache, below): (&Path, &Path),
    stand: bool,
    stack: antt_terms::StackBudget,
) -> LibraryChecked {
    STANDS_BELOW.set(stand);
    let (mut resolve, all, mut opts) = session_over(modules, how, Some(cache), false, stack);
    STANDS_BELOW.set(false);
    let roots: Vec<String> = all.iter().step_by(3).cloned().collect();
    opts.cache_below = vec![crate::session::Below {
        dir: below.to_path_buf(),
        modules: all.into_iter().filter(|m| !roots.contains(m)).collect(),
        under: Vec::new(),
        archive: None,
    }];
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
}

/// What a session over the tree `modules` is opened on: the resolver with the plug-in, every module but the library's root, and the options.
fn session_over(
    modules: &BTreeMap<String, Served>,
    how: AtTickets,
    cache: Option<&Path>,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
) -> (WithPlugins<'static>, Vec<String>, CheckOptions) {
    let mut modules = match ONLY_WHERE_CITED.get() {
        true => stating_all_that_they_reach(modules),
        false => modules.clone(),
    };
    // (only antt's read for the line holds this one to the field that it names)
    let others = (modules.iter_mut()).filter(|(name, _)| *name != "incr.HeaderNames");
    for (_, uses) in others.filter_map(|(_, m)| m.built.as_mut()) {
        uses.retain(|line| line.public || !ONLY_PUB_LINES.get());
    }
    let modules = &modules;
    let texts = (modules.iter().filter(|(_, s)| s.built.is_none()))
        .map(|(name, s)| (name.clone(), s.text.clone()));
    let inner = Box::new(OfTheLibrary(MemoryModules(texts.collect())));
    let fills = Fills {
        modules: modules.clone(),
        how,
        first_handle: FIRST_HANDLE.get(),
        only_where_cited: ONLY_WHERE_CITED.get(),
        marks: ONLY_PUB_LINES.get(),
        stands_below: STANDS_BELOW.get(),
    };
    let plugins = Plugins::new(vec![Arc::new(fills) as Arc<dyn Plugin>]).expect("one");
    let resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    let roots: Vec<String> = modules.keys().filter(|n| *n != ROOT).cloned().collect();
    let opts = CheckOptions {
        cache: cache.map(|dir| Cache {
            dir: dir.to_path_buf(),
            threads: 0,
        }),
        session_wanted,
        ..CheckOptions::on(stack)
    };
    (resolve, roots, opts)
}

/// The modules of the fixture that name a module by a whole path alone, with no `use` line for it. A built module states its imports
/// before it is filled, and this plug-in reads them off the `use` lines. (As texts they fare no better here: the resolver of these
/// tests holds its texts in memory, and finds no module for a path in a term.) They are left out, and so are the edits of their files.
const BY_PATH_ALONE: [&str; 3] = [
    "incr.NamesByPath",
    "incr.PathsNamed",
    "incr.PathsNamedBeside",
];

const STANDS: crate::session::CheckedFile =
    crate::session::CheckedFile::Held(crate::artifact::Validity::StandsAsJudged);

/// What a run says, as far as a run that takes a module from its checked file says the same as one that fills it.
pub(super) fn said(c: &LibraryChecked) -> Vec<String> {
    (c.modules.iter())
        .map(|m| {
            let of = |e: &crate::elab::error::ElabError| {
                format!(
                    "{:?} {:?} {} {:?}",
                    e.kind,
                    e.span,
                    e.message.finding(),
                    e.related
                )
            };
            let unadmitted: Vec<String> = (m.decls.iter())
                .filter(|d| d.status != crate::session::Status::Admitted)
                .map(|d| {
                    let errors: Vec<String> = d.errors.iter().map(of).collect();
                    format!("{} {:?} {:?} {errors:?}", d.name, d.status, d.span)
                })
                .collect();
            format!(
                "{} {:?} stopped {:?} handles {:?} {unadmitted:?}",
                m.name,
                m.verdict(),
                m.stopped.as_ref().map(of),
                m.handles
            )
        })
        .collect()
}

/// Everything that the kernel holds after a run: each item's name and hashes, sorted.
pub(super) fn kernel_items(c: &LibraryChecked) -> Vec<(String, String, String)> {
    use antt_text::digest::HashedAsStored as _;
    let g = &c.globals;
    let defs = (g.defs().iter().flatten()).map(|d| {
        let id = g.lookup(&d.name).expect("held");
        (
            d.name.to_string(),
            g.iface_hash(id).expect("held").to_hex(),
            g.body_hash(id).expect("held").to_hex(),
        )
    });
    let datas = (g.datas().iter().flatten()).map(|d| {
        let hash = g.data_hash(d.id).expect("held").to_hex();
        (d.sorts[0].name.to_string(), hash, String::new())
    });
    let records = (g.records().iter().flatten()).map(|r| {
        let hash = g.record_hash(r.id).expect("held").to_hex();
        (r.name.to_string(), hash, String::new())
    });
    let mut all: Vec<_> = defs.chain(datas).chain(records).collect();
    all.sort();
    all
}

/// The checked files under `dir`, each by its place there, with its bytes. The record packs, in the folder `records`, are left out: a
/// pack counts how often it was written, and keeps a record that nobody uses any more for some rewrites
/// ([`crate::records::KEEP_GENERATIONS`]), so a warm run's differs from a cold one's by design. What a pack is good for is held by a run
/// that must read it ([`a_share_of_the_edits`], the last pair of runs). The records of what was judged (`crate::judged`; [`super::records_in`]) are left out too: only a run that may leave modules unopened
/// makes one, so of two roads that are compared here one often has none, and a warm run's keeps lines that a cold run has no cause to make. `tests/standing.rs` holds the records.
pub(super) fn files(dir: &Path) -> BTreeMap<std::path::PathBuf, Vec<u8>> {
    let (mut out, mut folders) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            match entry.path() {
                path if path.is_dir() && path.ends_with("records") => {}
                path if super::records_in(dir).contains(&path) => {}
                path if path.is_dir() => folders.push(path),
                path => {
                    let at = path.strip_prefix(dir).expect("under it").to_path_buf();
                    out.insert(at, std::fs::read(&path).expect("read"));
                }
            }
        }
    }
    out
}

pub(super) fn taken(c: &LibraryChecked) -> usize {
    let from_a_file = |m: &&crate::session::ModuleReport| {
        matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
    };
    c.modules.iter().filter(from_a_file).count()
}

/// How many declarations a run installed from records.
pub(super) fn installed(c: &LibraryChecked) -> usize {
    let from_a_record = |d: &&crate::session::DeclReport| {
        matches!(d.record, crate::session::RecordUse::Installed { .. })
    };
    (c.modules.iter().flat_map(|m| &m.decls))
        .filter(from_a_record)
        .count()
}

/// Groups that are submitted ahead fare as those whose verdicts the plug-in waits for: all of them ahead, or every second; on this thread alone, or with helpers.
#[test]
fn groups_that_are_submitted_ahead_fare_as_those_that_are_waited_for() {
    let base = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub up : N → N\nup z = z\nup (s n) = s (up n)\n";
    let a = "from incr.Base use N, up\n\nunfoldable pub twice : N → N\ntwice q = up (up q)\n";
    let m = "from incr.Base use N, z, s, up\nfrom incr.A use twice\n\nhelped : (q : N) → Id N (twice q) q\nhelped q = refl\n\nv : N\nv = up z\n\ncites : (q : N) → Id N (twice q) q\ncites q = go\n  where\n    go : Id N (twice q) q\n    go = helped q\n\nf : N\nf = z z\n\nabbrev f-again : N\nf-again = z\n\nopens : Id N v z\nunfolding v up\nopens = refl\n\nlast : N\nlast = s v\n";
    super::with_large_stack(move |stack| {
        let root = std::env::temp_dir().join(format!("antt-ahead-{}", std::process::id()));
        let (src, cache) = (root.join("src"), root.join("cache"));
        std::fs::create_dir_all(&src).expect("a folder");
        let project = r#"{ "name": "incr" }"#;
        std::fs::write(root.join(crate::project::PROJECT_FILE), project).expect("written");
        let lib = "pub mod Base\npub mod A\npub mod M\n";
        let tree = |more: &str| -> BTreeMap<String, Served> {
            let texts = [
                ("Lib", lib),
                ("Base", base),
                ("A", a),
                ("M", &format!("{m}{more}")),
            ];
            let paths = texts.map(|(name, text)| {
                let path = src.join(format!("{name}.antt"));
                std::fs::write(&path, text).expect("written");
                (
                    format!("{ROOT}.{name}").replace(".Lib", ""),
                    path,
                    text.to_string(),
                )
            });
            let serve = |(name, path, text): (String, std::path::PathBuf, String)| {
                let module = served(&name, &path, text, name == ROOT, stack);
                (name, module)
            };
            paths.map(serve).into()
        };
        // (cold, and then with the modules below in the cache, from which items come by need)
        let told = |ahead: usize, helpers: usize, allow_holes: bool| {
            let _ = std::fs::remove_dir_all(&cache);
            ["", "-- edited\n"].map(|more| {
                let _ = std::fs::remove_dir_all(cache.join("records"));
                let (mut resolve, roots, mut opts) =
                    session_over(&tree(more), AtTickets::One, Some(&cache), false, stack);
                opts.allow_holes = allow_holes;
                AHEAD.set(ahead);
                crate::session::ahead::HELPERS.set(Some(helpers));
                let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                crate::session::ahead::HELPERS.set(None);
                AHEAD.set(0);
                let each = |d: &crate::session::DeclReport| {
                    let steps = (d.steps.elaboration, d.steps.kernel);
                    format!(
                        "{} {steps:?} {:?} {:?}",
                        d.name, d.notes, d.depends_on_holes
                    )
                };
                let reports = Vec::from_iter(c.modules.iter().flat_map(|m| &m.decls).map(each));
                let pack = std::fs::read(cache.join("records/incr.M.decls.oantt")).ok();
                (said(&c), reports, files(&cache), pack)
            })
        };
        for allow_holes in [false, true] {
            let waited = told(0, 0, allow_holes);
            assert_eq!(ASKED_TOO_EARLY.take(), 0);
            for (ahead, helpers) in [(usize::MAX, 0), (usize::MAX, 3), (2, 1)] {
                let there = told(ahead, helpers, allow_holes);
                for (a, b) in waited.iter().zip(&there) {
                    assert_eq!(
                        (&a.0, &a.1),
                        (&b.0, &b.1),
                        "{ahead} {helpers} {allow_holes}"
                    );
                    assert!(a == b, "other files: {ahead} {helpers} {allow_holes}");
                }
                assert!(ASKED_TOO_EARLY.take() > 0 || ahead == 2);
            }
        }
        let _ = std::fs::remove_dir_all(&root);
    })
}

thread_local! {
    /// Functions are submitted ahead, but for one in so many; 0: none is.
    static AHEAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Of how many rows [`Filling::is_admitted`] would not tell before [`Filling::settle`].
    static ASKED_TOO_EARLY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// [`Fills::first_handle`] in the checks that this thread runs from now on.
    static FIRST_HANDLE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    /// In the checks that this thread runs from now on, the plug-in takes the table of an import only if the module's text cites it
    /// ([`Filling::import`]), and not of every stated import ([`Filling::imports`]). The module's file then has no hash of the table of an
    /// import for which the text has only a `use` line of which it uses nothing: of that import it is held to what antt read for the line.
    static ONLY_WHERE_CITED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// In the checks that this thread runs from now on, the plug-in states only the `pub use` lines of a module. So to open one opens few others. And it states marks.
    static ONLY_PUB_LINES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// [`Plugin::stands_below`] of the plug-in
    static STANDS_BELOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// A file that the plug-in removes when it next fills a module.
    static REMOVES_AT_A_FILL: std::cell::Cell<Option<std::path::PathBuf>> = const { std::cell::Cell::new(None) };
    /// In the checks that this thread runs from now on, the plug-in goes on, at the end of this module's filling, to declare some things by hand as a host does, with nothing of
    /// them in the text (the end of this plug-in's `fill`).
    static BY_HAND_IN: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// In the checks that this thread runs from now on, the plug-in makes, in each group that it submits, a node for this name of this stated import, at the place of the group's
    /// first node, and uses it nowhere: as a host's builder does that makes several nodes at once and keeps one.
    static MENTIONS_AND_DROPS: std::cell::Cell<Option<(&'static str, &'static str)>> = const { std::cell::Cell::new(None) };
}

/// A fault that a control plants, to see whether these tests would notice it. Each is aimed at one of the comparisons.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Plant {
    /// the record's lines are believed whatever the marks say
    EveryLineHolds,
    Nothing,
    /// In the warm run no read is found stale, of a checked file or of a record ([`crate::incr::NO_READ_IS_ASKED`]). What else a file is
    /// held to, such as its imports' tables, is still asked.
    NoReadIsAsked,
    /// The same, in the run that leaves files unopened, and in no other.
    NoReadIsAskedUnopened,
    /// The same, in the warm run, over the edits of a module for which another has a `use` line of which it uses nothing. Only a difference
    /// in what is said of that other module counts: of the edited one its file is held to what antt read for the line.
    NoReadIsAskedOfWhatIsNotCited,
    /// The same, where only the module counts that holds the edited one by plain names ([`BY_A_PLAIN_NAME`]). Its file has no read of the
    /// edited module but reads by name, so for that file the plant is the loss of those and of nothing else.
    NoReadIsAskedOfWhatAPlainNameHolds,
    /// The files from before the edit were written by a plug-in that asked for its tickets under other handles, and whose
    /// [`crate::plugin::PluginModule::identity`] does not say so: a file that is taken brings handles that a fill would not.
    OtherHandles,
    /// The same, of the files that the run which leaves files unopened finds, and of no other run's: what it says of a module that it
    /// leaves unopened, it reads off the head of the file.
    OtherHandlesUnopened,
    /// The warm run finds no checked file, only the packs: it fills every module anew, and writes the files that were there.
    NoFileIsThere,
    /// The warm run leaves the record packs as they were before the edit, and the run over the packs asks about no read: a record is
    /// installed whatever has become of what it read.
    OldPacks,
}

/// What a thread has to say of its share of the edits.
#[derive(Default)]
struct Tally {
    /// modules that stood in the graph unread
    unread: usize,
    unread_under_the_flag: usize,
    /// modules that were no roots and stood
    stood_below: usize,
    /// each difference: the kind of edit, which comparison shows it, and the rest
    wrong: Vec<(String, &'static str, String)>,
    kinds: std::collections::BTreeSet<String>,
    made: usize,
    /// modules that the warm runs took from their checked files, of all that they reported
    taken: usize,
    reported: usize,
    /// declarations that were installed from the packs that the warm runs left
    installed: usize,
    /// old files of broken modules that were taken again once the edit was undone
    taken_again: usize,
    /// files that the runs which want nothing of the session left unopened
    unopened: usize,
    /// kernel items of the files that those runs opened which they left out
    left_out: usize,
    /// how often an edit moved what is said of a module that has a `use` line for the edited one and uses nothing of it
    moved_by_a_line: usize,
    /// and of those, how often it was the module that holds the edited one by plain names ([`BY_A_PLAIN_NAME`])
    moved_by_a_name: usize,
}

/// Of each kind of edit the first, and each `one_in`th after it. (The list is sorted by kind, so a plain stride would pass whole kinds by.)
fn a_sample(one_in: usize) -> Vec<super::edits::Edit> {
    let mut met: BTreeMap<String, usize> = BTreeMap::new();
    let nth_of_its_kind = |edit: &super::edits::Edit| {
        let n = met.entry(edit.kind.clone()).or_default();
        *n += 1;
        *n - 1
    };
    let mut nth_of_its_kind = nth_of_its_kind;
    (super::edits::edits().into_iter())
        .filter(|edit| nth_of_its_kind(edit) % one_in == 0)
        .collect()
}

/// Which edits are gone through.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Which {
    /// [`a_sample`]
    OneIn(usize),
    /// the same, under [`ONLY_PUB_LINES`]
    OneInWithPubLinesAlone(usize),
    /// every edit of a module for which another has a `use` line of which it uses nothing ([`have_an_idle_line_for`]). A sample has few
    /// of them, or none.
    OfWhatALineAloneHolds,
}

/// The modules of `modules` that have a `use` line for the module `import`, and use nothing of what their lines for it bring.
fn have_an_idle_line_for(modules: &BTreeMap<String, Served>, import: &str) -> Vec<String> {
    (modules.iter())
        .filter(|(_, m)| {
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            (stated.map(|line| &line.module)).any(|w| w == import && !m.cited.contains(w))
        })
        .map(|(name, _)| name.clone())
        .collect()
}

/// With no record pack a group's rows come from the entry's walk, unless the group was rewritten ([`crate::incr::key::is_as_hashed`]), as those of `incr.UsesSets` are.
#[test]
fn a_filled_modules_file_is_the_same_with_packs_and_without() {
    super::with_large_stack(|stack| {
        let scratch =
            std::env::temp_dir().join(format!("antt-filled-packs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        let modules = the_fixture(stack);
        assert!(modules["incr.UsesSets"].built.is_some(), "PREMISE");
        let [with, without] = [true, false].map(|packs| {
            let dir = scratch.join(format!("{packs}"));
            let (mut resolve, roots, mut opts) =
                session_over(&modules, AtTickets::Each, Some(&dir), true, stack);
            opts.keeps_records = if packs { |_, _| true } else { |_, _| false };
            let checked = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            assert!(checked.accepted(), "{:#?}", said(&checked));
            let groups = checked.modules.iter().flat_map(|m| &m.group_records);
            assert!(groups.clone().all(|g| g.key.is_some() == packs));
            let reads = Vec::from_iter(groups.map(|g| (g.name.clone(), g.reads.clone())));
            (said(&checked), files(&dir), reads)
        });
        assert!(with.1.len() > 50 && with == without);
        let _ = std::fs::remove_dir_all(&scratch);
    });
}

/// The fixture's modules as the plug-in serves them, by name.
fn the_fixture(stack: antt_terms::StackBudget) -> BTreeMap<String, Served> {
    let mut paths = Vec::new();
    super::edits::texts_under(&super::edits::fixture().join("src"), &mut paths);
    let modules: BTreeMap<String, Served> = (paths.iter())
        .map(|path| (name_of(path), path))
        .filter(|(name, _)| !BY_PATH_ALONE.contains(&&**name))
        .map(|(name, path)| {
            let text = std::fs::read_to_string(path).expect("read");
            // (the library's root has `mod` lines and nothing else)
            let module = served(&name, path, text, name == ROOT, stack);
            (name, module)
        })
        .collect();
    let filled = modules.values().filter(|m| m.built.is_some()).count();
    assert!(filled > 50, "{filled} modules are filled");
    modules
}

/// Of the edits `which`, the one number `first` and each `step`th after it. `cited`: [`ONLY_WHERE_CITED`]. With a fault planted it ends at
/// the first edit at which a difference shows.
fn a_share_of_the_edits(
    (how, cited): (AtTickets, bool),
    which: Which,
    (first, step): (usize, usize),
    plant: Plant,
) -> Tally {
    super::with_large_stack(move |stack| {
        ONLY_WHERE_CITED.set(cited);
        ONLY_PUB_LINES.set(matches!(which, Which::OneInWithPubLinesAlone(_)));
        let own = format!(
            "antt-filled-{}-{how:?}-{cited}-{which:?}-{first}-{plant:?}",
            std::process::id()
        );
        let scratch = std::env::temp_dir().join(own);
        let _ = std::fs::remove_dir_all(&scratch);
        let before = the_fixture(stack);
        // (no run meets a fault of antt's own: two runs that are compared can meet the same one, and agree)
        let sound = |c: LibraryChecked| {
            if plant == Plant::Nothing {
                super::internal::none(super::internal::in_library(&c));
            }
            c
        };
        // with no edit all is accepted, and a second run takes every file
        let kept = scratch.join("before");
        FIRST_HANDLE.set(if plant == Plant::OtherHandles {
            1000
        } else {
            0
        });
        let base = sound(check(&before, how, Some(&kept), true, stack));
        assert!(base.accepted(), "{:#?}", said(&base));
        let again = sound(check(&before, how, Some(&kept), true, stack));
        assert_eq!(taken(&again), again.modules.len(), "with no edit");
        assert_eq!(
            (said(&again), kernel_items(&again)),
            (said(&base), kernel_items(&base))
        );
        let judged = scratch.join("before-judged");
        super::edits::copy_dir(&kept, &judged);
        sound(check(&before, how, Some(&judged), false, stack));
        let above = scratch.join("before-above");
        sound(check_a_third(&before, how, (&above, &kept), true, stack));
        let kept_otherwise = scratch.join("before-otherwise");
        if plant == Plant::OtherHandlesUnopened {
            FIRST_HANDLE.set(1000);
            check(&before, how, Some(&kept_otherwise), true, stack);
        }
        FIRST_HANDLE.set(0);
        let as_before = files(&kept);
        // The files themselves show of which imports a table was taken, or was led into from another: an import's line has a hash of the
        // table only then ([`crate::artifact::SeenLine::tables`]). A module that has only an idle line for an import has taken none of it,
        // where tables are taken only of what is cited, and has taken one otherwise.
        for (name, m) in &before {
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            for import in stated.filter(|line| !m.cited.contains(&line.module)) {
                let file = &as_before[Path::new(&format!("{name}.oantt"))];
                let header = crate::artifact::Header::parse(file).expect("a checked file");
                let whole = &import.module;
                let line = header.imports.iter().find(|l| l.module == *whole);
                let taken = line.is_some_and(|l| l.tables.iter().any(Option::is_some));
                assert_eq!(taken, !cited, "{name}: the table of {whole}: {line:?}");
            }
        }
        // And of the module that it holds by plain names, the file of [`BY_A_PLAIN_NAME`]'s first has reads by name, and no other.
        if cited {
            let (holder, held, _) = BY_A_PLAIN_NAME;
            let file = &as_before[Path::new(&format!("{holder}.oantt"))];
            let header = crate::artifact::Header::parse(file).expect("a checked file");
            let reads = header
                .parsed_reads(file)
                .expect("well formed")
                .expect("all there");
            let kinds: Vec<_> = (reads.iter())
                .filter(|r| r.owner.as_deref() == Some(held))
                .map(|r| r.read.kind)
                .collect();
            let named = crate::records::ReadKind::Named;
            assert!(
                !kinds.is_empty() && kinds.iter().all(|k| *k == named),
                "{holder}: {kinds:?}"
            );
        }
        let edits = match which {
            Which::OneIn(one_in) | Which::OneInWithPubLinesAlone(one_in) => a_sample(one_in),
            Which::OfWhatALineAloneHolds => (super::edits::edits().into_iter())
                .filter(|edit| {
                    let edited = name_of(&super::edits::fixture().join(&edit.file));
                    !have_an_idle_line_for(&before, &edited).is_empty()
                })
                .collect(),
        };
        let mut t = Tally::default();
        for edit in edits.into_iter().skip(first).step_by(step) {
            if plant != Plant::Nothing && !t.wrong.is_empty() {
                break;
            }
            let path = super::edits::fixture().join(&edit.file);
            let name = name_of(&path);
            let Some(of) = before.get(&name) else {
                continue;
            };
            let by_name = plant == Plant::NoReadIsAskedOfWhatAPlainNameHolds;
            let aimed = plant == Plant::NoReadIsAskedOfWhatIsNotCited || by_name;
            let mut text = of.text.clone();
            text.replace_range(edit.range.clone(), &edit.text);
            let mut after = before.clone();
            after.insert(
                name.clone(),
                served(&name, &path, text, name == ROOT, stack),
            );
            t.made += 1;
            t.kinds.insert(edit.kind.clone());
            let (cold_in, warm_in) = (scratch.join("cold"), scratch.join("warm"));
            for dir in [&cold_in, &warm_in] {
                let _ = std::fs::remove_dir_all(dir);
            }
            super::edits::copy_dir(&kept, &warm_in);
            if plant == Plant::NoFileIsThere {
                for at in files(&warm_in).keys() {
                    std::fs::remove_file(warm_in.join(at)).expect("removed");
                }
            }
            let cold = sound(check(&after, how, Some(&cold_in), true, stack));
            assert_eq!(taken(&cold), 0, "a cold run takes no file");
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::NoReadIsAsked || aimed);
            let warm = sound(check(&after, how, Some(&warm_in), true, stack));
            crate::incr::NO_READ_IS_ASKED.set(false);
            t.taken += taken(&warm);
            t.reported += warm.modules.len();
            let mut parts = |what: &'static str, which: String| {
                let rest = format!("at {} in {}: {which:.400}", edit.site, edit.file);
                t.wrong.push((edit.kind.clone(), what, rest));
            };
            let first_of = |a: &[String], b: &[String]| {
                let found = a.iter().zip(b).find(|(a, b)| a != b);
                found.map_or(format!("{} and {} lines", a.len(), b.len()), |d| {
                    format!("{d:?}")
                })
            };
            // (how often the edit moves what is said of a module that has only an idle line for the edited one)
            let by_a_line = have_an_idle_line_for(&after, &name);
            let of_one = |lines: &[String], module: &str| {
                let begins = format!("{module} ");
                lines.iter().find(|l| l.starts_with(&begins)).cloned()
            };
            let (said_cold, said_base) = (said(&cold), said(&base));
            let moved: Vec<&String> = (by_a_line.iter())
                .filter(|m| of_one(&said_cold, m) != of_one(&said_base, m))
                .collect();
            t.moved_by_a_line += moved.len();
            t.moved_by_a_name += moved.iter().filter(|m| **m == BY_A_PLAIN_NAME.0).count();
            if aimed {
                // (only a difference in such a module counts for that control)
                let said_warm = said(&warm);
                let seen = (by_a_line.iter())
                    .filter(|m| !by_name || **m == BY_A_PLAIN_NAME.0)
                    .find(|m| of_one(&said_warm, m) != of_one(&said_cold, m));
                if let Some(m) = seen {
                    let which = format!("{:?}", (of_one(&said_warm, m), of_one(&said_cold, m)));
                    parts(
                        "warm and cold say, of a module that does not cite the edited one",
                        which,
                    );
                }
                continue;
            }
            if said(&warm) != said(&cold) {
                parts("warm and cold say", first_of(&said(&warm), &said(&cold)));
                continue;
            }
            if kernel_items(&warm) != kernel_items(&cold) {
                parts("the kernels hold other items", String::new());
                continue;
            }
            // The folders hold the same files, but for one thing. Of a module that the edit broke the cold folder may have no file. The
            // warm folder may then still have the one from before the edit, unchanged: the run passed it over and wrote nothing in its
            // place. It is taken again once the edit is undone: the run further down.
            let (left_warm, left_cold) = (files(&warm_in), files(&cold_in));
            let refused = |at: &Path| {
                let module = at
                    .file_name()
                    .and_then(|n| n.to_str())
                    .and_then(|n| n.strip_suffix(".oantt"));
                (cold.modules.iter()).any(|m| Some(&*m.name) == module && !m.accepted())
            };
            let amiss = (left_warm.iter())
                .find(|(at, bytes)| match left_cold.get(*at) {
                    Some(cold) => cold != *bytes,
                    None => !refused(at) || as_before.get(*at) != Some(*bytes),
                })
                .map(|(at, _)| at)
                .or_else(|| left_cold.keys().find(|at| !left_warm.contains_key(*at)));
            if let Some(at) = amiss {
                parts("the folders hold other files", at.display().to_string());
                continue;
            }
            // The oracle's rule of precision: where a fill gives the file from before the edit, that file should have been taken. (Without
            // it a warm run that filled anew all that the edit reaches, and not only what it changes, would pass.)
            let for_nothing: Vec<&str> = (warm.modules.iter())
                .filter(|m| !matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. }))
                .filter(|m| {
                    let at = std::path::PathBuf::from(format!("{}.oantt", m.name));
                    left_warm.contains_key(&at) && left_warm.get(&at) == as_before.get(&at)
                })
                .filter(|m| m.accepted())
                .map(|m| &*m.name)
                .collect();
            if !for_nothing.is_empty() {
                parts(
                    "modules were filled anew for nothing",
                    for_nothing.join(" "),
                );
                continue;
            }
            // A run whose caller wants nothing of the session afterward leaves unopened what it can. Other code judges those files, and
            // what is said of such a module, its handles too, is read off the head of its file.
            let light_in = scratch.join("light");
            let _ = std::fs::remove_dir_all(&light_in);
            let from = match plant {
                Plant::OtherHandlesUnopened => &kept_otherwise,
                _ => &kept,
            };
            super::edits::copy_dir(from, &light_in);
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::NoReadIsAskedUnopened);
            let mut light = sound(check(&after, how, Some(&light_in), false, stack));
            crate::incr::NO_READ_IS_ASKED.set(false);
            t.unopened += (light.modules.iter())
                .filter(|m| {
                    use crate::session::CheckedFile::Held;
                    matches!(&m.checked_file, Held(how) if how.unopened())
                })
                .count();
            if said(&light) != said(&cold) {
                let which = first_of(&said(&light), &said(&cold));
                parts("a run that leaves files unopened says", which);
                continue;
            }
            if files(&light_in) != left_warm {
                parts(
                    "a run that leaves files unopened leaves other files",
                    String::new(),
                );
                continue;
            }
            // (The oracle's two rules for such a run. It never starts over, which would open everything. And it takes the files that the warm
            // run takes: since the two leave the same files, it too fills nothing for nothing.)
            if let Some(given_up) = &light.first_attempt {
                parts(
                    "a run that leaves files unopened started over",
                    format!("{}: {:?}", given_up.module, given_up.why),
                );
                continue;
            }
            let names = |c: &LibraryChecked| -> Vec<String> {
                let from_a_file = |m: &&crate::session::ModuleReport| {
                    matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
                };
                (c.modules.iter().filter(from_a_file))
                    .map(|m| m.name.clone())
                    .collect()
            };
            if names(&light) != names(&warm) {
                let which = format!("{} for {}", taken(&light), taken(&warm));
                parts("a run that leaves files unopened takes other files", which);
                continue;
            }
            // Over the record of what was judged such a run does not read what stands, also beneath the edit. It says and leaves the same.
            let over_it = scratch.join("over-the-record");
            let _ = std::fs::remove_dir_all(&over_it);
            super::edits::copy_dir(&judged, &over_it);
            crate::session::EVERY_LINE_HOLDS.set(plant == Plant::EveryLineHolds);
            let unread = sound(check(&after, how, Some(&over_it), false, stack));
            crate::session::EVERY_LINE_HOLDS.set(false);
            t.unread += unread.unread;
            let rests = |c: &LibraryChecked| -> Vec<_> {
                c.modules.iter().map(|m| m.rests_on.clone()).collect()
            };
            // (a module that stands has its handles only where something is said at a place)
            let says = |c: &LibraryChecked| -> Vec<String> {
                let short = |line: String| match line.strip_suffix(" []") {
                    Some(whole) => whole.split(" handles ").next().unwrap_or(whole).to_string(),
                    None => line,
                };
                said(c).into_iter().map(short).collect()
            };
            let told = |c: &LibraryChecked| (says(c), names(c), rests(c), c.imports.clone());
            if told(&unread) != told(&light) || unread.first_attempt.is_some() {
                let which = first_of(&says(&unread), &says(&light));
                let over = unread.first_attempt.map(|it| (it.module, it.why));
                parts("over the record a run says", format!("{which} {over:?}"));
                continue;
            }
            if files(&over_it) != left_warm {
                parts("over the record a run leaves other files", String::new());
                continue;
            }
            // So too under `allow_holes`: first by the plain record's lines, and then, with each third file gone, by the run's own, over what hole the edit has dug.
            let under_the_flag = |record: bool| {
                let _ = std::fs::remove_dir_all(&over_it);
                super::edits::copy_dir(&judged, &over_it);
                [false, true].map(|some_are_gone| {
                    let gone = (after.keys().step_by(3).filter(|_| some_are_gone))
                        .map(|name| format!("{name}.oantt"));
                    let records = ["judged", "judged-with-holes"].map(str::to_string);
                    for file in gone.chain(records.into_iter().filter(|_| !record)) {
                        let _ = std::fs::remove_file(over_it.join(file));
                    }
                    let (mut resolve, roots, mut opts) =
                        session_over(&after, how, Some(&over_it), false, stack);
                    opts.allow_holes = true;
                    let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                    let c = sound(c);
                    let resting: Vec<_> = (c.modules.iter().flat_map(|m| &m.decls))
                        .filter(|d| !d.depends_on_holes.is_empty())
                        .map(|d| (d.name.clone(), d.depends_on_holes.clone()))
                        .collect();
                    let assumed = crate::session::assumed_of(&c.modules);
                    let rest = (resting, assumed, c.first_attempt.is_some());
                    ((told(&c), rest, files(&over_it)), c.unread)
                })
            };
            if ONLY_PUB_LINES.get() {
                let (with, without) = (under_the_flag(true), under_the_flag(false));
                t.unread_under_the_flag += with[0].1.min(with[1].1);
                if let Some((a, b)) = with.iter().zip(&without).find(|(a, b)| a.0 != b.0) {
                    let which = first_of(&a.0.0.0, &b.0.0.0);
                    let rest = format!("{which} {:?} {:?}", a.0.1, b.0.1);
                    parts("under the flag, over the record a run says or leaves", rest);
                    continue;
                }
            }
            // So too where modules that are no roots stand over their files below.
            let [stood, visited] = [true, false].map(|stand| {
                let _ = std::fs::remove_dir_all(&over_it);
                super::edits::copy_dir(&above, &over_it);
                let c = sound(check_a_third(&after, how, (&over_it, &kept), stand, stack));
                let idle = c.opened_for_nothing.iter().map(|m| m.name.clone());
                let rest = (idle.collect::<Vec<_>>(), c.first_attempt.is_some());
                t.stood_below += (c.modules.iter())
                    .filter(|m| !m.asked_for && m.checked_file == STANDS)
                    .count();
                (told(&c), rest, files(&over_it))
            });
            if stood != visited {
                let which = first_of(&stood.0.0, &visited.0.0);
                parts("where modules stand below, a run says or leaves", which);
                continue;
            }
            // BY NEED: of a file that such a run opens, it loads the definitions that are asked for. Here all that it has left out enters after
            // the check, one item at a time and the last first: so each comes with what its file's directory says that it needs, and with no more. The kernel and
            // the table must then hold, of what that run has opened, what the warm run's hold.
            let mut loader = light.loader.take().expect("such a run loads by need");
            let mut left_out = light.table.by_need().all_that_is_left(|_| true);
            t.left_out += left_out.len();
            left_out.reverse();
            let refused = left_out.into_iter().find_map(|item| {
                let (globals, table) = (&mut light.globals, &mut light.table);
                let has_entered = table.by_need().has_entered(item);
                match has_entered {
                    true => None,
                    // (what needs a module that was never opened stays out)
                    false => (loader.enter(globals, table, [item], None).err())
                        .filter(|(module, _)| !loader.is_late(*module)),
                }
            });
            if let Some(why) = refused {
                parts("what a run left out does not enter", format!("{why:?}"));
                continue;
            }
            let whole: std::collections::BTreeSet<_> = kernel_items(&warm).into_iter().collect();
            if let Some(other) = kernel_items(&light).iter().find(|it| !whole.contains(*it)) {
                parts(
                    "loaded by need, the kernel holds another item",
                    other.0.clone(),
                );
                continue;
            }
            let whole = warm.table.left_behind(&warm.globals);
            let by_need = light.table.left_behind(&light.globals);
            if let Some((key, _)) = by_need
                .iter()
                .find(|(key, what)| whole.get(*key) != Some(*what))
            {
                parts("loaded by need, the table holds another entry", key.clone());
                continue;
            }
            // what the warm run leaves is as good as what the cold one does
            // (How many files can be taken is asked of a second run over the cold folder. It is not how many modules are accepted: one
            // that imports a refused module may be accepted, and is yet filled anew in every run, since its import came from no file.)
            let next = sound(check(&after, how, Some(&warm_in), true, stack));
            let next_cold = sound(check(&after, how, Some(&cold_in), true, stack));
            if (said(&next), taken(&next)) != (said(&cold), taken(&next_cold)) {
                let which = format!("{} taken for {}", taken(&next), taken(&next_cold));
                parts("from what the warm run left", which);
                continue;
            }
            // With the edit undone, the old files that the warm folder kept are taken again, and all is as it was before the edit.
            let old: Vec<&std::path::PathBuf> = (left_warm.keys())
                .filter(|at| !left_cold.contains_key(*at))
                .collect();
            if !old.is_empty() {
                let undone_in = scratch.join("undone");
                let _ = std::fs::remove_dir_all(&undone_in);
                super::edits::copy_dir(&warm_in, &undone_in);
                let undone = sound(check(&before, how, Some(&undone_in), true, stack));
                let from_a_file = |at: &&&std::path::PathBuf| {
                    let module = at.file_name().and_then(|n| n.to_str());
                    let module = module.and_then(|n| n.strip_suffix(".oantt"));
                    let found = undone.modules.iter().find(|m| Some(&*m.name) == module);
                    let artifact = |m: &crate::session::ModuleReport| {
                        matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
                    };
                    found.is_some_and(artifact)
                };
                let again = old.iter().filter(from_a_file).count();
                t.taken_again += again;
                if again != old.len() || said(&undone) != said(&base) {
                    let which = format!("{again} of {} old files are taken", old.len());
                    parts("with the edit undone", which);
                    continue;
                }
            }
            // And so are its record packs, of which the runs above have read little: a module that is taken from its checked file asks for
            // none. With the checked files gone and the packs left, every module is filled again, from its pack. (A record that the warm
            // run installed is written out again. Were it spoiled on the way, the runs above might all agree, and the next be poisoned.)
            for dir in [&warm_in, &cold_in] {
                for at in files(dir).keys() {
                    std::fs::remove_file(dir.join(at)).expect("removed");
                }
            }
            if plant == Plant::OldPacks {
                let _ = std::fs::remove_dir_all(warm_in.join("records"));
                super::edits::copy_dir(&kept.join("records"), &warm_in.join("records"));
            }
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::OldPacks);
            let packed = sound(check(&after, how, Some(&warm_in), true, stack));
            crate::incr::NO_READ_IS_ASKED.set(false);
            let packed_cold = sound(check(&after, how, Some(&cold_in), true, stack));
            t.installed += installed(&packed);
            if (said(&packed), kernel_items(&packed)) != (said(&cold), kernel_items(&cold)) {
                parts(
                    "a run from the warm run's packs says",
                    first_of(&said(&packed), &said(&cold)),
                );
            } else if plant != Plant::OldPacks && installed(&packed) != installed(&packed_cold) {
                // (old packs have fewer records that fit, which is no fault: that control is after a record that is wrongly installed)
                let which = format!("{} for {}", installed(&packed), installed(&packed_cold));
                parts("declarations installed from the warm run's packs", which);
            } else if files(&warm_in) != left_cold {
                parts("the files written from the warm run's packs", String::new());
            }
        }
        let _ = std::fs::remove_dir_all(&scratch);
        ONLY_WHERE_CITED.set(false);
        ONLY_PUB_LINES.set(false);
        t
    })
}

/// The edits `which` of the fixture under the plug-in, with what it builds placed as `how` says. ANTT_EDITS_THREADS threads (6) share
/// them.
fn the_edits_under_a_plug_in(how: AtTickets, cited: bool, which: Which) {
    let threads = std::env::var("ANTT_EDITS_THREADS").ok();
    let threads: usize = threads.and_then(|n| n.parse().ok()).unwrap_or(6).max(1);
    let shares: Vec<_> = (0..threads)
        .map(|share| {
            let nothing = Plant::Nothing;
            let way = (how, cited);
            std::thread::spawn(move || a_share_of_the_edits(way, which, (share, threads), nothing))
        })
        .collect();
    let mut all = Tally::default();
    for share in shares {
        let t = share.join().expect("a thread of the test's own");
        all.wrong.extend(t.wrong);
        all.kinds.extend(t.kinds);
        all.made += t.made;
        all.taken += t.taken;
        all.reported += t.reported;
        all.installed += t.installed;
        all.taken_again += t.taken_again;
        all.unopened += t.unopened;
        all.left_out += t.left_out;
        all.unread += t.unread;
        all.stood_below += t.stood_below;
        all.unread_under_the_flag += t.unread_under_the_flag;
        all.moved_by_a_line += t.moved_by_a_line;
        all.moved_by_a_name += t.moved_by_a_name;
    }
    eprintln!(
        "EDITS-UNDER-A-PLUG-IN {how:?}, tables only where cited: {cited}, {which:?}: {} edits of {} kinds. {} times an edit moved what is said of a module that has only an idle line for the edited one, {} of them by a plain name. The warm runs took {} modules of {} from their files. {} files were left unopened, and {} kernel items of opened files were left out. {} declarations were installed from the packs that the warm runs left. {} old files of broken modules were taken again with the edit undone. {} differences",
        all.made,
        all.kinds.len(),
        all.moved_by_a_line,
        all.moved_by_a_name,
        all.taken,
        all.reported,
        all.unopened,
        all.left_out,
        all.installed,
        all.taken_again,
        all.wrong.len()
    );
    // (so that it cannot pass by making few edits, or by never going down one of its roads)
    match which {
        Which::OneIn(one_in) | Which::OneInWithPubLinesAlone(one_in) => {
            assert!(all.made * one_in > 2_500 && all.kinds.len() > 45);
            assert!(all.taken_again > 0);
        }
        // (an edit that moves such a module is what its file must be seen to fall to)
        Which::OfWhatALineAloneHolds => {
            assert!(all.made > 40 && all.moved_by_a_line >= 3 && all.moved_by_a_name > 0);
        }
    }
    assert!(all.taken * 2 > all.reported && all.unopened > all.made);
    assert!(
        all.left_out > all.made,
        "{} items were left out",
        all.left_out
    );
    assert!(all.installed > 50 * all.made && all.stood_below > all.made);
    eprintln!(
        "EDITS-UNDER-A-PLUG-IN: {} modules were not read, {} stood below",
        all.unread, all.stood_below
    );
    assert!(all.unread >= all.made, "{} were not read", all.unread);
    if let Which::OneInWithPubLinesAlone(_) = which {
        let unread = all.unread_under_the_flag;
        assert!(unread >= all.made, "{unread} were not read under the flag");
    }
    let mut sums: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    for (kind, what, _) in &all.wrong {
        *sums.entry((what, kind)).or_default() += 1;
    }
    let shown: Vec<_> = all.wrong.iter().take(6).collect();
    assert!(
        all.wrong.is_empty(),
        "{} differences: by the comparison and the kind of edit: {sums:#?}\nthe first: {shown:#?}",
        all.wrong.len()
    );
}

/// A session that prints loads by need too. Each filled module of the fixture is printed by itself over a full cache folder, for a caller that wants nothing of the
/// session and for one that wants it whole. The two get one print, to the byte and to the place, and the same reports. Neither writes a file. The first never starts over,
/// and all told it leaves kernel items out and modules shut.
#[test]
fn each_module_has_one_print_by_need_and_whole() {
    super::with_large_stack(|stack| {
        let scratch =
            std::env::temp_dir().join(format!("antt-filled-prints-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        let (modules, how) = (the_fixture(stack), AtTickets::Each);
        assert!(check(&modules, how, Some(&scratch), true, stack).accepted());
        let full = files(&scratch);
        let (mut printed, mut left_out, mut shut) = (0, 0, 0);
        for (name, _) in modules.iter().filter(|(_, m)| m.built.is_some()) {
            let prints = |session_wanted: bool| {
                let (mut resolve, _, opts) =
                    session_over(&modules, how, Some(&scratch), session_wanted, stack);
                print_modules(std::slice::from_ref(name), &mut resolve, opts).expect("it opens")
            };
            let (by_need, whole) = (prints(false), prints(true));
            assert!(by_need.checked.first_attempt.is_none(), "{name}");
            super::internal::none(super::internal::in_library(&by_need.checked));
            assert!(
                by_need.prints == whole.prints,
                "{name}: {:#?}",
                by_need.prints
            );
            assert_eq!(said(&by_need.checked), said(&whole.checked), "{name}");
            printed += by_need.prints.len();
            use crate::{artifact::Validity::Unopened, session::CheckedFile::Held};
            shut += (by_need.checked.modules.iter())
                .filter(|m| matches!(m.checked_file, Held(Unopened { .. })))
                .count();
            left_out += by_need
                .checked
                .table
                .by_need()
                .all_that_is_left(|_| true)
                .len();
        }
        assert!(
            files(&scratch) == full,
            "a print has written a checked file"
        );
        assert!(
            printed > 50 && left_out > printed && shut > 0,
            "{printed} prints, {left_out} items left out, {shut} modules shut"
        );
        let _ = std::fs::remove_dir_all(&scratch);
    });
}

/// Under `allow_holes`, what a run says of holes does not hang on what the cache held, for modules that a plug-in fills too, whose nodes and goals stand at
/// tickets, or all at one, and for what a host declares by hand, at tickets and at ranges of the text ([`BY_HAND_IN`]): each declaration that has a hole or rests on one is told from the cache as the run that filled the module told it, goals and all, and nothing else is.
#[test]
fn under_allow_holes_a_filled_module_from_the_cache_says_what_rests_on_a_hole() {
    const TEXTS: [(&str, &str); 4] = [
        (ROOT, "pub mod H\npub mod D\npub mod M\n"),
        (
            "incr.H",
            "pub data N : Type 0 where\n  z : N\n\npub hT : Type 0\nhT = ?\n\npub hN : N\nhN = ?\n\npub k : Type 0\nk = hT\n\npub idle : N\nidle = z\n",
        ),
        (
            "incr.D",
            "from incr.H use N, hN, hT, idle\n\npub data Wrap : Type 0 where\n  wrap : hT → Wrap\n\npub n : N\nn = hN\n",
        ),
        (
            "incr.M",
            "from incr.H use N, k\n\npub m : Type 0\nm = k\n\npub clear : N → N\nclear x = x\n",
        ),
    ];
    super::with_large_stack(|stack| {
        // ([`served`] reads a module's `use` lines as a project's resolver does: so the texts lie in a project of their own)
        let tree =
            std::env::temp_dir().join(format!("antt-filled-holes-tree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        let at = |name: &str| {
            let file = name.strip_prefix("incr.").unwrap_or("Lib");
            tree.join(format!("src/{file}.antt"))
        };
        for (name, text) in TEXTS {
            std::fs::write(at(name), text).expect("written");
        }
        let modules: BTreeMap<String, Served> = (TEXTS.iter())
            .map(|(name, text)| {
                let module = served(name, &at(name), text.to_string(), *name == ROOT, stack);
                (name.to_string(), module)
            })
            .collect();
        let _ = std::fs::remove_dir_all(&tree);
        assert_eq!(modules.values().filter(|m| m.built.is_some()).count(), 3);
        BY_HAND_IN.set(Some("incr.D"));
        for how in [AtTickets::Each, AtTickets::One] {
            let scratch = std::env::temp_dir()
                .join(format!("antt-filled-holes-{how:?}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&scratch);
            // of each row that has a goal or rests on a hole: all that is said of holes; and how many modules came from the cache
            let told = |session_wanted: bool| {
                let (mut resolve, roots, opts) =
                    session_over(&modules, how, Some(&scratch), session_wanted, stack);
                let opts = CheckOptions {
                    allow_holes: true,
                    ..opts
                };
                let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                super::internal::none(super::internal::in_library(&c));
                let rows: Vec<String> = (c.modules.iter())
                    .flat_map(|m| m.decls.iter().map(move |d| (m, d)))
                    .filter(|(_, d)| !d.goals.is_empty() || !d.depends_on_holes.is_empty())
                    .map(|(m, d)| {
                        let goals: Vec<_> = (d.goals.iter())
                            .map(|g| (g.span, g.context_text(), g.goal_text()))
                            .collect();
                        format!(
                            "{}.{} {:?} {:?} at {:?} goals {goals:?} on {:?}",
                            m.name, d.name, d.kind, d.status, d.span, d.depends_on_holes
                        )
                    })
                    .collect();
                (rows, taken(&c))
            };
            let (cold, none) = told(true);
            assert_eq!(none, 0, "{how:?}");
            // (the last ten are declared by hand: under a generated name, which holds a dot; over that; at a range of no width; with a hole of its own; two at one ticket; two whose
            // own helpers stand behind a generated name too; a data type)
            for name in [
                "incr.H.hT ",
                "incr.H.k ",
                "incr.D.Wrap ",
                "incr.D.n ",
                "incr.M.m ",
                "incr.D.h.@generated ",
                "incr.D.top ",
                "incr.D.gz ",
                "incr.D.gw.@generated ",
                "incr.D.gh.@generated ",
                "incr.D.s1 ",
                "incr.D.s2 ",
                "incr.D.h2 ",
                "incr.D.h3 ",
                "incr.D.Wd ",
            ] {
                assert!(
                    cold.iter().any(|row| row.starts_with(name)),
                    "PREMISE: {how:?}: {cold:#?}"
                );
            }
            // (the given name `h` rests on no hole, though the generated `h.@generated` beside it does; with `h2` and `h3` it is the other way round)
            for name in [
                "incr.D.h ",
                "incr.D.h2.@generated ",
                "incr.D.h3.@generated ",
            ] {
                assert!(
                    !cold.iter().any(|row| row.starts_with(name)),
                    "PREMISE: {cold:#?}"
                );
            }
            for session_wanted in [true, false] {
                let (warm, from_the_cache) = told(session_wanted);
                assert_eq!(from_the_cache, 3, "PREMISE: {how:?}");
                assert_eq!(warm, cold, "{how:?}, the session wanted: {session_wanted}");
            }
            let _ = std::fs::remove_dir_all(&scratch);
        }
        BY_HAND_IN.set(None);
    });
}

/// A host's builder makes a node for a global and then uses it nowhere: the term that it submits does not hold the node. The global is a definition of a cached module that
/// waits to be loaded by need, and the node shares its place with the head of an application that leaves an implicit argument out, of which antt says what to
/// write. The check does not start over.
#[test]
fn a_global_that_a_builder_mentions_and_drops_costs_no_start_over() {
    const A: &str = "pub data N : Type 0 where\n  z : N\n\npub data L (a : Type 0) : Type 0 where\n  nil : L a\n\npub len : {a : Type 0} → L a → N\nlen l = z\n\npub lone : N\nlone = z\n";
    const B: &str = "from incr.A use N, z\n\npub b : N\nb = z\n";
    const EDITED: &str =
        "from incr.A use N, z, nil, len\n\npub b : N\nb = z\n\npub c : N\nc = len nil\n";
    super::with_large_stack(|stack| {
        let tree = std::env::temp_dir().join(format!("antt-filled-drops-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        let over = |b: &str| -> BTreeMap<String, Served> {
            let texts = [
                (ROOT, "Lib", "pub mod A\npub mod B\n"),
                ("incr.A", "A", A),
                ("incr.B", "B", b),
            ];
            (texts.into_iter())
                .map(|(name, file, text)| {
                    let at = tree.join(format!("src/{file}.antt"));
                    std::fs::write(&at, text).expect("written");
                    let module = served(name, &at, text.to_string(), name == ROOT, stack);
                    (name.to_string(), module)
                })
                .collect()
        };
        let cache = tree.join("cache");
        assert!(check(&over(B), AtTickets::One, Some(&cache), true, stack).accepted());
        MENTIONS_AND_DROPS.set(Some(("incr.A", "lone")));
        let warm = check(&over(EDITED), AtTickets::One, Some(&cache), false, stack);
        MENTIONS_AND_DROPS.set(None);
        // (PREMISE: the implicit argument stays undetermined, so antt words what to write for it)
        let c = warm
            .module("incr.B")
            .expect("reported")
            .decls
            .iter()
            .find(|d| d.name == "c");
        assert!(c.is_some_and(|c| !c.obligations.is_empty()), "PREMISE");
        let started_over = warm.first_attempt.as_deref().map(|a| a.came_upon.clone());
        assert_eq!(started_over, None);
        let _ = std::fs::remove_dir_all(&tree);
    });
}

/// Of a chain of filled modules, an edit of the top one opens two below it, and the others when one of their items is needed. The run says what a run says that
/// opens all, of refusals and of axioms too, and leaves the same files. An edit of a module that nothing opens still moves what stands above it.
#[test]
fn a_filled_module_is_opened_when_it_is_needed() {
    const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
    const A: &str = "from incr.N use N, z\n\npub data T : Type 0 where\n  t : T\n\naxiom pub ax : N\n\nabbrev pub a : N\na = z\n\nunfoldable pub u : T\nu = t\n";
    const B: &str = "from incr.N use N\nfrom incr.A use T, a, ax, u\n\nabbrev pub U : Type 0\nU = T\n\nabbrev pub b : N\nb = a\n\npub shut : N\nshut = a\n\npub over : N\nover = ax\n\nunfoldable pub v : T\nunfolding u\nv = u\n";
    let link = |below: &str| {
        format!(
            "from incr.N use N\nfrom incr.{below} use U as U0, b as b0, shut as shut0, over as over0\n\nabbrev pub U : Type 0\nU = U0\n\nabbrev pub b : N\nb = b0\n\npub shut : N\nshut = shut0\n\npub over : N\nover = over0\n"
        )
    };
    let top = |more: &str| {
        format!(
            "from incr.N use N, z, s\nfrom incr.E use U, b, shut, over\n\npub x : N\nx = z\n{more}"
        )
    };
    super::with_large_stack(move |stack| {
        let tree = std::env::temp_dir().join(format!("antt-filled-late-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        let over = |a: &str, more: &str, too: &str| -> BTreeMap<String, Served> {
            let lib = "pub mod N\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\npub mod Top\npub mod Zop\n";
            let texts = [
                ("Lib", lib.to_string()),
                ("N", N.into()),
                ("A", a.into()),
                ("B", B.into()),
                ("C", link("B")),
                ("D", link("C")),
                ("E", link("D")),
                ("Top", top(more)),
                ("Zop", top(too).replace("incr.E", "incr.D")),
            ];
            for (file, text) in &texts {
                std::fs::write(tree.join(format!("src/{file}.antt")), text).expect("written");
            }
            (texts.into_iter())
                .map(|(file, text)| {
                    let at = tree.join(format!("src/{file}.antt"));
                    let root = file == "Lib";
                    let name = if root {
                        ROOT.into()
                    } else {
                        format!("{ROOT}.{file}")
                    };
                    (name.clone(), served(&name, &at, text, root, stack))
                })
                .collect()
        };
        ONLY_PUB_LINES.set(true);
        let kept = tree.join("kept");
        let first = check(&over(A, "", ""), AtTickets::Each, Some(&kept), true, stack);
        assert!(
            first.modules.iter().all(|m| m.stopped.is_none()),
            "{:#?}",
            said(&first)
        );
        let names_of_the_shut = |c: &LibraryChecked| -> Vec<String> {
            use crate::session::CheckedFile::Held;
            (c.modules.iter())
                .filter(|m| matches!(&m.checked_file, Held(how) if how.unopened()))
                .map(|m| m.name.clone())
                .filter(|name| name != "incr.Zop")
                .collect()
        };
        // (with the record of what was judged; and another state's files)
        let (judged, other) = (tree.join("judged"), tree.join("other"));
        super::edits::copy_dir(&kept, &judged);
        check(
            &over(A, "", ""),
            AtTickets::Each,
            Some(&judged),
            false,
            stack,
        );
        let (mut otherwise, at) = (over(A, "", ""), tree.join("src/C.antt"));
        let swapped = (link("B").replace("shut = shut0", "shut = over0"))
            .replace("over = over0", "over = shut0");
        otherwise.insert(
            "incr.C".into(),
            served("incr.C", &at, swapped, false, stack),
        );
        check(&otherwise, AtTickets::Each, Some(&other), true, stack);
        // what stays shut, and whether the check started over
        let checked = |a: &str, more: &str, too: &str| -> (Vec<String>, bool) {
            let modules = over(a, more, too);
            let run = |folder: &str, session_wanted: bool| {
                let cache = tree.join(folder);
                let _ = std::fs::remove_dir_all(&cache);
                super::edits::copy_dir(&kept, &cache);
                let c = check(
                    &modules,
                    AtTickets::Each,
                    Some(&cache),
                    session_wanted,
                    stack,
                );
                super::internal::none(super::internal::in_library(&c));
                let rests: Vec<_> = c.modules.iter().map(|m| m.rests_on.clone()).collect();
                ((said(&c), rests, files(&cache)), c)
            };
            let ((whole, _), (late, c)) = (run("whole", true), run("late", false));
            assert!(whole == late, "{more}: {:#?} for {:#?}", late.0, whole.0);
            // Over the record what stands beneath the edit is not read, but for A, which states an axiom. With another state's file at C's place, which has the length and
            // the `digest` line that were judged (as if it had come after the look at them), the run says the same, and starts over if it opens C.
            for foreign in [false, true] {
                let cache = tree.join("unread");
                let _ = std::fs::remove_dir_all(&cache);
                super::edits::copy_dir(&judged, &cache);
                let of_c = |dir: &Path| std::fs::read(dir.join("incr.C.oantt")).expect("written");
                if foreign {
                    let (mut then, now) = (of_c(&other), of_c(&cache));
                    assert!(then != now && then.len() == now.len(), "PREMISE");
                    let seal = crate::artifact::seal_of(&now).expect("a line");
                    then[..seal.len()].copy_from_slice(seal);
                    std::fs::write(cache.join("incr.C.oantt"), then).expect("written");
                }
                let it = check(&modules, AtTickets::Each, Some(&cache), false, stack);
                let rests: Vec<_> = it.modules.iter().map(|m| m.rests_on.clone()).collect();
                let but_handles = |said: &[String]| -> Vec<String> {
                    let short = |line: &String| {
                        let (name, rest) = line.split_once(" handles ").expect("said so");
                        format!("{name} {}", rest.split_once("] ").expect("a list").1)
                    };
                    said.iter().map(short).collect()
                };
                assert_eq!(but_handles(&said(&it)), but_handles(&whole.0), "{more}");
                assert!(
                    rests == whole.1 && (foreign || files(&cache) == whole.2),
                    "{more}"
                );
                let opens_c = !names_of_the_shut(&c).iter().any(|shut| shut == "incr.C");
                let over = c.first_attempt.is_some() || foreign && a == A && opens_c;
                assert_eq!(it.first_attempt.is_some(), over, "{more}");
                assert!(over || it.unread >= if a == A { 5 } else { 1 }, "{more}");
            }
            (names_of_the_shut(&c), c.first_attempt.is_some())
        };
        let shut = |a: &str, more: &str| {
            let (shut, started_over) = checked(a, more, "");
            assert!(!started_over, "{more}");
            shut
        };
        let three = ["incr.A", "incr.B", "incr.C"];
        assert_eq!(shut(A, "\npub y : N\ny = s shut\n"), three);
        // (an axiom under a body enters; what unfolds everywhere does, a type too; and a refusal shows them)
        assert_eq!(shut(A, "\npub y : N\ny = over\n"), ["incr.B", "incr.C"]);
        assert!(shut(A, "\npub y : N\ny = b\n").is_empty());
        assert!(shut(A, "\npub y : U → U\ny w = w\n").is_empty());
        assert!(shut(A, "\npub y : U\ny = z\n").is_empty());
        // (the modules above an edited one are judged by their files)
        let holds = "\npub y : Id N b z\ny = refl\n";
        assert!(shut(A, holds).is_empty());
        let moved = A
            .replace("use N, z", "use N, z, s")
            .replace("a = z", "a = s z");
        shut(&moved, holds);
        // (a table that was opened for one module gets what it reaches for the next)
        let plain = "\npub y : N\ny = s shut\n";
        let two = ["incr.A".to_string(), "incr.B".into()];
        assert_eq!(checked(A, plain, plain), (two.to_vec(), false));
        // A miss starts the check over: a name that is looked up under a shut module; a need where nothing can be opened; a file that is gone when it is needed.
        use crate::by_need::{LOOKS_UP, NOTHING_OPENS_LATE};
        LOOKS_UP.set(Some("incr.A.a"));
        assert!(checked(A, plain, "").1);
        LOOKS_UP.set(None);
        NOTHING_OPENS_LATE.set(true);
        assert!(checked(A, holds, "").1);
        NOTHING_OPENS_LATE.set(false);
        let cache = tree.join("gone");
        super::edits::copy_dir(&kept, &cache);
        REMOVES_AT_A_FILL.set(Some(cache.join("incr.A.oantt")));
        let modules = over(A, &format!("{holds}\npub w : N\nw = b\n"), "");
        let gone = check(&modules, AtTickets::Each, Some(&cache), false, stack);
        let cold = check(&modules, AtTickets::Each, None, true, stack);
        assert_eq!(
            (gone.first_attempt.is_some(), said(&gone)),
            (true, said(&cold))
        );
        // Under `allow_holes` the same modules stay shut. A file that is loaded for its hole opens what its items need.
        let under_the_flag = |modules: &BTreeMap<String, Served>, cache: &Path, whole: bool| {
            let (mut resolve, roots, opts) =
                session_over(modules, AtTickets::Each, Some(cache), whole, stack);
            let opts = CheckOptions {
                allow_holes: true,
                ..opts
            };
            let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            assert!(c.first_attempt.is_none());
            let holes: Vec<_> = (c.modules.iter().flat_map(|m| &m.decls))
                .filter(|d| !d.depends_on_holes.is_empty())
                .map(|d| (d.name.clone(), d.depends_on_holes.clone()))
                .collect();
            ((said(&c), holes, files(cache)), names_of_the_shut(&c))
        };
        let hole = "\npub h : N\nh = ?\n\npub k : N\nk = h\n";
        for (in_e, stay) in [("", &three[..]), (hole, &[])] {
            let with = |more: &str| {
                let mut modules = over(A, more, "");
                modules.get_mut("incr.E").expect("served").text += in_e;
                modules
            };
            let (late, whole) = (tree.join("holes-late"), tree.join("holes-whole"));
            _ = [&late, &whole].map(std::fs::remove_dir_all);
            under_the_flag(&with(""), &late, true);
            super::edits::copy_dir(&late, &whole);
            let (says, shut) = under_the_flag(&with(hole), &late, false);
            assert!(
                says == under_the_flag(&with(hole), &whole, true).0,
                "{in_e}"
            );
            assert_eq!(shut, stay);
        }
        ONLY_PUB_LINES.set(false);
        let _ = std::fs::remove_dir_all(&tree);
    });
}

#[test]
fn a_module_that_is_not_read_though_it_has_changed_is_seen() {
    let shows = [
        "over the record a run says",
        "over the record a run leaves other files",
    ];
    a_planted_fault_is_seen(Plant::EveryLineHolds, &shows, "");
}

/// Another run writes anew the file of a module that this run did not read at its turn and has opened since. The file that is made above it gets no mark that it cannot be judged apart.
#[test]
fn a_file_that_is_written_anew_beneath_leaves_no_mark_where_it_was_not_read() {
    super::with_large_stack(move |stack| {
        ONLY_PUB_LINES.set(true);
        let tree = std::env::temp_dir().join(format!("antt-filled-anew-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        let top = "from incr.L use T, t\n\npub x : T\nx = t\n";
        let texts = |more: &str| {
            let low = "pub data T : Type 0 where\n  t : T\n".to_string();
            let root = "pub mod L\npub mod Top\n".to_string();
            [("Lib", root), ("L", low), ("Top", format!("{top}{more}"))]
        };
        let cache = tree.join("cache");
        let modules = filled_tree(&tree, &texts(""), stack);
        check(&modules, AtTickets::Each, Some(&cache), false, stack);
        let modules = filled_tree(&tree, &texts("\npub y : T\ny = x\n"), stack);
        let (mut resolve, roots, mut opts) =
            session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
        ONLY_PUB_LINES.set(false);
        let (at, other) = (cache.join("incr.L.oantt"), cache.join("incr.Top.oantt"));
        opts.progress = Some(crate::session::Progress::to(move |event| {
            if let crate::session::Event::Begun { .. } = event {
                std::fs::copy(&other, &at).expect("copied");
            }
        }));
        let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
        assert!(c.accepted() && c.unread == 1 && c.first_attempt.is_none());
        let file = std::fs::read(cache.join("incr.Top.oantt")).expect("written");
        assert!(
            !crate::artifact::Header::parse(&file)
                .expect("it reads")
                .unowned
        );
        let _ = std::fs::remove_dir_all(&tree);
    });
}

/// A module that is not read enters unjudged only over the files over which it was judged. Here every line is made to hold, so `X` stands though `A` beneath it is made anew with another
/// body. The check starts over, and refuses what rests on `X`.
#[test]
fn a_module_that_is_not_read_does_not_stand_over_other_files() {
    super::with_large_stack(move |stack| {
        ONLY_PUB_LINES.set(true);
        let tree = std::env::temp_dir().join(format!("antt-filled-over-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        let cache = tree.join("cache");
        let run = |a: &str, more: &str| {
            // (an axiom keeps a module from being left unread)
            let n = "pub data N : Type 0 where\n  z : N\n  o : N\n\naxiom pub given : N\n";
            let uses = "from incr.A use N, z, a\n";
            let top = format!("{uses}from incr.X use p\n\npub q : Id N a z\nq = p\n{more}");
            let texts = [
                ("Lib", "pub mod A\npub mod X\npub mod Top\n".to_string()),
                ("A", format!("{n}\nabbrev pub a : N\na = {a}\n")),
                ("X", format!("{uses}\npub p : Id N a z\np = refl\n")),
                ("Top", top),
            ];
            let modules = filled_tree(&tree, &texts, stack);
            let c = check(&modules, AtTickets::Each, Some(&cache), false, stack);
            let top = c.module("incr.Top").expect("a root").all_admitted();
            (c.first_attempt.is_some(), top)
        };
        assert_eq!(run("z", ""), (false, true));
        crate::session::EVERY_LINE_HOLDS.set(true);
        let over_another = run("o", "-- edited\n");
        crate::session::EVERY_LINE_HOLDS.set(false);
        ONLY_PUB_LINES.set(false);
        assert_eq!(over_another, (true, false));
        let _ = std::fs::remove_dir_all(&tree);
    });
}

/// Over modules that are not read a refusal has the words of a run from nothing, and each module is told once. `P.c` is private to `P`, and is visited, since it states an
/// axiom; only modules that are not read lead to it.
#[test]
fn a_refusal_over_modules_that_are_not_read_is_worded_as_from_nothing() {
    const C: &str = "pub data T : Type 0 where\n  t : T\n\naxiom pub ax : T\n\npub g : T\ng = t\n";
    const OVER_C: &str =
        "from incr.P.c use T, g\n\nabbrev pub U : Type 0\nU = T\n\nabbrev pub f : U\nf = g\n";
    let over = |of: &str| {
        format!(
            "from incr.{of} use U as U0, f\n\nabbrev pub U : Type 0\nU = U0\n\nabbrev pub h : U\nh = f\n"
        )
    };
    let scenes = [
        vec![("P", format!("mod c\n{OVER_C}")), ("S", over("P"))],
        vec![
            ("P", "mod c\npub mod Q\n".to_string()),
            ("P.Q", OVER_C.to_string()),
            ("S", over("P.Q")),
        ],
    ];
    super::with_large_stack(move |stack| {
        let tree = std::env::temp_dir().join(format!("antt-filled-unread-{}", std::process::id()));
        for scene in scenes {
            let _ = std::fs::remove_dir_all(&tree);
            std::fs::create_dir_all(tree.join("src/P")).expect("a folder");
            let project = format!(r#"{{"name":"{ROOT}"}}"#);
            std::fs::write(tree.join("antt-project.json"), project).expect("written");
            let with = |more: &str| -> BTreeMap<String, Served> {
                let top = format!("from incr.S use h\n\npub ok : Type 1\nok = Type 0\n{more}");
                let root = "pub mod P\npub mod S\npub mod R\n".to_string();
                let texts = [("Lib", root), ("P.c", C.to_string()), ("R", top)];
                let texts: Vec<_> = texts.into_iter().chain(scene.clone()).collect();
                let at = |name: &str| tree.join(format!("src/{}.antt", name.replace('.', "/")));
                for (name, text) in &texts {
                    std::fs::write(at(name), text).expect("written");
                }
                (texts.into_iter())
                    .map(|(name, text)| {
                        let at = at(name);
                        let (root, below) = (name == "Lib", format!("{ROOT}.{name}"));
                        let name = if root { ROOT.to_string() } else { below };
                        (name.clone(), served(&name, &at, text, root, stack))
                    })
                    .collect()
            };
            ONLY_PUB_LINES.set(true);
            let cache = tree.join("cache");
            check(&with(""), AtTickets::Each, Some(&cache), false, stack);
            let edited = with("\npub bad : Type 1\nbad = h\n");
            let cold = check(&edited, AtTickets::Each, None, false, stack);
            let (mut resolve, roots, mut opts) =
                session_over(&edited, AtTickets::Each, Some(&cache), false, stack);
            ONLY_PUB_LINES.set(false);
            let told = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let hears = std::sync::Arc::clone(&told);
            opts.progress = Some(crate::session::Progress::to(move |event| {
                if let crate::session::Event::Done { module, .. } = event {
                    hears.lock().expect("held").push(module.to_string());
                }
            }));
            let warm = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            let of_r = |c: &LibraryChecked| {
                format!("{:?}", c.module("incr.R").map(|m| &m.decls[1].errors))
            };
            assert!(
                warm.unread > 0 && of_r(&cold).contains("out of reach"),
                "{}",
                of_r(&cold)
            );
            assert_eq!(of_r(&warm), of_r(&cold));
            assert_eq!(told.lock().expect("held").len(), warm.modules.len());
        }
        let _ = std::fs::remove_dir_all(&tree);
    });
}

/// What the gate runs.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn a_twentieth_of_the_edits_with_a_ticket_for_each_place() {
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneIn(20));
}

/// And with a plug-in that takes the table of an import only if it cites the module ([`ONLY_WHERE_CITED`]).
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn a_twentieth_of_the_edits_with_tables_taken_only_where_cited() {
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OneIn(20));
}

/// And with modules that are opened only when they are needed ([`ONLY_PUB_LINES`]).
#[test]
fn a_twentieth_of_the_edits_with_modules_that_are_opened_late() {
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneInWithPubLinesAlone(20));
}

#[test]
#[ignore = "minutes: run it by hand after a change to the cache"]
fn every_third_edit_with_modules_that_are_opened_late() {
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneInWithPubLinesAlone(3));
}

/// Every edit of a module that another holds by a `use` line alone: it uses nothing of what the line brings, so the plug-in takes no table,
/// and the other's file stands or falls by what antt itself read for the line. (A sample has next to none of these edits.)
#[test]
fn every_edit_of_what_a_use_line_alone_holds() {
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OfWhatALineAloneHolds);
}

/// The same, with an author's right sides under a host's signatures and patterns.
#[test]
fn every_edit_of_what_a_use_line_alone_holds_with_written_bodies_under_tickets() {
    the_edits_under_a_plug_in(AtTickets::AllButBodies, true, Which::OfWhatALineAloneHolds);
}

#[test]
#[ignore = "minutes: run it by hand after a change to the cache"]
fn every_third_edit_with_tables_taken_only_where_cited() {
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OneIn(3));
}

/// Every edit. For whoever changes the cache, the loader or what a checked file holds:
/// `cargo test -p antt-elab --lib -- --ignored tests::filled`.
#[test]
#[ignore = "minutes: run it by hand after a change to the cache (see the doc comment)"]
fn every_edit_with_a_ticket_for_each_place() {
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneIn(1));
}

#[test]
#[ignore = "minutes: run it by hand after a change to the cache"]
fn every_third_edit_with_one_ticket_for_each_group() {
    the_edits_under_a_plug_in(AtTickets::One, false, Which::OneIn(3));
}

/// An author's right sides under a host's signatures and patterns: Rattle's shape.
#[test]
#[ignore = "minutes: run it by hand after a change to the cache"]
fn every_third_edit_with_written_bodies_under_tickets() {
    the_edits_under_a_plug_in(AtTickets::AllButBodies, false, Which::OneIn(3));
}

/// The controls: the comparisons above are seen to find a difference. A fault is planted ([`Plant`]), and a fortieth of the
/// edits is gone through until one shows it, in a comparison that it is aimed at: one of `shows`, with `words` in what is said of it.
fn a_planted_fault_is_seen(plant: Plant, shows: &[&str], words: &str) {
    let (cited, which) = match plant {
        Plant::NoReadIsAskedOfWhatIsNotCited | Plant::NoReadIsAskedOfWhatAPlainNameHolds => {
            (true, Which::OfWhatALineAloneHolds)
        }
        _ => (false, Which::OneIn(40)),
    };
    let way = (AtTickets::Each, cited);
    let planted = std::thread::spawn(move || a_share_of_the_edits(way, which, (0, 1), plant));
    let t = planted.join().expect("the runs themselves go through");
    let (kind, what, rest) = t.wrong.first().cloned().unwrap_or_default();
    eprintln!(
        "EDITS-UNDER-A-PLUG-IN the control {plant:?}: seen at the edit number {}: {kind}: {what}: {rest:.300}",
        t.made
    );
    assert!(
        shows.contains(&what) && rest.contains(words),
        "{plant:?} was to show in one of {shows:?}, with {words:?}: {what:?}: {rest:?}"
    );
}

/// (Which of the two it was, a file or a record, the test cannot tell: the flag blinds both.)
#[test]
fn a_file_or_a_record_that_is_used_though_what_it_read_has_changed_is_seen() {
    let early = [
        "warm and cold say",
        "the kernels hold other items",
        "the folders hold other files",
    ];
    a_planted_fault_is_seen(Plant::NoReadIsAsked, &early, "");
}

#[test]
fn a_file_left_unopened_though_what_it_read_has_changed_is_seen() {
    let shows = [
        "a run that leaves files unopened says",
        "a run that leaves files unopened leaves other files",
    ];
    a_planted_fault_is_seen(Plant::NoReadIsAskedUnopened, &shows, "");
}

#[test]
fn a_file_that_is_held_by_a_use_line_alone_and_taken_though_that_has_changed_is_seen() {
    let shows = ["warm and cold say, of a module that does not cite the edited one"];
    a_planted_fault_is_seen(Plant::NoReadIsAskedOfWhatIsNotCited, &shows, "");
}

#[test]
fn a_file_that_is_held_by_reads_by_name_alone_and_taken_though_they_have_changed_is_seen() {
    let shows = ["warm and cold say, of a module that does not cite the edited one"];
    let plant = Plant::NoReadIsAskedOfWhatAPlainNameHolds;
    a_planted_fault_is_seen(plant, &shows, BY_A_PLAIN_NAME.0);
}

#[test]
fn a_file_that_brings_other_handles_than_a_fill_is_seen() {
    a_planted_fault_is_seen(Plant::OtherHandles, &["warm and cold say"], "Handle(1000)");
}

#[test]
fn a_file_left_unopened_that_brings_other_handles_than_a_fill_is_seen() {
    let shows = ["a run that leaves files unopened says"];
    a_planted_fault_is_seen(Plant::OtherHandlesUnopened, &shows, "Handle(1000)");
}

#[test]
fn a_run_that_fills_what_it_could_have_taken_is_seen() {
    let shows = ["modules were filled anew for nothing"];
    a_planted_fault_is_seen(Plant::NoFileIsThere, &shows, "incr.Base");
}

#[test]
fn a_pack_whose_records_are_installed_though_what_they_read_has_changed_is_seen() {
    let late = [
        "a run from the warm run's packs says",
        "the files written from the warm run's packs",
    ];
    a_planted_fault_is_seen(Plant::OldPacks, &late, "");
}

/// The texts of a tree under the test's plug-in, in `tree`: the first is the library's root, and `tree` holds its project file.
fn filled_tree(
    tree: &Path,
    texts: &[(&str, String)],
    stack: antt_terms::StackBudget,
) -> BTreeMap<String, Served> {
    std::fs::create_dir_all(tree.join("src")).expect("a folder");
    let project = format!(r#"{{"name":"{ROOT}"}}"#);
    std::fs::write(tree.join("antt-project.json"), project).expect("written");
    for (file, text) in texts {
        std::fs::write(tree.join(format!("src/{file}.antt")), text).expect("written");
    }
    (texts.iter())
        .map(|(file, text)| {
            let at = tree.join(format!("src/{file}.antt"));
            let root = *file == "Lib";
            let name = if root {
                ROOT.into()
            } else {
                format!("{ROOT}.{file}")
            };
            (name.clone(), served(&name, &at, text.clone(), root, stack))
        })
        .collect()
}

const N_OF_THE_TREE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";

/// A set lists the set of the module below it by its row. Nothing starts over where such a module is opened late.
#[test]
fn a_module_with_nested_sets_is_opened_late() {
    super::with_large_stack(move |stack| {
        let tree = std::env::temp_dir().join(format!("antt-filled-sets-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        let over = |kh: &str, x: &str| {
            let lib = "pub mod N\npub mod Lem\npub mod S1\npub mod S2\npub mod S3\npub mod S4\npub mod K\npub mod Top\n";
            let k = format!(
                "from incr.N use N, z\nfrom incr.S4 use R4\n\npub ruleset R5 = (R4)\n\npub kh : N\nkh = {kh}\n"
            );
            let top = format!("from incr.N use N, z\nfrom incr.K use kh\n\npub x : N\nx = {x}\n");
            let texts = [
                ("Lib", lib.to_string()),
                ("N", N_OF_THE_TREE.to_string()),
                (
                    "Lem",
                    "from incr.N use N\n\nabbrev pub same : (n : N) → Id N n n\nsame n = refl\n"
                        .to_string(),
                ),
                (
                    "S1",
                    "from incr.Lem use same\n\npub ruleset R1 = (same)\n".to_string(),
                ),
                (
                    "S2",
                    "from incr.S1 use R1\n\npub ruleset R2 = (R1)\n".to_string(),
                ),
                (
                    "S3",
                    "from incr.S2 use R2\n\npub ruleset R3 = (R2)\n".to_string(),
                ),
                (
                    "S4",
                    "from incr.S3 use R3\n\npub ruleset R4 = (R3)\n".to_string(),
                ),
                ("K", k),
                ("Top", top),
            ];
            filled_tree(&tree, &texts, stack)
        };
        ONLY_PUB_LINES.set(true);
        for (allow_holes, kh) in [(false, "z"), (true, "z"), (true, "?")] {
            let cache = tree.join("cache");
            let _ = std::fs::remove_dir_all(&cache);
            let run = |x: &str| {
                let modules = over(kh, x);
                let (mut resolve, roots, opts) =
                    session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
                let opts = CheckOptions {
                    allow_holes,
                    ..opts
                };
                check_modules(&roots, &mut resolve, opts).expect("the session opens")
            };
            run("z");
            let c = run("kh");
            assert!(c.first_attempt.is_none(), "{allow_holes} {kh}");
        }
        ONLY_PUB_LINES.set(false);
        let _ = std::fs::remove_dir_all(&tree);
    });
}

/// `e` comes to mention `dv` by unfolding `u0`, whose statement leads nowhere near it. So under `allow_holes` only the directory of `K`, which is loaded for its hole, names the module of `dv`.
/// If that module stayed shut, the load of `K` would be refused and `K` made from source.
#[test]
fn a_file_that_is_loaded_for_its_hole_opens_the_modules_that_its_directory_names() {
    super::with_large_stack(move |stack| {
        let tree = std::env::temp_dir().join(format!("antt-filled-named-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tree);
        let over = |top: &str| {
            let lib = "pub mod N\npub mod F\npub mod D3\npub mod D2\npub mod D1\npub mod D0\npub mod K\npub mod Top\n";
            let texts = [
                ("Lib", lib.to_string()),
                ("N", N_OF_THE_TREE.to_string()),
                ("F", "from incr.N use N, s\n\nabbrev pub f : N → N\nf n = s n\n".to_string()),
                ("D3", "from incr.N use N, z\n\npub dv : N\ndv = z\n".to_string()),
                ("D2", "from incr.N use N\nfrom incr.F use f\nfrom incr.D3 use dv\n\nunfoldable pub u2 : N\nu2 = f dv\n".to_string()),
                ("D1", "from incr.N use N\nfrom incr.D2 use u2\n\nunfoldable pub u1 : N\nunfolding u2\nu1 = u2\n".to_string()),
                ("D0", "from incr.N use N\nfrom incr.D1 use u1\n\nunfoldable pub u0 : N\nunfolding u1\nu0 = u1\n".to_string()),
                ("K", "from incr.N use N, z\nfrom incr.F use f\nfrom incr.D0 use u0\n\npub g : (a : N) → Id N a u0 → N\ng a p = a\n\npub e : N\nunfolding u0\ne = g (f _) refl\n\npub kh : N\nkh = ?\n".to_string()),
                ("Top", top.to_string()),
            ];
            filled_tree(&tree, &texts, stack)
        };
        ONLY_PUB_LINES.set(true);
        let cache = tree.join("cache");
        let run = |top: &str| {
            let modules = over(top);
            let (mut resolve, roots, opts) =
                session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
            let opts = CheckOptions {
                allow_holes: true,
                ..opts
            };
            check_modules(&roots, &mut resolve, opts).expect("the session opens")
        };
        let top = "from incr.N use N, z\nfrom incr.K use kh\n\npub x : N\nx = z\n";
        run(top);
        let c = run(&format!("{top}\npub y : N\ny = x\n"));
        let k = (c.modules.iter().find(|m| m.name == "incr.K")).expect("reported");
        assert!(!k.file_written && c.first_attempt.is_none());
        ONLY_PUB_LINES.set(false);
        let _ = std::fs::remove_dir_all(&tree);
    });
}
