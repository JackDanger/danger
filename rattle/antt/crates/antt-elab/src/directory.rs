// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The directory of the admitted data declarations that the compiler of matches reads, and the borrowed form of it
//! that answers its questions. They stand in a file of their own so that the compiler
//! cannot reach past the questions: [`TableData`] notes a look for each answer, and its fields, like
//! [`DataDir`]'s, are private to this file.

use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{KernelRef, Table};
use crate::hash::Map;
use crate::scope::GlobalKind;

/// How a constructor field recurs into the signature being eliminated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Recursion {
    /// not a recursive field
    None,
    /// a sort of the signature (any sort of it, for a mutual signature): the eliminator's
    /// method binds a hypothesis right after the field
    Direct,
    /// `(z̄ : B̄) → X …`: the hypothesis is a function of the same `arity`
    Infinitary { arity: u32 },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldInfo {
    /// the field's name as declared, if the constructor's type names it (for case skeletons
    /// and goal displays; binding is positional)
    pub name: Option<String>,
    /// the field's binder, if it is implicit
    pub implicit: Option<ImplicitBinder>,
    pub recursive: Recursion,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConInfo {
    /// the constructor's entry in the elaborator's table
    pub global: GlobalId,
    /// without the named blocks around
    pub name: String,
    pub fields: Vec<FieldInfo>,
    /// dimension parameters after the fields: non-zero for a path constructor, whose case is a
    /// cube over them with the boundary's faces prescribed (an `elim` case binds them after the
    /// fields; clauses over such a sort are refused)
    pub dims: u32,
    /// a path constructor whose declared boundary mentions one of its own RECURSIVE fields
    /// (`dp y i [i = 0 ↦ ds y]`, `squash x y i [i = 0 ↦ x | …]`): read through the eliminator,
    /// such a face is the sibling case applied at that field's induction hypothesis — or, for a
    /// bare field, the hypothesis itself — so the case's cube type names hypotheses; false for a point
    /// constructor and for faces over external fields or earlier constructors only (`loop`,
    /// `merid a i`, a quotient's `eq a b r i [i = 0 ↦ cls a | …]`)
    pub faces_name_hyp: bool,
    /// some face of the declared boundary IS one of the constructor's own recursive fields, bare
    /// (`dp x i [ i = 1 ↦ x ]`): beneath SOLVED index equations (matches §7.9) no case for it can be admitted
    pub face_is_rec_field: bool,
}

impl ConInfo {
    /// Whether its name alone is a pattern: it has no explicit field and no dimension.
    pub(crate) fn is_bare(&self) -> bool {
        self.dims == 0 && self.fields.iter().all(|f| f.implicit.is_some())
    }
}

/// The constructors of data sorts, by the scope checker's identities. The session implements it
/// from its table of admitted declarations.
pub trait DataInfo {
    /// The constructors of a sort in declaration order — the order of an eliminator's methods.
    fn constructors(&self, sort: GlobalId) -> &[ConInfo];
}

/// The directory of the admitted data declarations, keyed by [`GlobalId`]. It
/// is part of the session's [`Table`] and covers the first `covered()` rows in the order they were
/// FILLED; [`Table::index_data`] extends it, and says when the session calls it. An entry depends
/// only on its own row (a sort's or constructor's row is never written after it is filled) and
/// the kernel's declaration, never on when it is made.
#[derive(Default, PartialEq)]
pub struct DataDir {
    cons: Map<GlobalId, Vec<ConInfo>>,
    con_sort: Map<GlobalId, GlobalId>,
    sig_size: Map<GlobalId, usize>,
    names: Map<GlobalId, String>,
    /// the table's global for each kernel sort, for reading a value's head back
    by_sort: Map<antt_terms::syntax::SortRef, GlobalId>,
    conref: Map<GlobalId, antt_terms::syntax::ConRef>,
    /// the inverse of `conref`
    by_conref: Map<antt_terms::syntax::ConRef, GlobalId>,
    covered: usize,
}

/// Without the two tables keyed by the kernel's references, which have no order to print them
/// in. `by_conref` is the inverse of `conref`; two directories that differ in `by_sort` alone print
/// alike.
impl std::fmt::Debug for DataDir {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DataDir")
            .field("cons", &self.cons)
            .field("con_sort", &self.con_sort)
            .field("sig_size", &self.sig_size)
            .field("names", &self.names)
            .field("conref", &self.conref)
            .field("covered", &self.covered)
            .finish_non_exhaustive()
    }
}

impl DataDir {
    /// How many of the table's filled rows the directory covers, in the order they were filled.
    pub(crate) fn covered(&self) -> usize {
        self.covered
    }

    /// Extend the directory to the end of `filled`: the ids of the table's filled rows in the order
    /// they were filled, from the first on. `rows`: the table's cells, by id.
    pub(crate) fn catch_up(
        &mut self,
        (first, rows): (u32, &[crate::elab::RowCell]),
        filled: &[GlobalId],
        globals: &antt_terms::Globals,
    ) {
        assert!(
            self.covered <= filled.len(),
            "internal error in the compiler of matches: the table has fewer rows than its directory of data declarations covers; this is a bug in antt, not in the file being checked: please report this"
        );
        let from = self.covered;
        // the sorts that gained a constructor: their lists are put back in the kernel's order
        let mut touched: Vec<GlobalId> = Vec::new();
        for &gid in &filled[from..] {
            let g = rows[(gid.0 - first) as usize].get().unwrap_or_else(|| {
                panic!("internal error in the compiler of matches: row {} of the table is on the list of filled rows and is empty; this is a bug in antt, not in the file being checked: please report this", gid.0)
            });
            if let (GlobalKind::Con { sort }, KernelRef::Con(_)) = (&g.kind, g.kernel) {
                touched.push(*sort);
            }
            match (&g.kind, g.kernel) {
                (GlobalKind::Sort, KernelRef::Sort(s)) => {
                    self.names.insert(gid, g.name.clone());
                    self.by_sort.insert(s, gid);
                    self.cons.entry(gid).or_default();
                    #[expect(clippy::disallowed_methods, reason = "the directory of every data type. It is filled on no one group's behalf; TableData notes a look for each answer, and the hash of a sort's or a constructor's row holds its declaration's hash (which covers the fields' names, as the names of bound variables)")]
                    let d = globals
                        .data(s.data)
                        .expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                    self.sig_size.insert(gid, d.sorts.len());
                }
                (GlobalKind::Con { sort }, KernelRef::Con(c)) => {
                    self.con_sort.insert(gid, *sort);
                    self.conref.insert(gid, c);
                    let first = *self.by_conref.entry(c).or_insert(gid);
                    debug_assert_eq!(first, gid, "one table row per kernel constructor");
                    #[expect(clippy::disallowed_methods, reason = "as on the arm for a sort, above")]
                    let d = globals.data(c.data).expect("internal error in the compiler of matches: a table row names a data declaration the kernel does not hold; this is a bug in antt: please report this");
                    let decl = &d.cons[c.con as usize];
                    let terms = globals.terms();
                    let fields = (0..decl.fields.len())
                        .map(|k| {
                            let (fname, _) = terms.field(decl.fields, k);
                            let fname = terms.name_str(fname).to_string();
                            let recursive = match decl.kinds[k] {
                                antt_terms::data::FieldKind::Ext => Recursion::None,
                                antt_terms::data::FieldKind::Rec { arity: 0, .. } => {
                                    Recursion::Direct
                                }
                                antt_terms::data::FieldKind::Rec { arity, .. } => {
                                    Recursion::Infinitary { arity }
                                }
                            };
                            FieldInfo {
                                name: (fname != "_").then_some(fname),
                                implicit: g.telescope.get(k).cloned().flatten(),
                                recursive,
                            }
                        })
                        .collect();
                    // (a face term is scoped in the parameters, then all the fields, then the
                    // dimensions; recursive field `k` is level `params + k` there)
                    let faces_name_hyp = decl.path.as_ref().is_some_and(|p| {
                        let np = d.params.len() as u32;
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        (0..decl.fields.len()).any(|k| {
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                                && (p.boundary.iter()).any(|(_, face)| {
                                    crate::elab::derived::mentions(
                                        terms,
                                        *face,
                                        depth,
                                        np + k as u32,
                                    )
                                })
                        })
                    });
                    // (some face IS a bare recursive field: `dp x i [ i = 1 ↦ x ]`)
                    let face_is_rec_field = decl.path.as_ref().is_some_and(|p| {
                        let np = d.params.len() as u32;
                        let depth = np + decl.fields.len() as u32 + decl.dims;
                        (0..decl.fields.len()).any(|k| {
                            matches!(decl.kinds[k], antt_terms::data::FieldKind::Rec { .. })
                                && (p.boundary.iter()).any(|(_, face)| {
                                    matches!(terms.get(*face), antt_terms::syntax::Tm::Var(ix)
                                        if ix.0 == depth - 1 - (np + k as u32))
                                })
                        })
                    });
                    self.cons.entry(*sort).or_default().push(ConInfo {
                        global: gid,
                        name: antt_text::names::bare(&g.name).into(),
                        fields,
                        dims: decl.dims,
                        faces_name_hyp,
                        face_is_rec_field,
                    });
                }
                _ => {}
            }
        }
        // methods are peeled off the eliminator's type in the KERNEL's constructor order
        // (a declaration's constructors are filled one after another, so this removes every repeat)
        touched.dedup();
        for sort in touched {
            if let Some(cons) = self.cons.get_mut(&sort) {
                let conref = &self.conref;
                cons.sort_by_key(|c| conref.get(&c.global).map_or(u32::MAX, |r| r.con));
            }
        }
        self.covered = filled.len();
    }

    /// Whether a row filled since the directory was last extended is an admitted sort or
    /// constructor — one the directory should hold and does not.
    fn behind(&self, (first, rows, filled): (u32, &[crate::elab::RowCell], &[GlobalId])) -> bool {
        (filled[self.covered..].iter())
            .filter_map(|g| rows[(g.0 - first) as usize].get())
            .any(|g| {
                matches!(
                    (&g.kind, g.kernel),
                    (GlobalKind::Sort, KernelRef::Sort(_))
                        | (GlobalKind::Con { .. }, KernelRef::Con(_))
                )
            })
    }
}

/// A borrowed view of the table's [`DataDir`] that answers [`DataInfo`] from it. Each question notes a
/// look at the row that it asks about or finds ([`crate::incr::Recorder::looked_at`]), and
/// `constructors` also at each constructor's. When the group ends, the session makes each look a read
/// in the group's record.
pub struct TableData<'t> {
    table: &'t Table,
    rec: &'t crate::incr::Recorder,
}

impl<'t> TableData<'t> {
    /// # Panics
    /// If a row filled since the table's directory was extended is an admitted sort or constructor:
    /// rows were entered and [`Table::index_data`] was not called before compiling against them.
    /// (It reaches the session's task boundary and rejects the declaration.)
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "an assertion that the directory of data declarations is up to date, and the borrow of it: TableData notes a look for each answer"
    )]
    pub fn new(table: &'t Table, rec: &'t crate::incr::Recorder) -> TableData<'t> {
        assert!(
            !table.data_dir.behind(table.cells()),
            "internal error in the compiler of matches: its directory of data declarations covers {} of the table's {} filled rows, and one filled since is a sort or constructor; this is a bug in antt, not in the file being checked: please report this",
            table.data_dir.covered,
            table.cells().2.len()
        );
        TableData { table, rec }
    }

    /// The directory that has the row `g`.
    #[expect(
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        reason = "as `TableData::new`"
    )]
    fn dir(&self, g: GlobalId) -> &'t DataDir {
        &self.table.part(g).0.data_dir
    }

    #[expect(
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        reason = "as `TableData::new`"
    )]
    fn by_sort(&self, s: antt_terms::syntax::SortRef) -> Option<&'t GlobalId> {
        (self.table.about_data(s.data.0)).find_map(|part| part.data_dir.by_sort.get(&s))
    }

    /// Notes a look at `found`. On a miss, at the first sort of declaration `data`: a miss tells the caller
    /// that the declaration has no sort or constructor of that number.
    fn by_kernel_id(
        &self,
        found: Option<&GlobalId>,
        data: antt_terms::syntax::DataId,
    ) -> Option<GlobalId> {
        let first = antt_terms::syntax::SortRef { data, sort: 0 };
        let by_now = |row: Option<&GlobalId>| self.table.listed_by_now(*row?);
        let found = by_now(found);
        if let Some(row) = found.or_else(|| by_now(self.by_sort(first))) {
            self.rec.looked_at(row);
        }
        found
    }

    pub fn global_of_sort(&self, s: antt_terms::syntax::SortRef) -> Option<GlobalId> {
        self.by_kernel_id(self.by_sort(s), s.data)
    }

    pub fn con_ref(&self, con: GlobalId) -> Option<antt_terms::syntax::ConRef> {
        self.rec.looked_at(con);
        self.dir(con).conref.get(&con).copied()
    }

    /// The scope global of a kernel constructor (the inverse of [`Self::con_ref`]).
    pub fn global_of_conref(&self, c: antt_terms::syntax::ConRef) -> Option<GlobalId> {
        #[expect(
            clippy::disallowed_fields,
            clippy::disallowed_methods,
            reason = "as `TableData::new`"
        )]
        let found =
            (self.table.about_data(c.data.0)).find_map(|part| part.data_dir.by_conref.get(&c));
        self.by_kernel_id(found, c.data)
    }

    /// The constructor of the sort `sort` that was declared under the bare name `name`. One look, at the sort's row, whose hash holds the name
    /// of each of its declaration's constructors ([`crate::incr::row`]): so a "no" is looked at again if the type gains one.
    pub fn constructor_named(&self, sort: GlobalId, name: &str) -> Option<GlobalId> {
        self.rec.looked_at(sort);
        let con = self
            .dir(sort)
            .cons
            .get(&sort)?
            .iter()
            .find(|c| c.name == name)?;
        Some(con.global)
    }

    /// Of the constructors of the sort `sort` that a bare word can match, those with no explicit field and no dimension, the one whose declared name is nearest to `name`
    /// ([`crate::nearest`]), with that name. A name of two or three characters takes instead the first declared that is one edit away, if both begin with a capital. A name of one character takes none.
    pub(crate) fn bare_constructor_near(
        &self,
        sort: GlobalId,
        name: &str,
    ) -> Option<(String, GlobalId)> {
        self.rec.looked_at(sort);
        // (one character: `B` beside `A` is a variable's ordinary name)
        name.chars().nth(1)?;
        let mut bare = (self.each_looked_at(sort)?.iter())
            .filter(|c| c.is_bare())
            .map(|c| (c.name.as_str(), c.global));
        if name.chars().nth(3).is_none() {
            let capital = |it: &str| it.starts_with(char::is_uppercase);
            let near =
                |it: &str| capital(name) && capital(it) && crate::nearest::one_edit(name, it);
            return (bare.find(|it| near(it.0))).map(|(near, c)| (near.to_string(), c));
        }
        crate::nearest::nearest(name, bare).map(|(_, near, c)| (near.to_string(), c))
    }

    /// Whether `sort` has a constructor with no explicit field, each of its constructors begins with a Latin capital, and `name` has more than one character.
    pub(crate) fn all_capitals(&self, sort: GlobalId, name: &str) -> bool {
        self.rec.looked_at(sort);
        name.chars().nth(1).is_some()
            && self.each_looked_at(sort).is_some_and(|all| {
                all.iter().any(|c| c.is_bare())
                    && (all.iter()).all(|c| c.name.starts_with(|it: char| it.is_ascii_uppercase()))
            })
    }

    /// The constructors of `sort`, each listed as read: for an answer that turns on which fields are implicit, which only a constructor's own row holds.
    fn each_looked_at(&self, sort: GlobalId) -> Option<&Vec<ConInfo>> {
        let all = self.dir(sort).cons.get(&sort)?;
        all.iter().for_each(|c| self.rec.looked_at(c.global));
        Some(all)
    }

    /// A constructor's description by its own global id.
    pub fn constructors_of_any(&self, con: GlobalId) -> Option<&ConInfo> {
        self.rec.looked_at(con);
        let sort = self.dir(con).con_sort.get(&con)?;
        self.dir(*sort)
            .cons
            .get(sort)?
            .iter()
            .find(|c| c.global == con)
    }
}

impl DataInfo for TableData<'_> {
    fn constructors(&self, sort: GlobalId) -> &[ConInfo] {
        self.rec.looked_at(sort);
        let cons = self
            .dir(sort)
            .cons
            .get(&sort)
            .map_or(&[][..], Vec::as_slice);
        for c in cons {
            self.rec.looked_at(c.global);
        }
        cons
    }
}
