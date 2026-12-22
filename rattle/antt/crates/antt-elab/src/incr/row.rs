// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table row as another group's elaboration sees it ([`Row`]) and as the cache hashes it ([`rhash`]).
//! The macro below writes both from ONE list of fields, so that elaboration cannot read a field that the
//! hash leaves out: a saved result that depended on one would not go stale.
//!
//! WHAT THIS DOES NOT PREVENT. A method of `Writer` that writes less than its field holds. Code that
//! orders the ids in a row: they are numbers of this run, and the hash leaves them out.
//! [`Blocks::shared_with`] compares a block's file, which the hash leaves out: [`rhash`] says why that
//! does no harm.

use crate::ast::{GlobalId, ImplicitBinder};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table, determined};
use crate::scope::GlobalKind;
use antt_terms::Globals;
use antt_text::hash::{Digest, Sha256};
use std::cell::RefCell;
use std::sync::Arc;

const HELD: &str = "what a row stands for is there when the row is hashed";

/// `listed`: the fields of [`Global`] that a [`Row`] has, each with its type there and how it is made from
/// the table's. The method of [`Writer`] that has the field's name writes it into the hash; they are
/// hashed in this order. `left_out`: every other field of `Global`. A field of `Global` in neither list
/// does not compile.
macro_rules! row {
    (
        listed { $( $(#[$doc:meta])* $field:ident: $ty:ty = |$x:ident| $make:expr; )* }
        left_out { $( $out:ident; )* }
    ) => {
        /// What the elaboration of another group may learn from a table row: the fields that the row's
        /// hash covers, under the names that they have in [`Global`].
        /// ```
        /// fn hashed(row: antt_elab::incr::row::Row<'_>) -> usize {
        ///     row.telescope.len()
        /// }
        /// ```
        /// ```compile_fail,E0609
        /// fn where_it_was_declared(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.site;
        /// }
        /// ```
        /// ```compile_fail,E0609
        /// fn its_modules_prefix(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.home;
        /// }
        /// ```
        /// ```compile_fail,E0616
        /// fn a_blocks_file(row: antt_elab::incr::row::Row<'_>) {
        ///     let _ = row.module.0[0].0.file;
        /// }
        /// ```
        #[derive(Clone, Copy)]
        pub struct Row<'a> {
            $( $(#[$doc])* pub $field: $ty, )*
        }

        impl<'a> Row<'a> {
            pub(crate) fn of(row: &'a Global) -> Row<'a> {
                // If rustc stops here and says that the pattern requires `..`, it does not: a field of
                // `Global` is in neither list of `row!` below. Put it in one.
                let Global { $( $field, )* $( $out: _, )* } = row;
                Row { $( $field: { let $x = $field; $make }, )* }
            }

            fn walk(&self, w: &Writer<'_>) {
                $( w.$field(self.$field); )*
            }
        }
    };
}

row! {
    listed {
        name: &'a String = |x| x;
        kind: GlobalKind = |x| *x;
        /// what the kernel admitted for it, or `Unadmitted`
        kernel: KernelRef = |x| *x;
        level_names: &'a Vec<String> = |x| x;
        level_bounds: &'a antt_text::copy::LevelBounds = |x| x;
        /// the leading Π-binders of the declared type, in order, `Some` for an implicit one
        telescope: &'a Arc<[Option<ImplicitBinder>]> = |x| x;
        /// per position of `telescope`: how an implicit one is determined
        determined: &'a Vec<Option<determined::How>> = |x| x;
        /// the `module _` blocks it was declared in
        module: Blocks<'a> = |x| {
            let ModulePrefix { blocks } = x;
            Blocks(blocks)
        };
        /// for a `ruleset`: its members in the order written; empty in every other row
        set: &'a crate::elab::Members = |x| x;
        /// for a definition: marked `unfoldable` where it is declared
        unfoldable: bool = |x| *x;
        /// [`crate::elab::Global::private`]
        private: bool = |x| *x;
        /// [`crate::elab::Global::axiom`]
        axiom: bool = |x| *x;
        /// [`crate::elab::Global::pattern`]
        pattern: bool = |x| *x;
        /// [`crate::elab::Global::instance`]
        instance: bool = |x| *x;
        /// [`crate::elab::Global::lends`]
        lends: &'a Vec<crate::elab::Listed> = |x| x;
    }
    left_out {
        // an edit above the declaration moves its span: with the span in the hash, each such edit would
        // look like a change of the row
        site;
        // read only to make the stable name of a row that stands for nothing in the kernel, by which a read
        // finds it (`incr::row_name`)
        home;
    }
}

/// The `module _` blocks that a name was declared in. The field is private: [`Blocks::shared_with`] is
/// the only question. (A block's file is no secret for that: asking with one made-up `mine` after
/// another finds it.)
#[derive(Clone, Copy)]
pub struct Blocks<'a>(&'a [(BlockId, u32, u32)]);

impl<'a> Blocks<'a> {
    /// For the core, which asks of a block's file what [`Blocks::shared_with`] asks.
    pub(crate) fn for_the_core(self) -> Vec<antt_tree::rows::Block> {
        crate::trees::rows::blocks(self.0)
    }

    /// How many parameters they have together.
    pub fn parameters(self) -> u32 {
        self.0.iter().map(|b| b.2).sum()
    }

    /// Whether the name takes what `passes` gives: its first blocks have that many level parameters.
    pub fn take(self, passes: &crate::ast::Passes) -> bool {
        ModulePrefix::first_takes(self.0, passes)
    }

    /// How many levels a line gives to the module, or the named block, in which the name was declared.
    pub fn levels_of_its_module(self) -> u32 {
        antt_tree::rows::Block::to_the_last_named(&self.for_the_core()).0
    }

    /// [`antt_tree::rows::Block::lines_may_give`]
    pub(crate) fn lines_may_give(self) -> impl Iterator<Item = (u32, u32)> + 'a {
        ModulePrefix::lines_may_give(self.0)
    }

    /// `mine`: the blocks that the declaration being elaborated stands in. If the name was declared under
    /// some of them: how many leading level parameters and context entries a use of it is applied to
    /// silently (spec §4.12 "a reference from inside the block to a sibling"). `None` if they share
    /// none: the name is met from outside its blocks and has its full type.
    pub fn shared_with(self, mine: &ModulePrefix) -> Option<(u32, u32)> {
        // the blocks both stand in: the common prefix (a name of an inner block met, after the
        // block closed, from the outer one is applied to the outer one's variables and takes
        // the inner one's parameters as arguments)
        let shared = (self.0.iter().zip(&*mine.blocks))
            .take_while(|(a, b)| a.0 == b.0)
            .count();
        if shared == 0 {
            return None;
        }
        let (levels, params) = self.0[..shared]
            .iter()
            .fold((0, 0), |(l, p), b| (l + b.1, p + b.2));
        Some((levels, params))
    }
}

/// The bytes that [`rhash`] hashes, while they are gathered. One method for each field of [`Row`], named
/// as the field is, writes that field.
struct Writer<'t> {
    table: &'t Table,
    globals: &'t Globals,
    buf: RefCell<Vec<u8>>,
}

impl Row<'_> {
    /// The sealed constant or the symbol by which a line that names it opens something.
    pub(crate) fn opens_by(&self) -> Option<antt_terms::syntax::DefId> {
        match (self.kind, self.kernel) {
            (_, KernelRef::Sealed(d)) | (GlobalKind::Bundle, KernelRef::Def(d)) => Some(d),
            _ => None,
        }
    }
}

impl Writer<'_> {
    fn s(&self, x: &str) {
        let mut b = self.buf.borrow_mut();
        b.extend_from_slice(&(x.len() as u64).to_le_bytes());
        b.extend_from_slice(x.as_bytes());
    }

    fn name(&self, name: &str) {
        self.s(name);
    }

    /// The sort or record that it belongs to goes in by NAME: ids are per-run.
    fn kind(&self, kind: GlobalKind) {
        match &kind {
            GlobalKind::Def => self.s("def"),
            GlobalKind::Sort => self.s("sort"),
            GlobalKind::Con { sort } => {
                self.s("con");
                self.s(&self.table.get(*sort).name);
            }
            GlobalKind::Record => self.s("record"),
            GlobalKind::Field {
                record,
                index,
                fixity,
                public,
                opened,
            } => {
                self.s("field");
                self.s(&self.table.get(*record).name);
                self.s(&index.to_string());
                self.s(&format!("{fixity:?}"));
                self.s(if *public { "pub" } else { "private" });
                if let Some(public) = opened {
                    self.s(if *public { "pub open" } else { "open" });
                }
            }
            GlobalKind::Lifted => self.s("lifted"),
            GlobalKind::Set => self.s("set"),
            GlobalKind::Bundle => self.s("bundle"),
            // (what a call is read by; what stands for the tactic's code is hashed with the row's kernel half)
            GlobalKind::Tactic(shapes, besides) => {
                self.s("tactic");
                self.s(&format!("{shapes:?}"));
                self.s(&format!("{besides:?}"));
            }
        }
    }

    fn kernel(&self, kernel: KernelRef) {
        // the kernel identity: admitted or not, and the interface hash of what was admitted (its
        // type; a declaration's whole derived content) — ids are per-run and stay out
        match kernel {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                // (a sealed constant's mention elaborates to a different term from a plain definition's, so the two must
                // hash apart)
                self.s(match kernel {
                    KernelRef::Sealed(_) => "ksealed",
                    _ => "kdef",
                });
                let iface_hash = self.table.hashes(self.globals).iface_hash(d);
                self.s(&format!("{:?}", iface_hash.expect(HELD)));
            }
            KernelRef::Sort(antt_terms::syntax::SortRef { data, sort }) => {
                self.s("ksort");
                self.s(&sort.to_string());
                let hash = self.table.hashes(self.globals).data_hash(data);
                self.s(&format!("{:?}", hash.expect(HELD)));
                for c in &self.globals.data(data).expect(HELD).cons {
                    self.s(&c.name);
                }
                if let Some(crate::elab::derived::SortDerived {
                    // (where in `Table::derived` this entry was found: the declaration's id is per-run,
                    // the sort's number is written above)
                    sort: _,
                    ap,
                    tails,
                    no_confusion,
                    diag,
                    no_confusion_fn,
                    below_ty,
                    below,
                    rec,
                    belows,
                    is_set,
                    discrete,
                    level_names,
                    kappa,
                }) = self.table.derived_for_sort((data.0, sort))
                {
                    let name = |d| self.globals.def(d).expect(HELD).name.to_string();
                    for (c, d) in ap {
                        self.s(&format!("ap {c} {}", name(*d)));
                    }
                    for (c, hs) in tails {
                        for (p, d) in hs {
                            self.s(&format!("tail {c} {p} {}", name(*d)));
                        }
                    }
                    for (tag, d) in [
                        ("noConfusion", no_confusion),
                        ("diag", diag),
                        ("noConfusionFn", no_confusion_fn),
                        ("Below", below_ty),
                        ("below", below),
                        ("recBelow", rec),
                        ("belows", belows),
                        ("set_by_fields", is_set),
                        ("discrete_by_fields", discrete),
                    ] {
                        self.s(&format!("{tag} {}", d.map(name).unwrap_or_default()));
                    }
                    self.s(&format!("levels {level_names:?} {kappa}"));
                }
            }
            KernelRef::Con(antt_terms::syntax::ConRef { data, con }) => {
                self.s("kcon");
                let hash = self.table.hashes(self.globals).data_hash(data);
                self.s(&format!("{con} {:?}", hash.expect(HELD)));
            }
            KernelRef::Record(r) => {
                self.s("krecord");
                let hash = self.table.hashes(self.globals).record_hash(r);
                self.s(&format!("{:?}", hash.expect(HELD)));
                for i in 0..self.globals.record(r).expect(HELD).fields.len() as u32 {
                    let row = self.table.field((r, i)).expect(HELD);
                    self.s(&format!("field {i} {}", self.table.get(*row).name));
                }
            }
            KernelRef::Set => self.s("kset"),
            // (the number counts this run's tactics and stays out; what stands for the code goes in)
            KernelRef::Tactic(number) => {
                self.s("ktactic");
                self.s(self.table.tactic_identity(number));
            }
            KernelRef::Unadmitted => self.s("unadmitted"),
            KernelRef::Waiting(_) => unreachable!(
                "the hash of a row that waits is the one that its module's checked file states, kept from the row's entering on"
            ),
        }
    }

    fn level_names(&self, level_names: &[String]) {
        for l in level_names {
            self.s(l);
        }
    }

    fn level_bounds(&self, bounds: &antt_text::copy::LevelBounds) {
        for (p, least) in bounds.iter() {
            self.s(&format!("{} at least {:?}", p.0, least.summands()));
        }
    }

    fn telescope(&self, telescope: &[Option<ImplicitBinder>]) {
        self.s(&format!("{telescope:?}"));
    }

    fn determined(&self, determined: &Vec<Option<determined::How>>) {
        self.s(&format!("{determined:?}"));
    }

    fn module(&self, Blocks(blocks): Blocks<'_>) {
        for (block, l, p) in blocks {
            let crate::elab::BlockId {
                // (per-run. `Blocks::shared_with` does compare it: `rhash`'s doc says why the number is enough)
                file: _,
                module: crate::scope::ModuleId(number),
            } = block;
            self.s(&format!("block {number} {l} {p}"));
        }
    }

    fn unfoldable(&self, unfoldable: bool) {
        self.s(if unfoldable { "unfoldable" } else { "" });
    }

    fn private(&self, private: bool) {
        self.s(if private { "private" } else { "" });
    }

    fn pattern(&self, pattern: bool) {
        self.s(if pattern { "pattern" } else { "" });
    }

    fn instance(&self, instance: bool) {
        self.s(if instance { "instance" } else { "" });
    }

    fn lends(&self, names: &[crate::elab::Listed]) {
        for crate::elab::Listed { name, way, fixity } in names {
            self.s(&format!("{name} {} {fixity:?}", way.join(".")));
        }
    }

    fn axiom(&self, axiom: bool) {
        self.s(if axiom { "axiom" } else { "" });
    }

    /// Each member by its direction, its stable name and its own interface hash: its signature, never its proof; a
    /// nested set's hash covers that set's members in turn. So a reader's `Scope` read of the set goes stale when the
    /// list, a direction, a member's signature or a nested set changes. (A member's
    /// group has ended or its module is loaded, so its hash may be asked.
    /// [`Table::rhash`] has worked it out before it came here: sets nest as deep as a text likes, so this does not recurse.)
    fn set(&self, set: &[crate::elab::SetEntry]) {
        for e in set {
            self.s(if e.back { "back" } else { "forth" });
            if !e.passes.is_empty() {
                self.s(&self.table.passes_said(self.globals, &e.passes));
                // (where a line stands says where its arguments mean something)
                for line in e.passes.rows().map(crate::ast::GlobalId) {
                    let line = self.table.whether_it_waits_or_not(line);
                    self.module(Blocks(&line.module.blocks));
                }
            }
            self.s(&self.table.stable_name(self.globals, e.member));
            self.s(&format!("{:?}", self.table.rhash_worked_out(e.member)));
        }
    }
}

#[cfg(test)]
thread_local! {
    /// How many times [`rhash`] has been worked out on this thread (a test's, to see that
    /// [`crate::elab::Table::rhash`]'s memo is what is asked).
    pub(crate) static RHASHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The INTERFACE-RECORD hash of a global (`rhash`): everything
/// the elaborator can learn about it short of the kernel's own terms — name, kind (with the
/// sort/record it belongs to by NAME), whether the kernel admitted it and under which kernel
/// interface hash, level names, implicit skeleton, determinedness, the module blocks it stands
/// in, and for a sort its constructors' names and derived-definition table, for a record its field globals — and NOT
/// its site (a span in the hash would make every byte-length change above it look like an
/// interface change). A reader whose `Scope` read of this global recorded another value must
/// re-elaborate. A block goes in by its number alone, because files are numbered afresh in every
/// run. The number is enough: every block is of the file that declares the row, whose module begins
/// the row's stable name.
/// The encoding is only required to be injective within ONE kernel
/// build (the build id is in every key), so it may use `Debug` forms of small enums.
///
/// Ask [`Table::rhash`], which keeps the answer. For the row of a `ruleset` there is no other way: it works the members'
/// hashes out first, and this function only looks them up.
pub fn rhash(table: &Table, globals: &Globals, g: GlobalId) -> Digest {
    rhash_of(table, globals, (g, table.get(g)))
}

/// The same, were `row` the row of `g`.
pub(crate) fn rhash_of(table: &Table, globals: &Globals, (g, row): (GlobalId, &Global)) -> Digest {
    #[cfg(test)]
    RHASHES.set(RHASHES.get() + 1);
    let w = Writer {
        table,
        globals,
        buf: RefCell::new(Vec::with_capacity(512)),
    };
    w.s("antt rhash 1");
    Row::of(row).walk(&w);
    // (for an admitted type, `Writer::kernel` has written these names)
    if row.kernel == KernelRef::Unadmitted
        && matches!(row.kind, GlobalKind::Sort | GlobalKind::Record)
    {
        table.members_of(g).for_each(|member| w.s(&member.name));
    }
    Sha256::digest(&w.buf.borrow())
}
