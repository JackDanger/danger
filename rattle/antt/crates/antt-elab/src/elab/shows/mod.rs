// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core has found, shown in words: contexts with their display names, goals, hovers, refusals.

pub(crate) use super::*;
pub(crate) mod blanks_bound_once;
mod call_words;
pub(crate) mod cubical;
pub(crate) mod decl;
pub(crate) mod kcx;
pub(crate) mod lift;
mod lookup;
pub(crate) mod meta;
pub(crate) mod read_again;
pub(crate) mod refused;
mod shown_as_variables;
pub(crate) mod shown_helpers;
mod suggests;
mod tactic;
pub(crate) mod term;
pub(crate) mod tidy;
pub(crate) mod told;
use kcx::*;
pub(crate) use kcx::{Env, KCxt, Lvl, Reader, Theory, Val, View, view, view_unless_defined};
pub(crate) mod matches_sem;
mod patterns;
pub(crate) mod unfold;
pub(crate) mod unify;
pub(crate) mod written_out;
use crate::ast::{self, ArgLabel, Ast, BinderId, GlobalId, ImplicitBinder, TmRef};
use crate::hash::{Map, Set};
use crate::message::{Part, Parts};
use crate::span::Span;
use crate::token::{TokIx, Tokens};
use crate::values::lets::{ByPlaces, LetsHere, Variables};
use antt_terms::level::{Level as KLevel, LevelParam};
use antt_terms::syntax::{DataId, DefId, Name, RecordId, SortRef, Terms, Tm, TmId};
use error::{EResult, ElabError, ElabErrorKind};
use std::rc::Rc;

impl<'a> Elab<'a> {
    /// [`seen::Seen::data_read`].
    pub fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
        self.seen.data_read(id)
    }

    /// [`seen::Seen::copier`], also told what hides an item of the module at this declaration ([`Place`]).
    #[expect(
        clippy::disallowed_methods,
        reason = "as Seen::copier: each caller says why it needs no read, or calls Seen::printed"
    )]
    pub(crate) fn copier(&self) -> antt_text::copy::Copier<'a> {
        self.seen.at_place(self.seen.copier(), &self.place())
    }

    /// [`Place`], of this declaration.
    pub(crate) fn place(&self) -> Place {
        Place {
            where_names: self.where_names.clone(),
            declared: self.declared.clone(),
            blocks: self.modules.clone(),
            level_bounds: self.level_bounds.clone(),
            opened: self.opened_here().clone(),
            symbols: self.body_symbols.borrow().clone(),
            read: self.bodies_read.clone(),
            written: Default::default(),
            variables: Default::default(),
            unnameable: Default::default(),
            helpers: Default::default(),
            metas: self.metas.numbers(),
            untried: false,
            supposes: true,
            calls_stay: false,
            named_bare: self.named_bare.clone(),
        }
    }

    /// Brings [`Elab::bodies_read`] up to date. Called where something is about to be shown.
    pub(crate) fn note_reads(&self, st: &mut Reader<'_, '_>) {
        self.bodies_read.note(&st.reads());
    }

    /// [`Self::opened`] and [`Self::where_names`], for the display's question about a binder's name ([`kept_from_an_unwritable_binder`]).
    pub(crate) fn brought_here(&self) -> BroughtHere {
        use std::sync::Arc;
        let mut last = self.brought_last.borrow_mut();
        let same = |it: &BroughtHere| {
            Arc::ptr_eq(&it.opened, self.opened_here())
                && Arc::ptr_eq(&it.where_names, &self.where_names)
        };
        let new = || BroughtHere {
            opened: self.opened_here().clone(),
            where_names: self.where_names.clone(),
            words: Default::default(),
        };
        let it = last.take().filter(same).unwrap_or_else(new);
        last.insert(it).clone()
    }

    /// Sets [`Self::where_names`] and [`Self::where_arenas`] from the clauses of the functions that this elaborator is for. To be called before
    /// any of them is elaborated.
    pub fn read_where_names(
        &mut self,
        functions: impl Iterator<Item = &'a [crate::scope::Clause]>,
    ) {
        let functions: Vec<_> = functions.collect();
        self.where_names = where_names(|name| self.text(name), functions.iter().copied());
        let mut todo = functions;
        while let Some(clauses) = todo.pop() {
            for g in clauses.iter().flat_map(|c| &c.where_) {
                self.where_arenas.push(&g.ast);
                if let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind {
                    todo.push(clauses);
                }
            }
        }
    }

    /// A kernel item's name as a sentence about this declaration states it, ready to stand between backticks: as a term that is printed about the
    /// declaration would write it. An item of the module being checked is bare, unless the group binds a variable of that name somewhere. An item that the header
    /// brings is written in the best way that the header gives and that no `where`-bound function hides. (A way whose first name the group's text
    /// binds anew somewhere is none while the group is checked: `Admit::rebinds`.) Any other is whole ([`Self::whole_name_said`]), or, where no path
    /// leads to its module, stated through a module that passes it on or in the mark.
    pub fn said(&self, name: &str) -> Said {
        self.stated(None, name)
    }

    /// [`Self::said`] for a sentence about a place whose context is `cx`, of an item that the reader did not write
    /// there (the data type that owns a constructor, the record type of a value). Where a variable that can be
    /// written there hides a way to write it, or that way's first segment, the next way counts too, as in a term that
    /// is printed there.
    pub fn said_in(&self, cx: &Cx, name: &str) -> Said {
        self.stated(Some(cx), name)
    }

    /// [`Self::said`] of an item that the asker holds, and not its name alone. So the ways that go down from a module's start count too, as they do in a term that is
    /// printed: `Q.T.Below` for what is derived for `T`, `Z.K.x` under `use lib as Z`.
    pub(crate) fn said_of(&self, item: KernelRef, name: &str) -> Said {
        use antt_text::copy::Referent;
        let item = match item {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Referent::Def(d),
            KernelRef::Sort(s) => Referent::Sort(s),
            KernelRef::Con(c) => Referent::Con(c),
            KernelRef::Record(r) => Referent::Record(r),
            _ => return self.said(name),
        };
        // (Two constructors that share a name share their whole name, and the header's texts go by that name: so each of them may be the other's. Such a one is written
        // behind its data type, as in a term that is printed. So is one that no path leads to, if its type is passed on.)
        if let Referent::Con(c) = item
            && (self.seen.con_shares_its_name(c)
                || self.said_by_the_ways_to(item, name).is_a_mark())
            && let Some(decl) = self.data_read(c.data)
        {
            let sort = decl.con(c).sort;
            let its_type = antt_terms::syntax::SortRef { data: c.data, sort };
            let behind =
                self.said_by_the_ways_to(Referent::Sort(its_type), &decl.sorts[sort as usize].name);
            let own = name.rsplit('.').next().unwrap_or(name);
            if !behind.is_a_mark() {
                return Said::ready(format!("{behind}.{}", crate::names::shown(own)));
            }
            let (place, first) = (self.place(), antt_text::show::first_name);
            let free =
                |it: &&str| !(self.seen).means_something_of_the_declaration(&place, first(it));
            let mut texts = (self.seen).texts_before_a_constructor(&decl.sorts[sort as usize].name);
            let text = texts.find(free).map(Into::into);
            if let Some(text) =
                text.or_else(|| self.seen.by_a_line(&place, Referent::Sort(its_type)))
            {
                return Said::ready(crate::names::shown(&format!("{text}.{own}")).into_owned());
            }
            if let Some(antt_text::show::Spelling::OutOfReach(ways)) =
                self.seen.out_of_reach(&decl.sorts[sort as usize].name)
                && let Some(way) = ways.first()
            {
                return Said::ready(self.whole_name_said(&format!("{}.{own}", way.path())));
            }
        }
        self.said_by_the_ways_to(item, name)
    }

    /// [`Self::said_of`], but for what it does for a constructor that shares its name.
    fn said_by_the_ways_to(&self, item: antt_text::copy::Referent, name: &str) -> Said {
        use antt_text::show::Spelling;
        let (ways, own) = self.seen.ways_to(item, name);
        let place = self.place();
        // ([`Self::free_way`]'s test, with no context: so whatever the declaration binds anywhere counts)
        let bound = |text: &str| self.seen.means_something_of_the_declaration(&place, text);
        let free = ways.into_iter().find(|way| {
            let text = way.text(name);
            let first = antt_text::show::first_name(&text);
            !bound(&text) && !bound(first)
        });
        match free {
            // (What follows a qualifier for a module above the item's own goes down through modules, and a `mod` line on the way may be private: asked as for a term.)
            Some(Spelling::Behind(_, from))
                if own.is_some_and(|own| own > from) && self.seen.out_of_reach(name).is_some() =>
            {
                self.said(name)
            }
            Some(way) => Said::ready(crate::names::shown(&way.text(name)).into_owned()),
            None => self.said(name),
        }
    }

    fn stated(&self, cx: Option<&Cx>, name: &str) -> Said {
        use antt_text::show::Spelling;
        if let Some(text) = self.free_way(cx, name) {
            return Said::ready(crate::names::shown(text).into_owned());
        }
        // (as in a term: where no path leads from this module to the item's own, it is stated through a module that passes it on, or in the mark)
        match self.seen.out_of_reach(name) {
            Some(Spelling::Through(path)) => Said::ready(self.whole_name_said(&path)),
            Some(Spelling::OutOfReach(_)) => Said(self.seen.out_of_reach_mark(name), true),
            _ => Said::ready(self.whole_name_said(name)),
        }
    }

    /// The whole name `name` of a kernel item, or a whole path that stands for one, as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is
    /// spelled like its first segment, as in a term that is printed here ([`seen::Seen::hides_a_library`]). The question is listed as read.
    pub(crate) fn whole_name_said(&self, name: &str) -> String {
        let name = &*self.seen.by_the_mounts(name);
        let hidden = (name.split_once('.'))
            .is_some_and(|(first, _)| self.seen.hides_a_library(&self.place(), first));
        match hidden {
            true => crate::names::written_behind_package(name),
            false => crate::names::shown(name).into_owned(),
        }
    }

    /// The best of the texts that stand for the kernel item `name` in this module ([`antt_text::show::Home::texts`]) that is hidden by no variable which
    /// can be written at a place whose context is `cx` (with no `cx`: by none that the group binds anywhere), and by no `where`-bound function.
    /// Such a one hides a text that a reader takes for it, or whose first segment a reader does.
    fn free_way<'n>(&self, cx: Option<&Cx>, name: &'n str) -> Option<&'n str>
    where
        'a: 'n,
    {
        let variables: Vec<_> = (cx.into_iter())
            .flat_map(|cx| cx.writable(self).into_iter().flatten())
            .chain((cx.into_iter()).flat_map(|cx| cx.reach().bound_with_no_entry()))
            .map(|n| self.terms().name_str(n))
            .collect();
        let bound = |text: &str| {
            self.where_names.iter().any(|n| **n == *text)
                || variables.iter().any(|n| **n == *text)
                || (cx.is_none() && self.seen.the_group_binds(text))
        };
        (self.seen.texts(name)).find(|text| {
            let first = antt_text::show::first_name(text);
            !bound(text) && !bound(first)
        })
    }

    /// The spelling by which a text can name the kernel item `name` at a place whose context is `cx`. `None` if it is neither declared in
    /// this module nor given a spelling by a `use` line, or if a variable that can be written there, a `where`-bound function, or something else that a
    /// reader takes its first name for, hides each such spelling or its first segment ([`Self::said_in`]'s test).
    pub(crate) fn can_write<'n>(&self, cx: &Cx, name: &'n str) -> Option<&'n str>
    where
        'a: 'n,
    {
        // (A dotted text that no `use` line gave is one that antt made under a declaration of this module, `ve.@3`, `f.@where.go`, and no text can
        // write it.)
        let own = self.seen.in_its_block(name);
        (self.free_way(Some(cx), name)).filter(|text| {
            !(self.seen.short(name).ends_with(text) && text.ends_with(own) && own.contains('.'))
        })
    }

    /// Why sort `s` has no derived definition (§6.7), as a clause that
    /// reads after the sort's name ("`Y` …"), with which case it is. Two families, told apart
    /// by the declaration's shape — the test derived.rs applies when it decides what to generate:
    /// the signature does not QUALIFY (a higher inductive type or one declared with
    /// one: nothing; or its host asked for none, and its entry is empty), or it qualifies — and then its
    /// generated definitions were REFUSED when it was declared (that declaration's own error says
    /// which and why), since an admitted qualifying signature gets its entry at once
    /// (`session::admit`) and an import's or a cached module's entry travels with it.
    pub fn underived(&self, s: SortRef) -> (UnderivedWhy, String) {
        let Some(decl) = self.data_read(s.data) else {
            return (
                UnderivedWhy::Refused,
                "was not admitted, so nothing is derived for it".into(),
            );
        };
        let higher = decl.cons.iter().any(|c| c.dims != 0);
        if higher {
            return (UnderivedWhy::Shape, "is a higher inductive type, or declared together with one, and nothing is derived for those — no `NoConfusion`, congruences or `Below`".into());
        }
        if self.seen.derived_read(s).is_some() {
            return (UnderivedWhy::Shape, "was declared by a program that asked for no derived definitions (`no_confusion`, `Below` and their like)".into());
        }
        // the signature qualifies: its definitions were generated and refused
        (UnderivedWhy::Refused, "had its derived definitions refused when it was declared — that declaration's own error says which and why — so none of them can be used".into())
    }

    /// [`seen::Seen::record_read`].
    pub fn record_read(
        &self,
        id: antt_terms::syntax::RecordId,
    ) -> Option<&'a antt_terms::record::RecordDecl> {
        self.seen.record_read(id)
    }

    /// [`seen::Seen::def_read`].
    pub fn def_read(&self, id: DefId) -> Option<seen::DefIface<'a>> {
        self.seen.def_read(id)
    }

    /// [`seen::Seen::def_body_read`].
    pub fn def_body_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
        self.seen.def_body_read(id)
    }

    /// [`seen::Row`]'s `module.shared_with`, asked with this declaration's blocks.
    pub fn module_prefix_of(&self, gl: &seen::Row<'_>) -> Option<(u32, u32)> {
        gl.module.shared_with(&self.modules)
    }

    /// How many of the leading parameters of `gl` a name that passes `passes` stands applied to, unwritten.
    pub(crate) fn parameters_passed(&self, gl: &seen::Row<'_>, passes: &ast::Passes) -> u32 {
        (self.seen.terms_given(gl, passes))
            .unwrap_or_else(|| self.module_prefix_of(gl).map_or(0, |it| it.1))
    }

    /// The type AS DECLARED of the definition that a row stands for, sealed or not: of a sealed constant
    /// `c : A [ψ ↦ u]` that is `A`. Lists an interface read.
    pub(crate) fn declared_type(&self, kernel: KernelRef) -> Option<TmId> {
        match kernel {
            KernelRef::Def(d) => Some(self.def_read(d)?.ty),
            KernelRef::Sealed(c) => Some(self.seal(c).0),
            _ => None,
        }
    }

    /// The parts `A`, `ψ`, `u` of the sealed constant `c`'s type `A [ψ ↦ u]`, as the kernel holds them (over `c`'s own
    /// level parameters). Lists an interface read.
    pub(crate) fn seal(&self, c: DefId) -> (TmId, TmId, TmId) {
        let ty = self.def_read(c).expect("a row's constant is admitted").ty;
        match self.terms().get(ty) {
            Tm::SubTy(a, psi, u) => (a, psi, u),
            other => {
                unreachable!("a sealed constant's type is written as a subtype, not {other:?}")
            }
        }
    }

    /// Records that this declaration's text mentions the sealed constant `c`, for [`Elab::shut_here`].
    pub(crate) fn met_sealed(&mut self, c: DefId) {
        if !self.sealed_met.contains(&c) {
            self.sealed_met.push(c);
        }
    }

    /// Whether `def` equals its body where `cx` stands. `sealed`: it is a sealed constant. An axiom has no body, and unfolds nowhere; every
    /// other definition that is not sealed unfolds.
    pub(crate) fn unfolds_here(&self, cx: &Cx, def: DefId, sealed: bool) -> bool {
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        match sealed {
            true => self.guard_of(def).iter().all(holds),
            false => !self.seen.is_an_axiom(def),
        }
    }

    /// If the sealed constant `c` is one of several functions of an abstract `mutual` block: all of them; else none. Read off the name of the block's symbol.
    fn block_as_data(&self, c: DefId) -> Vec<crate::matter::NamedItem> {
        let members = || {
            let Tm::CofSym(symbol) = self.terms().get(self.seal(c).1) else {
                return None;
            };
            let (symbol, own) = (
                self.def_read(symbol)?.name.clone(),
                self.def_read(c)?.name.clone(),
            );
            let (home, members) = symbol_members(&symbol)?;
            // (an `abbrev` with a line has the line's symbols for its face, and those are other definitions')
            if !members.contains(&own.strip_prefix(home)?) || members.len() < 2 {
                return None;
            }
            Some(
                (members.iter())
                    .map(|m| self.named_bare(m, Some(&format!("{home}{m}"))))
                    .collect(),
            )
        };
        members().unwrap_or_default()
    }

    /// Names each definition in `terms`, and each of `also`, that was admitted without its body, since it or its `mutual` block has holes. Under
    /// `--allow-holes` it stands by its signature alone, so no `unfolding` line makes it compute. `cx`: the refusal's context, used to spell the names; `None` where
    /// it is not at hand. (Out of line: it is for a refusal.)
    #[cold]
    #[inline(never)]
    fn holed_among_these(&self, cx: Option<&Cx>, terms: &[TmId], also: &[DefId]) -> error::Legend {
        let mut met: Vec<DefId> = also.to_vec();
        self.terms().for_each_reachable(terms, |_, node| {
            if let Tm::Def(d, _) = node {
                met.push(d);
            }
        });
        let (definitions, refused) = self.those_that_stand_in(cx, met);
        if definitions.is_empty() {
            return error::Legend::default();
        }
        let said = crate::matter::reason::Clause::StandBySignature {
            definitions,
            refused,
        };
        error::Legend::of(said, Vec::new())
    }

    /// Puts in front of a tactic's refusal the definitions that stand by their signatures and whose bodies the declaration's check has asked for. No step is counted.
    fn say_what_the_call_could_not_compute(
        &self,
        cx: &Cx,
        met: Vec<DefId>,
        refusal: &mut ElabError,
    ) {
        let (definitions, refused) = self.those_that_stand_in(Some(cx), met);
        if !definitions.is_empty() {
            let added = crate::matter::Added::TheCallCouldNotComputeWith {
                definitions,
                refused,
            };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// Those of `met` that stand by their signatures, by name, and whether the body of one was refused.
    fn those_that_stand_in(
        &self,
        cx: Option<&Cx>,
        met: Vec<DefId>,
    ) -> (Vec<crate::matter::NamedItem>, bool) {
        // (each with its name between backticks, by which they are told apart and put in order, as they were when the names were strings)
        let mut holed: Vec<(String, crate::matter::NamedItem)> = Vec::new();
        let refused = met.iter().any(|d| self.seen.stands_in_refused(*d));
        for d in met {
            if self.seen.stands_by_its_signature(d).is_some()
                && let Some(def) = self.def_read(d)
            {
                // (as a term that is printed here names it: two modules may each declare that name, and a variable may hide it)
                let item = self.named_as_stated(cx, def.name);
                let name = format!("`{}`", item.spelled());
                if !holed.iter().any(|(other, _)| *other == name) {
                    holed.push((name, item));
                }
            }
        }
        holed.sort_by(|one, other| one.0.cmp(&other.0));
        (holed.into_iter().map(|(_, item)| item).collect(), refused)
    }

    /// A refusal that compares two values or two types, with [`Self::holed_among_these`] of the terms behind its printed sides: a definition that does not
    /// compute may be all that keeps them apart. Only the `_capped` prints fill `printed`, and a side too large to show is not in it. `values`: the two sides, which
    /// were compared at `ty` (`None`: they are types). What they are stuck on where they differ counts too ([`Self::assumed_where_they_differ`]): a side may reach such a
    /// definition through another one, and further in than its head, `suc (g m)` with `g m = unW (wr m)`.
    ///
    /// `refuse` makes the refusal around its closing clause, `why`; the note is put after that clause. If the sides are stuck on a definition that was refused, that is said in front.
    ///
    /// (Not inlined: its locals would enlarge its callers' stack frames, which repeat at each level of a nested term.)
    #[cold]
    #[inline(never)]
    pub(crate) fn noting_what_has_holes(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        shown: &ShownMetas,
        (ty, values): (Option<Val>, [Val; 2]),
        why: impl Into<error::Why>,
        refuse: impl Fn(error::Legend) -> ElabError,
    ) -> ElabError {
        let why = why.into().clause();
        if !self.seen.something_stands_by_its_signature() {
            return refuse(why);
        }
        let printed: Vec<TmId> = shown.printed.iter().map(|(t, _)| *t).collect();
        let stuck_on = match self.seeks {
            false => Vec::new(),
            true => {
                let [a, b] = values.map(|v| cx.k.here(st, v));
                let ty = ty.map(|v| cx.k.here(st, v));
                self.assumed_where_they_differ(cx.lvl(), st, ty, [a, b])
            }
        };
        let (definitions, refused) = self.those_that_stand_in(Some(cx), stuck_on.clone());
        if !refused || definitions.is_empty() {
            return refuse(why.then(self.holed_among_these(Some(cx), &printed, &stuck_on)));
        }
        let (mut refusal, added) = (
            refuse(why),
            crate::matter::Added::TheCallCouldNotComputeWith {
                definitions,
                refused,
            },
        );
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        refusal
    }

    /// Names each sealed constant that this declaration's text mentioned, that appears in `terms` and that does not unfold under `at`,
    /// with what to do about it; if `omega_is_named`, not an operation that `omega` reads. Empty when there is none.
    fn shut_here(
        &self,
        (cx, at): (&Cx, &Theory),
        terms: &[TmId],
        omega_is_named: bool,
    ) -> error::Legend {
        let mut met = self.shut_in_terms(at, terms, |d| self.sealed_met.contains(&d));
        let read = |d| (self.def_read(d)).is_some_and(|it| crate::report::omega_reads(it.name));
        met.retain(|d| !(omega_is_named && read(*d)));
        self.shut_among(cx, &met).0
    }

    /// The sealed constants in `terms` that `count` and do not unfold under `at`.
    pub(super) fn shut_in_terms(
        &self,
        at: &Theory,
        terms: &[TmId],
        count: impl Fn(DefId) -> bool,
    ) -> Vec<DefId> {
        let holds = |s| at.holds(s);
        let mut met = Vec::new();
        self.terms().for_each_reachable(terms, |_, node| {
            if let Tm::Def(d, _) = node
                && !met.contains(&d)
                && count(d)
                && (self.seen.row_of_kernel(&[KernelRef::Sealed(d)])).is_some()
                && !self.guard_of(d).into_iter().all(holds)
            {
                met.push(d);
            }
        });
        met
    }

    /// [`Self::shut_here`] for an error whose terms were not written out ([`NOT_SHOWN`]), so that there is nothing to look through: of all the
    /// sealed constants that this declaration's text has mentioned so far. Those of them that do not unfold here and that this module
    /// may unfold are in the error as data too ([`error::Related::Abstract`]): what the refusal MAY wait on, for a trial run to try.
    /// Empty where those are more than [`TRIED_AT_MOST`]: a list of every lemma of a long proof points at nothing,
    /// and one trial run would unfold them all at once.
    pub(crate) fn shut_among_all_mentioned(&self, cx: &Cx) -> error::Legend {
        let (said, could_unfold) = self.shut_among(cx, &self.sealed_met);
        if could_unfold.len() > TRIED_AT_MOST {
            return error::Legend::default();
        }
        let asked = (could_unfold.iter().filter_map(|d| self.def_read(*d)))
            .map(|def| error::Related::Abstract {
                definition: def.name.to_string(),
            })
            .collect();
        match said.is_empty() {
            true => error::Legend::default(),
            false => said.naming(asked),
        }
    }

    /// In a signature no trial runs, so the refusal names the definitions.
    pub(crate) fn asking_to_unfold(
        &self,
        cx: &Cx,
        mut refusal: ElabError,
        met: &[DefId],
    ) -> ElabError {
        let mut named = Vec::new();
        for &d in met {
            let Some((definition, may)) = self.sealed_as(d) else {
                continue;
            };
            let it = error::Related::Abstract {
                definition: definition.to_string(),
            };
            if refusal.related.contains(&it) {
                continue;
            }
            if may && self.signature_state.is_none() {
                named.push(self.named_as_stated(Some(cx), &definition));
            }
            if may || self.opens_with_its_line(cx, d).is_some() {
                refusal.related.push(it);
            }
        }
        if !named.is_empty() {
            let added = crate::matter::Added::what_a_signature_may_wait_on(named);
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
        refusal
    }

    /// If `d` is a sealed constant: its whole name, and whether this module may unfold it. It is read for a refusal alone.
    fn sealed_as(&self, d: DefId) -> Option<(std::sync::Arc<str>, bool)> {
        self.seen.for_a_refusal_alone(|seen| {
            let row = seen.row_of_kernel(&[KernelRef::Sealed(d)])?;
            let whole = seen.def_read(d)?.name;
            let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
            Some((whole.clone(), may))
        })
    }

    /// `def` counts as a lemma unless its declared type ends in a universe, a bare variable, or a data type with a constructor and no index.
    pub(crate) fn computes_under_a_line(&self, cx: &Cx, def: DefId) -> Option<bool> {
        let ts = self.terms();
        let a_function = self.seen.for_a_refusal_alone(|seen| {
            let mut end = ts.get(seen.def_read(def)?.ty);
            while let Tm::SubTy(t, ..) | Tm::Pi(_, _, t) = end {
                end = ts.get(t);
            }
            let bare = matches!(end, Tm::Var(_) | Tm::Type(_));
            while let Tm::App(f, _) = end {
                end = ts.get(f);
            }
            let of_values = match end {
                Tm::DataTy(s, _) => {
                    let sort = &seen.data_read(s.data)?.sorts[s.sort as usize];
                    sort.nindices == 0 && !sort.cons.is_empty()
                }
                _ => bare,
            };
            Some(of_values && !seen.is_an_axiom(def) && seen.stands_by_its_signature(def).is_none())
        });
        match self
            .sealed_as(def)
            .filter(|_| !self.unfolds_here(cx, def, true))
        {
            _ if a_function != Some(true) => None,
            Some((_, may)) => (may && self.signature_state.is_some()).then_some(true),
            None => Some(false),
        }
    }

    /// Names each of the sealed constants `met` that does not unfold in `cx`, with what to do about it; and those of them that this module
    /// may unfold. Empty when there is none.
    fn shut_among(&self, cx: &Cx, met: &[DefId]) -> (error::Legend, Vec<DefId>) {
        use crate::matter::NamedItem;
        use crate::matter::reason::{Clause, OfAModule, Shut};
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        let mut could_unfold = Vec::new();
        // (each beside the text by which it was told apart and put in order when the names were strings)
        let mut shut: Vec<(String, Shut)> = Vec::new();
        // (those that this module may not unfold, by the module that declares them)
        let mut barred: std::collections::BTreeMap<String, Vec<(String, NamedItem)>> =
            Default::default();
        let mut with_a_line = Vec::new();
        for &d in met {
            if let Some(row) = self.seen.row_of_kernel(&[KernelRef::Sealed(d)])
                && !self.guard_of(d).iter().all(holds)
            {
                let barred_in = self.shut_in(d, row.name, row.unfoldable);
                let whole = self.def_read(d).map(|def| &**def.name);
                let named = match whole.filter(|_| row.name.contains('.') && barred_in.is_none()) {
                    Some(whole) => self.named_as_said(whole),
                    None => self.named_bare(row.name, whole),
                };
                let name = format!("`{}`", named.spelled());
                match barred_in {
                    // (a named block keeps it, so no line can name it)
                    None if row.name.contains('.') && self.seen.is_written_nowhere_here(d) => {
                        could_unfold.push(d);
                    }
                    Some(_) if let Some(line) = self.opens_with_its_line(cx, d) => {
                        with_a_line.push((named, line));
                    }
                    Some(module) => {
                        let list = barred.entry(module).or_default();
                        if !list.iter().any(|(other, _)| *other == name) {
                            list.push((name, named));
                        }
                    }
                    None => {
                        could_unfold.push(d);
                        // (a block unfolds as a whole: whoever reads of one of its functions reads of all)
                        let block = self.block_as_data(d);
                        // (sorted as the words are: two of one name from two blocks are told in the order of what is said of them)
                        let ticked: Vec<String> = (block.iter())
                            .map(|m| format!("`{}`", m.spelled()))
                            .collect();
                        let key = match ticked.split_last() {
                            Some((last, rest)) => format!(
                                "{name} (which belongs to the `mutual` block of {} and {last}: to name one of them on an `unfolding` line unfolds them all)",
                                rest.join(", ")
                            ),
                            None => name,
                        };
                        shut.push((key, Shut { named, block }));
                    }
                }
            }
        }
        shut.sort_by(|one, other| one.0.cmp(&other.0));
        let of_a_module = |(module, mut names): (String, Vec<(String, NamedItem)>)| {
            names.sort_by(|one, other| one.0.cmp(&other.0));
            OfAModule {
                module: NamedItem::made(Some(&module), None, self.module_said(&module), false),
                definitions: names.into_iter().map(|(_, item)| item).collect(),
            }
        };
        // (nobody can mark a definition of a native extension's module)
        let (native, barred): (Vec<_>, Vec<_>) = barred.into_iter().partition(|(module, _)| {
            crate::report::may_be_a_native_operation(&format!("{module}."))
        });
        // (as the words had it: the module's name, and then the operation's as it is shown)
        let operations: Vec<String> = (native.iter())
            .flat_map(|(module, names)| {
                (names.iter()).map(move |(_, item)| format!("{module}.{}", item.spelled()))
            })
            .collect();
        let said = Clause::DoNotUnfold {
            may_be_unfolded: shut.into_iter().map(|(_, one)| one).collect(),
            a_trial_unfolds: (could_unfold.iter().filter_map(|d| self.def_read(*d)))
                .map(|def| self.named_bare(def.name, Some(&**def.name)))
                .collect(),
            in_a_body: self.signature_state.is_some(),
            laws: (!native.is_empty())
                .then(|| crate::report::native_laws(operations.iter().map(String::as_str))),
            native: native.into_iter().map(of_a_module).collect(),
            barred: barred.into_iter().map(of_a_module).collect(),
        };
        let mut said = error::Legend::of(said, Vec::new());
        for (named, line) in with_a_line {
            said = said.then(self.of_an_abbreviation(named, &line));
            for (d, _) in line {
                if !could_unfold.contains(&d) {
                    could_unfold.push(d);
                }
            }
        }
        (said, could_unfold)
    }

    /// If the sealed constant `c` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that it waits for in `cx`: those definitions, with their whole names.
    /// (As in [`Self::shut_in`], the `use` lines that pass a name on are not looked at.)
    fn opens_with_its_line(&self, cx: &Cx, c: DefId) -> Option<Vec<(DefId, String)>> {
        let holds = |s| cx.k.theory().holds(s);
        self.seen.for_a_refusal_alone(|seen| {
            let may_be_named = |whole: &str| {
                let d = seen.definition_met(whole)?;
                let row = seen.row_of_kernel(&[KernelRef::Sealed(d), KernelRef::Def(d)])?;
                let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
                (may && !seen.is_written_nowhere_here(d)).then(|| (d, whole.to_string()))
            };
            let symbol = |s| Some(seen.def_read(s)?.name.clone());
            let it = seen.def_read(c)?;
            let it = (&**it.name, it.ty);
            unfold::unfolds_with_its_line(self.terms(), it, &holds, &symbol, &may_be_named)
                .filter(|line| !line.is_empty())
        })
    }

    /// What is said of such an `abbrev`, `named`, which waits for `line`. Each definition is told by a whole path, since a shorter name may come by a `use` line that gives no right to unfold it.
    fn of_an_abbreviation(
        &self,
        named: crate::matter::NamedItem,
        line: &[(DefId, String)],
    ) -> error::Legend {
        let mut passed_on_by = None;
        let mut by_a_path = |whole: &str| match self.seen.out_of_reach(whole) {
            Some(antt_text::show::Spelling::Through(path)) => {
                passed_on_by = passed_on_by.take().or(self.seen.passed_on_by(whole));
                self.item_spelled(Some(whole), self.whole_name_said(&path), false)
            }
            _ => self.item_spelled(Some(whole), self.whole_name_said(whole), false),
        };
        let waits_for = line.iter().map(|it| by_a_path(&it.1)).collect();
        let module = |it: String| {
            crate::matter::NamedItem::made(Some(&it), None, self.module_said(&it), false)
        };
        let said = crate::matter::reason::Clause::AbbreviationWithALine {
            named,
            waits_for,
            passed_on_by: passed_on_by.map(module),
            in_a_body: self.signature_state.is_some(),
        };
        error::Legend::of(said, Vec::new())
    }

    /// If this module may not unfold the sealed constant `c`, declared as `declared_as`: the whole name of the module that declares it, as it is.
    /// (A text is held to more, which is not looked at here: each `use` line that passes the name on must say
    /// `unfoldable` too.)
    fn shut_in(&self, c: DefId, declared_as: &str, unfoldable: bool) -> Option<String> {
        let (whole, own_prefix) = (self.def_read(c)?.name, self.seen.prefix());
        // (no module is set while antt's built-in texts are checked, so the question is not asked of them)
        if unfoldable || own_prefix.is_empty() || at_home(whole, declared_as, own_prefix) {
            return None;
        }
        let module = whole.strip_suffix(declared_as)?.trim_end_matches('.');
        Some(module.to_string())
    }

    /// A module's whole name as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is spelled like
    /// its first segment, as an item's whole name is ([`Self::whole_name_said`]).
    fn module_said(&self, module: &str) -> String {
        let module = &*self.seen.by_the_mounts(module);
        let library = module.split('.').next().unwrap_or(module);
        match self.seen.hides_a_library(&self.place(), library) {
            true => crate::names::written_behind_package(module),
            false => crate::names::shown(module).into_owned(),
        }
    }

    /// What to do about a definition (`it`, or `them`) that this module may not unfold.
    fn without_unfolding(it: &str) -> String {
        format!(
            "use a lemma about {it}, or unfold `K`, if the library has a list `pub unfolding K = …` for {it} (this module may not unfold {it} by name: not marked `unfoldable`)"
        )
    }

    /// A hint for an error that wanted the type `ty` in head form and found it stuck: names the definition that `ty` waits
    /// on, by its whole name or, out of reach, as a term states it, if that is one that does not unfold in `cx`, with what to do about it. The text need not
    /// mention that definition: a computation has come to it. Of a definition with holes it says that. Empty otherwise. The error then holds the name as data too
    /// ([`error::Related::Abstract`]).
    pub(crate) fn waits_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val) -> error::Legend {
        self.waits_on_as(cx, st, ty, crate::matter::reason::Waits::AType)
    }

    /// [`Self::waits_on`]; `of`: whether `ty` is a type, or a value that was wanted in head form.
    pub(crate) fn waits_on_as(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Val,
        of: crate::matter::reason::Waits,
    ) -> error::Legend {
        let Some((d, name)) =
            (self.stuck_on(cx, st, ty)).and_then(|d| Some((d, self.def_read(d)?.name.to_string())))
        else {
            // (`stuck_on` has forced it: a definition with holes stands at its head by its signature)
            let ty = st.head_in_a_share(ty);
            let head = ty.stuck().then(|| st.spine(ty).head);
            return match head.and_then(|it| st.reference(it)) {
                Some((d, _)) => self.holed_among_these(Some(cx), &[], &[d]),
                None => error::Legend::default(),
            };
        };
        let barred = (self.seen.row_of_kernel(&[KernelRef::Sealed(d)]))
            .is_some_and(|row| self.shut_in(d, row.name, row.unfoldable).is_some());
        if barred && let Some(line) = self.opens_with_its_line(cx, d) {
            let said = self.of_an_abbreviation(self.named_as_stated(Some(cx), &name), &line);
            let asked = |(_, definition)| error::Related::Abstract { definition };
            return said.naming(line.into_iter().map(asked).collect());
        }
        let native = barred && crate::report::may_be_a_native_operation(&name);
        use crate::matter::reason::{Clause, Remedy};
        let remedy = match barred {
            true if native => Remedy::Native {
                laws: crate::report::native_laws([name.as_str()]),
            },
            true => Remedy::ALemma,
            false => Remedy::Unfold {
                in_a_body: self.signature_state.is_some(),
            },
        };
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // no line that the file cannot write.)
        use antt_text::show::Spelling;
        let as_a_term_states_it = || (self.said(&name).to_string(), self.said(&name).is_a_mark());
        let ((stated, a_mark), remedy) = match self.seen.out_of_reach(&name) {
            Some(Spelling::OutOfReach(_)) if !barred => {
                (as_a_term_states_it(), Remedy::NoNameToUnfoldItBy)
            }
            Some(Spelling::OutOfReach(_)) => (as_a_term_states_it(), remedy),
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
                // (whether that module passes it on as `unfoldable` is not known here)
                Some(module) if !barred => {
                    let by = crate::matter::NamedItem::made(
                        Some(&module),
                        None,
                        self.module_said(&module),
                        false,
                    );
                    (
                        (self.whole_name_said(&path), false),
                        Remedy::IfPassedOn { by },
                    )
                }
                Some(_) => ((self.whole_name_said(&path), false), remedy),
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                None => (as_a_term_states_it(), remedy),
            },
            _ => ((self.whole_name_said(&name), false), remedy),
        };
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // never leads. One finding does not print it, and leads its own advice with the line: `match-no-step-solves-the-equation`. (It is taken out again only where it is about a native operation and the note under the refusal says the same.)
        let what = match of {
            crate::matter::reason::Waits::AType => "type",
            crate::matter::reason::Waits::AValue => "value",
        };
        let said = Clause::WaitsOn {
            of,
            definition: self.item_spelled(Some(&name), stated, a_mark),
            remedy,
            a_trial_unfolds_it: !barred,
        };
        // (the name as data too: what the refusal asked for)
        let asked = vec![error::Related::Abstract {
            definition: name.clone(),
        }];
        error::Legend::of_checked(said, asked, || {
            self.waits_on_in_words(name.clone(), barred, native, what)
        })
    }

    /// The words of [`Self::waits_on`] as they were made before it was converted (`Legend::of_checked`).
    fn waits_on_in_words(
        &self,
        name: String,
        barred: bool,
        native: bool,
        what: &str,
    ) -> error::Legend {
        let remedy = match barred {
            true if native => {
                format!(": {}", crate::report::native_operations([name.as_str()]))
            }
            true => format!(": {}", Self::without_unfolding("it")),
            false => format!(": {}", self.to_unfold("it")),
        };
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // no line that the file cannot write.)
        use antt_text::show::Spelling;
        let (stated, remedy) = match self.seen.out_of_reach(&name) {
            Some(Spelling::OutOfReach(_)) if !barred => (
                self.said(&name).to_string(),
                ": antt found no name for this file to unfold it by (no path leads from here to its module; antt can miss a module that passes it on, if this file does not import that module); use a lemma about it".to_string(),
            ),
            Some(Spelling::OutOfReach(_)) => (self.said(&name).to_string(), remedy),
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
                // (whether that module passes it on as `unfoldable` is not known here)
                Some(module) if !barred => {
                    let remedy = format!(
                        ": it can be unfolded by that name only if `{}` passes it on by a line marked `unfoldable pub`; else use a lemma about it",
                        self.module_said(&module)
                    );
                    (self.whole_name_said(&path), remedy)
                }
                Some(_) => (self.whole_name_said(&path), remedy),
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                None => (self.said(&name).to_string(), remedy),
            },
            _ => (self.whole_name_said(&name), remedy),
        };
        let words = format!(
            " — to compute this {what} further antt would have to unfold `{stated}`, which does not unfold here{remedy}"
        );
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // never leads.
        let may = Box::new(crate::message::MayDo {
            hint: words,
            unfolds: match barred {
                true => Vec::new(),
                false => vec![name.clone()],
            },
            // (taken out again only where it is about a native operation and the note under the refusal says the same)
            on_unfolding: native,
            on_natives: false,
        });
        // (the name as data too: what the refusal asked for)
        let words = crate::message::Part::MayDo(may);
        error::Legend::new(
            crate::matter::Outstanding::HintInPlaceOfAReason,
            words,
            vec![error::Related::Abstract { definition: name }],
        )
    }

    /// What `v` in `cx` is stuck on; for the constant of an `unfold … in`, which no line can name, the first definition that it waits for. No other definition is read.
    fn stuck_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
        self.stuck_at(cx.k.theory(), st, v)
    }

    /// [`Self::stuck_on`] where `ev` stands.
    fn stuck_at(&self, at: &Theory, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
        let v = st.solved(v);
        let v = at.put_all(st, v);
        let d = st.in_a_share(|st| st.stuck_on(self.metas.natives(), v))??;
        let behind = || self.seen.definition_met(self.a_form(at, d)?.1.first()?);
        Some(behind().unwrap_or(d))
    }

    /// What to do about a definition (`it`, or `them`) that does not unfold where this declaration needs it. What to write comes first and the
    /// reason after it in brackets, since readers cut long lines.
    fn to_unfold(&self, it: &str) -> String {
        match self.signature_state {
            // (a function's body)
            Some(_) => format!(
                "if the body needs {it}, name {it} on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)"
            ),
            None => format!(
                "in a definition's signature, write `unfold … in` with {it} named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature, a `data` or a `record` declaration is read with nothing unfolded, whatever the `unfolding` line under it says; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself)"
            ),
        }
    }

    /// If `d` is a stuck constant that an `unfold … in` stands for (`x.@unfold-1`: [`unfold`]), of this declaration or of another: its whole name, and those of the definitions that must unfold
    /// for it to compute in the branch `at`.
    fn a_form(&self, at: &Theory, d: DefId) -> Option<(String, Vec<String>)> {
        let (name, ty) = self.a_forms_type(d)?;
        let holds = |s| at.holds(s);
        let symbol = |s| Some(self.def_read(s)?.name.clone());
        Some((name, unfold::waits_for(self.terms(), ty, &holds, &symbol)))
            .filter(|(_, waits_for)| !waits_for.is_empty())
    }

    /// [`ShownMetas::form`] of `t`, a term of `cx` as it is printed.
    fn form_shown(
        &self,
        cx: &Cx,
        written: &WrittenHere,
        t: TmId,
    ) -> Option<Box<crate::matter::reason::Clause>> {
        let (ts, mut found) = (self.terms(), None);
        ts.for_each_reachable(&[t], |_, node| {
            if let (Tm::Def(d, _), None) = (node, &found) {
                found = self.a_form(cx.k.theory(), d);
            }
        });
        let by_a_let = || (written.forms.get()?).one_named_in(ts, (cx.k.lvl().0, t));
        let said = match found {
            Some(form) => self.of_a_form(Some(cx), None, form),
            None => by_a_let().and_then(|(name, d)| {
                let form = self.a_form(cx.k.theory(), d)?;
                Some(self.of_a_form(Some(cx), Some(name), form))
            })?,
        };
        Some(Box::new(said))
    }

    /// What is said of [`Self::a_form`]'s constant, which is shown by its name or by the `let` `by`.
    fn of_a_form(
        &self,
        cx: Option<&Cx>,
        by: Option<Name>,
        (whole, waits_for): (String, Vec<String>),
    ) -> crate::matter::reason::Clause {
        crate::matter::reason::Clause::ConstantOfAForm {
            named: match by {
                Some(name) => self.named_bare(&self.terms().name_str(name), None),
                None => self.named_bare(self.seen.short(&whole), Some(&whole)),
            },
            by_a_let: by.is_some(),
            waits_for: (waits_for.iter())
                .map(|it| self.named_as_stated(cx, it))
                .collect(),
        }
    }

    /// Adds [`Self::of_a_form`]'s clause to a refusal in `cx`, if its terms show such a constant and it does not say so yet, and asks for what the constant waits for.
    #[cold]
    #[inline(never)]
    pub(crate) fn say_what_a_form_waits_for(&self, cx: &Cx, refusal: &mut ElabError) {
        self.say_so_by(&unfold::HeldByLets::at(cx, self), Some(cx), refusal);
    }

    /// [`Self::say_what_a_form_waits_for`] at the place that `lets` is of, whose context may be gone.
    fn say_so_by(&self, lets: &unfold::HeldByLets, cx: Option<&Cx>, refusal: &mut ElabError) {
        use antt_text::show::{Item, Node, Syntax, variables_shown};
        let terms = (refusal.message.found().iter()).filter_map(|part| match part {
            Part::Term(term) | Part::Clipped(term, _) => Some(term),
            _ => None,
        });
        let constant = |node: &Node| match node {
            Node::Def(Item::Known(it), _) if antt_text::names::names_a_form(&it.name) => {
                let mut own = self.unfolds.iter().flat_map(|lifts| &lifts.plans);
                let own = own
                    .find(|plan| *plan.name == *it.name)
                    .map(|plan| plan.entry);
                Some((None, own.or_else(|| self.seen.definition_met(&it.name))?))
            }
            _ => None,
        };
        let by_a_let = |term| {
            let shown = variables_shown(Syntax::Surface, term);
            lets.one_by(&|name, _| shown.iter().any(|it| **it == *self.terms().name_str(name)))
        };
        let found = (terms
            .clone()
            .find_map(|term| term.nodes().find_map(constant)))
        .or_else(|| (terms.clone().find_map(|term| by_a_let(term))).map(|(x, d)| (Some(x), d)));
        let Some((by, form)) = found.and_then(|(by, d)| Some((by, self.a_form(lets.branch(), d)?)))
        else {
            return;
        };
        let asked =
            (form.1.iter().cloned()).map(|definition| error::Related::Abstract { definition });
        let asked: Vec<_> = asked.filter(|it| !refusal.related.contains(it)).collect();
        refusal.related.extend(asked);
        let said = vec![self.of_a_form(cx, by, form)];
        let words =
            crate::message::antt_syntax::parts(crate::matter::reason::in_words(&said).as_slice());
        if !(refusal.message.finding()).contains(words.trim_start_matches(" — ")) {
            let said = crate::matter::reason::Reason(said);
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// The proposition symbols in the `ψ` of the sealed constant `c`'s type `A [ψ ↦ u]`, in the order written: where all
    /// of them are assumed, a mention of `c` is its body. Of a symbol, itself.
    pub(crate) fn guard_of(&self, c: DefId) -> Vec<DefId> {
        if (self.def_read(c)).is_some_and(|it| self.terms().get(it.ty) == Tm::CofType) {
            return vec![c];
        }
        let (ts, mut out, mut work) = (self.terms(), Vec::new(), vec![self.seal(c).1]);
        while let Some(phi) = work.pop() {
            match ts.get(phi) {
                Tm::CofAnd(a, b) => work.extend([b, a]),
                Tm::CofSym(d) => out.push(d),
                Tm::CofTop => {}
                other => unreachable!("a seal's face is a conjunction of symbols, not {other:?}"),
            }
        }
        out
    }

    /// For each of `symbols`, the first definition that the text named to have it assumed, each once. It is spelled as the text spelled it, since another
    /// way to the same definition may not have the right to unfold it; under an `as` name, or in another front end's text, as a sentence states it.
    fn named_for(&self, symbols: impl Iterator<Item = DefId>) -> Vec<String> {
        let (mut names, mut told) = (Vec::new(), crate::hash::TextSet::default());
        let first = (self.named_to_unfold.iter().rev()).map(|(its, named, at)| (*its, (named, at)));
        let first: Map<_, _> = first.collect();
        for symbol in symbols {
            let Some((definition, at)) =
                (first.get(&symbol)).and_then(|(named, at)| Some((self.def_read(**named)?, **at)))
            else {
                continue;
            };
            let own = definition.name.rsplit('.').next();
            let name = match self.written_at(at) {
                text if !self.toks.minted && text.rsplit('.').next() == own => text.to_string(),
                _ => self.said(definition.name).to_string(),
            };
            if told.insert(name.clone()) {
                names.push(name);
            }
        }
        names
    }
}

/// [`Postponed::goals`]
type GoalsNoted = std::collections::BTreeMap<(u32, u32), (Cx, Val)>;

/// What is noted for hovers, goals and refusals, shared by all the contexts that come of one root by binding and assuming.
#[derive(Default)]
pub struct Postponed {
    /// The kernel context of each hover's type that is printed again when the declaration ends ([`Elab::fill_in_hover_types`]), by its number in
    /// [`Elab::printed_early`].
    pub(crate) hovers: std::cell::RefCell<Map<u32, KCxt>>,
    /// what each `let`'s definition has been read to ([`meta::Reading`]), for all the places of the declaration
    pub(crate) readings: meta::Readings,
    /// The terms that were checked against a type of which a host wants a part, by their places: the context and the type of the last check ([`Elab::note_the_goal`]).
    pub(crate) goals: std::cell::RefCell<GoalsNoted>,
    /// the types that were recorded and are to be shown computed too, the last for each entry; and each entry's index in that list
    #[allow(clippy::type_complexity)]
    pub(crate) hovers_to_compute:
        std::cell::RefCell<(Vec<(Entered, Cx, Val)>, Map<Entered, usize>)>,
    /// Of each of [`Elab::nf_jobs`], by its number: the kernel context in which its [`NfSpec::types`] are read when the task ends, and which of its [`NfSpec::opened`] are `let`s.
    /// (Which jobs a goal has goes by the width of its prints.)
    pub(crate) of_jobs: std::cell::RefCell<Map<usize, (KCxt, Vec<u32>)>>,
}

/// A goal left by a hole (spec §7.2): the report's own record, built here.
pub use crate::report::Goal;
use crate::report::{Entry, EntryKind, Face, Note, NoteKind, Shown};

/// A face of what a hole is to extend.
#[derive(Clone, Copy)]
pub struct PFace {
    /// with no face put in
    pub cof: Val,
    pub val: Val,
    pub is: FaceIs,
    /// of a path constructor's case, the call that it is
    pub call: Option<Val>,
}

#[derive(Clone, Copy)]
pub enum FaceIs {
    Itself,
    /// of the subtype, whose base is shown
    OfASubtype,
    Partial,
}

/// The goal whose record is filled in when the declaration ends: the number of the goal's job, and the record's names.
type AtTheEnd<'a> = (usize, &'a ContextNames);

/// [`type_at_sight_of`] of the variables of `k` that `terms`, over `depth` of them, name, if the terms have fields at all.
fn types_at_sight(k: &KCxt, st: &Reader<'_, '_>, terms: &[TmId], depth: u32) -> TypesAtSight {
    let (ts, mut fields, mut named) = (st.ts, false, Set::<u32>::default());
    ts.for_each_reachable(terms, |_, node| {
        fields |= matches!(node, Tm::Proj(..) | Tm::Rec(_));
    });
    for t in terms.iter().filter(|_| fields) {
        derived::free_levels(ts, *t, depth, &mut |l| _ = named.insert(l));
    }
    let told = |l| Some((l as usize, Some(type_at_sight_of(k, st, l)?)));
    named.into_sorted().filter_map(told).collect()
}

/// The [`type_at_sight`] of the variable of `k` at `level`.
fn type_at_sight_of(
    k: &KCxt,
    st: &Reader<'_, '_>,
    level: u32,
) -> Option<antt_text::copy::TypeHead> {
    let ty = (k.lookup(st, k.lvl().0.checked_sub(1 + level)?))?.ty;
    let shown = type_at_sight(st, ty)?;
    let over = antt_text::copy::NOTHING_KNOWN;
    Some(antt_text::copy::TypeHead::Whole(shown, over))
}

/// A term for as much of the type `ty` as can be read off its value with nothing computed and no step counted. An argument or a domain that is no type, call or constructor stands as
/// `Tm::Prf`, and the free variables of the term mean nothing. For a print, which finds the record of a field by it.
fn type_at_sight(st: &Reader<'_, '_>, ty: Val) -> Option<TmId> {
    use antt_values::{Node, Tm as Text};
    use std::cell::Cell;
    /// (a former's levels are not looked at; a definition that may have some gets one, so that two uses of it are not taken for one)
    fn reference(st: &Reader<'_, '_>, node: Node<'_>) -> Option<Tm> {
        let (ts, id) = (st.ts, |it| st.m.outer_id(it).1);
        let levels = |n| ts.level_args(&vec![ts.level(KLevel::constant(0)); n]);
        Some(match node {
            Node::Record(r, _) => Tm::RecordTy(RecordId(id(r.0)), levels(0)),
            Node::Data(d, sort, _) => Tm::DataTy(
                SortRef {
                    data: DataId(id(d.0)),
                    sort,
                },
                levels(0),
            ),
            Node::Def(d, ls) => Tm::Def(st.def(d), levels(st.m.terms.levels(ls).len().min(1))),
            _ => return None,
        })
    }
    /// A text under `bound` binders of the closure `of`: a variable from further out is what it stands for.
    fn text(st: &Reader<'_, '_>, (t, bound): (Text, u32), of: Val, room: &Cell<u32>) -> TmId {
        let (ts, name) = (st.ts, |it| st.ts.name(&st.m.text_of(it)));
        let part = |t, more| text(st, (t, bound + more), of, room);
        let Some(left) = room.get().checked_sub(1) else {
            return ts.add(Tm::Prf);
        };
        room.set(left);
        ts.add(match st.m.node(t) {
            Node::Var(i) if i >= bound => {
                let entry = st.m.at_index(st.m.scope_of(of), i - bound);
                match value(st, entry, room) {
                    Some(it) => return crate::elab::termmap::shifted(ts, it, 0, bound),
                    None => Tm::Var(antt_terms::syntax::Ix(i)),
                }
            }
            Node::Var(i) => Tm::Var(antt_terms::syntax::Ix(i)),
            Node::Pi(a, b) => Tm::Pi(name(st.m.terms.binder(t)), part(a, 0), part(b, 1)),
            Node::RecTy(labels, types) => {
                let all = st.m.terms.labels(labels).iter().zip(types).zip(0..);
                Tm::RecTy(ts.fields(&Vec::from_iter(
                    all.map(|((&x, &ty), k)| (name(x), part(ty, k))),
                )))
            }
            Node::Ext(n, family, _) => {
                let body = Tm::ExtBody(part(family, n), ts.add(Tm::Sys(ts.args(&[]))));
                return (0..n).fold(ts.add(body), |b, _| ts.add(Tm::Ext(ts.name("_"), b)));
            }
            Node::App(f, args) => {
                return (args.iter()).fold(part(f, 0), |f, &u| ts.add(Tm::App(f, part(u, 0))));
            }
            Node::Proj(of, label) => Tm::Proj(part(of, 0), name(label)),
            Node::Sub(a, ..) | Node::The(_, a) => return part(a, 0),
            node => reference(st, node).unwrap_or(Tm::Prf),
        })
    }
    fn value(st: &Reader<'_, '_>, ty: Val, room: &Cell<u32>) -> Option<TmId> {
        room.set(room.get().checked_sub(1)?);
        let (ts, ty) = (st.ts, st.peek(ty));
        let part = |v| value(st, v, room).unwrap_or_else(|| ts.add(Tm::Prf));
        let (head, arguments) = match st.m.view(ty) {
            Form::Pi(..) | Form::RecTy(..) | Form::Ext(..) => {
                return Some(text(st, (st.m.text_in(ty), 0), ty, room));
            }
            Form::Sub(a, ..) => return Some(part(a)),
            Form::Con(c, fields) => {
                let fields = Vec::from_iter(fields.iter().map(part));
                return Some(ts.add(Tm::Con(st.con(c), ts.args(&fields))));
            }
            Form::Record(r, lv, args) => (Node::Record(r, lv.levels()), args),
            Form::Data(d, sort, lv, args) => (Node::Data(d, sort, lv.levels()), args),
            Form::Call(d, lv, args) | Form::Rigid(d, lv, args) => (Node::Def(d, lv.levels()), args),
            _ => return None,
        };
        let head = ts.add(reference(st, head)?);
        Some(
            arguments
                .iter()
                .fold(head, |f, u| ts.add(Tm::App(f, part(u)))),
        )
    }
    value(st, ty, &Cell::new(64))
}

/// What stands at the head of a type, as a context holds it: a declared record, or a definition at arguments.
pub(crate) fn record_of_a_type(st: &Reader<'_, '_>, ty: Val) -> Option<antt_text::copy::TypeHead> {
    use antt_text::copy::TypeHead;
    match st.m.view(st.peek(ty)) {
        Form::Record(r, ..) => Some(TypeHead::Record(RecordId(st.m.outer_id(r.0).1))),
        Form::Call(d, _, args) | Form::Rigid(d, _, args) => {
            Some(TypeHead::Definition(st.def(d), args.len()))
        }
        _ => None,
    }
}

/// The metavariable that is the type `ty`, as a context holds it, with how many arguments it stands at: `λ C.` checked against `?B → ℕ` binds `C` at such a type.
/// `None` too if something else than an argument is applied to it.
fn the_metavariable_that_is_a_type(
    st: &Reader<'_, '_>,
    ty: Val,
) -> Option<(antt_terms::syntax::MetaId, usize)> {
    let (mut head, mut given) = (st.peek(ty), 0);
    while let Form::App(f, args) = st.m.view(head) {
        (head, given) = (f, given + args.len());
    }
    match st.m.view(head) {
        Form::Var(level) => Some((st.meta_at(level)?, given)),
        _ => None,
    }
}

/// [`record_of_a_type`]; and of a type that was a metavariable when its entry was made, and is solved by now: what stands at the head of the solution.
/// The solution is a term, a λ for each of the metavariable's arguments, so nothing is computed here either. But of such a type the answer hangs on WHEN it is
/// asked. Names that are kept live therefore ask again ([`LiveNames::sync`]).
pub(crate) fn record_of_a_type_by_now(
    st: &Reader<'_, '_>,
    metas: &meta::MetaCxt,
    terms: &Terms,
    ty: Val,
) -> Option<antt_text::copy::TypeHead> {
    let Some((mut m, mut given)) = the_metavariable_that_is_a_type(st, ty) else {
        return record_of_a_type(st, ty);
    };
    // (a solution can be another metavariable at arguments: a few of those are followed)
    for _ in 0..8 {
        let mut body = metas.entry(m).solution()?;
        for _ in 0..given {
            body = match terms.get(body) {
                Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => under,
                Tm::LamP(_, under) => under,
                _ => return None,
            };
        }
        let (mut head, mut applied) = (body, 0);
        while let Tm::App(f, _) = terms.get(head) {
            (head, applied) = (f, applied + 1);
        }
        match terms.get(head) {
            Tm::Meta(next) => (m, given) = (next, applied),
            _ => return antt_text::copy::record_head(terms, body),
        }
    }
    None
}

/// A field of a record value: its label, its type at the value, and its position.
type FieldAt = (Name, Val, usize);

/// An `open` line of a `where` block.
struct OpenedInAClause {
    /// the clause whose block it stands in, with the block
    clause: Span,
    /// what it opens, how many binders that stands beneath, and its type
    value: (TmId, u32, Val),
    /// each name, with the labels that lead from the value to its field
    names: Vec<(TokIx, Vec<String>)>,
}

/// What [`Elab::parts_wanted`] gives.
type PartsWanted = (std::sync::Arc<str>, Vec<(usize, Val)>);

/// What it takes to print the type of an [`Info`] again when its declaration ends: with what has been solved since, and read back ([`Elab::fill_in_hover_types`]).
struct PrintedEarly<'a> {
    /// which of [`Elab::info`], and its span
    info: usize,
    span: Span,
    /// the type as it was printed: a term over `depth` binders
    ty: TmId,
    /// the values that `ty` was read back from ([`Elab::read_back_the_arrows`]), if the text showed a metavariable
    from: Vec<Val>,
    depth: u32,
    /// whether the text showed a metavariable. (Types that are to be read back are kept without. In a build with debug assertions some types that showed none are
    /// kept too: they are printed again as they are, only to hold the second printing to the first, which stays.)
    open: bool,
    /// the binders in scope there
    reach: Reach,
    /// the level below which `let`s were named, and how many moves their table had made ([`meta::LiveLets::moves`])
    lets: (u32, usize),
    /// [`types_at_sight`] of `ty`
    at_sight: TypesAtSight,
    /// for [`Elab::as_a_hover_writes`], if the hover showed a metavariable
    place: Option<WrittenAt>,
    /// if the type may be read back ([`read_again`])
    to_read: Option<read_again::AtAHover<'a>>,
    /// [`AmbientShared::opened_in_a_guest`]
    opened: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
}

/// What [`Elab::compute_sides_later_over`] wants for the two sides of a comparison that waited and failed.
struct Later {
    deeper: (Vec<LevelKind>, unfold::HeldByLets),
    quoted: [String; 2],
    printed: Few<(TmId, ContextNames)>,
    values: [Val; 2],
    /// [`Reach::guest`]
    guest: Option<(u32, u32)>,
}

/// The unsolved metavariables and level metavariables a printed term or type can show, in the
/// order it shows them (each kind apart; those that only the printed form brings in, and holes
/// shown through hidden entries, come last), and the written `_` whose solved values are part of
/// what it shows, for a message's legend ([`Elab::whose`]). [`ShownMetas::note_as_recorded`]
/// also lists a level metavariable solved to a compound level: a text printed as recorded shows it.
#[derive(Clone, Default, Debug)]
pub struct ShownMetas {
    pub terms: Vec<antt_terms::syntax::MetaId>,
    pub levels: Vec<LevelParam>,
    /// written placeholders (`_`) that a comparison solved and whose values are part of what is
    /// shown (and those their solutions name): the reader sees a value they did not write
    pub decided: Vec<antt_terms::syntax::MetaId>,
    /// the name a listed hole is shown under, when it is not `?N` by its number: a named hole
    /// (`?foo`) shown through a hidden entry that stands for it
    pub shown_as: Few<(antt_terms::syntax::MetaId, std::rc::Rc<str>)>,
    /// the names under which the text shows induction hypotheses that no pattern has named (a
    /// boundary refusal says what such a name is: the user never wrote it)
    pub unnamed_hyps: FewNames,
    /// for each text printed under a message's cap, its term and the names that the print gave
    /// the context's variables: [`Elab::compute_sides_later`] starts from these, so that no term is
    /// read back twice
    pub printed: Few<(TmId, ContextNames)>,
    /// the variables of the context that the printed terms show and that the source cannot name where the message stands, in the
    /// order in which they are shown ([`ContextNames::not_in_scope_in`])
    pub not_in_scope: Few<NotInScope>,
    /// The names that the print gave the context's variables, under a cap or not. What the same message prints later goes by these, so that one name is one variable throughout it.
    pub names: Option<Rc<ContextNames>>,
    /// what is said of the first constant of an `unfold … in` that the printed terms show, by its name or by a `let` that holds it
    pub form: Option<Box<crate::matter::reason::Clause>>,
}

/// What [`Elab::shown_together_with`] gives: the two sides, each with what it shows; and of each further value its term and its print, or `None` where antt
/// does not write it out.
pub(crate) type ShownWith = ([(Part, ShownMetas); 2], Vec<Option<(TmId, Part)>>);

impl ShownMetas {
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty() && self.levels.is_empty() && self.decided.is_empty()
    }

    /// Appends the unsolved level metavariables that `l` shows once solved ones are substituted
    /// and that are not already listed, in the order the level prints them.
    pub fn note_level(&mut self, metas: &meta::MetaCxt, l: &antt_terms::level::Level) {
        for &(p, _) in metas.zonk_level(l).summands().1 {
            if metas.is_level_meta(p)
                && metas.level_solution(p).is_none()
                && !self.levels.contains(&p)
            {
                self.levels.push(p);
            }
        }
    }

    /// The name a message shows `m` under: `?` and the number that it is shown by (`?3`; `numbers`: [`meta::MetaCxt::numbers`]), or for a named hole shown
    /// through a hidden entry, that name (`?foo`).
    pub fn name_of(
        &self,
        numbers: &antt_text::print::MetaNumbers,
        m: antt_terms::syntax::MetaId,
    ) -> String {
        (self.shown_as.iter())
            .find(|(x, _)| *x == m)
            .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
    }

    /// Puts `first`, the variables that something printed before these terms shows and that the source cannot name, before those of these terms. One that both show is listed
    /// once, if both were printed in one context.
    pub(crate) fn after_what_no_text_names(&mut self, first: Few<NotInScope>) {
        let later = std::mem::replace(&mut self.not_in_scope, first);
        self.not_in_scope.extend(later);
    }

    /// For a refusal that says in its own words what [`Self::unnamed_hyps`] are: the clause on variables leaves them out.
    pub(crate) fn tells_of_its_hypotheses_apart(&mut self) {
        let rest: Vec<NotInScope> = (self.not_in_scope.iter())
            .filter(|one| !self.unnamed_hyps.contains(&one.name))
            .cloned()
            .collect();
        self.not_in_scope = rest.into();
    }

    /// Adds those of `more` that are not yet told of by their names: what only a later print of the message shows is told of with what the sides show, each once.
    fn and_not_in_scope(&mut self, more: &[NotInScope]) {
        let told = |v: &&NotInScope| !self.not_in_scope.iter().any(|w| w.name == v.name);
        let more: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
        self.not_in_scope.extend(more.into());
    }

    /// Appends each metavariable of `more` not already listed, in `more`'s order.
    pub fn extend(&mut self, more: ShownMetas) {
        for m in more.terms {
            if !self.terms.contains(&m) {
                self.terms.push(m);
            }
        }
        for p in more.levels {
            if !self.levels.contains(&p) {
                self.levels.push(p);
            }
        }
        for m in more.decided {
            if !self.decided.contains(&m) {
                self.decided.push(m);
            }
        }
        for (m, n) in more.shown_as.iter() {
            if !self.shown_as.iter().any(|(x, _)| x == m) {
                self.shown_as.push((*m, n.clone()));
            }
        }
        self.unnamed_hyps.extend(more.unnamed_hyps);
        self.printed.append(more.printed);
        self.not_in_scope.extend(more.not_in_scope);
        // (The two sides of a refusal are printed by one assignment: either's names are both's. Where a third print is added, the first's are kept: the sides come first.)
        self.names = self.names.take().or(more.names);
        self.form = self.form.take().or(more.form);
    }

    /// For a text the printer cut ([`antt_text::print::CUT_MARKER`]): keeps only the metavariables
    /// and level metavariables whose names occur in `printed`, so that a legend explains what the
    /// reader can see. `level_name` gives a level metavariable's printed name.
    pub fn keep_printed(
        &mut self,
        numbers: &antt_text::print::MetaNumbers,
        printed: &str,
        level_name: impl Fn(&LevelParam) -> String,
    ) {
        if !printed.ends_with(antt_text::print::CUT_MARKER) {
            return;
        }
        // (a whole name: `?3` is not found inside `?32`, nor a hole's own name `?a` inside `?ab`,
        // `?a-b` or the printer's `?a'`. A hole's own name may hold any character the lexer allows in a
        // name, so it ends only before a character the lexer does not allow in a name. Two exceptions,
        // `⟩` and `]`: a name may hold them, but the printer writes them with no space after a name
        // (`⟨?a, ?b⟩`, `[φ ↦ ?a]`), so they end it too. The printer puts a space before the cut's
        // marker; a name directly followed by the marker counts as ended all the same, since the
        // marker's first character, `…`, is one a name may hold)
        let ends_name = |rest: &str, by_number: bool| {
            let next = rest.chars().next();
            if by_number {
                // (`?` and a number: only a further digit continues it)
                return !next.is_some_and(|c| c.is_ascii_digit());
            }
            rest.starts_with(antt_text::print::CUT_MARKER)
                || !next.is_some_and(|c| crate::token::is_name_char(c) && !matches!(c, '⟩' | ']'))
        };
        let occurs = |name: &str, by_number: bool| {
            (printed.match_indices(name))
                .any(|(at, _)| ends_name(&printed[at + name.len()..], by_number))
        };
        let shown_as = self.shown_as.clone();
        let name_of = |m: &antt_terms::syntax::MetaId| {
            (shown_as.iter())
                .find(|(x, _)| x == m)
                .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
        };
        // (a hole's own name, or `?` and a number)
        let by_number = |name: &str| name[1..].bytes().all(|b| b.is_ascii_digit());
        self.terms.retain(|m| {
            let name = name_of(m);
            occurs(&name, by_number(&name))
        });
        self.levels.retain(|p| occurs(&level_name(p), true));
    }

    /// Appends the unsolved metavariables and level metavariables of `t` not already listed, in
    /// `t`'s child order.
    pub fn note(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.unsolved_levels_in(ts, t, &mut self.levels);
    }

    /// [`Self::note`] for a term that is printed AS RECORDED, its levels not substituted (a late
    /// failure's values). The level metavariables it lists are those the text shows by their own
    /// name under [`meta::MetaCxt::level_names_as_solved`]: open ones, and any solved to a compound
    /// level. Follow it, once the list is final, by [`Self::note_solutions`].
    pub fn note_as_recorded(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.written_levels_in(ts, t, &mut self.levels);
    }

    /// Appends the level metavariables still open in what the listed SOLVED ones were solved to:
    /// the message names them when it says what became of those ([`Elab::level_place`]).
    pub fn note_solutions(&mut self, metas: &meta::MetaCxt) {
        for p in self.levels.clone() {
            if metas.level_solution(p).is_some() {
                self.note_level(metas, &antt_terms::level::Level::param(p, 0));
            }
        }
    }
}

/// The part of [`Elab`]'s state that says WHERE a term stands, beside its context.
#[derive(Clone, Default)]
pub struct Ambient {
    /// the copy of a clause that the text being read stands in; 0: none
    pub(crate) in_the_copy: u32,
    /// the rest, which is larger and changes seldom: shared until written to
    shared: Rc<AmbientShared>,
}

impl std::ops::Deref for Ambient {
    type Target = AmbientShared;
    fn deref(&self) -> &AmbientShared {
        &self.shared
    }
}

/// (A copy is made if some [`Ambient`] kept elsewhere shares that part, whether or not the write changes anything: so a
/// `truncate` that may have nothing to cut is guarded by a look at the length.)
impl std::ops::DerefMut for Ambient {
    fn deref_mut(&mut self) -> &mut AmbientShared {
        Rc::make_mut(&mut self.shared)
    }
}

/// The part of [`Ambient`] that is larger and changes seldom.
#[derive(Clone, Default)]
pub struct AmbientShared {
    /// [`Elab::opened`] in a term that was read for a host, with what is lent to that term alone, or in a block's parameters
    pub(crate) opened_in_a_guest: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
    /// functions whose name is an ordinary variable while their clauses' bodies are read: [`OpaqueFn`]
    pub opaque_fns: Vec<OpaqueFn>,
}

/// What is read and accumulated to word what the core has found of one declaration. Borrowed pieces are the session's;
/// the rest is this declaration's and is dropped or harvested when it ends.
pub struct Elab<'a> {
    pub src: &'a str,
    pub toks: &'a Tokens,
    /// the declaration group's term arena
    pub ast: &'a Ast,
    /// the other arenas that this elaboration has been in ([`Elab::in_arena`]): those of the members of a `mutual` block. A message that is worded when the block ends finds
    /// in them the node that an origin names ([`Elab::item_to_write`]).
    pub(crate) arenas: Vec<&'a Ast>,
    /// the session's declarations, as this elaboration may ask about them
    pub seen: seen::Seen<'a>,
    /// the declaration's level parameter names, outermost (enclosing modules') first
    pub level_names: Vec<String>,
    /// [`ast::Ast::levels_at_least`] of the declaration
    pub level_bounds: antt_text::copy::LevelBounds,
    /// the `module _` blocks the declaration being elaborated stands in (spec §4.12): their
    /// parameters are the leading entries of every context it is elaborated under, their level
    /// parameters the leading ones of `level_names`; a sibling declared under (a prefix of) them
    /// is met applied to those variables ([`Elab::module_prefix_of`]). Set by the session.
    pub modules: ModulePrefix,
    /// the names that `open` lines brought and that are in force where the declaration stands ([`crate::scope::Scoped::opened`]): a
    /// text about it writes such a field by its name, unless the line was refused. With them, the operators of the blocks around it.
    /// Set by the session.
    pub opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    /// the Π nodes of the declared signature's leading telescope — the only place an implicit
    /// binder `{x : A}` may stand (spec §4.11); filled by [`Elab::skeleton`]
    pub(crate) signature_pis: Set<(usize, TmRef)>,
    /// the source span of each term built, for locating a kernel rejection (the innermost term
    /// the kernel names wins)
    pub spans: Spans,
    /// (whoever changes it then calls [`Elab::goals_changed_from`])
    pub goals: Vec<Goal>,
    /// a copy of `goals` that outlives the task ([`Elab::keep_goals_in`])
    goals_kept: Option<GoalSink>,
    /// for each hole, by its place: the binders in scope
    pub(crate) binders_at_holes: Vec<(Span, Reach)>,
    /// Of each of `nf_jobs` that is a goal's, by its number there: the place, if it lies in a leaf of a match, and what the text writes there once the declaration has been read
    /// ([`Self::as_the_text_writes_at_the_end`]).
    pub(crate) places_of_goals: Map<usize, (Option<WrittenAt>, WrittenHere)>,
    /// the group's own names are taken by the group itself
    pub(crate) stands_by_its_signature: bool,
    of_holes_as_told: meta::OfHoles,
    decided_as_told: Vec<(Span, antt_terms::syntax::MetaId)>,
    /// each metavariable that was pruned, with the one whose scope forced it; none for an intersection
    narrowed_as_told: Vec<(
        antt_terms::syntax::MetaId,
        Option<antt_terms::syntax::MetaId>,
    )>,
    /// one per goal whose type was shown: how to compute its normal form after the task
    pub nf_jobs: Vec<NfJob>,
    /// the two jobs of the last refusal that asked for its sides to be computed, or none ([`Elab::compute_sides_later`]). Where several
    /// refusals are told, what they left here is put back, the later ones' marked
    side_jobs: Vec<NfJob>,
    /// the last few prints of [`Elab::shown`], each with the job that shows it computed: taken up if the declaration's refusal holds that very print
    last_prints: std::cell::RefCell<Vec<(std::sync::Arc<antt_text::show::Term>, NfJob)>>,
    /// a few prints of values, each with the job that unfolds it ([`Elab::keep_for_its_head`])
    prints_for_a_host: std::cell::RefCell<Vec<(std::sync::Weak<antt_text::show::Term>, NfJob)>>,
    /// where a print with no cap of its own stops, while a [`Beginnings`] lives
    beginnings: Rc<std::cell::Cell<Option<usize>>>,
    /// the display names and the `let`s of the last context a hover type was recorded in, kept live
    /// ([`LiveNames`]): the next node's context is almost always a step or two from it
    live_names: Option<(LiveNames<'a>, meta::LiveLets)>,
    /// the same for the terms of messages ([`Cx::by_live_names`]), with what they were made under
    names_of_prints: std::cell::Cell<Option<(seen::Seen<'a>, BroughtHere, LiveNames<'a>)>>,
    /// the type at each resolved use of a name, for the editor
    pub info: Vec<Info>,
    /// those of `info` to be printed again when the declaration ends
    printed_early: Vec<PrintedEarly<'a>>,
    /// how many hovers' types were too large to read back with calls read through; `u32::MAX` once one was dear to compute ([`Self::through_grant`])
    through_lost: std::cell::Cell<u32>,
    /// what [`Self::asking_for_hovers`] has cost so far
    hovers_asked_for: std::cell::Cell<u64>,
    /// the steps that the types read for [`shown_as_variables::Hovered`] have cost so far
    types_read_for_hovers: std::cell::Cell<u64>,
    /// remarks that are not errors, reported with the declaration
    pub notes: Vec<Note>,
    /// [`crate::elab::Spent::solved_late`]
    pub solved_late: Vec<(String, Span, u64)>,
    /// for each row of [`crate::elab::Spent::own_work`], its blank
    pub worked_for: Vec<Option<crate::report::Origin>>,
    /// what is to be said of each term that waits for its type, or did: the session makes notes of those that the report shows
    /// ([`Self::note_the_terms_that_wait`])
    pub waiting: Vec<crate::report::Waits>,
    /// source text passed over because the cofibration it stands under could not hold on SOME
    /// visit — settled against `live`, since under a disjunction a face
    /// dead in one branch is usually live in another, and some text is elaborated more than once
    pub(crate) dead: Vec<DeadText>,
    /// what each case of a call has noted of idle entries
    idle: call_words::Idle,
    /// whether to record `info` at all (the editor wants it; `antt check` does not)
    pub record_info: bool,
    /// whether to record where each projection `.f` and each label of a record term leads ([`Elab::note_projection`], [`Elab::note_label`]): set throughout an editor's analysis of a
    /// declaration. So it holds also in the run that records nothing else, which is made where recording the types met a limit
    /// or an internal check of antt's failed. Noting one prints no type and takes no step
    pub record_projections: bool,
    /// [`Elab::for_a_print`]
    pub(crate) printed: bool,
    /// if `info`'s types are printed whole ([`crate::session::CheckOptions::whole_types`]): their bounds
    pub whole_types: Option<HoverRoom>,
    gathers: Gather,
    pub(crate) filled: Vec<Filled>,
    /// where a refusal at a resource limit reads which of the mode switch's comparisons was being
    /// made when the task stopped ([`Elab::keep_comparison_in`]); `None`: not kept
    comparing: Option<std::rc::Rc<ComparisonSink>>,
    /// what costs steps to say beside a refusal is sought
    pub(crate) seeks: bool,
    pub(crate) named_bare: Option<std::sync::Arc<super::NamedBare>>,
    /// the run is a trial, of which the status and the first refusal are asked
    pub(crate) in_a_trial: bool,
    /// where a refusal at a resource limit reads what the task was deciding when it stopped
    /// ([`Deciding`], [`Elab::keep_question_in`]); `None`: not kept
    deciding: Option<QuestionSink>,
    /// this declaration's metavariables (spec §5): holes' placeholders, `_`, omitted implicit
    /// and level arguments
    pub metas: meta::MetaCxt,
    /// postponed constraints that FAILED when a later solution re-ran them (spec §5.3 "Blocked
    /// constraints"): definite mismatches found after the comparison that postponed them had
    /// returned, reported at the horizon at each constraint's own site
    pub woken_failures: Vec<(meta::ConstraintId, unify::UnifyError)>,
    look_ups: lookup::Kept<'a>,
    /// the `module _` block whose parameters are being read, with its place among those around
    block_in_hand: Option<(usize, crate::scope::ModuleId)>,
    /// `Some`: what is being told stands in a body, and not in a signature
    pub signature_state: Option<crate::report::Signature>,
    /// the group that is being told, or the tactic's call, stands in an `abbrev`
    pub of_an_abbrev: bool,
    /// the group is `unfoldable`
    pub(crate) of_an_unfoldable: bool,
    /// it is an `open` or `use` line
    pub(crate) of_a_line: bool,
    /// the sealed constants that this declaration's text has mentioned ([`Elab::met_sealed`]), for a refusal's note
    /// ([`Elab::shut_here`])
    sealed_met: Vec<DefId>,
    /// the first thing that this run has asked for and that was not admitted ([`Elab::rests_on`])
    not_admitted: NotAdmittedSink,
    /// the proposition symbols that the declaration's body stands under, those of its `unfolding` line ([`Elab::under_symbols`] sets it): empty
    /// while the signature is read
    pub(crate) body_symbols: std::cell::RefCell<LineSymbols>,
    /// what [`Elab::brought_here`] gave last, so that its words are gathered once
    brought_last: std::cell::RefCell<Option<BroughtHere>>,
    /// each proposition symbol that the text has asked for, with the definition that it named for it and the place of that name
    named_to_unfold: Vec<(DefId, DefId, Span)>,
    /// how many lines of their contexts this declaration's goals have found too large to write out at the whole grant ([`Cx::render`])
    lines_too_large: std::cell::Cell<u32>,
    /// The functions of this declaration that stood as variables while their clauses were compiled ([`AmbientShared::opaque_fns`]), and do so no more. A comparison that waited is told at the
    /// declaration's end, in its own context, where such a variable still stands: it is named as the text names it ([`is_a_variable_of`] knows it there).
    pub(crate) were_in_hand: Vec<OpaqueFn>,
    /// [`BodiesRead`] of this declaration's task, as of the last [`Elab::note_reads`]
    bodies_read: BodiesRead,
    /// those of them that the core has read
    read_in_the_run: BodiesRead,
    /// the definitions that head patterns of this declaration: what a clause has matched is shown as their call
    pub(crate) patterns: std::sync::Arc<[written_out::StandsFor]>,
    /// what is left of [`written_out::FOLDING_STEPS`]
    folding_left: std::cell::Cell<u64>,
    /// why the patterns could not be written out
    pub(crate) patterns_unwritten: Option<ElabError>,
    /// the variables that stand for their arguments: each binder, the definition, and the argument's place among all its arguments
    arguments_of_patterns: Vec<(BinderId, DefId, usize)>,
    /// the `where`-bound functions lifted so far (spec §4.12; `lift.rs`), by the token of their
    /// signature's name — what a `Head::Where` denotes in the text that is being read
    pub where_fns: lift::WhereFns,
    /// the `open` lines of the `where` blocks that have been read, for the goals of the holes in their clauses
    opened_in_clauses: Vec<OpenedInAClause>,
    /// what [`Self::helpers_in_view`] has found out
    helpers_bodies: std::cell::RefCell<Map<antt_terms::syntax::MetaId, Option<(u32, TmId)>>>,
    /// what this task keeps of its `unfold … in` forms; `None`: it was opened with no layer, and refuses the form
    pub(crate) unfolds: Option<unfold::Lifts>,
    /// the written names of ALL the `where`-bound functions of the declaration, or of the `mutual` group, however
    /// deep ([`Self::read_where_names`]). An item of the module that is so spelled is printed whole throughout the
    /// declaration (`Copier::hidden_by`): also in a clause that the function does not reach, where nothing hides
    /// the item. So the list is the same whenever a text is printed, or printed again
    pub where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the arenas of those functions' texts
    where_arenas: Vec<&'a crate::ast::Ast>,
    /// the written names of what this elaborator is for: the function, the record, the data type and its constructors, or those of the `mutual`
    /// group. Inside its declaration such a name hides a library of its spelling (a constructor's from its own type
    /// on), though the module has no item of that name until the group is admitted. So throughout the declaration the library's items are printed behind `package.`
    /// (`Copier::knowing_what_hides_a_library`)
    pub declared: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the declaration or group in hand is read as a sketch, for a hole in a `where` block or a sibling's text too
    pub a_hole_in_the_group: bool,
    /// what the rules around the term being elaborated have set for it
    pub amb: Ambient,
    /// the positions of the type of each `elim [ … ]` with no scrutinee whose type has an implicit one, for a refusal's hint
    ahead_of_an_elim: Map<(usize, TmRef), Box<[Option<ImplicitBinder>]>>,
    /// the list entries, each with its arena's number, whose last reading was made a function of some fields of a blank
    pub(crate) leave_fields_open: Set<(u32, crate::ast::TmRef)>,
}

impl<'a> Elab<'a> {
    pub fn new(
        src: &'a str,
        toks: &'a Tokens,
        ast: &'a Ast,
        seen: seen::Seen<'a>,
        level_names: Vec<String>,
    ) -> Elab<'a> {
        let decl_levels = u32::try_from(level_names.len()).expect("level parameter count fits u32");
        Elab {
            src,
            toks,
            ast,
            arenas: Vec::new(),
            seen,
            level_bounds: (ast.levels_at_least(level_names.len())).unwrap_or_default(),
            level_names,
            modules: ModulePrefix::default(),
            opened: std::sync::Arc::new([]),
            signature_pis: Set::default(),
            spans: Spans::default(),
            goals: Vec::new(),
            goals_kept: None,
            binders_at_holes: Vec::new(),
            places_of_goals: Map::default(),
            stands_by_its_signature: false,
            of_holes_as_told: Default::default(),
            decided_as_told: Vec::new(),
            narrowed_as_told: Vec::new(),
            nf_jobs: Vec::new(),
            side_jobs: Vec::new(),
            last_prints: Default::default(),
            prints_for_a_host: Default::default(),
            beginnings: Default::default(),
            live_names: None,
            names_of_prints: Default::default(),
            comparing: None,
            seeks: false,
            named_bare: None,
            in_a_trial: false,
            deciding: None,
            info: Vec::new(),
            printed_early: Vec::new(),
            through_lost: Default::default(),
            hovers_asked_for: Default::default(),
            types_read_for_hovers: Default::default(),
            notes: Vec::new(),
            solved_late: Vec::new(),
            worked_for: Vec::new(),
            waiting: Vec::new(),
            dead: Vec::new(),
            idle: Default::default(),
            record_info: false,
            record_projections: false,
            printed: false,
            whole_types: None,
            gathers: Gather::Nothing,
            filled: Vec::new(),
            amb: Ambient::default(),
            ahead_of_an_elim: Map::default(),
            leave_fields_open: Set::default(),
            metas: meta::MetaCxt::new(decl_levels, seen.stack())
                .numbering_after(seen.holes_of_the_group())
                .with_native_ops(seen.natives())
                .standing_in(ast.tree()),
            woken_failures: Vec::new(),
            look_ups: Default::default(),
            block_in_hand: None,
            signature_state: None,
            of_an_abbrev: false,
            of_an_unfoldable: false,
            of_a_line: false,
            sealed_met: Vec::new(),
            not_admitted: Default::default(),
            body_symbols: Default::default(),
            brought_last: Default::default(),
            named_to_unfold: Vec::new(),
            lines_too_large: Default::default(),
            were_in_hand: Vec::new(),
            bodies_read: Default::default(),
            read_in_the_run: Default::default(),
            patterns: Default::default(),
            folding_left: written_out::FOLDING_STEPS.into(),
            patterns_unwritten: None,
            arguments_of_patterns: Vec::new(),
            where_fns: lift::WhereFns::default(),
            opened_in_clauses: Vec::new(),
            helpers_bodies: Default::default(),
            unfolds: None,
            where_names: std::sync::Arc::new([]),
            where_arenas: Vec::new(),
            declared: std::sync::Arc::new([]),
            a_hole_in_the_group: false,
        }
    }

    pub fn terms(&self) -> &'a Terms {
        self.seen.terms()
    }

    pub fn text(&self, t: TokIx) -> &'a str {
        self.toks.text(self.src, t)
    }

    /// The whole name of what the group declares at `t`.
    pub(crate) fn whole_name_at(&self, t: TokIx) -> String {
        [self.seen.prefix(), self.toks.declared(self.src, t)].concat()
    }

    pub fn name(&self, t: TokIx) -> Name {
        self.terms().name(self.text(t))
    }

    pub fn anon(&self) -> Name {
        self.terms().name("_")
    }

    pub fn span(&self, t: TmRef) -> Span {
        self.ast.span(t)
    }

    /// Whether the group in hand is printed while its types are recorded. An editor shows a binder that
    /// has a written type by that text, which it reads off the concrete syntax. A print is of a tree that has none, so there such a
    /// binder's type is recorded like any other's.
    pub(crate) fn for_a_print(&self) -> bool {
        self.printed
    }

    /// The node `e` as a whole, for a record of its type.
    pub(crate) fn whole(&self, e: TmRef) -> At {
        At {
            span: self.span(e),
            about: About::Node(self.ast.tree(), e),
        }
    }

    /// The name at the head of the node `e`, or a part of it, written at `span`, for a record of its type.
    pub(crate) fn head_of(&self, e: TmRef, span: Span) -> At {
        At {
            span,
            about: About::Head(self.ast.tree(), e),
        }
    }

    /// The name that the token `tok` is, for a record of its type.
    pub(crate) fn name_at(&self, tok: TokIx) -> At {
        At {
            span: self.toks.span(tok),
            about: About::Name(tok),
        }
    }

    /// [`Self::source_of`]; but of a node that stands for a member of a set, which is written in no text, the name that the member
    /// has where it is declared, with its mark. It lists a read of the member's row.
    pub(crate) fn as_written(&self, t: TmRef) -> String {
        self.naming_a_member(t, |row, _| crate::names::shown(row.name).into_owned())
    }

    /// [`Self::as_written`], with a member named as a call whose context is `cx` could write it in the set's place.
    pub(crate) fn as_a_call_writes(&self, cx: &Cx, t: TmRef) -> String {
        self.naming_a_member(t, |row, passes| {
            let Some(whole) = self.whole_name_of(row.kernel) else {
                return crate::names::shown(row.name).into_owned();
            };
            // (two constructors that share a name share their whole name, by which the ways to write it go)
            let shared =
                matches!(row.kernel, KernelRef::Con(c) if self.seen.con_shares_its_name(c));
            let by_a_line = match row.kernel {
                KernelRef::Def(d) | KernelRef::Sealed(d) if !passes.is_empty() => {
                    (self.seen).by_a_line_that_passes(&self.place(), (d, whole), passes)
                }
                _ => None,
            };
            let near = || self.can_write(cx, whole).filter(|_| !shared);
            let said = match by_a_line.as_deref().or_else(near) {
                Some(near) => crate::names::shown(near).into_owned(),
                None => self.said_of(row.kernel, whole).to_string(),
            };
            let said = match !said.contains('.') && self.seen.names_a_part_at(&self.place(), &said)
            {
                true => format!("({said})"),
                false => said,
            };
            if by_a_line.is_some() || !row.module.take(passes) {
                return said;
            }
            let name = |p: antt_terms::level::LevelParam| match self.level_names.get(p.0 as usize) {
                Some(name) => crate::names::written(name).into_owned(),
                None => "_".to_string(),
            };
            // (what the place shares with the item is not written behind a name of this module's)
            let shared = row.module.shared_with(&self.modules).map_or(0, |it| it.0);
            let shared = if near().is_some() { shared as usize } else { 0 };
            let passed = passes.levels().iter().skip(shared);
            let passed = passed.flatten().map(|l| l.show_with(&name));
            let own = row.level_names.len() - passes.levels().len().max(shared);
            if shared == row.level_names.len() {
                return said;
            }
            let levels = passed.chain(std::iter::repeat_n("_".to_string(), own));
            format!(
                "{said} {}",
                crate::names::braces(Vec::from_iter(levels).join(", "))
            )
        })
    }

    fn naming_a_member(
        &self,
        t: TmRef,
        name: impl Fn(seen::Row<'_>, &ast::Passes) -> String,
    ) -> String {
        use crate::ast::{Head, Tm};
        if !self.ast.is_brought(t) {
            return self.source_of(t);
        }
        let (mark, named) = match self.ast.get(t) {
            Tm::Back(e) => (format!("{} ", crate::tactic::BACK_MARK), *e),
            _ => (String::new(), t),
        };
        match self.ast.get(named) {
            Tm::Head(Head::Global(g, passes)) => {
                format!("{mark}{}", name(self.seen.row(*g), passes))
            }
            Tm::Head(Head::Con(one)) if one.len() == 1 => {
                format!("{mark}{}", name(self.seen.row(one[0]), &Default::default()))
            }
            _ => self.source_of(t),
        }
    }

    /// The source text at `at`, for a message that quotes it; "…" for the place of what a host built, which stands in no text.
    pub(crate) fn quoted_at(&self, at: Span) -> &'a str {
        match at.holds_in(self.src) {
            true => at.text(self.src),
            false => "…",
        }
    }

    /// [`Self::source_of`] as a datum of a message: `None` inside for what a host built, which stands in no text.
    pub(crate) fn quoted(&self, t: TmRef) -> crate::matter::Quoted {
        let at = self.span(t);
        // (an empty stretch holds no text either: what a host built at no place of its own)
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        crate::matter::Quoted::of_the_source(in_a_text.then(|| self.source_of(t)))
    }

    /// The item of the whole name `whole`, if antt knows which is meant, spelled `spelled`: with the module that declares it ([`seen::Seen::module_of`]).
    fn item_spelled(
        &self,
        whole: Option<&str>,
        spelled: String,
        a_mark: bool,
    ) -> crate::matter::NamedItem {
        let module = whole.and_then(|whole| self.seen.module_of(whole));
        crate::matter::NamedItem::made(whole, module, spelled, a_mark)
    }

    /// A kernel item as a datum of a message about a place whose context is `cx`: its whole name, its module, and how a term that is printed there would write it ([`Self::said_in`]).
    pub(crate) fn named_in(&self, cx: &Cx, whole: &str) -> crate::matter::NamedItem {
        let said = self.said_in(cx, whole);
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// A kernel item as a datum of a message, as a sentence about this declaration states it ([`Self::stated`]); `cx`: the refusal's context, where it is at hand.
    fn named_as_stated(&self, cx: Option<&Cx>, whole: &str) -> crate::matter::NamedItem {
        let said = self.stated(cx, whole);
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// A kernel item as a datum of a message, as a sentence about this declaration states it where no context is at hand ([`Self::said`]).
    pub(crate) fn named_as_said(&self, whole: &str) -> crate::matter::NamedItem {
        self.named_as_stated(None, whole)
    }

    /// [`Self::named_as_stated`] of the constructor `c`; behind its data type, if a way leads to that alone.
    pub(crate) fn constructor_named(
        &self,
        cx: Option<&Cx>,
        (c, whole): (antt_terms::syntax::ConRef, &str),
    ) -> crate::matter::NamedItem {
        let said = Some(self.stated(cx, whole)).filter(|said| !said.is_a_mark());
        let said = said.unwrap_or_else(|| self.said_of(KernelRef::Con(c), whole));
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
    }

    /// The author's own text at `at`, on one line, as a datum of a message: `None` inside for what a host built, which stands in no text. ([`Self::quoted`], for whoever has a span and
    /// no node: the compiler of matches.)
    pub(crate) fn quoted_span(&self, at: Span) -> crate::matter::Quoted {
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        let marks = || self.toks.layout_on_one_line(at);
        let on_one_line = || crate::session::one_line(self.src, &[], &marks(), at);
        crate::matter::Quoted::of_the_source(in_a_text.then(on_one_line))
    }

    /// A variable as a datum of a message, by the name `shown` that the message's terms show it by.
    pub(crate) fn named_as_shown(&self, shown: &str) -> crate::matter::NamedItem {
        crate::matter::NamedItem::made(None, None, shown.to_string(), false)
    }

    /// A piece of the author's text that was kept, on one line and perhaps abridged, when something was made of it: the term that a metavariable stands in for, the words of a
    /// nested action, a numeral's digits, a quoted text.
    pub(crate) fn quoted_as_kept(&self, text: &str) -> crate::matter::Quoted {
        crate::matter::Quoted::of_the_source(Some(text.to_string()))
    }

    /// An item as a datum of a message, named AS THE AUTHOR WROTE IT at `t`; `whole`: its whole name, where antt knows which item is meant.
    pub(crate) fn named_as_written(
        &self,
        t: TmRef,
        whole: Option<&str>,
    ) -> crate::matter::NamedItem {
        self.item_spelled(whole, self.source_of(t), false)
    }

    /// An item as a datum of a message, named BARE, by the last part `bare` of its name, as a sentence names a constructor of a type that it has just named, or a type that is
    /// being declared; `whole`: its whole name, where it has one yet.
    pub(crate) fn named_bare(&self, bare: &str, whole: Option<&str>) -> crate::matter::NamedItem {
        let spelled = crate::names::shown(bare).into_owned();
        self.item_spelled(whole, spelled, false)
    }

    /// [`Self::named_bare`] of an item whose whole name the kernel's table holds: for a list that can be as long as a declaration, once for each error. The text is shared.
    pub(crate) fn named_bare_of(&self, whole: &std::sync::Arc<str>) -> crate::matter::NamedItem {
        let bare = whole.rsplit('.').next().unwrap_or(whole);
        let spelled = crate::names::shown(bare).into_owned();
        let module = self.seen.module_of(whole);
        crate::matter::NamedItem::sharing(Some(whole.clone()), module, spelled, false)
    }

    /// A record's label as a datum of a message ([`crate::names::label`]).
    pub(crate) fn label_named(&self, label: &str) -> crate::matter::NamedItem {
        self.named_so(&crate::names::label(label), None)
    }

    /// The name that the author wrote at the token `tok`, as a datum of a message: a binder's, a label's, or that of the function being defined.
    pub(crate) fn named_at(&self, tok: TokIx) -> crate::matter::NamedItem {
        match self.toks.kind(tok) {
            crate::token::TokKind::Name => self.named_bare(self.text(tok), None),
            _ => self.label_named(self.text(tok)),
        }
    }

    /// [`Self::named_at`] of a label, with its brackets.
    pub(crate) fn named_label(&self, label: ArgLabel) -> crate::matter::NamedItem {
        self.named_at(label.tok).of_an_instance(label.instance)
    }

    /// An implicit binder of a signature as a datum of a message, with its brackets.
    pub(crate) fn named_implicit(&self, binder: &ImplicitBinder) -> crate::matter::NamedItem {
        (self.named_bare(&binder.name, None)).of_an_instance(binder.instance)
    }

    /// [`ImplicitBinder::takes`] of a label of the text in hand.
    pub(crate) fn fits(&self, label: ArgLabel, binder: &ImplicitBinder) -> bool {
        binder.takes(label, self.text(label.tok))
    }

    /// The one of `binders` that would take `label` in the other brackets, if none takes it as it is.
    pub(crate) fn fits_in_other_brackets<'b>(
        &self,
        label: ArgLabel,
        mut binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
    ) -> Option<&'b ImplicitBinder> {
        let other = ArgLabel {
            instance: !label.instance,
            ..label
        };
        let found = binders.clone().find(|b| self.fits(other, b))?;
        (!binders.any(|b| self.fits(label, b))).then_some(found)
    }

    /// The refusal of `label`, if [`Self::fits_in_other_brackets`] finds a binder. `binds`: the label is a pattern's or a λ's.
    #[cold]
    #[inline(never)]
    pub(crate) fn in_other_brackets<'b>(
        &self,
        label: ArgLabel,
        binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
        binds: bool,
    ) -> Option<ElabError> {
        let binder = self.named_implicit(self.fits_in_other_brackets(label, binders)?);
        let finding = crate::matter::type_mismatch::Finding::InOtherBrackets { binder, binds };
        Some(ElabError::of(self.toks.span(label.tok), finding))
    }

    /// An item as a datum of a message, named by `written`, which is as a text writes it already, escapes and all (`Elab::constructor_as_written`); `whole`: its whole name, where
    /// antt knows which item is meant.
    pub(crate) fn named_so(&self, written: &str, whole: Option<&str>) -> crate::matter::NamedItem {
        self.item_spelled(whole, written.to_string(), false)
    }

    /// A native extension as a datum of a message, by the name that it gives itself. It is no item of the language: it has no whole name, and the name is written as it is.
    pub(crate) fn named_extension(&self, name: &str) -> crate::matter::NamedItem {
        crate::matter::NamedItem::made(None, None, name.to_string(), false)
    }

    /// The metavariable `m`, which is not determined yet, as a datum of a message; `stands_for`: what it stands for.
    fn open_as(
        &self,
        m: antt_terms::syntax::MetaId,
        stands_for: crate::matter::reason::StandsFor,
    ) -> crate::matter::clauses::Open {
        crate::matter::clauses::Open {
            shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
            stands_for,
            introduced_at: self.metas.entry(m).origin.site(),
        }
    }

    /// The unsolved metavariable `m` as a datum of a message: "?k (whose it is)".
    pub(crate) fn open(&self, m: antt_terms::syntax::MetaId) -> crate::matter::clauses::Open {
        self.open_as(m, self.described_as_data(m))
    }

    /// The metavariable `m` as a datum of a message, described by its own origin ([`meta::Origin::describe`]) and not by what it came from.
    pub(crate) fn open_by_its_own_origin(
        &self,
        m: antt_terms::syntax::MetaId,
    ) -> crate::matter::clauses::Open {
        let of = self.origin_as_data(&self.metas.entry(m).origin);
        self.open_as(m, crate::matter::reason::StandsFor { a_part: false, of })
    }

    /// What [`meta::MetaCxt::first_undetermined_in`] has found, as a datum of a message ([`meta::MetaCxt::undetermined_in`] has the same in words).
    pub(crate) fn first_open_as_data(
        &self,
        open: meta::Undetermined,
    ) -> crate::matter::clauses::FirstOpen {
        use crate::matter::clauses::FirstOpen;
        match open {
            meta::Undetermined::Meta(m) => FirstOpen::Metavariable {
                which: Box::new(self.open_by_its_own_origin(m)),
            },
            meta::Undetermined::Level(p) => {
                let legend = self.level_legend(p);
                FirstOpen::Level {
                    shown_as: crate::matter::MetaName::shown_as(legend.name),
                    stands_for: crate::matter::NotYet::of(
                        crate::matter::Outstanding::WhatAMetavariableStandsFor,
                        legend.whose.into(),
                    ),
                    introduced_at: legend.site,
                }
            }
        }
    }

    /// The edit that decides `open`, for a sentence that has mentioned it.
    pub(crate) fn what_decides(&self, open: meta::Undetermined) -> crate::matter::NotYet {
        match open {
            meta::Undetermined::Meta(m) => crate::matter::NotYet::of(
                crate::matter::Outstanding::WhatDecidesAMetavariable,
                self.decided_by(m, true).into(),
            ),
            meta::Undetermined::Level(p) => self.undetermined_level_as_data(p).1,
        }
    }

    /// The refusal of a call that went without `open`, which was left out outside it, begins by saying what to write, and where. `named`: it has the edit already.
    pub(crate) fn asks_first_for(
        &self,
        (open, named): (meta::Undetermined, bool),
        call: Span,
        refusal: &mut ElabError,
    ) {
        // (the edit is for what the refusal itself names)
        let its = refusal.undetermined().map(meta::Undetermined::Meta);
        let (open, what, related) = match its.filter(|_| named).unwrap_or(open) {
            meta::Undetermined::Meta(m) => {
                let m = self.metas.waits_on(m).first().copied().unwrap_or(m);
                (
                    meta::Undetermined::Meta(m),
                    self.described(m),
                    self.place_of(m),
                )
            }
            meta::Undetermined::Level(p) => {
                let lines = self.toks.lines(self.src);
                (
                    meta::Undetermined::Level(p),
                    self.level_legend(p).whose,
                    self.level_place(&lines, p).1,
                )
            }
        };
        let error::Related::Introduced { at, .. } = &related else {
            return;
        };
        let blank = what.ends_with("`_`");
        if named && (blank || call.covers(*at))
            || matches!(open, meta::Undetermined::Meta(m) if self.metas.is_hole(m))
            || matches!(open, meta::Undetermined::Level(p) if self.metas.level_origin(p).of_the_hole.is_some())
        {
            return;
        }
        let edit = (!named && !blank).then(|| match open {
            meta::Undetermined::Meta(m) => self.undetermined_as_data(m).decided_by,
            meta::Undetermined::Level(_) => self.what_decides(open),
        });
        let what = if what == "`_`" {
            "the `_`".into()
        } else {
            what
        };
        let what = crate::matter::NotYet::of(
            crate::matter::Outstanding::WhatAMetavariableStandsFor,
            what.into(),
        );
        let behind = !named && refusal.kind == ElabErrorKind::RewriteNoOccurrence;
        let added = crate::matter::Added::WhatNoTacticChooses {
            what,
            behind,
            at: self.place_of_the_token(*at),
            edit,
        };
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        if !refusal.related.contains(&related) {
            refusal.related.push(related);
        }
    }

    /// The unsolved metavariable `m`, for a message about a type that is `m`, with what decides it: "?1 (the implicit argument {B} of `omap`)" and "give it as `omap {B = …}`". A pruned, split or
    /// refined metavariable is decided where the one it came from is. For a term that waits for its type: what it waits for, and what decides that.
    pub(crate) fn undetermined_as_data(
        &self,
        m: antt_terms::syntax::MetaId,
    ) -> crate::matter::clauses::Undetermined {
        use crate::matter::{NotYet, Outstanding};
        let decided_by = |m, mentioned| {
            let edit = self.decided_by(m, mentioned).into();
            NotYet::of(Outstanding::WhatDecidesAMetavariable, edit)
        };
        let on = self.metas.waits_on(m);
        match on.iter().find(|b| !self.metas.is_hole(**b)).or(on.first()) {
            Some(&b) => crate::matter::clauses::Undetermined {
                which: self.open(m),
                waits_for: Some(self.open(b)),
                decided_by: decided_by(b, true),
            },
            None => crate::matter::clauses::Undetermined {
                which: self.open(m),
                waits_for: None,
                decided_by: decided_by(m, false),
            },
        }
    }

    /// Of the level metavariable `p`, as data of a message: its name as it is shown, and what decides it ([`Self::level_decided_by`]).
    pub(crate) fn undetermined_level_as_data(
        &self,
        p: antt_terms::level::LevelParam,
    ) -> (crate::matter::MetaName, crate::matter::NotYet) {
        use crate::matter::{MetaName, NotYet, Outstanding};
        (
            MetaName::shown_as(self.metas.level_meta_legend(p).name),
            NotYet::of(
                Outstanding::WhatDecidesAMetavariable,
                self.level_decided_by(p),
            ),
        )
    }

    /// The refusal of the finding that `finding` makes around which metavariable `m` is and what decides it. It is about `m`, and carries the place where `m` was introduced.
    pub(crate) fn finds_undetermined<F: Into<crate::matter::Matter>>(
        &self,
        m: antt_terms::syntax::MetaId,
        span: Span,
        finding: impl FnOnce(Box<crate::matter::clauses::Undetermined>) -> F,
    ) -> ElabError {
        let undetermined = Box::new(self.undetermined_as_data(m));
        ElabError::of(span, finding(undetermined))
            .about(m)
            .with_related(vec![self.place_of(m)])
    }

    /// A subterm's own source text as its tokens joined by single spaces (comments and line
    /// breaks gone), with the brackets around its first and last parts and its `do` blocks whole — for quoting what the user
    /// wrote back in a message; for another front end's text, the text itself on one line, its
    /// comments kept.
    pub fn source_of(&self, t: TmRef) -> String {
        use crate::token::TokKind::{LParen, ProjName, ProjNum, RParen};
        let sp = self.ast.with_its_blocks(t);
        // (what a host built stands in no text)
        if !sp.holds_in(self.src) {
            return "…".into();
        }
        let on_one_line = || {
            let text = crate::session::one_line(self.src, &[], &[], sp);
            if text.is_empty() { "…".into() } else { text }
        };
        // tokens another front end minted are names only, in no order of place, so the search
        // below does not apply: quote the span's own text, joined onto one line
        if self.toks.minted {
            return on_one_line();
        }
        let toks = &self.toks.toks;
        let first = toks.partition_point(|tok| tok.span.start < sp.start);
        let after = first
            + (toks[first..].iter())
                .take_while(|tok| tok.span.end <= sp.end)
                .count();
        let written =
            |tok: &&crate::token::Token| !tok.kind.is_virtual() && tok.span.end > tok.span.start;
        // A bracket is no part of the term that it encloses, so the span of `f (g x)` ends at `x`, and that of
        // `(f x) y` begins at `f`. An unmatched bracket is completed from the tokens just outside the span.
        let (mut depth, mut lacks_before) = (0usize, 0usize);
        for tok in &toks[first..after] {
            match tok.kind {
                LParen => depth += 1,
                RParen if depth == 0 => lacks_before += 1,
                RParen => depth -= 1,
                _ => {}
            }
        }
        let closers = toks[after..].iter().filter(written).take(depth);
        let openers = toks[..first]
            .iter()
            .rev()
            .filter(written)
            .take(lacks_before);
        let closers: Vec<_> = closers.take_while(|tok| tok.kind == RParen).collect();
        let openers: Vec<_> = openers.take_while(|tok| tok.kind == LParen).collect();
        let whole = (openers.iter().chain(&closers)).fold(sp, |whole, tok| whole.join(tok.span));
        let mut marks = self.toks.layout_on_one_line(whole).into_iter().peekable();
        // (each with whether it touches the word before it, as a projection does)
        let mut words: Vec<(&str, bool)> = Vec::new();
        let within = toks[first..after].iter().filter(written);
        for tok in openers.into_iter().rev().chain(within).chain(closers) {
            words.extend(
                marks
                    .next_if_eq(&(tok.span.start, "("))
                    .map(|_| ("(", false)),
            );
            let touches = matches!(tok.kind, ProjName | ProjNum(_));
            words.push((tok.span.text(self.src), touches));
            while let Some((_, mark)) = marks.next_if(|m| m.0 == tok.span.end && m.1 != "(") {
                words.push((mark, true));
            }
        }
        // tokens joined by spaces, except around the punctuation that is written tight
        let mut out = String::new();
        for (k, (w, touches)) in words.iter().enumerate() {
            let tight = k == 0 || *touches || matches!(*w, "." | "," | ")") || out.ends_with('(');
            if !tight {
                out.push(' ');
            }
            out.push_str(w);
        }
        // (no whole token of the file's lies in it: a term inside the raw body of imported syntax)
        if out.is_empty() { on_one_line() } else { out }
    }

    /// Build a kernel term, remembering the surface span it came from.
    pub fn mk(&mut self, span: Span, tm: antt_terms::syntax::Tm) -> TmId {
        let id = self.terms().add(tm);
        self.spans.entry(id).or_insert(span);
        id
    }

    /// Keep in `sink`, which outlives the task and is cleared here, what the task is deciding
    /// ([`Deciding`], noted by [`Elab::deciding`]): a task that unwinds at a resource limit
    /// leaves it there, and the refusal says what was being decided. It decides nothing but this: a refusal that was being
    /// worded ([`FailedTypes`], [`FailedFace`]) is given with its own kind at its own place, and one that was
    /// finished ([`Deciding::Finished`]) as it stood.
    pub fn keep_question_in(&mut self, sink: QuestionSink) {
        sink.replace(None);
        self.deciding = Some(sink);
    }

    /// Keep in `sink`, which outlives the task and is cleared here, a copy of [`Elab::goals`]: a task that unwinds at a
    /// resource limit leaves there the goals of the holes that it had met, and they are shown beside the refusal.
    /// A goal is text from the moment that its hole is met, and little of it changes later. No verdict, step, kernel item or cache
    /// record reads the copy.
    pub fn keep_goals_in(&mut self, sink: GoalSink) {
        sink.borrow_mut().clear();
        self.goals_kept = Some(sink);
    }

    /// Keep in `sink`, which outlives the task and is cleared here, what [`Elab::rests_on`] notes. A refusal that the session makes of a task which
    /// unwound at a limit then gives way to the note, as one that the task returns does.
    pub fn keep_what_was_not_admitted_in(&mut self, sink: NotAdmittedSink) {
        sink.borrow_mut().take();
        self.not_admitted = sink;
    }

    /// To be called when [`Elab::goals`] has changed from its entry `from` on (one was added or changed there, or the list was cut
    /// there): brings the copy that outlives the task up to it. Nothing when no copy is kept.
    pub(crate) fn goals_changed_from(&self, from: usize) {
        if let Some(kept) = &self.goals_kept {
            let mut kept = kept.borrow_mut();
            kept.truncate(from);
            let held = kept.len().min(self.goals.len());
            kept.extend_from_slice(&self.goals[held..]);
            debug_assert!(
                *kept == self.goals,
                "the goals were changed before entry {from}, and nobody said so"
            );
        }
    }

    /// Leave a note of what the task is doing from here on (nothing when no sink is kept). It stays until replaced:
    /// a later question replaces it while its guard lives and puts it back afterward, but a guard already alive
    /// now will erase it when dropped, so call this with none alive.
    pub(crate) fn deciding_from_here_on<Q: Into<Deciding>>(&self, what: impl FnOnce() -> Q) {
        // (but a finished refusal keeps its place, as in [`Elab::deciding`])
        if let Some(q) = &self.deciding
            && !self.a_refusal_is_noted()
        {
            q.replace(Some(what().into()));
        }
    }

    pub(crate) fn printing_beginnings(&self, bytes: usize) -> Beginnings {
        let (bound, before) = (
            self.beginnings.clone(),
            self.beginnings.replace(Some(bytes)),
        );
        Beginnings { bound, before }
    }

    /// Whether what is noted is a finished refusal, which keeps its place.
    pub(crate) fn a_refusal_is_noted(&self) -> bool {
        (self.deciding.as_ref())
            .is_some_and(|q| matches!(&*q.borrow(), Some(Deciding::Finished(_))))
    }

    /// Note a question until the guard is dropped (nothing is noted when no sink is kept, nor while a finished refusal is noted:
    /// [`Deciding::Finished`]).
    pub(crate) fn deciding<Q: Into<Deciding>>(
        &self,
        question: impl FnOnce() -> Q,
    ) -> DecidingGuard {
        // (while a finished refusal is noted nothing takes its place: whatever is asked or worded meanwhile serves only what
        // is sought to add to it)
        let sink = (self.deciding.as_ref()).filter(|_| !self.a_refusal_is_noted());
        let noted = sink.map(|_| question().into());
        let Some((sink, noted)) = sink.zip(noted) else {
            return DecidingGuard {
                question: None,
                enclosing: None,
            };
        };
        // (a question asked while another is noted puts that one back when its guard is dropped)
        DecidingGuard {
            enclosing: sink.replace(Some(noted)),
            question: Some(sink.clone()),
        }
    }

    /// What is told of the comparison at which a run stopped goes into `sink`, which outlives the task.
    pub fn keep_comparison_in(&mut self, sink: std::rc::Rc<ComparisonSink>) {
        sink.shown.replace(None);
        sink.by_then.replace(None);
        sink.failed.replace(None);
        self.comparing = Some(sink);
    }

    /// The entry of [`AmbientShared::opaque_fns`] for the function whose name's token is `tok`, if it is one now.
    pub(crate) fn opaque_fn(&self, tok: TokIx) -> Option<&OpaqueFn> {
        self.amb.opaque_fns.iter().rev().find(|o| o.0 == tok)
    }

    /// The name of the variable that stands for the function declared at `tok`: its own, or an item's whole name where a host's term would read its own as something else.
    pub(crate) fn name_in_hand(&self, tok: TokIx) -> Name {
        let among = |names: &[std::sync::Arc<str>]| names.iter().any(|it| **it == *self.text(tok));
        let whole = (self
            .seen
            .whole_where_taken(self.toks.declared(self.src, tok)))
        .filter(|whole| {
            let free = || self.stands_by_its_signature || !self.seen.name_taken(whole);
            among(&self.declared) && !among(&self.where_names) && free()
        });
        whole.map_or_else(|| self.name(tok), |whole| self.terms().name(&whole))
    }

    /// Each of [`AmbientShared::opaque_fns`] as a [`FunctionInHand`].
    fn functions_in_hand(&self) -> Vec<FunctionInHand> {
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
            let telescope = telescope_in_hand(skeleton, told);
            (*lvl, self.name_in_hand(*tok), *its, telescope)
        };
        self.amb.opaque_fns.iter().map(one).collect()
    }

    /// [`Self::functions_in_hand`], and those that were ([`Self::were_in_hand`]): for a refusal that is told at the declaration's end.
    fn functions_in_hand_now_or_before(&self) -> Vec<FunctionInHand> {
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
            let telescope = telescope_in_hand(skeleton, told);
            (*lvl, self.name_in_hand(*tok), *its, telescope)
        };
        (self.were_in_hand.iter().map(one))
            .chain(self.functions_in_hand())
            .collect()
    }

    /// [`Self::functions_in_hand`], each at its level in the context of the clause that is being read: for a refusal of the kernel's. While a clause is read, the kernel is
    /// mostly asked in that context or beneath it, where a level means what it means there. [`said_by_the_kernel`] takes a variable for the function only if it also has the
    /// function's name, which guards the questions that are asked in another context.
    fn functions_placed(&self) -> Vec<(Lvl, Name, Telescope)> {
        placed(&self.functions_in_hand(), None)
    }

    /// The refusal of what needs `name`, a declaration that was not admitted ([`ElabError::depends_on`]).
    pub(crate) fn rests_on(
        &self,
        span: Span,
        name: &str,
        msg: impl Into<crate::message::Message>,
    ) -> ElabError {
        let refusal = ElabError::depends_on(span, name, msg).came_out_of(self.ast.tree());
        (self.not_admitted.borrow_mut()).get_or_insert_with(|| Box::new(refusal.clone()));
        refusal
    }

    /// Where the metavariable `m` was introduced and what it stands for, as an error's place,
    /// under the name that a message shows it by.
    fn place_of(&self, m: antt_terms::syntax::MetaId) -> error::Related {
        error::Related::Introduced {
            name: self.metas.shown(m),
            describe: self.described(m),
            at: self.metas.entry(m).origin.site(),
        }
    }

    /// The solver's reason, for a refusal that has printed its two sides.
    pub fn because(&self, e: &unify::UnifyError) -> error::Why {
        self.the_solvers_reason(e).into()
    }

    /// [`Self::because`], as a clause.
    fn the_solvers_reason(&self, e: &unify::UnifyError) -> error::Legend {
        match self.the_solvers_reason_as_data(e) {
            (None, _) => error::Legend::default(),
            (Some(why), places) => error::Legend::of(
                crate::matter::reason::Clause::WhyDifferent { why: Box::new(why) },
                places,
            ),
        }
    }

    /// The solver's reason as data, if it has one, with the places that it names, in the order in which it names them. (Out of line: it is for a refusal.)
    #[cold]
    #[inline(never)]
    fn the_solvers_reason_as_data(
        &self,
        e: &unify::UnifyError,
    ) -> (Option<crate::matter::reason::Solvers>, Vec<error::Related>) {
        use crate::matter::reason::{Edit, LevelShown, Solvers, Sortless, StandsFor, Who};
        use crate::matter::{NotYet, Outstanding};
        use unify::UnifyError as U;
        let stale = |m: antt_terms::syntax::MetaId| {
            // (solved outright — not merely pruned or split into a fresh metavariable that is
            // itself still open: then the sides still show a metavariable and the reason speaks
            // to it)
            self.metas.is_solved_outright(self.terms(), m)
        };
        // (made where the first place is named: most refusals have no reason of the solver's, and the map is read off the whole text)
        let lines = std::cell::OnceCell::new();
        let lines = || lines.get_or_init(|| self.toks.lines(self.src));
        // (each mention that `who` makes is recorded as a place too, in the order made)
        let mut places = Vec::new();
        let mut who = |m: antt_terms::syntax::MetaId| {
            let o = &self.metas.entry(m).origin;
            places.push(error::Related::Introduced {
                name: self.metas.shown(m),
                describe: self.describes(o),
                at: o.site(),
            });
            Who {
                stands_for: StandsFor {
                    a_part: false,
                    of: self.origin_as_data(o),
                },
                shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
                at: self.place_of_text(lines(), o.site()),
            }
        };
        // (a reason's levels are printed HERE, with the level metavariables solved by now substituted, as a late failure's pair is: two printed levels,
        // then what each unsolved level metavariable that they show stands for, each once, in the order printed, and the same as places)
        let levels_now = |ls: &[&antt_terms::level::Level; 2]| {
            let names = self.metas.level_names(&self.level_names);
            let mut shown = ShownMetas::default();
            let mut show = |l: &antt_terms::level::Level| {
                shown.note_level(&self.metas, l);
                let printed =
                    self.metas
                        .zonk_level(l)
                        .show_with(&|p| match names.get(p.0 as usize) {
                            Some(n) => n.to_string(),
                            None => format!("?ℓ{}", p.0),
                        });
                crate::matter::ShownLevel::as_printed(printed)
            };
            let (a, b) = (show(ls[0]), show(ls[1]));
            let (stand_for, level_places): (Vec<LevelShown>, Vec<error::Related>) =
                (shown.levels.iter().map(|p| self.level_shown(lines(), *p))).unzip();
            (a, b, stand_for, level_places)
        };
        let mut level_places = Vec::new();
        let why = match e {
            U::Mismatch => None,
            U::Scope { meta, .. } | U::Occurs { meta } if stale(*meta) => None,
            U::Scope {
                meta,
                variable: (variable, _),
            } => {
                // (made first: the clause names the subject before those its prunings served)
                let subject = who(*meta);
                // (as the words have it: a remainder of prunings is described as the metavariable that it came from, whose scope is narrower than "in scope there")
                let mut root = *meta;
                let mut servers = Vec::new();
                let mut intersected = false;
                loop {
                    for (_, on_behalf) in self.narrowed_as_told.iter().filter(|it| it.0 == root) {
                        match on_behalf {
                            Some(k) if !servers.contains(k) => servers.push(*k),
                            Some(_) => {}
                            None => intersected = true,
                        }
                    }
                    match &self.metas.entry(root).origin {
                        meta::Origin::Projected { from, .. }
                        | meta::Origin::Refined { from, .. } => root = *from,
                        _ => break,
                    }
                }
                let edit = |m: antt_terms::syntax::MetaId| match &self.metas.entry(m).origin {
                    meta::Origin::Implicit { head, binder, .. } => Some(Edit::Implicit {
                        binder: self.named_implicit(binder),
                        head: self.named_bare(head, None),
                    }),
                    meta::Origin::Field { con, field, .. } => Some(Edit::Field {
                        field: self.named_implicit(field),
                        constructor: self.named_bare(con, None),
                    }),
                    meta::Origin::Placeholder { .. } => Some(Edit::Blank),
                    _ => None,
                };
                let seen_also_by = servers.iter().map(|k| who(*k)).collect();
                // the edit: at the one implicit whose scope excluded the variable when that is known (a single pruning), else at the root the reader wrote
                let edit = match servers.as_slice() {
                    [one] => edit(*one).or_else(|| edit(root)),
                    _ => edit(root),
                };
                Some(Solvers::OutOfScope {
                    subject,
                    variable: self.named_bare(variable, None),
                    seen_also_by,
                    intersected,
                    edit,
                })
            }
            U::Occurs { meta } => Some(Solvers::Occurs {
                subject: who(*meta),
            }),
            U::OffItsBoundary { meta } => Some(Solvers::OffItsBoundary {
                subject: who(*meta),
            }),
            U::LevelUnsolvable { lhs, rhs } => {
                let (one, other, stand_for, named) = levels_now(&[lhs, rhs]);
                level_places = named;
                Some(Solvers::Levels {
                    one,
                    other,
                    stand_for,
                })
            }
            // (about a metavariable that IS solved, and kept for that: with its value in place the two sides print alike, and this is the one thing that tells them apart)
            U::SolutionUniverse {
                meta,
                family,
                wants,
                has,
            } => {
                let (wants, has, stand_for, named) = levels_now(&[wants, has]);
                level_places = named;
                Some(Solvers::Universe {
                    subject: who(*meta),
                    family: *family,
                    wants,
                    has,
                    stand_for,
                })
            }
            U::SolutionPretype {
                meta,
                family,
                found,
                hint,
            } => {
                use unify::NoUniverse as N;
                Some(Solvers::NoUniverse {
                    subject: who(*meta),
                    family: *family,
                    found: match found {
                        N::Pretype => Sortless::Pretype,
                        N::Interval => Sortless::Interval,
                        N::Cofibrations => Sortless::Cofibrations,
                        N::Proofs => Sortless::Proofs,
                    },
                    hint: NotYet::of(Outstanding::WhatMakesItAPretype, (*hint).into()),
                })
            }
        };
        places.append(&mut level_places);
        (why, places)
    }

    /// Where a metavariable came from, as a datum of a message ([`meta::Origin::describe`] has the same in words).
    fn origin_as_data(&self, o: &meta::Origin) -> crate::matter::reason::Origin {
        use crate::matter::reason::Origin as Data;
        use crate::matter::{NotYet, Outstanding};
        let in_words =
            |what: &str| NotYet::of(Outstanding::WhatAMetavariableStandsFor, what.into());
        let head_named = |declared: &str| match self.head_in_the_text(o) {
            Some(written) => self.item_spelled(None, written, false),
            None => self.named_bare(declared, None),
        };
        match o {
            meta::Origin::Hole { .. } => Data::Hole,
            meta::Origin::Placeholder { .. } => Data::Blank,
            meta::Origin::Guarded { text, .. } => Data::TermThatWaits {
                written: (!text.is_empty()).then(|| self.quoted_as_kept(text)),
            },
            meta::Origin::Implicit { head, binder, .. } => Data::Implicit {
                binder: self.named_implicit(binder),
                head: head_named(head),
            },
            meta::Origin::Lifted { name, .. } => Data::WhereBound {
                function: self.named_bare(name, None),
            },
            meta::Origin::Field { con, field, .. } => Data::Field {
                field: self.named_implicit(field),
                constructor: head_named(con),
            },
            meta::Origin::Pruned { what, .. }
            | meta::Origin::Refined { what, .. }
            | meta::Origin::ConType { what, .. } => Data::InWords {
                said: in_words(what),
            },
            meta::Origin::Projected { field, what, .. } => Data::Component {
                field: self.label_named(field),
                of: in_words(what),
            },
        }
    }

    /// [`Self::described`] as a datum of a message.
    fn described_as_data(&self, m: antt_terms::syntax::MetaId) -> crate::matter::reason::StandsFor {
        let own = &self.metas.entry(m).origin;
        let mut root = own;
        while let meta::Origin::Pruned { from, .. }
        | meta::Origin::Refined { from, .. }
        | meta::Origin::Projected { from, .. } = root
        {
            root = &self.metas.entry(*from).origin;
        }
        crate::matter::reason::StandsFor {
            a_part: !std::ptr::eq(own, root),
            of: self.origin_as_data(root),
        }
    }

    /// The error of a refusal that the kernel gave when it was asked in `cx` or beneath it. The variables of `cx` have the names that a goal there shows them
    /// by, so what the text at the place writes is shown as it writes it, and the refusal says which of the variables shown are out of scope there, as the
    /// elaborator's own refusals do. Without the context they have their binders' names: the text's `x` could be shown `x'`, and a variable that it
    /// hides `x`.
    pub fn kernel_error_in(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: Denied,
        fallback: Span,
    ) -> ElabError {
        let there = self.shown_there(cx, st, &e, Asker::NOBODY);
        self.kernel_error_by(e, fallback, there.map(|there| (cx, there)))
    }

    /// `place`: the context in which the kernel was asked, if the caller has it ([`Self::kernel_error_in`]).
    fn kernel_error_by(
        &self,
        e: Denied,
        fallback: Span,
        place: Option<(&Cx, ShownThere)>,
    ) -> ElabError {
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let limit = e.limit.map(error::Limit::of);
        let (said, _, _, whose) = self.said_and_whose(&e, place, Asker::NOBODY);
        let whose = self.open_levels_in(&e, &said).then(whose);
        let refused = error::refused_by_the_kernel((e.kind, limit), said);
        whose
            .finds(at.unwrap_or(fallback), |whose| {
                crate::matter::kernel_rejected::Finding::RefusedByTheKernel { refused, whose }
            })
            .limited_by(limit)
    }

    /// The clause on the open levels that `said`, the words of `e`, show. The kernel takes such a level for a fixed one.
    fn open_levels_in(&self, e: &Denied, said: &crate::message::Parts) -> error::Legend {
        let mut open = ShownMetas::default();
        for part in e.parts().iter().filter(|_| self.metas.a_level_is_open()) {
            if let antt_terms::error::Part::Term(shown) = part {
                (self.metas).unsolved_levels_in(self.terms(), shown.term(), &mut open.levels);
            }
        }
        // (a long term is cut)
        open.levels.retain(|p| {
            let name = self.metas.level_meta_legend(*p).name;
            said.as_slice().iter().map(Part::print).any(|text| {
                let mut ends = text.match_indices(&name).map(|it| it.0 + name.len());
                ends.any(|end| !text[end..].starts_with(|c: char| c.is_ascii_digit()))
            })
        });
        self.whose_blanks(&open)
    }

    /// What the kernel says in `e` ([`Self::said_by_the_kernel`]), and the clause on what it shows: the variables that the text at `place` cannot write, then the
    /// definitions with holes, in the order of the elaborator's own refusals. `asker`: what a tactic that quotes the kernel adds ([`Asker`]); with the words come its terms,
    /// printed by the same names, and the names of its binders.
    fn said_and_whose(
        &self,
        e: &Denied,
        place: Option<(&Cx, ShownThere)>,
        asker: Asker<'_>,
    ) -> (crate::message::Parts, Vec<Part>, Vec<String>, error::Legend) {
        let holed = match self.seen.something_stands_by_its_signature() {
            true => {
                let shown: Vec<TmId> = (e.parts().iter())
                    .filter_map(|part| match part {
                        antt_terms::error::Part::Term(shown) => Some(shown.term()),
                        _ => None,
                    })
                    .collect();
                self.holed_among_these(None, &shown, &[])
            }
            false => error::Legend::default(),
        };
        let Some((cx, shown_there)) = place else {
            // (the asker then prints what it has by itself)
            let said = self.said_by_the_kernel(e, &self.functions_placed());
            return (said, Vec::new(), Vec::new(), holed);
        };
        let ShownThere {
            said,
            beside,
            names,
            depth,
            beneath,
        } = shown_there;
        let mut places = Vec::new();
        let said = crate::m![error::beneath_unwritten(&beneath, &mut places), said];
        // (Of an induction hypothesis that no pattern has named it is said whose it is, if that is known, and else nothing: the text has no place to name it. Nothing is
        // said of a binder beneath the place, which is no variable of the place: of the asker's the refusal says that its terms stand beneath it.)
        let reach = cx.reach();
        let mut shown = ShownMetas::default();
        for part in said.as_slice().iter().chain(&beside) {
            let more = names.not_in_scope_in(part, &|l| cx.made_for(self, l), &|l| {
                cx.blank_that_binds(self.terms(), l)
            });
            let told = |v: &&NotInScope| {
                (v.level as usize) < depth
                    && (matches!(v.made_for, Some(MadeFor::AHypothesis(..)))
                        || !reach.is_an_unnamed_hypothesis(Lvl(v.level)))
            };
            let told: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
            shown.not_in_scope.extend(told.into());
        }
        let bound = (names.names[depth..].iter())
            .take(asker.bound.len())
            .cloned()
            .collect();
        let whose = self.not_in_scope(&shown).then(holed).also_naming(places);
        (said, beside, bound, whose)
    }

    /// [`Self::kernel_error_in`] apart, for a refusal that quotes the kernel's words in a sentence of its own: the place, the words, and the clause on what they show.
    pub(crate) fn said_by_the_kernel_in(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: &Denied,
        fallback: Span,
        asker: Asker<'_>,
    ) -> (
        Span,
        crate::message::Parts,
        Vec<Part>,
        Vec<String>,
        error::Legend,
    ) {
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let place = self.shown_there(cx, st, e, asker).map(|there| (cx, there));
        let (said, beside, bound, whose) = self.said_and_whose(e, place, asker);
        (at.unwrap_or(fallback), said, beside, bound, whose)
    }

    /// The terms of the kernel's refusal `e`, which was asked in `cx` or beneath it, and the asker's own, all shown by ONE assignment of names, the display's
    /// ([`Cx::show_beneath`]). `None` if the names that the kernel hands back with a term do not begin with the binders of `cx` and then the asker's: it was asked
    /// elsewhere, and `cx` says nothing of its terms.
    fn shown_there(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: &Denied,
        asker: Asker<'_>,
    ) -> Option<ShownThere> {
        use antt_terms::error::Part as Said;
        let depth = cx.k.lvl().0 as usize;
        let mut binders: Vec<Name> = (0..depth as u32)
            .rev()
            .map(|i| cx.k.lookup(st, i).expect("a variable of the context").name)
            .collect();
        binders.extend(asker.bound.iter().map(|b| b.0));
        // (the contexts of one refusal's terms lie one beneath another: the longest holds them all)
        let terms = || {
            e.parts().iter().filter_map(|part| match part {
                Said::Term(shown) => Some(shown),
                _ => None,
            })
        };
        for shown in terms() {
            if shown.names().len() > binders.len() && shown.names().starts_with(&binders) {
                binders = shown.names().to_vec();
            }
        }
        let beneath_the_place = |shown: &antt_terms::error::Shown| {
            shown.names().len() >= depth && binders.starts_with(shown.names())
        };
        if !terms().all(beneath_the_place) {
            return None;
        }
        let kind = |k: usize| match asker.bound.get(k) {
            Some((_, true)) => LevelKind::Dim,
            Some((_, false)) => LevelKind::Term,
            None => LevelKind::Prf,
        };
        let beneath: Vec<_> = (binders[depth..].iter().enumerate())
            .map(|(k, name)| (*name, kind(k)))
            .collect();
        let zonked = |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        let theirs = terms().map(|shown| (shown.names().len() - depth, zonked(shown.term())));
        let own = asker.beside.iter().copied();
        // (With what the text writes put for what it cannot write: matches §20.7a. That reads values back, which a task at a limit cannot do.)
        let written = WrittenHere::default();
        let asked: Vec<(usize, TmId)> = (theirs.chain(own))
            .map(|(k, t)| match e.limit {
                None => (
                    k,
                    cx.put(self, st, &written, false, ((depth + k) as u32, t)),
                ),
                Some(_) => (k, t),
            })
            .collect();
        let (mut shown, names) = cx.show_beneath(st, self, &beneath, &asked);
        let beside = shown.split_off(shown.len() - asker.beside.len());
        // The binders beneath the place that the kernel's terms mention. The kernel hands back names alone, and a dimension is written with its type. So one that is not the
        // asker's must be found in the asker's term, or be seen to be a dimension by a path that is applied at it; else nothing is said.
        let (of_the_asker, went_under) = (asker.bound.len(), &binders[depth..]);
        let in_its_term = (asker.beside.iter().find(|(k, _)| *k == of_the_asker))
            .zip(went_under.get(of_the_asker..))
            .map_or_else(Vec::new, |((_, t), names)| {
                derived::dimensions_among_the_binders(self.terms(), *t, names)
            });
        let (mut mentioned, mut dimensions): (Set<u32>, Set<u32>) = Default::default();
        for (k, t) in &asked[..shown.len()] {
            derived::free_levels(self.terms(), *t, (depth + k) as u32, &mut |l| {
                if l as usize >= depth {
                    mentioned.insert(l);
                }
            });
            derived::levels_a_path_is_applied_at(self.terms(), *t, (depth + k) as u32, &mut |l| {
                dimensions.insert(l);
            });
        }
        let told = |l: u32| {
            let k = l as usize - depth;
            let dimension = (asker.bound.get(k).map(|b| b.1))
                .or_else(|| *in_its_term.get(k - of_the_asker)?)
                .or(dimensions.contains(&l).then_some(true))?;
            let name = crate::names::shown(&names.names[l as usize]);
            Some((name.into_owned(), dimension))
        };
        let told: Option<Vec<_>> = mentioned.into_sorted().map(told).collect();
        let mut shown = shown.into_iter();
        let mut said = crate::message::Parts::default();
        for part in e.parts() {
            match part {
                Said::Words(words) => said.push(words.clone()),
                Said::Limit(limit) => said.push(antt_text::words::in_words(limit).to_string()),
                Said::Term(_) => said.push(shown.next().expect("a print for each term")),
            }
        }
        Some(ShownThere {
            said,
            beside,
            names,
            depth,
            beneath: told.unwrap_or_default(),
        })
    }

    /// [`said_by_the_kernel`], its terms copied by this elaborator's copier, with the metavariables and level metavariables that it has solved substituted. `functions`: see
    /// [`said_by_the_kernel`].
    #[expect(
        clippy::disallowed_methods,
        reason = "said_by_the_kernel calls Seen::printed beside each copy"
    )]
    fn said_by_the_kernel(
        &self,
        e: &Denied,
        functions: &[(Lvl, Name, Telescope)],
    ) -> crate::message::Parts {
        said_by_the_kernel(
            e,
            &self.seen,
            || self.copier(),
            |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t),
            functions,
        )
    }

    /// The names that a host has put behind `name`, each whole: `x.old`.
    fn lent_behind<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
        (self.opened_here().iter().map(|o| o.name.as_str()))
            .filter(move |it| (it.strip_prefix(name)).is_some_and(|rest| rest.starts_with('.')))
    }

    /// [`Self::opened`], as the text in hand has it.
    pub(crate) fn opened_here(&self) -> &std::sync::Arc<[crate::scope::OpenedHere]> {
        self.amb.opened_in_a_guest.as_ref().unwrap_or(&self.opened)
    }

    /// The context that a declaration's elaboration begins with, over the kernel's `k`. Call it after [`Elab::gather`]: if fillings are
    /// gathered, the context notes its binders' names for [`Cx::writable_at_levels`].
    pub(crate) fn root(&self) -> Cx {
        let mut cx = Cx::new(KCxt::empty());
        if matches!(self.gathers, Gather::Fillings(_)) {
            cx.surface = surface::Surface::noting_names();
        }
        cx
    }

    /// Says what this elaboration gathers beside its result, before anything is elaborated.
    pub(crate) fn gather(&mut self, what: Gather) {
        self.gathers = what;
    }

    /// Whether `t`, a term of a goal's record, printed bare reads as the display would have shown it: it mentions none of the index unifier's toolkit ([`tidy`]).
    fn reads_bare(&self, t: TmId) -> bool {
        !tidy::mentions_toolkit(self, t)
    }

    /// `t`, a term of a goal's record, with the metavariables solved by now filled in, if that changes it and the
    /// result can be printed ([`Self::reads_bare`]). Otherwise the text printed from `t` stays; so it does where the result may be larger
    /// than [`SHOWN_STEPS`] nodes (`sizes`: [`meta::MetaCxt::zonked_size`]'s). A term that holds no metavariable costs no step.
    fn filled_in(
        &self,
        st: &mut Reader<'_, '_>,
        sizes: &mut crate::hash::Map<TmId, (u64, bool)>,
        (t, over): (TmId, u32),
        (of, is): (AtTheEnd<'_>, InARecord),
    ) -> Result<Option<TmId>, antt_terms::store::ResourceLimitExceeded> {
        if !(self.metas).holds_any_metavariable(self.seen.terms(), t) {
            return Ok(None);
        }
        let (filled, anew) = self.zonk_at_the_end(st, Some(sizes), t)?;
        Ok(anew.then(|| self.as_the_text_writes_at_the_end(st, of, (over, filled), is)))
    }

    /// `t`, a term of a goal's record over `over` variables that has been filled in, with what the text writes put for what a solution has brought in and the text cannot write (matches §20.7a).
    /// It reads values back. A limit that strikes in the evaluator cannot be caught and gone on from, so near the step limit `t` is left as it is.
    fn as_the_text_writes_at_the_end(
        &self,
        st: &mut Reader<'_, '_>,
        (job, names): AtTheEnd<'_>,
        (over, t): (u32, TmId),
        is: InARecord,
    ) -> TmId {
        let Some((place, written)) = self.places_of_goals.get(&job) else {
            return t;
        };
        let (forms, cap) = (
            written.forms_at_the_end(self),
            crate::report::GOAL_PRINT_CAP,
        );
        let t = forms.map_or(t, |forms| forms.put(self, (over, t), is, cap));
        let Some(place) = place else { return t };
        // (the record shows a function by its own name, or has a line that says which function it is)
        let shown = |f: &&FunctionInHand| names.written.get(f.0.0 as usize) == Some(&true);
        if self.seen.max_steps().saturating_sub(st.steps()) <= 4 * SHOWN_STEPS {
            self.seen.limit_felt(error::Limit::Steps);
            return t;
        }
        if st.steps_left() <= 4 * SHOWN_STEPS {
            return t;
        }
        let in_hand = self.functions_in_hand_now_or_before();
        let (of, shown) = ((self.seen, &self.metas), in_hand.iter().filter(shown));
        place.asking(of, st, shown, |at, st| {
            written.put_in_a_record(at, st, (over, t), is)
        })
    }

    /// [`meta::MetaCxt::zonk_to_show`] of `t`, a term of a goal's record, and whether the result is another term that can be
    /// printed ([`Self::reads_bare`]). With `sizes`, `t` is handed back as it is where the result may be larger than [`SHOWN_STEPS`] nodes.
    /// For the end of the task, when the declaration's result is settled: a resource limit met here is handed back and not
    /// raised, so it costs what was to be filled in and not the declaration.
    fn zonk_at_the_end(
        &self,
        st: &mut Reader<'_, '_>,
        sizes: Option<&mut crate::hash::Map<TmId, (u64, bool)>>,
        t: TmId,
    ) -> Result<(TmId, bool), antt_terms::store::ResourceLimitExceeded> {
        let ts = self.seen.terms();
        caught(st, |st| {
            if sizes.is_some_and(|sizes| self.metas.zonked_size(ts, sizes, t) > SHOWN_STEPS) {
                return (t, false);
            }
            let filled = self.metas.zonk_to_show(ts, st, t);
            let anew = filled != t && self.reads_bare(filled);
            (filled, anew)
        })
    }

    /// [`meta::MetaCxt::blanks_bound_once`] of `t`, a term of a goal's record over the first `depth` variables of the context that `names` names, with the solutions
    /// filled in. `past_the_bound`: whether a tree that is past the rule's bound is gone into; not a line's value. `None`: `t` is printed as it is. For the very end of the task, as
    /// [`Self::zonk_at_the_end`] is: a resource limit met here costs the `let`s and nothing else.
    fn bound_once(
        &self,
        st: &mut Reader<'_, '_>,
        kept: &mut blanks_bound_once::Kept<'a>,
        (t, depth): (TmId, u32),
        past_the_bound: bool,
        unwritable: &[bool],
    ) -> Option<TmId> {
        let ts = self.seen.terms();
        let over = blanks_bound_once::Context {
            past_the_bound,
            depth,
            cannot_be_written: &|level| unwritable.get(level as usize) == Some(&true),
            reads_bare: &|t, _| self.reads_bare(t),
            eliminated_after: &|sort| {
                (self.seen.data_read(sort.data)).map(|d| d.elim_prefix(sort.sort))
            },
            under_its_binders: &|item, binders| match ts.get(item) {
                Tm::Def(d, _) => {
                    let body = self.seen.def_body_read(d)?.term()?;
                    (0..binders).try_fold(body, |body, _| match ts.get(body) {
                        Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => Some(under),
                        _ => None,
                    })
                }
                Tm::RecordTy(record, _) => (self.seen.record_read(record))
                    .filter(|r| r.nparams() == binders)
                    .map(|r| ts.add(Tm::RecTy(r.fields))),
                _ => None,
            },
        };
        let bound = caught(st, |st| {
            (self.metas).blanks_bound_once(ts, st, kept, t, &over)
        });
        bound.ok().flatten()
    }

    /// What of a goal's `record` is to be printed again. `goal` is the goal's type as it is to be shown, where that is not as recorded. Each
    /// listed line and each face's value is filled in, and its blanks are bound once ([`Self::bound_once`]).
    /// What is listed is worked out again by [`Cx::render`]'s rule over the terms that the record will show: a
    /// line goes if only a metavariable's arguments mentioned its binder and the solution does not, or if the metavariable is still open and
    /// the printer leaves the binder out of its arguments. None comes, since a solution is closed.
    /// The context stays as recorded at a resource limit, and if `goal`, filled in from the type before it was tidied, names a binder with no line.
    /// A face's value that would name such a binder stays as recorded.
    fn record_anew(
        &self,
        st: &mut Reader<'_, '_>,
        kept: &mut blanks_bound_once::Kept<'a>,
        (record, job): (RecordTerms, usize),
        goal: Option<TmId>,
        mut bound: Vec<super::Bound>,
        (wide, wide_values): (&[usize], Vec<WideValue>),
    ) -> Option<Reprint> {
        let ts = self.seen.terms();
        let wide = record.types_of(wide);
        let depth = record.names.names.len() as u32;
        let mut line_of: Vec<Option<usize>> = vec![None; depth as usize];
        for (at, line) in record.lines.iter().enumerate() {
            line_of[line.level as usize] = Some(at);
        }
        // (by what the prints show: a variable that is left out of a metavariable's arguments is not mentioned there)
        let left_out = |l: u32| record.names.unwritable.get(l as usize) == Some(&true);
        // (a function in hand has no line: the text writes it by its own name, applied)
        let is_told = |l: u32| {
            line_of[l as usize].is_some() || (left_out(l) && record.names.written[l as usize])
        };
        let (of, bound_before) = ((job, &record.names), bound.len());
        let faces: Vec<FaceTerms> = (record.faces.iter())
            .filter_map(|face| {
                let of = (of, InARecord::Face(None));
                let filled = self.filled_in(st, &mut kept.sizes, (face.value, depth), of);
                let filled = filled.ok()?;
                let plain = filled.unwrap_or(face.value);
                let anew =
                    self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable);
                bound.extend(anew.map(|term| super::Bound {
                    term,
                    plain,
                    as_recorded: filled.is_none(),
                }));
                let value = anew.or(filled)?;
                let mut has_its_lines = true;
                let seen = &mut Default::default();
                derived::free_levels_once_shown(ts, seen, value, depth, &left_out, &mut |l| {
                    has_its_lines &= is_told(l)
                });
                has_its_lines.then_some(FaceTerms { at: face.at, value })
            })
            .collect();
        let under_a_face: Vec<TmId> = (faces.iter().map(|face| face.value))
            .chain(bound[bound_before..].iter().map(|it| it.plain))
            .collect();
        let face_shown = |face: &FaceTerms| {
            let anew = faces.iter().find(|anew| anew.at == face.at);
            (anew.unwrap_or(face).value, depth)
        };
        let (mut mentioned, mut walked) = (vec![false; depth as usize], Default::default());
        // the shown terms whose mentions are still to be read, and the lines that are still to be listed
        let mut terms: Vec<(TmId, u32)> = (goal.or(record.goal).map(|t| (t, depth)).into_iter())
            .chain(record.faces.iter().map(face_shown))
            .chain(record.beside.iter().copied())
            .collect();
        let mut to_list: Vec<usize> = (0..record.lines.len())
            .filter(|at| !record.lines[*at].if_mentioned)
            .collect();
        let mut anew: Vec<Option<LineAnew>> = vec![None; record.lines.len()];
        let (mut at_a_limit, mut unlisted) = (false, false);
        loop {
            if let Some(at) = to_list.pop() {
                let line = &record.lines[at];
                if anew[at].is_some() {
                    continue;
                }
                let sizes = &mut kept.sizes;
                let [a_type, its_value] =
                    [InARecord::Type, InARecord::ValueOf(line.level)].map(|is| (of, is));
                let ty = (line.ty).map(|t| self.filled_in(st, sizes, (t, depth), a_type));
                let value = (line.value).map(|value| self.filled_in(st, sizes, value, its_value));
                let (Ok(ty), Ok(value)) = (ty.transpose(), value.transpose()) else {
                    at_a_limit = true;
                    break;
                };
                let value = value.flatten().zip(line.value.map(|(_, d)| d));
                let filled = ty.flatten();
                let ty = (filled.or(line.ty)).and_then(|plain| {
                    let term =
                        self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable)?;
                    bound.push(super::Bound {
                        term,
                        plain,
                        as_recorded: filled.is_none(),
                    });
                    Some(term)
                });
                let ty = ty.or(filled);
                // (the value likewise, at the depth that it is scoped at)
                let value = (value.or(line.value))
                    .and_then(|(plain, d)| {
                        let term =
                            self.bound_once(st, kept, (plain, d), false, &record.names.unwritable)?;
                        bound.push(super::Bound {
                            term,
                            plain,
                            as_recorded: value.is_none(),
                        });
                        Some((term, d))
                    })
                    .or(value);
                let against = value.and(filled.or(line.ty));
                terms.extend(ty.or(line.ty).map(|t| (t, depth)));
                terms.extend(value.or(line.value));
                anew[at] = Some(LineAnew {
                    at,
                    ty,
                    value,
                    against,
                    held_a_form: (self.unfolds.as_ref().zip(line.value))
                        .is_some_and(|(lifts, (value, _))| lifts.named_in(ts, &[value])),
                    unnamed: false,
                });
            } else if let Some((t, d)) = terms.pop() {
                derived::free_levels_once_shown(ts, &mut walked, t, d, &left_out, &mut |l| {
                    if !std::mem::replace(&mut mentioned[l as usize], true) {
                        unlisted |= !is_told(l);
                        to_list.extend(line_of[l as usize]);
                    }
                });
            } else {
                break;
            }
        }
        for (line, anew) in record.lines.iter().zip(&mut anew) {
            if let Some(anew) = anew {
                anew.unnamed = line.anonymous && !mentioned[line.level as usize];
            }
        }
        let as_recorded = |line: &Option<LineAnew>| {
            (line.as_ref()).is_some_and(|l| l.ty.is_none() && l.value.is_none() && !l.unnamed)
        };
        let lines = (!at_a_limit && !unlisted && !anew.iter().all(as_recorded))
            .then(|| anew.into_iter().flatten().collect());
        let anew = goal.is_some() || lines.is_some() || !faces.is_empty();
        let anything = anew || !wide.is_empty() || !wide_values.is_empty();
        let mut names = record.names;
        names.under_a_face.extend(under_a_face);
        anything.then_some(Reprint {
            goal,
            lines,
            faces_against: goal.or(record.goal).filter(|_| !faces.is_empty()),
            faces,
            bound,
            wide,
            wide_values,
            names,
            // (as the task ends: a solution may bring a level metavariable that was made after the hole was met)
            level_names: self.metas.level_names(&self.level_names),
            place: record.place,
            to_read: None,
        })
    }

    /// [`Reprint::to_read`] of `record`, which `anew` fills in. `types`: [`NfSpec::types`], for the variables that have no line.
    #[allow(clippy::type_complexity)]
    fn to_read(
        &self,
        (record, types): (&RecordTerms, &[(TmId, u32)]),
        anew: &Reprint,
    ) -> (read_again::Around, Vec<(Option<usize>, TmId)>) {
        let (ts, depth) = (self.seen.terms(), record.names.names.len() as u32);
        let mut entries = vec![(None, None); depth as usize];
        for &(ty, level) in types.iter().filter(|it| read_again::is_small(ts, it.0)) {
            entries[level as usize].0 = Some(ty);
        }
        let applies = |t: &TmId| {
            let mut any = false;
            ts.for_each_reachable(&[*t], |_, form| {
                any |= matches!(form, Tm::App(..) | Tm::Con(..))
            });
            any && read_again::is_small(ts, *t)
        };
        let goal = record.goal.filter(|_| anew.goal.is_none());
        let mut stand = Vec::from_iter(goal.filter(applies).map(|t| (None, t)));
        let mut now = vec![(None, None); record.lines.len()];
        for line in anew.lines.iter().flatten() {
            now[line.at] = (line.ty, line.value);
        }
        // (the innermost first, should the readings run out)
        for (at, (line, (ty, value))) in record.lines.iter().zip(now).enumerate().rev() {
            let stands = line.ty.filter(|_| ty.is_none()).filter(applies);
            stand.extend(stands.map(|t| (Some(at), t)));
            let below = |(t, over): (TmId, u32)| {
                let fit = read_again::is_small(ts, t) && !self.metas.holds_any_metavariable(ts, t);
                moved_down(ts, fit.then_some(t)?, over.checked_sub(line.level)?)
            };
            let value = value.or(line.value).map(below);
            let ty = ty.or(line.ty).and_then(|t| below((t, depth)));
            // (a definition without its value would be read as a variable, so it stays unknown)
            let value = value.flatten();
            entries[line.level as usize] = (ty.filter(|_| value.is_some() || !line.defined), value);
        }
        let around = read_again::Around {
            kinds: record.names.kinds.clone(),
            assumed: record.assumed.clone(),
            entries,
            ambient: record.ambient.clone(),
        };
        (around, stand)
    }

    /// The end of every kind of declaration's task, when its result is settled; `refusal`: the error that ends it. What is left serves the words, and some of it goes by answers of the
    /// display. So a limit on steps, toil or bytes that is met here costs words and the group's record, and holds the module's file to that limit; it costs no verdict.
    /// `root`: the context that every other context of this elaboration was made from ([`Self::root`]).
    pub(crate) fn finish(
        &mut self,
        root: &Cx,
        st: &mut Reader<'_, '_>,
        refusal: Option<&ElabError>,
    ) {
        use antt_terms::store::Resource::{Steps, StoreBytes, Toil};
        std::mem::take(&mut self.idle).tell_what_holds_in_some_cases_only(&mut self.notes);
        self.note_the_terms_that_wait(refusal.map(|it| it.span));
        let seen = self.seen;
        let done = caught(st, |st| {
            self.finish_nf_jobs(root, st, refusal);
            self.finish_goal_records(st);
        });
        if let Err(met) = done {
            // (A run for the editor that stops is made again without its records. The other limits are not the task's own counts.)
            if self.record_info || !matches!(met.resource, Steps | Toil | StoreBytes) {
                std::panic::resume_unwind(Box::new(met));
            }
            self.seen = seen;
            self.nf_jobs.clear();
            seen.limit_felt(error::Limit::of(met.resource));
            let why = antt_text::words::in_words(&met);
            let why = format!(
                "a resource limit was met while this goal was made ready to show, so a `?N` in it may be solved by now: {why}"
            );
            (self.goals.iter_mut().filter(|g| g.unreachable.is_none()))
                .for_each(|g| g.normal_note = Some(why.clone()));
            self.goals_changed_from(0);
        }
    }

    /// The very last step of the task: the goals' records are filled in whole ([`Self::record_anew`]). It comes after everything else
    /// that the task's steps count, [`Self::finish_nf_jobs`], so a limit met here costs a goal's context its
    /// filling in, or a warning, or what [`Self::finish`] says.
    fn finish_goal_records(&mut self, st: &mut Reader<'_, '_>) {
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        let mut kept = blanks_bound_once::Kept::over(self.seen.terms());
        for (nth, job) in jobs.iter_mut().enumerate() {
            let Some(record) = job.record.take() else {
                continue;
            };
            let wide: Vec<usize> = (self.goals.get(job.goal).into_iter())
                .flat_map(|g| g.context.iter().enumerate())
                .filter(|(_, e)| crate::report::hypothesis_is_wide(e))
                .map(|(at, _)| at)
                .collect();
            let wide_values =
                (self.goals.get(job.goal)).map_or(Vec::new(), |g| record.wide_values(g));
            // (a match defines opened names, so their types alone would bind them as variables)
            let types = (job.spec.as_ref().ok().filter(|spec| spec.opened.is_empty()))
                .map_or(&[][..], |spec| &spec.types);
            let as_recorded = || Reprint {
                goal: None,
                lines: None,
                faces: Vec::new(),
                faces_against: None,
                bound: Vec::new(),
                wide: Vec::new(),
                wide_values: Vec::new(),
                names: record.names.clone(),
                level_names: self.metas.level_names(&self.level_names),
                place: record.place.clone(),
                to_read: None,
            };
            // (nothing to fill in: no step is spent on it)
            if !record.open {
                let anew = job.reprint.get_or_insert_with(as_recorded);
                (anew.wide, anew.wide_values) = (record.types_of(&wide), wide_values);
                anew.to_read = Some(self.to_read((&record, types), anew));
                continue;
            }
            let (unchanged, recorded) = (as_recorded(), record.clone());
            let mut goal = job.reprint.as_ref().and_then(|re| re.goal);
            // (a type that is plainly its own normal form has had no filling in: a level metavariable may stand in it)
            if let (Err(why), Some(t)) = (&job.spec, record.goal)
                && why.is_empty()
            {
                let (depth, of) = (record.names.names.len() as u32, (nth, &record.names));
                let of = (of, InARecord::Type);
                let filled = self.filled_in(st, &mut kept.sizes, (t, depth), of);
                goal = filled.ok().flatten();
            }
            let bound = (goal.or(record.goal)).and_then(|plain| {
                let names = &record.names;
                let whole = (plain, names.names.len() as u32);
                let term = self.bound_once(st, &mut kept, whole, true, &names.unwritable)?;
                Some(super::Bound {
                    term,
                    plain,
                    as_recorded: goal.is_none(),
                })
            });
            let goal = bound.as_ref().map(|bound| bound.term).or(goal);
            let bound = bound.into_iter().collect();
            job.reprint = self.record_anew(
                st,
                &mut kept,
                (record, nth),
                goal,
                bound,
                (&wide, wide_values),
            );
            let anew = job.reprint.get_or_insert(unchanged);
            anew.to_read = Some(self.to_read((&recorded, types), anew));
        }
        self.nf_jobs = jobs;
    }

    /// The first step of [`Self::finish_nf_jobs`]. `jobs`: [`Elab::nf_jobs`].
    fn fill_in_the_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, jobs: &mut [NfJob]) {
        let ts = self.seen.terms();
        let contexts = root.postponed.of_jobs.take();
        for (nth, job) in jobs.iter_mut().enumerate() {
            let filled_in = |it: &mut TermNoted| std::mem::replace(&mut it.filled_in, true);
            if job.asked.as_mut().is_some_and(filled_in) {
                continue;
            }
            let Ok(spec) = &mut job.spec else { continue };
            if let Some((k, lets)) = contexts.get(&nth) {
                let until = st.steps() + st.steps_left().saturating_sub(1);
                let read = |st: &mut Reader<'_, '_>| types_named_by((k, lets), st, ts, spec);
                match st.broken_off_at(until, read) {
                    Some(types) => spec.types = types,
                    None => self.seen.limit_felt(error::Limit::Steps),
                }
            }
            // (the zonk is counted in the task's steps — one per node of the graph that it walks, when any
            // metavariable was solved; a refusal here costs this goal its normal form, not the declaration)
            let goal = spec.goal;
            // (the types of fields and lines were kept only if they hold no metavariable, and variables hold none)
            let filled = match job.fields.is_empty() && job.lines.is_empty() && !job.paths {
                true => self.zonk_at_the_end(st, None, goal),
                false => Ok((goal, false)),
            };
            let (zonked, anew) = match filled {
                Ok(z) => z,
                // (the reason quotes the kernel's sentence for the limit, except the step limit, the usual one here)
                Err(limit) => {
                    let what = job.asked.as_ref().map_or("type", |_| "term");
                    job.spec = Err(match limit.resource {
                        antt_terms::store::Resource::Steps => format!(
                            "filling in its solved metavariables went past the declaration's step limit — lift the {what} into a definition for `antt nf`"
                        ),
                        _ => format!(
                            "filling in its solved metavariables met a resource limit: {}",
                            antt_text::words::in_words(&limit)
                        ),
                    });
                    continue;
                }
            };
            let zonked = match zonked == goal {
                true => goal,
                false => {
                    let of = (nth, &spec.names);
                    let whole = (spec.depth, zonked);
                    self.as_the_text_writes_at_the_end(st, of, whole, InARecord::Type)
                }
            };
            if anew {
                job.reprint = Some(Reprint {
                    goal: Some(zonked),
                    lines: None,
                    faces: Vec::new(),
                    faces_against: None,
                    bound: Vec::new(),
                    wide: Vec::new(),
                    wide_values: Vec::new(),
                    names: spec.names.clone(),
                    level_names: self.metas.level_names(&self.level_names),
                    place: spec.place.clone(),
                    to_read: None,
                });
            }
            spec.goal = zonked;
            if zonked != goal
                && let Some((Some(place), _)) = self.places_of_goals.get(&nth)
            {
                let before = std::mem::take(&mut spec.opened);
                (spec.opened, spec.wholes) =
                    (place.written).opened_in(ts, &spec.lets, (zonked, spec.depth));
                for name in before {
                    if !spec.opened.iter().any(|it| it.1 == name.1) {
                        spec.opened.push(name);
                    }
                }
            }
            // (the `let`s that it names are evaluated with it)
            let mut lets = std::mem::take(&mut spec.lets);
            let filled = (lets.iter_mut().chain(&mut spec.opened)).try_for_each(|(t, _lvl)| {
                *t = self.zonk_at_the_end(st, None, *t)?.0;
                Ok::<(), antt_terms::store::ResourceLimitExceeded>(())
            });
            if filled.is_err() {
                job.spec = Err("filling in the solved metavariables of a `let` that it names met a resource limit".to_string());
                continue;
            }
            spec.lets = lets;
            // (A variable's type only lets a face fire. One that cannot be filled in, or is still open, is left out.)
            let types = std::mem::take(&mut spec.types);
            spec.types = (types.into_iter())
                .filter_map(|(t, lvl)| {
                    let filled = self.zonk_at_the_end(st, None, t);
                    Some((filled.ok()?.0, lvl))
                })
                .filter(|&(t, _)| self.metas.undetermined_in(ts, t, true).is_none())
                .collect();
            // (what is still open stands in such a term's normal form)
            if job.asked.is_some() {
                spec.level_names = self.metas.level_names(&self.level_names);
                continue;
            }
            self.metas.came_through.set(None);
            let defined = spec.lets.iter().chain(&spec.opened);
            let open = (std::iter::once(spec.goal).chain(defined.map(|l| l.0)))
                .find_map(|t| self.metas.undetermined_in(ts, t, true));
            if let Some(m) = open {
                job.spec = Err(match self.metas.came_through.take() {
                    // (what the type SHOWS is the term's metavariable, not what that waits for)
                    Some(g) => format!(
                        "the type mentions ?{n}, which stands for a term that waits (see the note on ?{n})",
                        n = self.metas.number(g)
                    ),
                    None if m.ends_with("(a hole)") => "the type mentions another hole".to_string(),
                    None => {
                        format!(
                            "the type mentions {m}, still undetermined when the declaration ends"
                        )
                    }
                });
            }
        }
    }

    /// The last in-task step of the goals' normal-form jobs ([`NfJob`]), when the declaration's
    /// elaboration is over: fill in the metavariables solved since each hole was recorded (one
    /// solved by the application the hole stands in, a moment later, counts), and turn a job
    /// whose type still mentions an unsolved one or another hole — a fresh task knows nothing of
    /// `?k` — into the reason its normal form is not shown. The jobs for a refusal's sides
    /// ([`NfSide`]: two, or one that stands alone) are kept, unchanged, only when `refusal`, the error that ends the declaration, is
    /// the one they were made for. Last, the hover types are filled in ([`Self::fill_in_hover_types`]).
    fn finish_nf_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, refusal: Option<&ElabError>) {
        let ts = self.seen.terms();
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        self.fill_in_the_jobs(root, st, &mut jobs);
        let goals = root.postponed.goals.take();
        if let Some(e) = refusal {
            jobs.extend(self.jobs_for_the_words_of(e));
            for (print, mut job) in self.prints_for_a_host.take() {
                if let (Some(shown), Some(side)) = (print.upgrade(), &mut job.side)
                    && let Some(at) = e.place_that_holds(&shown)
                {
                    let head = Box::new(error::HeadOf { shown, call: None });
                    side.part_of_the_goal = Some(Box::new(error::Related::HeadOf(head)));
                    side.at = at;
                    jobs.push(job);
                }
            }
        }
        if !goals.is_empty() {
            // (an editor is told at each hole too)
            let holes = self.goals.iter().filter(|_| self.record_info);
            let mut places = Vec::from_iter(refusal.iter().flat_map(|e| e.places()));
            for hole in holes.map(|g| g.span) {
                if !places.contains(&hole) {
                    places.push(hole);
                }
            }
            let seen = self.seen;
            seen.for_a_refusal_alone(|apart| {
                self.seen = apart;
                for at in places {
                    jobs.extend(self.jobs_for_the_goal_around(&goals, st, at));
                }
                self.seen = seen;
            });
        }
        // (the shortest first, and one job for the entries that have one value in one context)
        let mut hovers = root.postponed.hovers_to_compute.take().0;
        hovers.sort_by_key(|((at, _, of_a_name), ..)| (at.end - at.start, *of_a_name, at.start));
        let (seen, most) = (self.seen, if self.for_a_print() { 256 } else { 64 });
        let mut made: Map<(Val, usize), usize> = Map::default();
        for (entered, cx, ty) in hovers {
            let value = (ty, cx.identity().0);
            if !made.contains_key(&value) {
                let left = st.steps_left();
                if made.len() == most || left <= 4 * SHOWN_STEPS {
                    continue;
                }
                let at = entered.0;
                made.insert(value, jobs.len());
                seen.for_a_refusal_alone(|apart| {
                    self.seen = apart;
                    jobs.push(self.job_for_a_part(&cx, st, (ty, at), (String::new(), 0, at)));
                    self.seen = seen;
                });
            }
            (jobs[made[&value]].side.iter_mut()).for_each(|side| side.of_hovers.push(entered));
        }
        // (the jobs are run after the task, when its layer is gone)
        if let Some(lifts) = &self.unfolds {
            for job in &mut jobs {
                let mut roots = Vec::new();
                if let Ok(spec) = &mut job.spec {
                    // (a variable's type only lets a face fire: one that names such a constant is left out)
                    spec.types.retain(|&(t, _)| !lifts.named_in(ts, &[t]));
                    // (nor does it cost a side its job, below)
                    if job.side.is_some() {
                        (spec.names.variables.1).retain(|&(_, t)| !lifts.named_in(ts, &[t]));
                    }
                    crate::evacuate::Handles::each_handle(spec, &mut |t| roots.push(*t));
                }
                // (a goal that is printed again there needs the constants' names alone, which the session keeps)
                if job.asked.is_some() && lifts.named_in(ts, &roots) {
                    job.spec = Err("antt can't compute a term that contains an `unfold … in` of its own declaration. Choose the term after `in`".to_string());
                } else if lifts.named_in(ts, &roots) {
                    job.spec = Err("it mentions the constant that an `unfold … in` of this declaration stands for, and antt computes normal forms after the declaration's task, when that constant is no longer in view".to_string());
                }
            }
            // (nor is a part of a side computed there, if either side of that refusal mentions such a constant)
            let whose = |job: &NfJob| job.side.as_ref().map(|side| side.of_a_later_refusal);
            for jobs in jobs.chunk_by_mut(|a, b| whose(a) == whose(b)) {
                let mut roots = Vec::new();
                let sides = jobs.iter_mut().filter_map(|job| job.side.as_mut());
                for side in sides.filter(|side| side.part_of_the_goal.is_none()) {
                    roots.push(side.term);
                    if let Some(over) = &mut side.over {
                        crate::evacuate::Handles::each_handle(over, &mut |t| roots.push(*t));
                    }
                }
                if lifts.named_in(ts, &roots) {
                    // (nor the other side, beside one that stays as it is quoted: what is asked for would then be sought in head forms, over that side's context)
                    let mixed = (jobs.iter().filter_map(|job| job.side.as_ref())).any(|s| s.open);
                    for job in jobs {
                        if mixed {
                            job.spec = Err(String::new());
                        }
                        if let Some(side) = &mut job.side {
                            side.over = None;
                        }
                    }
                }
            }
        }
        self.nf_jobs = jobs;
        self.fill_in_hover_types(root, st);
    }

    /// Adds `note` by [`Note::joins`].
    pub(crate) fn note_once(&mut self, note: Note) {
        if note.kind == NoteKind::TacticIdleEntry {
            self.idle.now.push(note.clone());
        }
        note.joins(&mut self.notes);
    }

    /// A goal for each of `holes`, which stand in text that is never elaborated, under a cofibration that reads `shown`.
    fn list_as_unreachable(&mut self, holes: Vec<(Span, Option<String>)>, shown: &str) {
        for (span, name) in holes {
            self.goals.push(Goal {
                id: String::new(),
                span,
                name,
                context: Vec::new(),
                opened: Vec::new(),
                opened_left_out: 0,
                records: Vec::new(),
                unfolding: Vec::new(),
                cofibration: None,
                goal: None,
                boundary: Vec::new(),
                probe: None,
                unreachable: Some(shown.to_string()),
                normal_note: None,
                computed: None,
                by_shape: None,
                stated_lines: None,
                unfolded_lines: None,
                waiting: Vec::new(),
                decides: Vec::new(),
                met_before_a_stop: false,
                left_blank: false,
                counted: false,
                uses: Vec::new(),
                parts: Default::default(),
                projections: None,
                stated_from: Vec::new(),
                shows: Vec::new(),
            });
        }
    }

    /// Remember that `written` was passed over on this visit, in `cx`, because the cofibration `phi` it
    /// stands under cannot hold there.
    pub(crate) fn passed_over(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        phi: &Val,
        written: Written<'_>,
    ) {
        if self.text_key(written).is_none() {
            return;
        }
        let under_a_face = "this stands under a face or hypothesis";
        let empty = "the empty system `[ ]` stands for it";
        let instead = "write `[ ]` instead (in parentheses where it is an argument)";
        let (texts, alone, stands, becomes, remedy): (&[TmRef], bool, &str, &str, &str) =
            match &written {
                Written::Term(e) => (
                    std::slice::from_ref(e),
                    true,
                    under_a_face,
                    empty,
                    "write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component",
                ),
                Written::InAV(e) => (
                    std::slice::from_ref(e),
                    true,
                    "this part of a V form stands under `r = 0`, where `r` is the form's dimension, a face",
                    empty,
                    instead,
                ),
                Written::AtAPartialType(e) => (
                    std::slice::from_ref(e),
                    true,
                    "this is expected at a partial type `[φ] → …`, so it stands under `φ`, a hypothesis",
                    empty,
                    instead,
                ),
                Written::Section(e) => (
                    std::slice::from_ref(e),
                    false,
                    "the type expected here has a hypothesis `[φ]`; after it this operator section stands under `φ`, a hypothesis",
                    empty,
                    "write a λ instead of the section, with `[ ]` for its body from that hypothesis on",
                ),
                Written::TermsAnd(ts, more) => match more {
                    More::Binders => (
                        ts,
                        false,
                        under_a_face,
                        "the empty system `[ ]` stands for it and for the λ's binders after that hypothesis",
                        "delete those binders and write `[ ]` for the body",
                    ),
                    More::Patterns(block) => (
                        ts,
                        false,
                        under_a_face,
                        match block {
                            None => {
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis"
                            }
                            Some(_) => {
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis, and the clause's `where` block is not checked there"
                            }
                        },
                        "delete those patterns and write `[ ]` for the body",
                    ),
                    More::Telescope => (
                        ts,
                        false,
                        under_a_face,
                        "one empty system `[ ]` stands for everything after that hypothesis",
                        "write one `[ ]` for all of it, as in `[ φ ] → [ ]`",
                    ),
                },
                Written::TubeInAFace(e, _) => (
                    std::slice::from_ref(e),
                    false,
                    "this tube in a constructor's face has a cofibration",
                    "the face is read without the tube",
                    "remove the tube, or correct its cofibration",
                ),
            };
        // (`[ ]` is what stands there anyway: nothing to tell)
        if alone && matches!(self.ast.get(texts[0]), ast::Tm::Sys(faces) if faces.is_empty()) {
            return;
        }
        let at = match written {
            Written::TubeInAFace(_, cofibration) => cofibration,
            _ => self.span(texts[0]),
        };
        // (printed as read back, not through `show_val`: it may never be shown, and a cofibration
        // has nothing for display tidying to compute)
        let shown = {
            // (a note holds strings)
            let t = st.quote_cof(cx.k.q(), *phi);
            self.show_tm(cx, st, t).print().into_text()
        };
        // (Of a tube in a face the assumptions are not told: in the `x ≡ y` spelling the face's equation is on a dimension
        // that the author never named.)
        let in_a_face = matches!(written, Written::TubeInAFace(..));
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let all = cx
            .assumed
            .iter()
            .map(|&(face, at)| crate::elab::termmap::shifted(ts, face, 0, depth - at));
        let all = all.reduce(|a, b| ts.add(Tm::CofAnd(a, b)));
        let assumed =
            (all.filter(|_| !in_a_face)).map(|t| as_written(&self.show_tm(cx, st, t).print()));
        self.dead.push(DeadText {
            at,
            stands,
            becomes,
            remedy,
            shown,
            assumed,
        });
    }

    fn text_key(&self, written: Written<'_>) -> Option<TextKey> {
        let first = match written {
            Written::Term(e)
            | Written::InAV(e)
            | Written::AtAPartialType(e)
            | Written::Section(e)
            | Written::TubeInAFace(e, _) => e,
            Written::TermsAnd(ts, _) => ts[0],
        };
        Some(TextKey(std::ptr::from_ref(self.ast) as usize, first))
    }

    /// Whether hover information is being recorded here: the session asked for it
    /// (`record_info`).
    pub(crate) fn recording(&self) -> bool {
        self.record_info
    }

    /// Record that the projection `.f` whose label is the token `label` names field `k` of `record`, for the editor
    /// (under [`Elab::record_info`] or [`Elab::record_projections`]; not where a repeat binder's shared type is elaborated again).
    pub(crate) fn note_projection(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
    ) {
        self.note_field(label, record, k, InfoKind::Projection);
    }

    /// [`Self::note_projection`] for the label of a record term, `record { f = e }`'s `f`.
    pub(crate) fn note_label(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
    ) {
        self.note_field(label, record, k, InfoKind::Label);
    }

    fn note_field(
        &mut self,
        label: TokIx,
        record: antt_terms::syntax::RecordId,
        k: usize,
        kind: InfoKind,
    ) {
        if !(self.record_info || self.record_projections) {
            return;
        }
        let Some(field) = self.seen.field_row(record, k as u32) else {
            return;
        };
        // (a field whose projection function was refused has no item to be known by)
        let of @ KernelRef::Field(_) = self.seen.row(field).kernel else {
            return;
        };
        let of = Named::Item(of);
        let At { span, about } = self.name_at(label);
        self.info.push(Info {
            span,
            about,
            kind,
            ty: String::new(),
            names: vec![NameIn { at: 0..0, of }],
            cut: None,
            run: None,
        });
    }

    /// Record `words` for what stands at `at`, which has no type to print: a sort that lies in no universe, a tactic's account of its call. `run`: [`Info::run`].
    pub(crate) fn note_words(&mut self, at: At, words: &str, run: Option<Run>) {
        let At { span, about } = at;
        if self.recording() {
            self.info.push(Info {
                span,
                about,
                kind: InfoKind::Checked,
                ty: words.to_string(),
                names: Vec::new(),
                cut: None,
                run,
            });
        }
    }

    /// Record, for hover at the token `tok` that binds a variable of `cx`, the variable's type as `cx` has it: what a
    /// use of it there shows. A type is printed with the metavariables solved so far, so a caller whose binder can
    /// be bound at an undetermined type calls this after it has elaborated the binder's scope. A `_` is such a token too. The type names the `let`s above the binder alone.
    pub(crate) fn note_binder(&mut self, cx: &Cx, st: &mut Reader<'_, '_>, tok: TokIx) {
        let id = self.binder_id(tok);
        if self.recording()
            && !id.is_inserted()
            && cx.slot(id).is_some()
            && let Some((index, ty)) = cx.local(st, id)
        {
            let level = cx.lvl().0 - 1 - index.0;
            self.note_node_below(cx, st, self.name_at(tok), ty, InfoKind::Name, level);
        }
    }

    /// Warns of a pattern's variable at this data type, if its name calls for that.
    fn warns_at_a_data_type(&mut self, tok: TokIx, sort: SortRef, bound_in: BoundIn) {
        let in_a_match = matches!(bound_in, BoundIn::AMatch);
        match self.constructor_of_the_sort_like(tok, sort, in_a_match) {
            Some(like) => self.warns_of_a_variable(None, tok, like, bound_in),
            None if in_a_match => self.a_capital_binds_at(tok, sort),
            None => {}
        }
    }

    /// The warning at `tok`, by what [`Self::constructor_spelled_like`] found.
    fn warns_of_a_variable(
        &mut self,
        cx: Option<&Cx>,
        tok: TokIx,
        (sort, near, c): (SortRef, Option<String>, GlobalId),
        bound_in: BoundIn,
    ) {
        let name = self.text(tok);
        let written = || {
            crate::elab::shows::matches_sem::forms::constructor_to_write(
                self.seen,
                &self.place(),
                c,
            )
        };
        // (the type as it can be written at this place: the advice is to write the constructor behind it)
        let Some(data) = self.data_read(sort.data) else {
            return;
        };
        let ty = self.stated(cx, &data.sorts[sort.sort as usize].name);
        let note = match bound_in {
            _ if let Some(near) = near => crate::report::near_a_constructor_note(
                name,
                ty.as_str(),
                &near,
                written().as_deref(),
            ),
            // (behind a mark nothing can be written; a module may still pass the constructor itself on)
            _ if ty.is_a_mark() => crate::report::like_a_constructor_note_out_of_reach(
                name,
                ty.as_str(),
                written().as_deref(),
                matches!(bound_in, BoundIn::ATupleOfNames),
            ),
            BoundIn::AMatch => crate::report::like_a_constructor_note(name, ty.as_str()),
            BoundIn::ATupleOfNames => {
                crate::report::like_a_constructor_note_in_a_tuple(name, ty.as_str())
            }
        };
        let at = self.name_at(tok).span;
        self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
    }

    /// Warns of an unused variable of two characters or more that begins with a Latin capital, if every constructor of its type does too and one has no explicit field.
    fn a_capital_binds_at(&mut self, tok: TokIx, sort: SortRef) {
        let (name, directory) = (self.text(tok), self.seen.directory());
        if name.starts_with(|c: char| c.is_ascii_uppercase())
            && self.toks.generated(tok).is_none_or(|(_, made)| made.given)
            && (directory.global_of_sort(sort)).is_some_and(|row| directory.all_capitals(row, name))
            && self.may_be_a_misspelling(tok)
            && let Some(data) = self.data_read(sort.data)
        {
            let ty = self.stated(None, &data.sorts[sort.sort as usize].name);
            let note = crate::report::capital_as_a_constructor_note(name, ty.as_str());
            let at = self.name_at(tok).span;
            self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
        }
    }

    /// The data type, the constructor's name if it is only near (asked only if `or_near`), and the constructor.
    pub(crate) fn constructor_spelled_like(
        &self,
        st: &Reader<'_, '_>,
        tok: TokIx,
        ty: Val,
        or_near: bool,
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
        self.constructor_of_the_sort_like(tok, self.data_type_seen(st, ty)?, or_near)
    }

    fn constructor_of_the_sort_like(
        &self,
        tok: TokIx,
        sort: SortRef,
        or_near: bool,
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
        let name = self.text(tok);
        if name == "_" || (self.toks.generated(tok)).is_some_and(|(_, made)| !made.given) {
            return None;
        }
        let directory = self.seen.directory();
        let row = directory.global_of_sort(sort)?;
        if let Some(c) = directory.constructor_named(row, name) {
            return Some((sort, None, c));
        }
        let (near, c) = or_near.then(|| directory.bare_constructor_near(row, name))??;
        (self.may_be_a_misspelling(tok)).then_some((sort, Some(near), c))
    }

    /// Whether the pattern's variable `tok` may have been meant as a constructor of another spelling.
    fn may_be_a_misspelling(&self, tok: TokIx) -> bool {
        // (in `{x}`, short for `{x = x}`, the name is the signature's, so it is no misspelling)
        use crate::token::{Rw, TokKind as K};
        let name = self.text(tok);
        let a_pun = match self.toks.toks.get(..tok.ix()).unwrap_or_default() {
            [.., open, label, eq] if eq.kind == K::Rw(Rw::Eq) => {
                open.kind.opens_bracket()
                    && self.text(TokIx(tok.0 - 2)) == name
                    && label.kind == K::Name
            }
            [.., open] => matches!(open.kind, K::LBrace | K::LInstance),
            [] => false,
        };
        // (a variable that the text goes on to use was meant as one: `zeros`, `zero'`)
        !a_pun
            && !([&self.ast].into_iter().chain(&self.where_arenas))
                .chain(&self.arenas)
                .any(|ast| ast.names_the_variable(self.binder_id(tok)))
    }

    /// The sort that the type `ty` is an application of, as far as LOOKING tells: nothing is computed, so no step or toil is spent, and an admitted
    /// text cannot come to a limit by it. A data type at sight is seen ([`at_sight`]). So is one behind definitions that have a body, an `abbrev`
    /// above all: each is replaced by the head of its body, past the λs of its parameters (with a typed one's annotation) and the arguments of an application, with no
    /// substitution, for a few links. Each link lists a read of that body. Not seen: a type that a computation has to produce; an abbreviation
    /// whose body's head is its own parameter (`Same A = A`) or a `let`; a sealed definition, also where an `unfolding` line unfolds it.
    fn data_type_seen(&self, st: &Reader<'_, '_>, ty: Val) -> Option<SortRef> {
        let d = match at_sight(st, ty) {
            AtSight::Data(sort) => return Some(sort),
            AtSight::Folded(d) => d,
            AtSight::Other => return None,
        };
        match self.terms().get(self.head_behind(d)?) {
            Tm::DataTy(sort, _) => Some(sort),
            _ => None,
        }
    }

    /// The head of the body of `d`, through further definitions, as [`Self::data_type_seen`] looks for it.
    fn head_behind(&self, mut d: antt_terms::syntax::DefId) -> Option<TmId> {
        const LINKS: usize = 8;
        let terms = self.terms();
        for _ in 0..LINKS {
            let mut head = self.seen.def_body_alone_read(d)?.term()?;
            loop {
                head = match terms.get(head) {
                    Tm::Lam(_, t) | Tm::App(t, _) | Tm::The(_, t) => t,
                    // (a typed parameter's annotation, which is kept under its λ)
                    Tm::Let(_, _, _, t) if termmap::keeps_an_annotation(terms, head) => t,
                    _ => break,
                };
            }
            match terms.get(head) {
                Tm::Def(next, _) => d = next,
                _ => return Some(head),
            }
        }
        None
    }

    /// If looking shows that `ty` is a record type: of each field a type whose head alone says something, or `None` if the text may not name the field. It is the declared type, or the
    /// argument of `ty` where that is a parameter.
    pub(crate) fn fields_that_can_be_named(&self, ty: TmId) -> Option<Vec<Option<TmId>>> {
        let terms = self.terms();
        // (the last argument first, as a declaration's indices count its parameters)
        let (mut head, mut given) = (ty, Vec::new());
        while let Tm::App(f, a) = terms.get(head) {
            given.push(a);
            head = f;
        }
        if let Tm::Def(d, _) = terms.get(head) {
            (head, given) = (self.head_behind(d)?, Vec::new());
        }
        let (fields, declared) = match terms.get(head) {
            Tm::RecTy(fields) => (fields, None),
            Tm::RecordTy(id, _) => (self.record_read(id)?.fields, Some(id)),
            _ => return None,
        };
        let hidden = |k| declared.is_some_and(|id| self.field_is_hidden(id, k));
        let of = |k: usize| {
            let ty = terms.field(fields, k).1;
            let Tm::Var(i) = terms.get(ty) else { return ty };
            let parameter = (i.0 as usize).checked_sub(k).and_then(|p| given.get(p));
            parameter.copied().unwrap_or(ty)
        };
        Some(
            (0..fields.len())
                .map(|k| (!hidden(k)).then(|| of(k)))
                .collect(),
        )
    }

    /// The printer and the copier for a hover's type, which stop at `cap` bytes. `shared`: the type has [`shared_parts`]' `let`s.
    fn hover_pens(&self, cap: usize, shared: bool) -> Pens<'a> {
        let levels = self.metas.level_names(&self.level_names);
        #[expect(
            clippy::disallowed_methods,
            reason = "a hover's text, made only for a group whose types are recorded, which leaves no record"
        )]
        let printer = (self.seen.printer().with_level_names(levels.clone()))
            .numbering_the_metavariables(self.metas.numbers());
        let place = self.hover_place();
        #[expect(
            clippy::disallowed_methods,
            reason = "as the printer above: for the same text"
        )]
        let copier = (self.seen.at_place(self.seen.copier(), &place)).with_level_names(levels);
        let pens = Pens {
            printer,
            copier: match shared {
                true => copier.leaving_the_types_of_lets_to_antt(),
                false => copier,
            },
        };
        pens.with_output_cap(cap)
    }

    /// [`Pens::hover_text`] of `t` within [`Self::hover_cap`], and the bound that cut it. A text that passes the display's cap is given with its shared parts bound once
    /// ([`shared_parts`]), if it is then whole. The third result says whether it was.
    fn hover_text(
        &self,
        scope: &mut crate::live_scope::LiveScope<'_>,
        (depth, t): (u32, TmId),
        (at_sight, reader): (&TypesAtSight, Option<&dyn antt_text::copy::Reader>),
    ) -> ((String, Noted, bool), Option<crate::report::CutBy>, bool) {
        let (ts, (cap, by), display) = (self.terms(), self.hover_cap(), crate::report::PRINT_CAP);
        let mut within = |cap, it| {
            let pens = self.hover_pens(cap, it != t);
            let copier = pens.copier.asking(reader);
            Pens { copier, ..pens }.hover_text(scope, ts, (depth, it), at_sight)
        };
        let is_cut = |it: &(String, _, _)| it.0.ends_with(antt_text::print::CUT_MARKER);
        let short = within(display, t);
        if !is_cut(&short) {
            return (short, None, false);
        }
        let shared = shared_parts::bound_once(self.seen, t).map(|t| within(cap, t));
        if let Some(whole) = shared.filter(|it| !is_cut(it)) {
            return (whole, None, true);
        }
        let long = if cap == display {
            short
        } else {
            within(cap, t)
        };
        let cut = is_cut(&long).then_some(by);
        (long, cut, false)
    }

    /// Whether a hover's type, which the rule prints as `text`, is read back. Where all of a file's types are recorded, only one that writes an argument in braces is, or in `⦃ ⦄` if a place is asked for.
    fn is_read_back(&self, text: &str) -> bool {
        let an_argument = |(at, brace): (usize, &str)| {
            let mut words = text[at + brace.len()..].split_whitespace();
            words.nth(1) == Some("=") && !text[..at].ends_with("record ")
        };
        let opens = |c| c == '{' || c == '⦃' && matches!(self.gathers, Gather::Types(_));
        self.seen.types_within().is_some() || text.match_indices(opens).any(an_argument)
    }

    /// The place at which a hover's type is printed: the declaration's, with the bodies that its run has read. A hover's type may be printed twice, and what the telling
    /// reads grows between the two. It is not weighed against the folded form: a text that comes out long is cut, and says so ([`Info::cut`]), which is no ground to write `‹private m.f›` for
    /// what can be shown unfolded.
    fn hover_place(&self) -> Place {
        Place {
            read: self.read_in_the_run.clone(),
            untried: true,
            supposes: false,
            ..self.place()
        }
    }

    /// The bound at which a hover's type stops, in bytes, and whose bound it is. A hover that a person reads
    /// shows at most what a message quotes of a type: the display's cap, [`crate::report::PRINT_CAP`]. For a program
    /// ([`Self::whole_types`]) it is the least of [`crate::report::DATA_CAP`], what is left of the file's room and the
    /// caller's own limit, and in no case less than the display's cap.
    fn hover_cap(&self) -> (usize, crate::report::CutBy) {
        use crate::report::{CutBy, DATA_CAP, PRINT_CAP};
        match &self.whole_types {
            None => (PRINT_CAP, CutBy::Display),
            // (the printer writes a space where it stops: one byte less, and the text keeps the bound)
            Some(room) => ([(DATA_CAP, CutBy::Type), (room.left(), CutBy::Answer)].into_iter())
                .chain(room.limit.map(|bytes| (bytes, CutBy::Caller)))
                .map(|(bytes, by)| (bytes.saturating_sub(1).max(PRINT_CAP), by))
                .min_by_key(|(bytes, _)| *bytes)
                .expect("two bounds at the least"),
        }
    }

    /// A hover's type of `bytes` bytes has been printed: it comes off the room for whole types, if there is one.
    fn hover_printed(&self, bytes: usize) {
        if let Some(room) = &self.whole_types {
            room.set_left(room.left().saturating_sub(bytes));
        }
    }

    /// A hover's type of `bytes` bytes is kept no longer: they go back to the room for whole types.
    fn hover_dropped(&self, bytes: usize) {
        if let Some(room) = &self.whole_types {
            room.set_left(room.left().saturating_add(bytes));
        }
    }

    /// When the declaration's elaboration is over: each hover type whose text showed a metavariable when it was
    /// printed is printed again with what has been solved since filled in, as a goal's type is
    /// ([`Self::finish_nf_jobs`]). It is printed by the names that its context had at the first printing: the steps that
    /// the live names took are taken again, on a scope of their own ([`LiveStep`]), and each type is printed where
    /// it was printed among them. A resource limit met here ends the recording run, as one met at a first printing
    /// does: the session then elaborates the declaration again without recording.
    fn fill_in_hover_types(&mut self, root: &Cx, st: &mut Reader<'_, '_>) {
        let early = std::mem::take(&mut self.printed_early);
        let mut places = root.postponed.hovers.take();
        let live = (self.live_names.take()).and_then(|(names, lets)| Some((names.steps?, lets)));
        let (Some((steps, first_lets)), false) = (live, early.is_empty()) else {
            return;
        };
        let ts = self.seen.terms();
        let mut lets = meta::LiveLets::sharing(&root.postponed.readings);
        let (mut again, here) = (Again::default(), self.brought_here());
        let is_long = |a: &str, b: &str| a.len().max(b.len()) > crate::report::PRINT_CAP;
        let readings = read_again::Shared::default();
        // (the readings of a text that is read in several cases are joined by their texts, which are the rule's)
        let mut cases: Map<_, Set<_>> = Map::default();
        for it in &self.info {
            let case = it.run.map(|run| (run.copy, run.branch));
            cases.entry((it.span, it.about)).or_default().insert(case);
        }
        // (by the place and the rule's text)
        let mut read_before: Map<_, _> = Map::default();
        let opened = self.amb.opened_in_a_guest.clone();
        for step in steps {
            let Some(n) = again.take(step, self.seen, &here) else {
                continue;
            };
            let e = &early[n];
            self.amb.opened_in_a_guest.clone_from(&e.opened);
            let Some(first) = self.info.get(e.info).filter(|i| i.span == e.span) else {
                continue;
            };
            if !e.open && e.to_read.is_none() {
                // (a sample that only a build with debug assertions keeps: it is printed again as it is and held to
                // the first printing, which stays in `info`. If either printing is cut or long the two are not compared:
                // they may have had different bounds.)
                let ((text, noted, _), cut, _) =
                    self.hover_text(again.scope(), (e.depth, e.ty), (&e.at_sight, None));
                debug_assert!(
                    first.cut.is_some()
                        || cut.is_some()
                        || is_long(&first.ty, &text)
                        || (text == first.ty && names_in(noted, &e.reach) == first.names),
                    "the second printing's text or names drifted from the first's: {text:?}, first {:?}",
                    first.ty
                );
                continue;
            }
            // (the first text goes: its bytes are room again)
            self.hover_dropped(first.ty.len());
            // The values are read back anew, now that more is solved: so what a solution holds is read as all else in a hover's type is, through the names that no
            // text can write ([`Self::read_back_for_a_hover`]). A solution's term holds their calls as they were made. If that takes too many steps, the solutions are put
            // into the first term.
            let place = places.remove(&(n as u32));
            let anew = place.as_ref().filter(|_| e.open).and_then(|k| {
                lets.follow(&first_lets, e.lets.1, st);
                let named = (&lets, &*again.scope(), &*e.reach.display, e.lets.0);
                let read = self.read_back_the_arrows(k, st, &e.from, named)?;
                let fit = a_hover_names(again.scope(), &e.reach.display, e.lets.0);
                Some((lets.as_written).named_in((ts, &self.metas), st, (read, e.depth), &fit))
            });
            // (The zonk is counted in the task's steps, as a goal's is. The term is printed and dropped, so shared parts are kept shared: written out as a
            // tree, a solution can take the run to the task's limit, which costs the declaration all its types.)
            let ty = self.metas.zonk_to_show(ts, st, anew.unwrap_or(e.ty));
            let at = (e.place.as_ref(), &*again.scope());
            let ty = self.as_a_hover_writes(st, at, (e.depth, ty));
            let at_sight = (place.as_ref().filter(|_| ty != e.ty))
                .map(|k| types_at_sight(k, st, &[ty], e.depth));
            let at_sight = at_sight.as_ref().unwrap_or(&e.at_sight);
            let mut shown = self.hover_text(again.scope(), (e.depth, ty), (at_sight, None));
            let one_case = cases[&(e.span, self.info[e.info].about)].len() == 1;
            let whole = shown.1.is_none() && !shown.0.2;
            let reads = one_case && whole && self.is_read_back(&shown.0.0);
            let there = e.to_read.as_ref().filter(|_| reads);
            let known = there.map(|it| (it.key(), shown.0.0.clone()));
            if let Some(read) = known.as_ref().and_then(|it| read_before.get(it)) {
                shown.clone_from(read);
            } else if let (Some(k), Some(there), Some(left)) =
                (place, there, readings.left.get().checked_sub(1))
            {
                readings.left.set(left);
                let Reach { surface, display } = e.reach.clone();
                let cx = Cx {
                    k,
                    surface,
                    display,
                    ..root.clone()
                };
                if let Some(around) = self.around_a_hover((&cx, st), (there, &readings), ty) {
                    let levels = self.metas.level_names(&self.level_names);
                    let symbols = there.symbols.clone();
                    let place = Place {
                        symbols,
                        ..self.hover_place()
                    };
                    let at = (place, levels);
                    let reader = read_again::ReadsAgain::new((self.seen, &readings), around, at);
                    shown =
                        self.hover_text(again.scope(), (e.depth, ty), (at_sight, Some(&reader)));
                }
                read_before.extend(known.map(|it| (it, shown.clone())));
            }
            let ((text, noted, _), cut, _) = shown;
            self.hover_printed(text.len());
            let i = &mut self.info[e.info];
            // (if either printing is cut or long the two are not compared: they may have had different bounds)
            debug_assert!(
                ty != e.ty
                    || reads
                    || text == i.ty
                    || i.cut.is_some()
                    || cut.is_some()
                    || is_long(&i.ty, &text),
                "the names of the second printing drifted from the first's: {text:?}, first {:?}",
                i.ty
            );
            i.cut = cut;
            i.ty = text;
            i.names = names_in(noted, &e.reach);
        }
        self.amb.opened_in_a_guest = opened;
    }

    /// Records the job that computes `t : ty`, which stands at `at`, if that may be the term whose normal form is asked for. It is recorded as a goal is, so that it
    /// has the names, and the calls as written, that a goal would have there.
    #[inline(never)]
    pub(super) fn note_term(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        At { span, about }: At,
        (t, ty): (TmId, Val),
    ) {
        let Some(asked) = (self.seen.normal_form_of()).filter(|_| self.recording()) else {
            return;
        };
        let Some(rank) = asked.rank(span) else {
            return;
        };
        let mut noted = self.nf_jobs.iter().filter_map(|job| job.asked.as_ref());
        if noted.any(|it| asked.rank(it.info.span) < Some(rank)) {
            return;
        }
        let ts = self.terms();
        let spec = match view_unless_defined(st, ty) {
            View::IType | View::CofType | View::PrfType(_) => {
                Err("a dimension or a cofibration has nothing to compute".to_string())
            }
            _ => {
                let ty = (ty != Val::NONE).then(|| read_back_to_show(&cx.k, st, ty, &[]));
                let ty = ty.flatten().unwrap_or_else(|| ts.add(Tm::Prf));
                let both = [(ts.name("0"), t), (ts.name("1"), ty)];
                let both = cx.k.eval(st, ts.add(Tm::Rec(ts.fields(&both))));
                let shown = self.showing_what_is_not_found_again(cx, st, |el, st| {
                    cx.show_goal(st, el, Some(both), &[], span)
                });
                let mut written = WrittenHere::of_a_goal(cx.k.env());
                written.keep_the_place(cx);
                let kept = (cx.place_in_a_leaf(), written);
                self.places_of_goals.insert(self.nf_jobs.len(), kept);
                match shown.goal_tm {
                    Some(both) => cx.job_of_a_goal(st, self, both, shown.names, true, &shown.lets),
                    None => Err("the term is too large to write out here. Make it a definition, and ask for that".to_string()),
                }
            }
        };
        let info = Info {
            span,
            about,
            kind: InfoKind::NormalForm,
            ty: String::new(),
            names: Vec::new(),
            cut: None,
            run: Some(self.run_in(cx, st)),
        };
        self.nf_jobs.push(NfJob {
            goal: usize::MAX,
            spec,
            record: None,
            reprint: None,
            side: None,
            fields: Vec::new(),
            lines: Vec::new(),
            paths: false,
            asked: Some(TermNoted {
                info,
                filled_in: false,
            }),
        });
    }

    /// Notes a node, naming no `let` from the level `below` on.
    fn note_node_below(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: At,
        ty: Val,
        kind: InfoKind,
        below: u32,
    ) {
        if !self.recording() {
            return;
        }
        if let Val::NONE = ty {
            let At { span, about } = at;
            self.info.push(Info {
                span,
                about,
                kind,
                ty: "(a pretype)".to_string(),
                names: Vec::new(),
                cut: None,
                run: Some(self.run_in(cx, st)),
            });
            return;
        }
        // (Without a bound one type can take the recording run to the task's limit, which costs the declaration all its types.)
        self.note_the_arrows(cx, st, [at], &[ty], kind, below);
    }

    /// `ty`, a type or a part of one that a hover is to show, read back as the graph that it is in memory ([`read_back_a_graph_to_show`]). A call, a stuck
    /// value or a type that is shared is written once, and the print shows the type as far as its cap goes. So whatever walks the term must remember the nodes that it
    /// has met, or stop at a bound of its own.
    /// The call of a definition whose name no text of this module can write ([`seen::Seen::is_written_nowhere_here`]) is read through: what is written is what the evaluator
    /// makes of it, `6` for `lower (6 ∷ []) 7 7`, or the eliminator that it is stuck at. The printer would unfold such a call too, but on terms, where
    /// it computes nothing that stands behind a name that can be written. Such a call is not written once if it comes to a constructor, a record or a λ, so a small
    /// call can read as a tree of any size: this reading has a grant of its own ([`Self::through_grant`]), past which the type is read again with the calls left folded.
    /// `None` if the graph takes more steps than the hover's cap allows: as many for each byte as a term that a message shows gets ([`SHOWN_STEPS`] for
    /// [`crate::report::SHOWN_CAP`]). `lets` are shown by their names.
    fn read_back_for_a_hover(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        ty: Val,
        lets: Option<LetsHere<'_>>,
    ) -> Option<TmId> {
        let known = std::cell::RefCell::new(crate::hash::Map::<DefId, bool>::default());
        let some = std::cell::Cell::new(false);
        let through = |d: DefId| {
            let through = *(known.borrow_mut().entry(d)).or_insert_with(|| {
                self.seen.numbered_by_antt(d) || self.seen.is_written_nowhere_here(d)
            });
            some.set(some.get() || through);
            through
        };
        // (What such a call unfolds to may be too large to write out where the call is not: `slow 22`, or the top of a tower in which each names the one below twice.)
        let steps = self.hover_steps();
        let Some(granted) = self.through_grant().map(|granted| granted.min(steps)) else {
            return read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps);
        };
        let began = st.steps();
        let read = read_back_a_graph_to_show(k, st, ty, &[], (Some(&through), lets), granted);
        if read.is_some() || (!some.get() && granted == steps) {
            return read;
        }
        if some.get() {
            // (A read-back goes few steps past its grant. The evaluation that a call asks for is not held to it.)
            let dear = st.steps() - began > 4 * granted;
            let lost = self.through_lost.get().saturating_add(1);
            self.through_lost.set(if dear { u32::MAX } else { lost });
        }
        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps)
    }

    /// What the reading of a hover's type with calls read through is granted, in steps ([`Self::read_back_for_a_hover`]): what a term in a message gets, whatever the hover's
    /// cap, since past it the type is read again. And less once some hovers of the declaration have lost that, as for the lines of a goal's context ([`LINE_GRANTS`]): a proof may
    /// have thousands of hovers over one such call. `None`, so that no call is read through any more, once a call of the declaration has been dear to compute: nothing
    /// bounds an evaluation but the task's limit, past which the declaration shows no types.
    fn through_grant(&self) -> Option<u64> {
        let lost = self.through_lost.get();
        Some(
            LINE_GRANTS[match lost {
                u32::MAX => return None,
                _ if lost < MOST_TOO_LARGE_IN_ALL => 0,
                _ if lost < MOST_TOO_LARGE_IN_ALL + MOST_AT_A_SIXTEENTH => 1,
                _ => 2,
            }],
        )
    }

    /// The type `A₀ → … → B`, `pieces` being `A₀`, …, `B`, values of the context `k`: each is read back there ([`Self::read_back_for_a_hover`]), and stands under the arrows
    /// before it, which bind nothing. `None`: a piece is too large to write out. It names those of `lets` below the level `below` that a goal at the place would name ([`Cx::lets_to_show`]).
    fn read_back_the_arrows(
        &self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        pieces: &[Val],
        (lets, names, display, below): (
            &meta::LiveLets,
            &crate::live_scope::LiveScope<'_>,
            &Display,
            u32,
        ),
    ) -> Option<TmId> {
        let fit = a_hover_names(names, display, below);
        let lets = (lets.table()).map(|lets| LetsHere { lets, fit: &fit });
        let ts = self.terms();
        let mut shown = None;
        for (arrows, piece) in pieces.iter().enumerate().rev() {
            let mut piece = self.read_back_for_a_hover(k, st, *piece, lets)?;
            if shown_as_variables::some_argument_projects(ts, &[piece]) {
                let type_of = |st: &mut Reader<'_, '_>, r| {
                    let (spent, began) = (&self.types_read_for_hovers, st.steps());
                    (spent.get() < self.seen.max_steps() / 16).then_some(())?;
                    let most = shown_as_variables::MOST_NODES_OF_A_TYPE;
                    let ty = (k.infer(st, r).ok()).and_then(|ty| {
                        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), most)
                    });
                    spent.update(|it| it + (st.steps() - began));
                    Some(self.metas.zonk_to_show(ts, st, ty?))
                };
                piece = self.metas.zonk_to_show(ts, st, piece);
                piece = shown_as_variables::Hovered::new(self.seen, &type_of).shown(st, piece, 0);
            }
            // (a piece is a graph)
            let piece = termmap::shift_a_graph(ts, st, piece, arrows as u32);
            shown = Some(match shown {
                None => piece,
                Some(rest) => ts.add(Tm::Pi(ts.name("_"), piece, rest)),
            });
        }
        shown
    }

    /// [`Self::note_node_below`] of the type `A₀ → … → B` ([`Self::read_back_the_arrows`]), at each of `ats`.
    pub(crate) fn note_the_arrows(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ats: impl IntoIterator<Item = At>,
        pieces: &[Val],
        kind: InfoKind,
        below: u32,
    ) {
        if !self.recording() {
            return;
        }
        let within = self.seen.types_within();
        let inside =
            |at: &At| within.is_none_or(|it| it.start <= at.span.start && at.span.end <= it.end);
        let ats = Vec::from_iter(ats.into_iter().filter(inside));
        if ats.is_empty() {
            return;
        }
        let is_a_name = |at: &At| match at.about {
            About::Node(_, e) => {
                use crate::ast::Tm::{Head, Proj, ProjN};
                matches!(self.ast.get(e), Head(_) | Proj(..) | ProjN(..))
            }
            _ => true,
        };
        let in_a_print = self.for_a_print() && self.seen.computed_types();
        if let [ty] = pieces
            && (within.is_some() || in_a_print && ats.iter().all(is_a_name))
        {
            // (a fresh `postponed`)
            let postponed = Rc::default();
            let apart = Cx {
                postponed,
                ..cx.clone()
            };
            let (all, places) = &mut *cx.postponed.hovers_to_compute.borrow_mut();
            for at in &ats {
                let entered = (at.span, at.about, kind == InfoKind::Name);
                let it = (entered, apart.clone(), *ty);
                match *places.entry(entered).or_insert(all.len()) {
                    new if new == all.len() => all.push(it),
                    had => all[had] = it,
                }
            }
        }
        // the names that the context displays, and its `let`s — kept live from the previous
        // node's context rather than settled anew (one print per node: settling the whole
        // context each time was quadratic in the nesting)
        let mut live = self.live_names.take().unwrap_or_else(|| {
            let levels = self.metas.level_names(&self.level_names);
            let names = LiveNames::new(levels, self.seen, self.brought_here(), Some(Vec::new()));
            (names, meta::LiveLets::sharing(&cx.postponed.readings))
        });
        live.0.sync(cx, st, self);
        // (put back before a step is counted: a tactic may catch the end of its steps and go on)
        let (names, lets) = self.live_names.insert(live);
        lets.move_to(&cx.k, st, &names.lets, names.same_lets);
        names.same_lets = names.lets.len();
        // (to depth 300, as the names are checked: it is a pass over the context)
        debug_assert!(
            cx.lvl().0 > 300 || lets.held().eq(cx.written_lets(st)),
            "the live table of `let`s drifted from the context"
        );
        let (names, lets) = self.live_names.as_ref().expect("put back above");
        let named = (lets, &names.scope, &*cx.display, below);
        let shown = self.read_back_the_arrows(&cx.k, st, pieces, named);
        let (names, lets) = self.live_names.as_mut().expect("put back above");
        let shown = shown.map(|t| {
            let (by, fit) = (
                (self.seen.terms(), &self.metas),
                a_hover_names(&names.scope, &cx.display, below),
            );
            lets.as_written.named_in(by, st, (t, cx.lvl().0), &fit)
        });
        for at in ats {
            match shown {
                Some(t) => self.note_node_at(cx, st, at, (t, pieces), kind, below),
                None => self.note_a_type_not_shown(at, kind, self.run_in(cx, st)),
            }
        }
    }

    /// [`Info::run`], in `cx`.
    fn run_in(&self, cx: &Cx, st: &Reader<'_, '_>) -> Run {
        Run {
            copy: self.amb.in_the_copy,
            branch: cx.k.theory().digest(st),
            depth: cx.lvl().0,
        }
    }

    /// [`SHOWN_STEPS`] scaled from a message's cap to this hover's. (The hover's cap is one byte under the bound that it was made from.)
    fn hover_steps(&self) -> u64 {
        let a_byte = SHOWN_STEPS / crate::report::SHOWN_CAP as u64;
        a_byte.saturating_mul(self.hover_cap().0 as u64 + 1)
    }

    /// The note of a type for which [`Self::read_back_for_a_hover`] gave `None`. The row holds words and no type, whole, as [`Self::note_words`] leaves them.
    fn note_a_type_not_shown(&mut self, at: At, kind: InfoKind, run: Run) {
        if !self.recording() {
            return;
        }
        let At { span, about } = at;
        self.info.push(Info {
            span,
            about,
            kind,
            ty: TYPE_NOT_SHOWN.to_string(),
            names: Vec::new(),
            cut: None,
            run: Some(run),
        });
    }

    /// [`Self::note_the_arrows`] at a type that has been read back: `t`, which stands in `cx`, from `pieces`, when the live names are those of `cx`.
    fn note_node_at(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: At,
        (t, pieces): (TmId, &[Val]),
        kind: InfoKind,
        below: u32,
    ) {
        let At { span, about } = at;
        let (shown, names, cut) = {
            let t = self.metas.zonk_to_show(self.terms(), st, t);
            let (depth, place) = (cx.k.lvl().0, cx.place_in_a_leaf());
            let names = (self.live_names.as_ref()).expect("the caller has moved them here");
            let at = (place.as_ref(), &names.0.scope);
            let t = self.as_a_hover_writes(st, at, (depth, t));
            // (taken only now: a tactic may catch the end of its steps and go on)
            let (mut live, lets) = (self.live_names.take()).expect("as above");
            let cap = self.hover_cap().0;
            let at_sight = types_at_sight(&cx.k, st, &[t], depth);
            let ((s, noted, open), cut, shared) =
                self.hover_text(live.scope(), (depth, t), (&at_sight, None));
            self.hover_printed(s.len());
            let reach = cx.reach();
            let names = names_in(noted, &reach);
            let to_read = open || cut.is_none() && self.is_read_back(&s);
            let to_read = to_read.then(|| self.at_a_hover(cx));
            let again = open || to_read.is_some();
            if again || (cfg!(debug_assertions) && self.info.len().is_multiple_of(7)) {
                live.printed(self.printed_early.len());
                if again {
                    let n = self.printed_early.len() as u32;
                    cx.postponed.hovers.borrow_mut().insert(n, cx.k.clone());
                }
                self.printed_early.push(PrintedEarly {
                    info: self.info.len(),
                    span,
                    ty: t,
                    from: if open { pieces.to_vec() } else { Vec::new() },
                    depth,
                    open,
                    reach,
                    lets: (below, lets.moves()),
                    at_sight,
                    place: place.filter(|_| open),
                    to_read,
                    opened: self.amb.opened_in_a_guest.clone(),
                });
            }
            // (every node is checked to depth 300, and every 997th beyond it, because a fresh
            // replay costs the whole context. A text the cap cut is not compared: the replay reads
            // the whole term for the hidden binders it mentions, the cut print only what it shows,
            // so the two may name a hidden binder differently. The replay prints at the hover's own place, so that only the names can differ: a
            // message's print also depends on which bodies the task has read, [`Self::hover_place`].)
            debug_assert!(
                cut.is_some()
                    || shared
                    || !(depth <= 300 || self.info.len().is_multiple_of(997))
                    || s == cx.show_term_as_a_hover(st, self, t, cap),
                "the live display names drifted from a fresh replay: live {s:?}, fresh {:?}",
                cx.show_term_as_a_hover(st, self, t, cap)
            );
            self.live_names = Some((live, lets));
            (s, names, cut)
        };
        self.info.push(Info {
            span,
            about,
            kind,
            ty: shown,
            names,
            cut,
            run: Some(self.run_in(cx, st)),
        });
    }

    /// `t`, a hover's type over the `depth` variables of `names`, with what the text at `place` writes put for what it cannot name ([`WrittenHere`]).
    fn as_a_hover_writes(
        &self,
        st: &mut Reader<'_, '_>,
        (place, names): (Option<&WrittenAt>, &crate::live_scope::LiveScope<'_>),
        (depth, t): (u32, TmId),
    ) -> TmId {
        let (place, mut asks) = (place.filter(|it| !it.written.tells_nothing()), false);
        if place.is_some() {
            derived::free_levels(self.terms(), t, depth, &mut |l| {
                asks |= !names.writable(l as usize)
            });
        }
        let put = place.filter(|_| asks).and_then(|place| {
            let (of, in_hand) = (
                (self.seen, &self.metas),
                self.functions_in_hand_now_or_before(),
            );
            self.asking_for_hovers(st, (&place.written, place.env?), |st, asked| {
                place.asking(of, st, in_hand.iter(), |at, st| asked.put(at, st, depth, t))
            })
        });
        put.map_or(t, |it| it.0)
    }

    /// What `ask` gives, and what it has worked out of `written`, as for a goal with the environment `env`. `None` once the task's hovers have spent a sixteenth of the step limit on it.
    fn asking_for_hovers<R>(
        &self,
        st: &mut Reader<'_, '_>,
        (written, env): (&WrittenAtALeaf, Env),
        ask: impl FnOnce(&mut Reader<'_, '_>, &WrittenHere) -> R,
    ) -> Option<(R, WrittenNow)> {
        let left = (self.seen.max_steps() / 16).checked_sub(self.hovers_asked_for.get())?;
        let (began, asked) = (st.steps(), WrittenHere::of_a_goal(env));
        let answer = st.broken_off_at(began + left, |st| ask(st, &asked));
        let list = asked.so_far();
        // (going through the list and its pairs counts no step)
        let looked_at = written.calls.borrow().len().min(MOST_PAIRS_LOOKED_AT);
        let nodes: usize = list.pairs.iter().map(|pair| pair.size).sum();
        let cost = st.steps() - began + (looked_at + nodes) as u64;
        self.hovers_asked_for.update(|spent| spent + cost);
        Some((answer?, list))
    }

    /// A value printed in `cx`, level parameters by name, the index unifier's toolkit computed
    /// away where that leaves a smaller term ([`tidy::tidy`]).
    pub fn show_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> Part {
        self.shown(cx, st, v, false).0
    }

    /// [`Elab::show_val`] for a tactic, with the variables that the print shows and the source cannot name, and, if `kept`, with the term that is shown.
    pub(crate) fn shown_val(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        kept: bool,
    ) -> (Part, Few<NotInScope>, Option<Printed>) {
        let (shown, metas, term) = self.shown_with_its_term(cx, st, v, false);
        let print = (term.filter(|_| kept).zip(metas.names)).map(|(term, by)| Printed {
            quoted: shown.print().into_text(),
            term,
            names: (*by).clone(),
            told_computed: false,
            a_part: None,
        });
        (shown, metas.not_in_scope, print)
    }

    /// The formula `f` read back in `cx`, where its face is not assumed, for [`Self::show_formula_read_back`]: its term, or the words that stand for one that is not written out.
    /// To read it back counts steps, and to print it counts none: so a refusal that prints its face twice reads it back once.
    pub(crate) fn read_back_a_formula(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        f: Val,
    ) -> Result<TmId, Part> {
        match self.ready_to_show(cx, st, None, &f, false, &Default::default()) {
            Ok((t, _)) => Ok(t),
            Err((words, _)) => Err(words),
        }
    }

    /// Prints a formula that [`Self::read_back_a_formula`] has read back in `cx`, and also returns the variables that the formula shows and that the source
    /// cannot name: `λ _. t` at a path binds a dimension that the face of a refusal speaks of, `x = 0`. `shown_in`: the context in which the refusal
    /// shows its terms, which is `cx`, on a face or not, or `cx` under further binders. The formula's variables are named as `shown_in` names them: in `λ _ x. suc x` the
    /// dimension gives way to the text's `x`.
    pub(crate) fn show_formula_read_back(
        &self,
        cx: &Cx,
        shown_in: &Cx,
        st: &mut Reader<'_, '_>,
        read: &Result<TmId, Part>,
    ) -> (String, Part, Few<NotInScope>) {
        let (part, unnamed) = match read {
            Ok(t) => {
                let further = shown_in.k.lvl().0 - cx.k.lvl().0;
                let t = crate::elab::termmap::shifted(self.terms(), *t, 0, further);
                let (mut texts, names) = shown_in.show_terms_naming(st, self, &[t], &[], false);
                let (text, _) = texts.pop().expect("a text for the term");
                let unnamed = names.not_in_scope_in(&text, &|l| shown_in.made_for(self, l), &|l| {
                    shown_in.blank_that_binds(self.terms(), l)
                });
                (text, unnamed)
            }
            Err(words) => (words.clone(), Few::default()),
        };
        let part = part.plain();
        (part.print().into_text(), part, unnamed)
    }

    /// [`Self::level_place`] as a datum of a message, and the same place.
    fn level_shown(
        &self,
        lines: &crate::span::LineMap,
        p: antt_terms::level::LevelParam,
    ) -> (crate::matter::reason::LevelShown, error::Related) {
        let legend = self.level_legend(p);
        let solved_to = self.metas.level_solution(p).map(|_| {
            let names = self.metas.level_names(&self.level_names);
            self.metas
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .show_with(&|q| match names.get(q.0 as usize) {
                    Some(n) => n.to_string(),
                    None => format!("?ℓ{}", q.0),
                })
        });
        let solved = (solved_to.as_ref())
            .map(|now| format!(" (since solved to `{now}`)"))
            .unwrap_or_default();
        let place = error::Related::Introduced {
            name: legend.name.clone(),
            describe: format!("{}{solved}", legend.whose),
            at: legend.site,
        };
        let shown = crate::matter::reason::LevelShown {
            shown_as: crate::matter::MetaName::shown_as(legend.name),
            solved_to: solved_to.map(crate::matter::ShownLevel::as_printed),
            stands_for: crate::matter::NotYet::of(
                crate::matter::Outstanding::WhatAMetavariableStandsFor,
                legend.whose.into(),
            ),
            at: self.place_of_text(lines, legend.site),
        };
        (shown, place)
    }

    /// What the level metavariable `p` stands for, as a message says it ("`?ℓ0` is the level
    /// argument {ℓ} of `f` (introduced at 3:9)"; of one solved to a compound level, "`?ℓ1` (since
    /// solved to `?ℓ0 + 1`) is …"), and the same as one of the error's places.
    fn level_place(
        &self,
        lines: &crate::span::LineMap,
        p: antt_terms::level::LevelParam,
    ) -> (Parts, error::Related) {
        let legend = self.level_legend(p);
        let at = self.place_of_text(lines, legend.site);
        // (only [`ShownMetas::note_as_recorded`] lists a solved level metavariable, one solved to
        // a compound level: a text printed as recorded still writes it; say what it was solved to)
        let solved = self.metas.level_solution(p).map(|_| {
            let names = self.metas.level_names(&self.level_names);
            let now = self
                .metas
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .show_with(&|q| match names.get(q.0 as usize) {
                    Some(n) => n.to_string(),
                    None => format!("?ℓ{}", q.0),
                });
            format!(" (since solved to `{now}`)")
        });
        let solved = solved.unwrap_or_default();
        let said = crate::m![
            format!(
                "`{}`{solved} is {} (introduced at ",
                legend.name, legend.whose
            ),
            at,
            ")"
        ];
        let place = error::Related::Introduced {
            name: legend.name,
            describe: format!("{}{solved}", legend.whose),
            at: legend.site,
        };
        (said, place)
    }

    /// The clause a refusal quotes about `shown`, empty if it lists nothing: " — here `?0` is the
    /// implicit argument {A} of `f` (introduced at 3:9), `?ℓ0` is …" (metavariables, then level
    /// ones: the first four, then how many more), then "the `_` at 19:20 was given its value when
    /// the text at 19:32–19:35 was checked" for the first three of [`ShownMetas::decided`], etc. Last, the variables that it shows and the text
    /// does not name ([`Self::not_in_scope`]).
    pub fn whose(&self, shown: &ShownMetas) -> error::Legend {
        let form = (shown.form.as_deref().cloned())
            .map_or_else(Default::default, |said| error::Legend::of(said, Vec::new()));
        (self.whose_blanks(shown).then(self.not_in_scope(shown))).then(form)
    }

    /// Adds [`Self::not_in_scope`] to a refusal whose terms were shown one by one in `cx`, after what was found. `unnamed`: the variables that those prints have shown and the text cannot
    /// name. It is said of those that the refusal shows, by name, and does not tell of yet.
    #[cold]
    #[inline(never)]
    pub(crate) fn say_what_the_text_cannot_name(
        &self,
        cx: &Cx,
        unnamed: &[NotInScope],
        refusal: &mut ElabError,
    ) {
        let message = &refusal.message;
        let parts = (message.found().iter()).chain(message.advice().unwrap_or_default());
        let names: Vec<String> = parts
            .flat_map(|part| match part {
                Part::Term(term) | Part::Clipped(term, _) => {
                    let (syntax, text) = (antt_text::show::Syntax::Surface, part.print());
                    let mut names = antt_text::show::variables_shown(syntax, term);
                    // (a clipped text may end before the name)
                    names.retain(|name| text.contains(&**name));
                    names
                }
                _ => Vec::new(),
            })
            .collect();
        let (reach, mut shown) = (cx.reach(), ShownMetas::default());
        for one in unnamed.iter().filter(|one| names.contains(&one.name)) {
            let name = crate::names::shown(&one.name).into_owned();
            // (of a hypothesis that no pattern names only whose it is can be said, as of the kernel's words)
            if !(refusal.related).contains(&error::Related::NotInScope { name })
                && (matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                    || !reach.is_an_unnamed_hypothesis(Lvl(one.level)))
            {
                shown.and_not_in_scope(std::slice::from_ref(one));
            }
        }
        if !shown.not_in_scope.is_empty() {
            let (said, related) = self.not_in_scope(&shown).into_reason();
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            refusal.related.extend(related);
        }
    }

    /// " — `A` is not in scope here, …": the variables that the printed terms show and that the source cannot name where the refusal stands
    /// ([`ShownMetas::not_in_scope`]), each by the name that it is shown by. A goal's context flags such a variable, and a refusal shows no context.
    /// Empty if there is none.
    fn not_in_scope(&self, shown: &ShownMetas) -> error::Legend {
        use crate::matter::reason::Unnamed;
        // (of an induction hypothesis that no pattern has named, only whose it is, where that is known: the advice to name it on the left does not fit)
        let all: Vec<&NotInScope> = (shown.not_in_scope.iter())
            .filter(|one| {
                matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                    || !shown.unnamed_hyps.contains(&one.name)
            })
            .collect();
        if all.is_empty() {
            return error::Legend::default();
        }
        let related = (all.iter())
            .map(|shown_as| error::Related::NotInScope {
                name: crate::names::shown(&shown_as.name).into_owned(),
            })
            .collect();
        let lines = self.toks.lines(self.src);
        let mut variables = Vec::new();
        for one in &all {
            let shown_as = || self.named_as_shown(&crate::names::shown(&one.name));
            // (what a nested action of a `do` statement gave)
            if let Some(MadeFor::AnAction(action)) = &one.made_for {
                variables.push(Unnamed::GivenByAnAction {
                    shown_as: shown_as(),
                    action: self.quoted_as_kept(action),
                    to_name_it: crate::matter::NotYet::of(
                        crate::matter::Outstanding::HowToNameWhatAnActionGave,
                        crate::scope::how_to_name_what_it_gave(&one.name, action).into(),
                    ),
                });
            }
            // (A function whose clauses are being read, and which stands as a variable meanwhile ([`AmbientShared::opaque_fns`]): the text writes it by its own name, so only a nearer binder of that spelling
            // takes it out of scope.)
            let function = match one.made_for {
                Some(MadeFor::AFunction(name)) => Some(name),
                _ => (self.amb.opaque_fns.iter())
                    .find(|f| f.1.0 == one.level)
                    .map(|f| self.name(f.0)),
            };
            if let Some(name) = function {
                variables.push(Unnamed::HiddenFunction {
                    shown_as: shown_as(),
                    function: self.named_bare(&self.terms().name_str(name), None),
                });
            }
            if let Some(MadeFor::AHypothesis(field, can_be_named)) = one.made_for {
                variables.push(Unnamed::InductionHypothesis {
                    shown_as: shown_as(),
                    field: field.map(|field| self.named_bare(&self.terms().name_str(field), None)),
                    can_be_named,
                });
            }
            // (the text has no place to name it: the advice for a variable that a clause passes over does not fit)
            if one.made_for == Some(MadeFor::ASection) {
                variables.push(Unnamed::PlaceOfASection {
                    shown_as: shown_as(),
                });
            }
            if one.made_for == Some(MadeFor::AHostsOwn) {
                variables.push(Unnamed::NotLent {
                    shown_as: shown_as(),
                });
            }
            if let Some(MadeFor::AMatchedArgument(argument)) = one.made_for {
                variables.push(Unnamed::MatchedByTheClauses {
                    shown_as: shown_as(),
                    argument,
                });
            }
            if one.made_for.is_none() && function.is_none() {
                variables.push(match (one.blank, one.written_as.as_deref()) {
                    (Some(at), _)
                        if crate::elab::shows::matches_sem::a_records_pattern_is_at(self, at) =>
                    {
                        Unnamed::LeftToARest {
                            shown_as: shown_as(),
                            at: self.place_of_text(&lines, at),
                        }
                    }
                    (Some(at), _) => Unnamed::BoundAsABlank {
                        shown_as: shown_as(),
                        at: self.place_of_text(&lines, at),
                    },
                    // (no pattern passes it over: "name it on the left" would be false advice)
                    (None, Some((written, hidden_by_a_nearer))) => Unnamed::WrittenElsewhere {
                        shown_as: shown_as(),
                        written: self.named_as_shown(&crate::names::shown(written)),
                        hidden_by_a_nearer: *hidden_by_a_nearer,
                    },
                    (None, None) if one.dimension => Unnamed::Dimension {
                        shown_as: shown_as(),
                    },
                    (None, None) => Unnamed::Variable {
                        shown_as: shown_as().of_an_instance(one.instance),
                    },
                });
            }
        }
        error::Legend::of(
            crate::matter::reason::Clause::NotInScope { variables },
            related,
        )
    }

    /// [`Self::whose`] without the clause about variables.
    fn whose_blanks(&self, shown: &ShownMetas) -> error::Legend {
        use crate::matter::MetaName;
        use crate::matter::reason::{Clause, Decided, Shown};
        if shown.is_empty() {
            return error::Legend::default();
        }
        let lines = self.toks.lines(self.src);
        // (the places named, as data: ALL of them, where the text stops at four and at three)
        let mut related: Vec<error::Related> = Vec::new();
        let (mut all, mut met): (Vec<Shown>, Set<_>) = Default::default();
        for m in shown
            .terms
            .iter()
            .filter(|m| met.insert(shown.name_of(&self.metas.numbers(), **m)))
        {
            let o = &self.metas.entry(*m).origin;
            related.push(error::Related::Introduced {
                name: shown.name_of(&self.metas.numbers(), *m),
                describe: self.described(*m),
                at: o.site(),
            });
            let (shown_as, at) = (
                MetaName::shown_as(shown.name_of(&self.metas.numbers(), *m)),
                self.place_of_text(&lines, o.site()),
            );
            // (a written `_` and a hole are said to be that, where they are written; what the elaborator inferred is described and said to be introduced there)
            all.push(match o {
                meta::Origin::Placeholder { .. } => Shown::Blank { shown_as, at },
                meta::Origin::Hole { .. } => Shown::Hole { shown_as, at },
                _ => Shown::Introduced {
                    shown_as,
                    stands_for: self.described_as_data(*m),
                    at,
                },
            });
        }
        for p in shown.levels.iter() {
            let (level, place) = self.level_shown(&lines, *p);
            related.push(place);
            all.push(Shown::Level { level });
        }
        // (a value the reader did not write: which `_` it is and where it got the value)
        let mut decided: Vec<Decided> = Vec::new();
        for m in shown.decided.iter() {
            let e = self.metas.entry(*m);
            if let Some(by) = e.solved_at {
                related.push(error::Related::Decided {
                    placeholder: e.origin.site(),
                    by,
                });
            }
            decided.push(Decided {
                blank: self.place_of_text(&lines, e.origin.site()),
                when: (e.solved_at).map(|at| self.stretch_of_text(&lines, at)),
            });
        }
        let said = Clause::WhatIsShown {
            shown: all,
            decided,
        };
        error::Legend::of(said, related)
    }

    /// The place of the token that begins at `at`, in a text that antt's lexer has read. It is cheap enough for a refusal that may be caught.
    fn place_of_the_token(&self, at: Span) -> Option<crate::message::Place> {
        let toks = (!self.toks.minted).then_some(&self.toks.toks)?;
        let from = toks.partition_point(|tok| tok.span.start < at.start);
        let mut there = (toks[from..].iter()).take_while(|tok| tok.span.start == at.start);
        (there.find(|tok| !tok.kind.is_virtual())).map(crate::message::Place::of)
    }

    /// The place `at` of this text, to be a part of a message. A reader of antt's own words sees the line and the column where it
    /// begins, `3:9`; another front end can write a place of its user's file.
    pub(crate) fn place_of_text(
        &self,
        lines: &crate::span::LineMap,
        at: Span,
    ) -> crate::message::Place {
        crate::message::Place::new(self.src, lines, at)
    }

    /// [`crate::message::Place::range`] of this text, as a datum of a message.
    fn stretch_of_text(
        &self,
        lines: &crate::span::LineMap,
        at: Span,
    ) -> crate::matter::reason::Stretch {
        let end = match at.placed() {
            crate::span::Placed::Ticket(_) => None,
            _ => Some(Span {
                start: at.end,
                end: at.end,
            }),
        };
        crate::matter::reason::Stretch {
            whole: self.place_of_text(lines, at),
            end: end.map(|end| self.place_of_text(lines, end)),
        }
    }

    /// The solver's reason ([`Elab::because`]), then what each of `metas` stands for
    /// ([`Elab::whose`]) — all of them when the solver has no reason, else those the reason has
    /// not named: the reason explains the metavariable it is about, and the two sides a message
    /// prints can show others.
    pub fn because_and_whose(&self, e: &unify::UnifyError, metas: &ShownMetas) -> error::Why {
        self.then_whose(self.the_solvers_reason(e), metas).into()
    }

    /// `why`, then what each of `metas` that `why` has not named stands for.
    pub fn then_whose(&self, why: error::Legend, metas: &ShownMetas) -> error::Legend {
        if why.is_empty() {
            return self.whose(metas);
        }
        let rest = {
            let named: Vec<&str> = why.names().collect();
            self.not_named(&named, metas)
        };
        let more = self.whose(&rest);
        why.then(more)
    }

    /// [`Self::then_whose`] for an [`error::Why`]; the result is a `Why` too.
    pub fn and_whose(&self, why: error::Why, metas: &ShownMetas) -> error::Why {
        self.then_whose(why.clause(), metas).into()
    }

    /// `metas` without the metavariables and level metavariables printed as one of `named`
    /// ("?0", "?ℓ1"): what a reason that names those leaves for a closing clause to explain.
    fn not_named(&self, named: &[&str], metas: &ShownMetas) -> ShownMetas {
        ShownMetas {
            terms: (metas.terms.iter().copied())
                .filter(|m| !named.contains(&metas.name_of(&self.metas.numbers(), *m).as_str()))
                .collect(),
            levels: (metas.levels.iter().copied())
                .filter(|p| !named.contains(&self.metas.level_meta_legend(*p).name.as_str()))
                .collect(),
            decided: metas.decided.clone(),
            shown_as: metas.shown_as.clone(),
            unnamed_hyps: metas.unnamed_hyps.clone(),
            printed: Few::default(),
            not_in_scope: metas.not_in_scope.clone(),
            names: metas.names.clone(),
            form: metas.form.clone(),
        }
    }

    /// [`Elab::show_val`], with the unsolved metavariables and level metavariables of the term read
    /// back and tidied for it (before [`Elab::show_tm`]'s rewrites, in the term's child order; then
    /// any that only the term as printed shows, such as an earlier case's hole read back) and the
    /// decided `_` whose values it shows. Finding those costs a second counted read-back, made
    /// only once a comparison has solved a written `_` in the declaration.
    pub fn show_val_metas(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> (Part, ShownMetas) {
        self.shown(cx, st, v, true)
    }

    /// [`Elab::show_val_metas`] for two such values.
    pub fn show_two_vals_metas(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        first: &Val,
        second: &Val,
    ) -> [(Part, ShownMetas); 2] {
        self.shown_together(cx, st, None, [first, second], true, false)
    }

    /// [`Elab::show_two_vals_metas`] for values of any size (a compiled case, in a boundary refusal), each printed no further than a
    /// message quotes ([`crate::report::PRINT_CAP`]). [`Elab::two_types`] does the same for a mismatch's types. `ty`: the type of the two, if the caller has it
    /// ([`read_back_to_show_at`]).
    pub fn show_two_vals_metas_capped(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        first: &Val,
        second: &Val,
    ) -> [(Part, ShownMetas); 2] {
        self.shown_together(cx, st, ty, [first, second], true, true)
    }

    /// The two types of a `TypeMismatch` at `at`, each made ready to print as [`Elab::shown`] does (`decided` as there), to the goal
    /// records' cap, with what they show. While it runs the failure is noted ([`FailedTypes`]), so that a limit met here leaves the
    /// refusal its kind and place.
    pub(crate) fn two_types(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        expected: &Val,
        actual: &Val,
        at: Span,
        decided: bool,
    ) -> (Part, Part, ShownMetas) {
        let _printing = self.deciding(|| FailedTypes {
            at,
            steps: st.steps(),
        });
        let settled = self.seen.lines_settled();
        let mut both = self.shown_together(cx, st, None, [expected, actual], decided, true);
        // (where the two have an item at different levels, both levels are to stand in the sentence)
        if self.seen.unsettles_lines(settled) {
            both = self.shown_together(cx, st, None, [expected, actual], decided, true);
        }
        if both.iter().any(|it| it.0.print().contains('⦃')) {
            self.look_ups.reads_types_back.set(true);
            let read = self.shown_together(cx, st, None, [expected, actual], decided, true);
            self.look_ups.reads_types_back.set(false);
            // (both or none, since the two texts are compared)
            if self.look_ups.all_were_read.take() {
                both = read;
            }
        }
        let [(expected, mut metas), (actual, more)] = both;
        metas.extend(more);
        (expected, actual, metas)
    }

    /// The two types that [`Self::two_types`] gave as `sides`, with `shown`, printed once more and further, if the message's cap cut either, or they read alike and hold a fold: for the question where the two
    /// part, and for nothing else ([`crate::report::where_they_differ_further_on`]). Printing counts no step.
    pub(crate) fn two_types_further_on(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        sides: [&str; 2],
        shown: &ShownMetas,
    ) -> Option<[Part; 2]> {
        let [(one, _), (other, _)] = &shown.printed[..] else {
            return None;
        };
        let alike_by_a_fold = sides[0] == sides[1] && crate::report::marks_in(sides[0]).folded;
        if !(sides.iter()).any(|text| text.ends_with(antt_text::print::CUT_MARKER))
            && !alike_by_a_fold
        {
            return None;
        }
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let cap = Some(crate::report::MATCHED_PRINT_CAP);
        let (texts, _) = cx.show_terms_naming_as_far_as(st, self, &[*one, *other], &hyps, cap);
        let mut texts = texts.into_iter().map(|(text, _)| text);
        let [mut one, mut other] = [texts.next()?, texts.next()?];
        // (in full if either is cut here too, as in [`Self::shown_together_naming`])
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        if cut(&one) || cut(&other) {
            [one, other] = [one, other].map(Part::with_every_implicit_written);
        }
        Part::tell_apart(&mut one, &mut other, |x, y| x.print() == y.print());
        Some([one, other])
    }

    /// Records jobs that, after the task, put what the two sides of the refusal at `at` compute to
    /// before its own sentence ([`NfSide`]). `sides`: each side's label and quoted text. `printed`: the
    /// two terms behind them. It evaluates nothing but the two values' heads (below).
    /// A side that has a hole or `?N`, which no later task can evaluate, is not normalized: its term is kept as it is, for `session/words/asked.rs` to
    /// walk, with its context ([`NfSide::over`]). The other side is computed all the same if the two have different heads: `T (leb 3 2)` against `Unit {?ℓ}` is told as `Empty`.
    /// Records nothing if `printed` is not two terms,
    /// or if one of them names a `let`, as a side that was too large to write out does.
    /// `values`: the two sides as values. They are forced to head form ([`Self::stuck_on`]; of a stuck call of a native operation at the
    /// head, the arguments that the kernel has forced are gone through again). A head that the failed comparison has forced already is
    /// kept and costs next to nothing again. Any other forcing counts steps, and can meet a limit, as the printing of the two sides
    /// just before this call can.
    pub(crate) fn compute_sides_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        what: &str,
        sides: [(&str, &str); 2],
        printed: &[(TmId, ContextNames)],
        values: [Val; 2],
    ) {
        self.compute_sides_later_over(cx, None, st, at, what, sides, printed, values);
    }

    /// Records a job for the refusal at `at`, which says that a search of the type `v` has found nothing and quotes `v` as `quoted`. `t`: `v`
    /// read back in `cx`. It is an [`NfSide`] that stands alone: after the task the session looks for the abstract definitions that parts
    /// of `v` are stuck on (`session/words/asked.rs`, `stuck_in`), and shows `v` computed, if that is much shorter than a long quote. Nothing is evaluated here but
    /// what [`Self::stuck_on`] forces. That counts steps: a few, where a search has been through `v`.
    pub(crate) fn look_later_for_what_it_is_stuck_on(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        quoted: &str,
        (v, t): (Val, TmId),
    ) {
        let names_a_let = !(cx.written_lets_named_by(self.terms(), t, cx.lvl().0, &[])).is_empty();
        let read = names_a_let.then(|| read_back_to_show_in(&cx.k, st, None, v, &[]));
        let t = self.written_out_if_small(read.flatten().unwrap_or(t));
        // (too long to show, and not by what it repeats)
        let mut nodes = 0;
        self.terms().for_each_reachable(&[t], |_, _| nodes += 1);
        if nodes > SHOWN_STEPS / 4
            && termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize).is_none()
        {
            return;
        }
        let (texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
        let (sides, printed) = ([("searched", quoted)], [(t, names)]);
        self.compute_sides_later_over(cx, None, st, at, "type", sides, &printed, [v]);
        // (a later task knows no metavariable, and would print a solved one, such as a `where` function, by its number)
        let holds_a_metavariable = meta::a_metavariable_in(self.terms(), t).is_some();
        for job in &mut self.side_jobs {
            if holds_a_metavariable {
                job.spec = Err(String::new());
            }
            (job.side.iter_mut()).for_each(|side| side.whole = *texts[0].0.print() == *quoted);
        }
    }

    /// `t` with its solved metavariables written out, unless that may be a tree of more than [`SHOWN_STEPS`] nodes. No step is counted.
    fn written_out_if_small(&self, t: TmId) -> TmId {
        let (ts, most) = (self.terms(), SHOWN_STEPS as usize);
        let size = || (self.metas).zonked_size_within(ts, &mut Map::new(), t, most);
        match meta::a_metavariable_in(ts, t).and_then(|_| size()) {
            Some(size) if size <= SHOWN_STEPS => {
                self.metas.zonk_to_show_what_the_kernel_shows(ts, t)
            }
            _ => t,
        }
    }

    /// If one of `printed`, terms of `cx` or of a context that extends it, is longer than a line, records a job for each of the first few that `refusal` quotes, the long ones first and then, if one of those has a job, the short ones, so that all read alike: after the task the session shows them computed, if that is much shorter.
    /// If none is long, each term that asks for it ([`Printed::told_computed`]) stays, and what it computes to is told beside it.
    /// (None for a variable or a literal, which computes to itself.)
    /// No step is counted: the refusal may be caught, and the text admitted.
    #[cold]
    #[inline(never)]
    fn compute_long_terms_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        printed: &[Printed],
        refusal: &ElabError,
    ) {
        const MOST: usize = 24;
        let (long, short): (Vec<_>, Vec<_>) = (printed.iter())
            .filter(|it| it.a_part.is_none())
            .filter(|it| !matches!(self.terms().get(it.term), Tm::Var(_) | Tm::Lit(_)))
            .partition(|it| it.quoted.len() > crate::report::BY_SHAPE.width);
        let asks = || short.iter().filter(|it| it.told_computed).take(MOST);
        if long.is_empty() && asks().next().is_none() {
            return;
        }
        let own =
            |job: &NfJob| (job.side.as_ref()).is_some_and(|it| it.of_a_later_refusal.is_none());
        self.side_jobs.retain(own);
        if !NfSide::all_of(&self.side_jobs, refusal) {
            self.side_jobs.clear();
        }
        if long.is_empty() {
            for one in asks() {
                if let Some(mut job) = self.to_show_computed(cx, st, refusal.span, one) {
                    job.side.iter_mut().for_each(|side| side.told_beside = true);
                    self.side_jobs.push(job);
                }
            }
            return;
        }
        let before = self.side_jobs.len();
        let said = what_it_quotes(refusal);
        let longs = long.len();
        for (k, one) in long.into_iter().chain(short).enumerate() {
            // (a searched type of which a part is quoted does not compute that part)
            let is_it = |it: &NfSide| it.quoted == one.quoted && (it.whole || it.is != "searched");
            let asked = |job: &NfJob| job.side.as_ref().is_some_and(is_it);
            let is_long = |it: &NfSide| it.quoted.len() > crate::report::BY_SHAPE.width;
            if k == longs
                && !(self.side_jobs.iter()).any(|job| job.side.as_ref().is_some_and(is_long))
            {
                return;
            }
            // (a text that is cut does not tell which of two terms that begin alike it is)
            let alike = |it: &&Printed| it.a_part.is_none() && it.quoted == one.quoted;
            if self.side_jobs.len() < before + MOST
                && !(one.quoted.ends_with(antt_text::print::CUT_MARKER)
                    && printed.iter().filter(alike).count() > 1)
                && said.contains(&format!("`{}`", one.quoted))
                && !self.side_jobs.iter().any(asked)
                && let Some(job) = self.to_show_computed(cx, st, refusal.span, one)
            {
                self.side_jobs.push(job);
            }
        }
    }

    /// Records a job for each of `printed` that is a part of the goal which the refusal at `at` leaves, or stands around one ([`Printed::a_part`]). No step is counted.
    fn compute_parts_later(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        printed: &[Printed],
        at: Span,
    ) {
        for one in printed {
            let Some((part, is_around)) = one.a_part.as_deref().cloned() else {
                continue;
            };
            let mut job = (self.to_show_computed(cx, st, at, one)).unwrap_or_else(|| NfJob {
                spec: Err(String::new()),
                ..self.job_to_show_computed(cx, st, at, one, false)
            });
            if let Some(side) = &mut job.side {
                side.part_of_the_goal = Some(Box::new(error::Related::PartLeft(Box::new(part))));
                side.is_around_the_part = is_around;
            }
            self.side_jobs.push(job);
        }
    }

    /// The job that shows `printed`, which the refusal at `at` quotes, computed. It is a term of `cx`, or beneath binders that a tactic has opened there. None for a term that holds something open,
    /// names a `let`, or was printed over fewer variables. No step is counted.
    fn to_show_computed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        printed: &Printed,
    ) -> Option<NfJob> {
        let (term, depth) = (printed.term, printed.names.names.len() as u32);
        if depth < cx.k.lvl().0
            || self.holds_something_open(term)
            || !(cx.written_lets_named_by(self.terms(), term, depth, &[])).is_empty()
        {
            return None;
        }
        Some(self.job_to_show_computed(cx, st, at, printed, false))
    }

    /// [`Self::to_show_computed`]'s job, of any term; with `always`, also of one in which nothing can compute.
    fn job_to_show_computed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        at: Span,
        printed: &Printed,
        always: bool,
    ) -> NfJob {
        let term = printed.term;
        let side = NfSide {
            at,
            spent: st.steps(),
            what: String::new(),
            is: String::new(),
            quoted: printed.quoted.clone(),
            term,
            assumed: Vec::new(),
            stuck_on: None,
            names_a_held_form: false,
            in_a_signature: false,
            differ: false,
            open: false,
            whole: true,
            only_long: true,
            told_beside: false,
            of_a_later_refusal: None,
            over: None,
            as_data: None,
            part_of_the_goal: None,
            is_around_the_part: None,
            of_hovers: Vec::new(),
        };
        NfJob {
            goal: 0,
            spec: cx.job_with_no_types(st, self, term, printed.names.clone(), always, &[]),
            record: None,
            reprint: None,
            side: Some(side),
            fields: Vec::new(),
            lines: Vec::new(),
            paths: false,
            asked: None,
        }
    }

    /// Keeps `term`, of which `print` was made under `names`, if a host wants heads: it is unfolded after the task if the declaration's refusal holds that very print. No step is counted.
    fn keep_for_its_head(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (print, term): (&Part, TmId),
        names: &ContextNames,
    ) {
        const KEPT: usize = 16;
        let (true, Part::Term(shown)) = (self.seen.heads_are_wanted(), print) else {
            return;
        };
        let printed = Printed {
            quoted: String::new(),
            term,
            names: names.clone(),
            told_computed: false,
            a_part: None,
        };
        let job = self.job_to_show_computed(cx, st, Span::default(), &printed, true);
        // (the blanks in a `let`'s value are not filled in for a later task)
        if !job.spec.as_ref().is_ok_and(|spec| spec.lets.is_empty()) {
            return;
        }
        let mut kept = self.prints_for_a_host.borrow_mut();
        if kept.len() == KEPT {
            // (those go first that no refusal holds any more; of the others the first and the last stay)
            let last = self.last_prints.borrow();
            let there = |print| (last.iter()).any(|it| std::sync::Arc::as_ptr(&it.0) == print);
            kept.retain(|(it, _)| it.strong_count() > usize::from(there(it.as_ptr())));
            if kept.len() == KEPT {
                kept.remove(KEPT / 2);
            }
        }
        kept.push((std::sync::Arc::downgrade(shown), job));
    }

    /// The item or constructor that heads `ty`, a type or a part of one, as it stands, and those of its arguments that the host wants, each with its place. Nothing is computed, and no read is noted: `ty`
    /// names the item.
    #[expect(
        clippy::disallowed_methods,
        reason = "the name of an item that the value holds, for data beside a refusal"
    )]
    fn parts_wanted(&self, st: &Reader<'_, '_>, ty: Val) -> Option<PartsWanted> {
        use crate::session::ArgumentPlace::{FromTheEnd, FromTheStart};
        let (items, id) = (st.g.items(), |it| st.m.outer_id(it).1);
        let (name, arguments) = match st.m.view(st.peek(ty)) {
            Form::Record(record, _, all) => (&items.record(RecordId(id(record.0)))?.name, all),
            Form::Data(d, sort, _, all) => {
                (&items.data(DataId(id(d.0)))?.sorts[sort as usize].name, all)
            }
            Form::Con(c, all) => (&items.data(st.con(c).data)?.con(st.con(c)).name, all),
            Form::Call(d, _, all) | Form::Rigid(d, _, all) => (&items.def(st.def(d))?.name, all),
            _ => return None,
        };
        let all = arguments.len();
        let wanted = |k: usize| {
            let places = [FromTheStart(k), FromTheEnd(all - 1 - k)];
            (self.seen.parts_of_the_goal().iter())
                .any(|row| *row.of == **name && places.contains(&row.place))
        };
        let these = (arguments.iter().enumerate()).filter(|(k, _)| wanted(*k));
        Some((name.clone(), these.collect::<Vec<_>>())).filter(|(_, these)| !these.is_empty())
    }

    /// The jobs that tell a refusal at `at` the wanted parts of the innermost of `goals` around it. A part with wanted parts of
    /// its own is replaced by them. It reads values back, so near the step limit there are none.
    fn jobs_for_the_goal_around(
        &self,
        goals: &GoalsNoted,
        st: &mut Reader<'_, '_>,
        at: Span,
    ) -> Vec<NfJob> {
        let around = (goals.iter())
            .filter(|((start, end), _)| *start <= at.start && at.end <= *end)
            .min_by_key(|((start, end), _)| end - start);
        let Some((&(start, end), (cx, ty))) = around else {
            return Vec::new();
        };
        let wanted = |st: &Reader<'_, '_>, of: Val| {
            let (name, parts) = self.parts_wanted(st, of)?;
            Some((parts.into_iter().rev()).map(move |(place, part)| (name.clone(), place, part)))
        };
        let mut todo: Vec<_> = wanted(st, *ty).into_iter().flatten().collect();
        let mut jobs = Vec::new();
        // (a host that wants every part of every part gets the first few)
        for _ in 0..64 {
            let Some((of, place, part)) = todo.pop() else {
                break;
            };
            if st.steps_left() <= 4 * SHOWN_STEPS {
                self.seen.limit_felt(error::Limit::Steps);
                break;
            }
            let head = st.through_solutions(part).v;
            if let Some(within) = wanted(st, head) {
                todo.extend(within);
                continue;
            }
            let whose = (of.to_string(), place as u32, Span { start, end });
            jobs.push(self.job_for_a_part(cx, st, (part, at), whose));
        }
        jobs
    }

    /// The job that computes `part`, a value in `cx`, for what stands at `at`. The last argument: [`error::PartOfTheGoal`]'s first three fields.
    fn job_for_a_part(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (part, at): (Val, Span),
        (of, place, checked): (String, u32, Span),
    ) -> NfJob {
        let (stated, found, read) = self.shown_with_its_term(cx, st, &part, false);
        let printed = Printed {
            quoted: stated.print().into_text(),
            term: read.unwrap_or_else(|| self.terms().add(Tm::Prf)),
            names: found.names.as_deref().cloned().unwrap_or_default(),
            told_computed: false,
            a_part: None,
        };
        let mut job = self.job_to_show_computed(cx, st, at, &printed, false);
        // (one that was too large to write out whole is not computed)
        if read.is_none() || job.spec.as_ref().is_ok_and(|spec| !spec.lets.is_empty()) {
            job.spec = Err(String::new());
        }
        if let Some(side) = &mut job.side {
            let part = Box::new(error::PartOfTheGoal {
                of,
                place,
                at: checked,
                stated,
                computed: None,
            });
            side.part_of_the_goal = Some(Box::new(error::Related::PartOfTheGoal(part)));
        }
        job
    }

    /// Takes what is to be computed after the task for the words of `refusal`: [`Elab::side_jobs`] if they were made for it, and the jobs of those of [`Elab::last_prints`] that it holds. Beside
    /// two sides only the long prints count, and beside a tactic's own jobs none.
    fn jobs_for_the_words_of(&mut self, refusal: &ElabError) -> Vec<NfJob> {
        let mut jobs = std::mem::take(&mut self.side_jobs);
        if !NfSide::all_of(&jobs, refusal) {
            jobs.clear();
        }
        let own = || {
            (jobs.iter().filter_map(|job| job.side.as_ref()))
                .filter(|side| side.of_a_later_refusal.is_none())
        };
        let sides: Vec<String> = (own().filter(|side| !side.only_long))
            .map(|side| side.quoted.clone())
            .collect();
        if own().next().is_some() && sides.len() != 2 {
            return jobs;
        }
        let counts =
            |side: &NfSide| sides.is_empty() || !(side.told_beside || sides.contains(&side.quoted));
        let holds = |print: &std::sync::Arc<antt_text::show::Term>| {
            (refusal.message.found().iter())
                .any(|part| matches!(part, Part::Term(it) if std::sync::Arc::ptr_eq(it, print)))
        };
        for (print, mut job) in self.last_prints.take() {
            if let Some(side) = (job.side.as_mut()).filter(|side| holds(&print) && counts(side)) {
                side.at = refusal.span;
                jobs.push(job);
            }
        }
        jobs
    }

    /// Whether the terms `a` and `b` are calls of one definition, or one declared type at whatever arguments, or are both of one other kind of node.
    fn of_one_head(&self, a: TmId, b: TmId) -> bool {
        let ts = self.terms();
        let head = |mut t: TmId| {
            while let Tm::App(f, _) = ts.get(t) {
                t = f;
            }
            ts.get(t)
        };
        match (head(a), head(b)) {
            (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
            (Tm::DataTy(s, _), Tm::DataTy(t, _)) => s == t,
            (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
            (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
        }
    }

    /// [`Self::compute_sides_later`] for two sides that stand over a context which extends `cx` by binders alone, with no face assumed
    /// since: `deeper` is what each level of that context binds. `None`: they stand over `cx` itself. (With one side:
    /// [`Self::look_later_for_what_it_is_stuck_on`].)
    fn compute_sides_later_over<const N: usize>(
        &mut self,
        cx: &Cx,
        deeper: Option<(Vec<LevelKind>, unfold::HeldByLets)>,
        st: &mut Reader<'_, '_>,
        at: Span,
        what: &str,
        sides: [(&str, &str); N],
        printed: &[(TmId, ContextNames)],
        values: [Val; N],
    ) {
        self.side_jobs.clear();
        let open =
            |(t, _): &(TmId, _)| self.metas.undetermined_in(self.terms(), *t, true).is_some();
        if printed.len() != N {
            return;
        }
        // (A side that was too large to write out names `let`s. It is not computed, as when it was not shown at all. Any side may name one that holds the constant of an `unfold … in`.)
        let (deeper, held) = deeper.unzip();
        let depth = deeper
            .as_ref()
            .map_or(cx.k.lvl().0, |kinds| kinds.len() as u32);
        let held = held.unwrap_or_else(|| unfold::HeldByLets::at(cx, self));
        let names_a_let = |(t, _): &(TmId, _)| {
            let (lets, mut one) = (
                cx.written_lets_named_by(self.terms(), *t, depth, &[]),
                false,
            );
            derived::free_levels(self.terms(), *t, depth, &mut |l| {
                one |= lets.iter().any(|it| it.1 == l) && (deeper.is_some() || !held.one_is_by(l));
            });
            one
        };
        if printed.iter().any(names_a_let) {
            return;
        }
        let mut open: Vec<bool> = printed.iter().map(open).collect();
        // (Beside a side that stays as it is quoted, the other's normal form tells something only if the two have different heads as quoted: `T (leb 3 2)`
        // against `Unit {?ℓ}`. Under one head, `a ≡ ?0` against `b ≡ c`, it would only unfold that head on one side.)
        if let ([(one, _), (other, _)], true) = (printed, open.contains(&true))
            && self.of_one_head(*one, *other)
        {
            open.fill(true);
        }
        // (read off the faces as the context keeps them: no definition is looked at)
        let (ts, mut assumed) = (self.terms(), Vec::new());
        let faces = cx.assumed.iter().rev();
        for face in faces.flat_map(|it| antt_text::copy::conjuncts(ts, it.0)) {
            if let Tm::CofSym(d) = ts.get(face) {
                assumed.push(d);
            }
        }
        for (goal, ((is, quoted), (t, names))) in sides.into_iter().zip(printed).enumerate() {
            // (an empty reason: not computed, and nothing to be said)
            let spec = match &deeper {
                None => cx.normal_form_job(st, self, *t, names.clone(), false, &[]),
                // (Its variables get no types: the sides stand over the comparison's own context, whose entries need not be `cx`'s, and a
                // wrong type is worse than none.)
                Some(kinds) => cx.job_over(self, kinds.clone(), *t, names.clone(), false, &[]),
            };
            let (spec, over) = match open[goal] {
                true => (Err(String::new()), spec.ok()),
                false => (spec, None),
            };
            let [what, is, quoted] = [what, is, quoted].map(str::to_string);
            let stuck_on = self.stuck_on(cx, st, values[goal]);
            self.side_jobs.push(NfJob {
                goal,
                spec,
                record: None,
                reprint: None,
                fields: Vec::new(),
                lines: Vec::new(),
                paths: false,
                asked: None,
                side: Some(NfSide {
                    at,
                    spent: st.steps(),
                    what,
                    is,
                    quoted,
                    term: *t,
                    assumed: assumed.clone(),
                    stuck_on,
                    names_a_held_form: held.one_named_in(self.terms(), (depth, *t)).is_some(),
                    in_a_signature: self.signature_state.is_none(),
                    differ: true,
                    open: open[goal],
                    whole: false,
                    only_long: false,
                    told_beside: false,
                    of_a_later_refusal: None,
                    over,
                    as_data: None,
                    part_of_the_goal: None,
                    is_around_the_part: None,
                    of_hovers: Vec::new(),
                }),
            });
        }
        self.tell_the_sides_their_variables(cx);
    }

    /// A refusal's side may compute to a call with an argument that nothing tells, `od _ xs` of `ev u (cons x xs)`. The printer fills that blank from [`ContextNames::variables`], which gets
    /// the variables of [`NfSpec::types`]: their types have been read back already, so no step is counted. Left out: one that the text cannot name, one that a match has taken apart, and one
    /// whose type holds a metavariable.
    fn tell_the_sides_their_variables(&mut self, cx: &Cx) {
        let (ts, n) = (self.terms(), cx.k.lvl().0);
        let specs = (self.side_jobs.iter())
            .filter_map(|job| job.spec.as_ref().ok().or(job.side.as_ref()?.over.as_ref()));
        let named: std::collections::BTreeMap<u32, TmId> = specs
            .flat_map(|spec| spec.types.iter().map(move |&(ty, l)| (spec, l, ty)))
            .filter(|(spec, l, ty)| {
                spec.names.unwritable.get(*l as usize) == Some(&false)
                    && !cx.display.matched.has(Lvl(*l))
                    && !self.metas.holds_any_metavariable(ts, *ty)
            })
            .map(|(_, l, ty)| (l, ty))
            .collect();
        let over_all = |(l, ty): (u32, TmId)| {
            let moved = ts.rebuild_free_vars(ty, &mut |ts, _, i, under| {
                Ok::<_, ()>(ts.add(Tm::Var(antt_terms::syntax::Ix(i + n - l + under))))
            });
            Some((l, moved.ok()?))
        };
        let variables: Vec<(u32, TmId)> = named.into_iter().filter_map(over_all).collect();
        for spec in (self.side_jobs.iter_mut()).filter_map(|job| job.spec.as_mut().ok()) {
            spec.names.variables = (n, variables.clone());
        }
    }

    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded what they are, as data ([`NfSide::as_data`]). That call must have been given `compared.words()` and
    /// each side's `words()`: nothing checks it.
    pub(crate) fn the_sides_are(
        &mut self,
        compared: crate::matter::Compared,
        are: [crate::matter::SideIs; 2],
    ) {
        let sides = (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut());
        for (side, is) in sides.zip(are) {
            side.as_data = Some((compared.clone(), is));
        }
    }

    /// Cancels the computing of each side that `as_quoted` marks, which then stays as quoted. Call it right after [`Elab::compute_sides_later`], which records both sides or none.
    fn leave_as_quoted(&mut self, as_quoted: [bool; 2]) {
        for (job, _) in (self.side_jobs.iter_mut().zip(as_quoted)).filter(|(_, it)| *it) {
            job.spec = Err(String::new());
        }
    }

    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded that no comparison found them to differ
    /// ([`NfSide::differ`]).
    pub(crate) fn the_sides_were_not_found_to_differ(&mut self) {
        for side in (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut()) {
            side.differ = false;
        }
    }

    /// [`Elab::show_val_metas`]; `decided`: as for [`Elab::ready_to_show`]. The refusal that holds the print may show it computed ([`Elab::last_prints`]).
    /// (Out of line: it is for a message, and if it were inlined, its locals would lie
    /// in the frames of the recursions that call it.)
    #[cold]
    #[inline(never)]
    pub(crate) fn shown(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        decided: bool,
    ) -> (Part, ShownMetas) {
        // (a refusal that quotes an older print shows it as stated)
        const KEPT: usize = 16;
        let (text, found, term) = self.shown_with_its_term(cx, st, v, decided);
        if let (Part::Term(print), Some(term), Some(by)) = (&text, term, &found.names)
            && kind_of(st, *v) == LevelKind::Term
        {
            let printed = Printed {
                quoted: text.print().into_text(),
                term,
                names: (**by).clone(),
                told_computed: false,
                a_part: None,
            };
            self.keep_for_its_head(cx, st, (&text, term), by);
            if let Some(mut job) = self.to_show_computed(cx, st, Span::default(), &printed)
                && job.spec.is_ok()
                && let Some(side) = &mut job.side
            {
                side.told_beside = side.quoted.len() <= crate::report::BY_SHAPE.width;
                let mut kept = self.last_prints.borrow_mut();
                if kept.len() == KEPT {
                    kept.remove(0);
                }
                kept.push((print.clone(), job));
            }
        }
        (text, found)
    }

    /// Makes the refusal at `at`: `finding` gets `ty` as it is shown and the labels of `tele`, the fields of the record type that `ty` computes to. Returns the refusal and the shown type.
    #[cold]
    #[inline(never)]
    fn refused_by_the_fields_of<F: Into<crate::matter::Matter>>(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (ty, tele): (&Val, &Tele),
        at: Span,
        finding: impl FnOnce(
            &Self,
            crate::matter::ShownTerm,
            Vec<crate::matter::NamedItem>,
            crate::matter::reason::Reason,
        ) -> F,
    ) -> (ElabError, Part) {
        let (shown, metas) = self.shown(cx, st, ty, false);
        let label = |it| self.label_named(&self.terms().name_str(it));
        let fields = tele.labels(st).into_iter().map(label).collect();
        let refusal = self.whose(&metas).finds(at, |reason| {
            finding(self, crate::matter::ShownTerm::of(&shown), fields, reason)
        });
        (refusal, shown)
    }

    /// The print of [`Self::shown`], of which nothing is kept, and the term that is shown, if one is. (For a tactic, which has a rule of its own for long terms.)
    fn shown_with_its_term(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        v: &Val,
        decided: bool,
    ) -> (Part, ShownMetas, Option<TmId>) {
        let written = WrittenHere::of_values(cx.k.env());
        match self.ready_to_show(cx, st, None, v, decided, &written) {
            Ok((t, mut found)) => {
                // (as `Cx::show_term` prints it, and with the names that the print gave the context's variables)
                let (mut texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
                let (text, _) = texts.pop().expect("a text for the term");
                found.not_in_scope =
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                        cx.blank_that_binds(self.terms(), l)
                    });
                found.names = Some(Rc::new(names));
                (text, found, Some(t))
            }
            Err((words, _)) => (words, ShownMetas::default(), None),
        }
    }

    /// The two values that one refusal holds against each other, each made ready as [`Elab::shown`] does, and BOTH PRINTED BY ONE
    /// ASSIGNMENT OF NAMES ([`Cx::show_terms_naming`]). Printed one by one, a name that only one of them shows (an item that the
    /// header brings) was kept from the context's variables in that one alone, and one name stood for two variables.
    /// `capped`: stop printing each at a message's cap, and fill in each side's `printed` (its term
    /// and every level's name) and `unnamed_hyps`. The two are read back in the order given, before either is printed; printing
    /// counts no step. `ty`: the type of the two, if they are terms and the caller has it ([`read_back_to_show_at`]).
    pub(crate) fn shown_together(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        sides: [&Val; 2],
        decided: bool,
        capped: bool,
    ) -> [(Part, ShownMetas); 2] {
        let (sides, _) = self.shown_together_naming(cx, st, ty, sides, decided, capped, &[], &[]);
        sides
    }

    /// [`Elab::show_two_vals_metas_capped`] of `sides`, and with them the types `more`, values over `cx` too, all printed by one assignment of names.
    /// Of each of `more`: its term and its print, or `None` where antt does not write it out.
    pub(crate) fn shown_together_with(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        sides: [&Val; 2],
        more: &[Val],
    ) -> ShownWith {
        self.shown_together_naming(cx, st, None, sides, true, true, &[], more)
    }

    /// [`Elab::shown_together`]; `named`: metavariables that are shown as the variable at the level beside each; `more`: as in [`Elab::shown_together_with`].
    fn shown_together_naming(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        sides: [&Val; 2],
        decided: bool,
        capped: bool,
        named: &[(antt_terms::syntax::MetaId, Lvl)],
        more: &[Val],
    ) -> ShownWith {
        let as_named = |t: TmId| {
            if named.is_empty() {
                return t;
            }
            let (ts, depth) = (self.terms(), cx.k.lvl().0);
            // (uncounted: the walk is bounded by the nodes of a term that has just been read back)
            let uncounted = &mut termmap::Uncounted::in_a_task(self.seen.stack());
            termmap::map_nodes(ts, uncounted, t, 0, false, &mut |_, under, node| {
                let (mut head, mut n) = (node, 0);
                while let Tm::App(f, _) = ts.get(head) {
                    (head, n) = (f, n + 1);
                }
                let Tm::Meta(m) = ts.get(head) else {
                    return None;
                };
                let (_, l) = named.iter().find(|(w, _)| *w == m)?;
                (n == self.metas.entry(m).arity)
                    .then(|| ts.add(Tm::Var(antt_terms::syntax::Ix(depth + under - 1 - l.0))))
            })
        };
        // (the first side alone: in the second, what the call has, a blank is what the call writes)
        let written = WrittenHere::of_values(cx.k.env());
        let [first, second] = sides.map(|v| self.ready_to_show(cx, st, ty, v, decided, &written));
        let mut ready = [first.map(|(t, found)| (as_named(t), found)), second];
        if let [Ok((one, _)), Ok((other, _))] = &mut ready {
            let both = [*one, *other];
            [*one, *other] =
                shown_as_variables::spelled_alike(self.terms(), self.seen.stack(), both);
        }
        let more: Vec<Option<TmId>> = (more.iter())
            .map(|v| {
                self.ready_to_show(cx, st, None, v, false, &written)
                    .ok()
                    .map(|(t, _)| t)
            })
            .collect();
        // (A side that is too large to write out is printed as far as it was written out, where the sides are printed under a cap. Nothing else is done
        // with that term.)
        let printed_of = |side: &Result<(TmId, ShownMetas), (Part, Option<TmId>)>| match side {
            Ok((t, _)) => Some(*t),
            Err((_, so_far)) => so_far.filter(|_| capped),
        };
        let of_the_sides = ready.iter().filter_map(printed_of).count();
        let terms: Vec<TmId> = (ready.iter().filter_map(printed_of))
            .chain(more.iter().flatten().copied())
            .collect();
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let (mut texts, names) = cx.show_terms_naming(st, self, &terms, &hyps, capped);
        // (a text that is cut writes every implicit argument of the leaf in which it is cut (`antt_text::show`); so both sides are written in
        // full, or the first place where the two texts differ could be an argument that only one of them writes)
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        // (of the two sides alone: that one of `more` is cut is no ground to write the sides otherwise)
        if capped && texts[..of_the_sides].iter().any(|(text, _)| cut(text)) {
            for (text, _) in &mut texts[..of_the_sides] {
                *text =
                    std::mem::replace(text, Part::Words("".into())).with_every_implicit_written();
            }
        }
        if let [(one, _), (other, _)] = &mut texts[..of_the_sides] {
            Part::tell_apart(one, other, |one, other| one.print() == other.print());
        }
        let mut texts = texts.into_iter();
        let by = Rc::new(names);
        let names = &*by;
        let sides = ready.map(|side| match side {
            Ok((t, mut found)) => {
                let (text, named) = texts.next().expect("a text for each term");
                found.not_in_scope =
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                        cx.blank_that_binds(self.terms(), l)
                    });
                found.names = Some(by.clone());
                self.keep_for_its_head(cx, st, (&text, t), names);
                if capped {
                    found.unnamed_hyps = named.into();
                    found.printed.push((t, names.clone()));
                    found.keep_printed(&self.metas.numbers(), &text.print(), |p| {
                        self.metas.level_meta_legend(*p).name.to_string()
                    });
                }
                (text, found)
            }
            // (A message prints such a term up to the first part that was not reached: `message::antt_syntax::part`. A report does not list a copy that holds such a part
            // among its terms. Where the print's cap comes first the copy holds none, and is listed as any term that the printer has cut.)
            Err((_, Some(_))) if capped => {
                let (text, _) = texts.next().expect("a text for each term");
                (text, ShownMetas::default())
            }
            Err((words, _)) => (words, ShownMetas::default()),
        });
        let more = (more.into_iter())
            .map(|one| one.map(|t| (t, texts.next().expect("a text for each term").0)))
            .collect();
        (sides, more)
    }

    /// `v` read back and made legible, with what it shows; or, where it is not shown, the words that stand for it, and the term as far as it was written out, if that is why
    /// ([`read_back_as_far_as_it_goes`]).
    /// `decided`: also look for written placeholders a comparison solved (a second, counted read-back, so only for a message
    /// that can carry the legend). `ty`: the type of `v`, if it is a term and the caller has it ([`read_back_to_show_at`]).
    /// `written`: what the text writes in `cx` for what it cannot write, one for all the values of a message.
    fn ready_to_show(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        v: &Val,
        decided: bool,
        written: &WrittenHere,
    ) -> Result<(TmId, ShownMetas), (Part, Option<TmId>)> {
        if *v == Val::NONE {
            return Err((crate::message::words(SHOWN_FOR_A_PRETYPE), None));
        }
        let t = (cx.written_out_or_naming_lets(st, self, ty, *v))
            .map_err(|so_far| (crate::message::words(NOT_SHOWN), Some(so_far)))?;
        let t = tidy::tidy(self, &cx.k, st, t);
        let t = cx.put(self, st, written, true, (cx.k.lvl().0, t));
        let mut found = ShownMetas::default();
        found.note(&self.metas, self.terms(), t);
        let kept = self.metas.decided_placeholders();
        if decided && !kept.is_empty() {
            // (the legible read-back has looked through every solved metavariable; this one keeps
            // the decided placeholders as metavariables, so each appears where the value shown
            // holds its solution)
            if let Some(through) = read_back_to_show(&cx.k, st, *v, kept) {
                self.metas
                    .decided_placeholders_in(self.terms(), through, &mut found.decided);
            }
        }
        let t = self.as_shown(st, t);
        // (the term as printed: an earlier case read back as what it computes to can bring in
        // holes of its own, listed after the others; and the hidden entries standing for holes)
        found.note(&self.metas, self.terms(), t);
        found.form = self.form_shown(cx, written, t);
        Ok((t, found))
    }

    /// The refusal: `what`, at `span`, mentions `open`.
    #[cold]
    #[inline(never)]
    fn not_fit_for_the_kernel(
        &self,
        open: meta::Undetermined,
        span: Span,
        what: &str,
    ) -> ElabError {
        use crate::matter::cannot_infer::{Finding, Mentioned};
        use crate::matter::{NotYet, Outstanding};
        let refusal = |mentions| {
            let what = NotYet::of(Outstanding::WhatIsToBeDetermined, what.into());
            let finding = Finding::TermForTheKernelMentionsSomethingOpen {
                what: Box::new(what),
                mentions: Box::new(mentions),
            };
            ElabError::of(span, finding)
        };
        match open {
            meta::Undetermined::Meta(m) => {
                let through = self.metas.came_through.take();
                let on = through.map_or(Vec::new(), |g| self.metas.waits_on(g));
                let m = *(on.iter().find(|b| !self.metas.is_hole(**b)))
                    .or(on.first())
                    .unwrap_or(&m);
                let origin = &self.metas.entry(m).origin;
                // (what the text SHOWS is the metavariable of a term that waits, not what that waits for)
                let mentions = match through {
                    Some(g) => Mentioned::ATermThatWaits {
                        undetermined: self.undetermined_as_data(g),
                    },
                    None if matches!(origin, meta::Origin::Hole { .. }) => Mentioned::AHole {
                        which: self.open(m),
                    },
                    None => Mentioned::AMetavariable {
                        which: self.open_by_its_own_origin(m),
                        decided_by: self.what_decides(open),
                    },
                };
                // (not place_of: the words give m's own description, and the place must match them)
                let place = error::Related::Introduced {
                    name: self.metas.shown(m),
                    describe: self.describes(origin),
                    at: origin.site(),
                };
                refusal(mentions).about(m).with_related(vec![place])
            }
            meta::Undetermined::Level(p) => {
                let lines = self.toks.lines(self.src);
                let place = self.level_place(&lines, p).1;
                let origin = self.metas.level_origin(p);
                let mentions = Mentioned::ALevel {
                    which: self.first_open_as_data(open),
                    a_part_of: (origin.refined_from.or(origin.of_the_hole)).map(|of| self.open(of)),
                    decided_by: self.undetermined_level_as_data(p).1,
                };
                refusal(mentions).about_a_level(p).with_related(vec![place])
            }
        }
    }

    /// Whether something open stands in `t`. A solved metavariable is looked through, so `t` need not be zonked.
    pub(crate) fn holds_something_open(&self, t: TmId) -> bool {
        self.looked_at_quietly(|metas, ts| metas.something_is_open_but_in(ts, t, &|_| false))
    }

    /// Runs `look` and returns its answer, then restores `came_through`, which `look` may set.
    pub(crate) fn looked_at_quietly<R>(&self, look: impl FnOnce(&meta::MetaCxt, &Terms) -> R) -> R {
        let before = self.metas.came_through.get();
        let found = look(&self.metas, self.terms());
        self.metas.came_through.set(before);
        found
    }

    /// The edit that decides the level metavariable `p`.
    fn level_decided_by(&self, p: antt_terms::level::LevelParam) -> crate::message::Parts {
        let o = self.metas.level_origin(p);
        if let Some(of) = o.refined_from.or(o.of_the_hole) {
            // (the level of a part of a refined type metavariable, or that at which a hole stands for a type: decided where that one is)
            return self.decided_by(of, true).into();
        }
        let edit = if o.written_as_a_blank {
            match o.head.is_empty() {
                true => "write the level".to_string(),
                false => "write the type".to_string(),
            }
        } else if o.param.is_empty() {
            // (of a form that takes no level argument)
            "write the level arguments of what is written there, or an `elim`'s motive, `elim e as (λ _. Type ℓ) [ … ]`".to_string()
        } else if let Some(con) = &o.stated_by {
            format!(
                "put `{con} …` where its data type is known (a signature, an argument of known type, a typed `let`)",
                con = crate::names::written(con)
            )
        } else {
            format!(
                "give `{head}` its level arguments, `{head} {levels}`{} (all of them, in the order of its level parameters)",
                self.in_brackets_if_projected(o.site),
                head = (o.item.and_then(|item| self.item_to_write(item)))
                    .unwrap_or_else(|| crate::names::written(&o.head).into_owned()),
                levels = crate::names::braces("…")
            )
        };
        edit.into()
    }

    /// The edit that decides the unsolved metavariable `m` ([`Elab::undetermined_as_data`]).
    /// Pass `mentioned` when the sentence's "it" is not `m` ("X is not yet determined — it mentions
    /// ?1 (…): …"): the edit then reads "give that argument as …" where it would read "give it as …".
    fn decided_by(
        &self,
        m: antt_terms::syntax::MetaId,
        mentioned: bool,
    ) -> impl Into<crate::message::Parts> + use<> {
        let whole = |of: antt_terms::syntax::MetaId| {
            let mut part = &self.metas.entry(of).origin;
            while let meta::Origin::Pruned { from, .. }
            | meta::Origin::Refined { from, .. }
            | meta::Origin::Projected { from, .. } = part
            {
                part = &self.metas.entry(*from).origin;
            }
            part
        };
        let own = &self.metas.entry(m).origin;
        let root = whole(m);
        // (a part's own description names another argument too: the edit then says which it gives)
        let part = mentioned && own.describe() != root.describe();
        let edit = match root {
            meta::Origin::Implicit {
                head, binder, site, ..
            } => {
                let it = if part {
                    format!(
                        "the implicit argument {binder} of `{head}` in full,",
                        binder = binder.shown(),
                        head = crate::names::shown(&head)
                    )
                } else if mentioned {
                    "that argument".to_string()
                } else {
                    "it".to_string()
                };
                let how = self.how_to_give(root);
                // the implicits inserted beside it that are unsolved too: said now, where each would
                // otherwise cost a check of its own (`f {A} {B} (λ x. …)`: first `{A}`, then `{B}`)
                let mut beside: Vec<String> = (0..self.metas.len() as u32)
                    .map(antt_terms::syntax::MetaId)
                    .filter(|&k| self.metas.is_open(k))
                    .filter_map(|k| match whole(k) {
                        meta::Origin::Implicit {
                            head: h,
                            binder: b,
                            site: s,
                            ..
                        } if (h, s) == (head, site) && b != binder => Some(b.shown()),
                        _ => None,
                    })
                    .collect();
                // (an argument that is open in several parts is named once)
                let mut told: crate::hash::Set<String> = crate::hash::Set::default();
                beside.retain(|it| told.insert(it.clone()));
                let also = match beside.as_slice() {
                    [] => String::new(),
                    [one] => {
                        format!(
                            " ({one} beside it is not determined yet either, and may need the same)"
                        )
                    }
                    many => format!(
                        " ({} beside it are not determined yet either, and may need the same)",
                        many.join(", ")
                    ),
                };
                let brackets = self.in_brackets_if_projected(*site);
                format!("give {it} {how}{brackets}{also}")
            }
            // (a constructor's implicit field is written like a function's implicit argument: after
            // the fields that come before it, and with the constructor first when it is an
            // operator applied in operator form, `x ∷ xs`)
            meta::Origin::Field { con, field, .. } => {
                let it = if part {
                    format!(
                        "the implicit field {field} of constructor `{con}` in full,",
                        field = field.shown(),
                        con = crate::names::shown(&con)
                    )
                } else if mentioned {
                    "that field".to_string()
                } else {
                    "it".to_string()
                };
                format!("give {it} {}", self.how_to_give(root))
            }
            // (a reader of the advice alone cannot tell which one is meant, unless it has the place)
            meta::Origin::Hole { span } => match self.place_of_the_token(*span) {
                Some(at) => return crate::m!["fill the hole at ", at, " first"],
                None => "fill that hole first".to_string(),
            },
            meta::Origin::Placeholder { span } => match self.place_of_the_token(*span) {
                Some(at) => {
                    return crate::m!["replace the `_` at ", at, " with the term it stands for"];
                }
                None => "replace that `_` with the term it stands for".to_string(),
            },
            meta::Origin::ConType {
                con, short: true, ..
            } => format!(
                "write a λ that gives `{con}` its missing arguments and dimensions",
                con = crate::names::shown(&con)
            ),
            meta::Origin::ConType { site, .. }
                if let Some((_, Some(con))) = self.metas.of_a_block.get(site) =>
            {
                format!(
                    "for the block's own parameter write the bare name `{con}`, for another bind the term with a typed `let`"
                )
            }
            meta::Origin::ConType { con, site, .. } if self.metas.as_a_function.contains(site) => {
                format!(
                    "`{con}` is short of arguments: write its λ where its data type is known, or state its function type with no blank",
                    con = crate::names::shown(&con)
                )
            }
            meta::Origin::ConType { con, .. } => format!(
                "put `{con} …` where its data type is known (a signature, an argument of known type, a typed `let`)",
                con = crate::names::shown(&con)
            ),
            meta::Origin::Guarded { span, .. } if self.metas.has_a_hole_within(*span) => {
                "fill the hole in that term first".to_string()
            }
            _ if mentioned => "determine that first".to_string(),
            _ => "determine it first".to_string(),
        };
        edit.into()
    }

    /// How the reader is to write the head of the application that an implicit argument or field was left out of, where antt says what to write:
    /// "to decide it, write: `Q.len {a = ▢}`". An origin holds the name that the head was DECLARED
    /// under. At the place that may be unbound, or another item's. So the origin also says which item the head is and which node names it
    /// ([`Self::item_to_write`]). `None`: the head is no item, or antt knows no text for it. The origin's own name is then written.
    pub(crate) fn head_to_write(&self, origin: &meta::Origin) -> Option<String> {
        match origin {
            // (A head that is no item: a function whose clauses are being read, say, in a recursive call. Its own name is written; in brackets, as an item's is, if it is spelled like a part
            // of an operator.)
            meta::Origin::Implicit { applied, head, .. }
                if applied.item.is_none() && !applied.projection =>
            {
                (self.seen.names_a_part_at(&self.place(), head))
                    .then(|| format!("({})", crate::names::written(head)))
            }
            meta::Origin::Implicit { applied, .. } if applied.opened.is_some() => {
                self.as_the_text_has_it(applied.opened?)
            }
            meta::Origin::Implicit { applied, .. } => self.item_to_write(applied.item?),
            meta::Origin::Field { item, .. } => self.item_to_write((*item)?),
            _ => None,
        }
    }

    /// How the reader is to write the item `head` at its place. AS THE TEXT HAS IT THERE, if the text has it: that was read there, and meant this item. In operator form the name is
    /// put together from the parts that are written, `◌⊗◌` for `x ⊗ y`. The origin says which node names the item, so nothing is searched for.
    ///
    /// The operator of a `do` block, the value of an `open` line and what a plug-in or a host built stand in no text ([`Ast::stands_in_no_text`]). Such a head is written as
    /// a term that is printed about the declaration would write the item ([`Self::said_of`]). That lists a read of how the header lets the item be written. A refusal that only waits
    /// is worded too, so admitted text can have that read.
    ///
    /// Either is in brackets if it is spelled like a part of an operator. It is made when a message is worded, and not with the origin, which is made for every argument
    /// that is left out. `None`: the kernel has no such item; or antt knows no text of this file that names it; or the head stands in no text, is an item of this module whose bare
    /// name is hidden, and the declaration lies inside `module _` blocks, where the whole path may mean another thing.
    pub(crate) fn item_to_write(&self, head: meta::HeadItem) -> Option<String> {
        let in_brackets = |name: String| match self.seen.names_a_part_at(&self.place(), &name) {
            true => format!("({name})"),
            false => name,
        };
        if let Some(written) = head.node.and_then(|node| self.as_the_text_has_it(node)) {
            return Some(written);
        }
        let whole = self.whole_name_of(head.kernel)?;
        if head.from_outside {
            return Some(self.whole_name_said(whole));
        }
        let said = self.said_of(head.kernel, whole);
        // (Inside `module _` blocks the whole path of an item of the module may mean another thing than its bare name: the item as other modules see it.)
        let bare_is_hidden = self.seen.short(whole).len() < whole.len()
            && said.as_str().len() > self.seen.short(whole).len()
            && !self.modules.blocks.is_empty();
        (!said.is_a_mark() && !bare_is_hidden).then(|| in_brackets(said.to_string()))
    }

    /// The name that the text has at a node, given with its arena's number; in brackets if it is spelled like a part of an operator.
    fn as_the_text_has_it(&self, node: (u32, crate::ast::TmRef)) -> Option<String> {
        let name = self.name_in_the_text(node)?;
        Some(match self.seen.names_a_part_at(&self.place(), &name) {
            true => format!("({name})"),
            false => name,
        })
    }

    /// The same with no brackets. To ask whether they are wanted records a read, which a description can do without.
    fn name_in_the_text(&self, (tree, node): (u32, crate::ast::TmRef)) -> Option<String> {
        let mut arenas = std::iter::once(self.ast).chain(self.arenas.iter().copied());
        let ast = arenas.find(|ast| ast.tree() == tree && ast.span(node).holds_in(self.src))?;
        self.name_as_written_in(ast, node)
    }

    /// [`Filled::named`] of the node of `ast` that heads an application.
    fn head_named_at(&self, ast: &Ast, node: crate::ast::TmRef) -> Option<super::NamedHead> {
        use crate::ast::{Head, Tm};
        ast.span(node).holds_in(self.src).then_some(())?;
        let name = self.name_as_written_in(ast, node)?;
        let (head, at, operator) = match ast.get(node) {
            Tm::Head(head) => (head, ast.span(node), None),
            Tm::OpApp { op, parts, args } => match (&parts[..], &args[..]) {
                ([part], [Some(_), Some(_)]) => (op, *part, Some(name)),
                _ => return None,
            },
            _ => return None,
        };
        let passed = match head {
            Head::Global(g, passes) => self.parameters_passed(&self.seen.row(*g), passes),
            Head::Sibling(_) => self.modules.params(),
            Head::FromOutside(_) | Head::Con(_) | Head::Where(_) | Head::Local(_) => 0,
            _ => return None,
        };
        Some(super::NamedHead {
            at,
            operator,
            passed,
        })
    }

    /// Where an omitted argument or field is written.
    pub(crate) fn how_to_give(&self, left_out: &meta::Origin) -> String {
        let as_written = self.head_to_write(left_out);
        match left_out {
            meta::Origin::Implicit {
                head,
                binder,
                applied,
                site,
                ..
            } => {
                // (an opened field may have another name here than in its record)
                let named = as_written.as_deref().filter(|_| applied.opened.is_some());
                applied.in_words(
                    head,
                    as_written.as_deref(),
                    binder,
                    self.in_operator_form(named.unwrap_or(head), *site),
                    self.writes_the_projection(head, *site),
                )
            }
            meta::Origin::Field {
                con,
                field,
                after_fields,
                site,
                ..
            } => {
                let at = meta::Applied {
                    projection: false,
                    after_arguments: *after_fields,
                    ..Default::default()
                };
                let in_operator_form = self.in_operator_form(con, *site);
                at.in_words(con, as_written.as_deref(), field, in_operator_form, false)
            }
            other => format!("in place of {}", other.describe()),
        }
    }

    /// [`in_operator_form`] of the source text at `site`.
    fn in_operator_form(&self, head: &str, site: Span) -> bool {
        in_operator_form(head, self.written_at(site))
    }

    /// [`writes_the_projection`] of the source text at `site`.
    fn writes_the_projection(&self, head: &str, site: Span) -> bool {
        writes_the_projection(head, self.written_at(site))
    }

    /// Whether the text projects from what it writes at `site`, `f.0`: what is added to that goes in brackets with it, `(f {A = T}).0`.
    fn a_projection_follows(&self, site: Span) -> bool {
        let after = self
            .src
            .get(site.end as usize..)
            .filter(|_| site.start < site.end);
        (after.and_then(|it| it.strip_prefix('.')))
            .is_some_and(|field| field.starts_with(|c: char| !c.is_whitespace()))
    }

    /// The places of names that are arguments with no brackets, as `length` in `map length xs`.
    fn names_that_are_arguments(&self) -> crate::hash::Set<Span> {
        use crate::ast::{Arg, Tm, TmRef};
        let of = |ast: &'_ crate::ast::Ast| {
            let all = (0..ast.len() as u32).filter_map(|k| match ast.get(TmRef(k)) {
                // (`◌>>◌` has its statement's place, and is not written)
                Tm::App(f, Arg::Explicit(it)) if matches!(ast.get(*it), Tm::Head(_)) => {
                    Some(ast.span(*it)).filter(|at| ast.span(*f).end <= at.start)
                }
                _ => None,
            });
            Vec::from_iter(all)
        };
        let bare = |at: &Span| {
            at.holds_in(self.src) && !self.src[..at.start as usize].trim_end().ends_with('(')
        };
        let arenas = std::iter::once(self.ast).chain(self.arenas.iter().copied());
        arenas.flat_map(of).filter(bare).collect()
    }

    /// The words that ask for brackets, if a projection follows `site`.
    fn in_brackets_if_projected(&self, site: Span) -> &'static str {
        match self.a_projection_follows(site) {
            true => ", in brackets before the projection",
            false => "",
        }
    }

    fn written_at(&self, site: Span) -> &str {
        (self.src.get(site.start as usize..site.end as usize)).unwrap_or("")
    }

    /// The source text at `site` for a sentence: as far as its first line break or 60 characters,
    /// then `…` if more follows. Under another front end it is that front end's text. Only the
    /// first 240 bytes are looked at, whatever the length of the span. An application's span ends
    /// with its last argument's own text, `f (g x`: the brackets that it leaves open are closed, if
    /// the source closes them at once. Round brackets that it closes are opened likewise, `g x).0`.
    pub(crate) fn written_briefly(&self, site: Span) -> String {
        let whole = self.written_at(site);
        if whole.is_empty() {
            return String::new();
        }
        let mut end = whole.len().min(240);
        while !whole.is_char_boundary(end) {
            end -= 1;
        }
        let line = whole[..end].lines().next().unwrap_or("");
        let taken: usize = line.chars().take(60).map(char::len_utf8).sum();
        // (antt's lexer refuses control characters; another front end's text is not lexed)
        let mut brief: String = (line[..taken].chars().filter(|c| !c.is_control())).collect();
        let depths = brief.chars().scan(0, |depth, c| {
            *depth += i32::from(c == '(') - i32::from(c == ')');
            Some(*depth)
        });
        let unopened = depths.min().map_or(0, |least| (-least).max(0) as usize);
        let before = self.src[..site.start as usize].chars().rev().take(unopened);
        brief.insert_str(0, &String::from_iter(before.take_while(|c| *c == '(')));
        if taken < whole.len() {
            return format!("{}…", brief.trim_end());
        }
        let open =
            |l: char, r: char| (brief.matches(l).count()).saturating_sub(brief.matches(r).count());
        let (mut round, mut curly, mut white) = (open('(', ')'), open('{', '}'), open('⦃', '⦄'));
        for c in self.src[site.end as usize..].chars() {
            match c {
                ')' if round > 0 => round -= 1,
                '}' if curly > 0 => curly -= 1,
                '⦄' if white > 0 => white -= 1,
                _ => break,
            }
            brief.push(c);
        }
        brief
    }

    /// An entry of [`Self::waiting`] for each term of this declaration that waits for its type, and, if the
    /// declaration has goals, for each that did: a goal is printed when its hole is met, so it can show
    /// the metavariable of a term that has been let through since. The note that is made of it says what
    /// `?N` stands for, in the user's own text, at the term's own place, and what to do about it
    /// ([`crate::report::waiting_note_text`] has its first words, spec §7.2 the whole form).
    ///
    /// ALL of them get an entry here. The session makes notes of those that the declaration's report
    /// shows and drops the rest (`notes_on_what_is_shown` in `crate::session`), when every string of it
    /// has been made. An admitted declaration has none. A place that a sentence speaks of is kept apart
    /// from the words ([`crate::report::Waits`]): where there is one, the session makes a second note,
    /// which stands at that place.
    fn note_the_terms_that_wait(&mut self, refused_at: Option<Span>) {
        use meta::StandInState as S;
        let rows = self.metas.stand_ins(!self.goals.is_empty());
        let mut waiting = Vec::with_capacity(rows.len());
        for r in rows {
            let what = match r.text.as_str() {
                "" => "the term written here".to_string(),
                text => format!("`{text}`"),
            };
            // (what is named is NECESSARY, and may not be enough: the term can wait for more than one
            // thing, and one is kept. So "until then antt cannot tell", and not "then it can")
            let cannot_tell = "antt cannot tell whether it has the type expected here";
            let nothing = "and nothing that needs its value reduces.";
            let (said, place) = match r.state {
                S::Waits { root, through } => {
                    let origin = &self.metas.entry(root).origin;
                    // (what stands there, in the words of the note that will stand there)
                    let there = match origin {
                        meta::Origin::Hole { .. } => "this hole".to_string(),
                        meta::Origin::Placeholder { .. } => "this `_`".to_string(),
                        _ => format!("{}, introduced here", self.described(root)),
                    };
                    // (another front end's names are not lexed. The note at the place has always left their control characters
                    // out, and the note at the term has not: kept so, that no printed byte moves)
                    let there: String = there.chars().filter(|c| !c.is_control()).collect();
                    let through = match through {
                        0 => String::new(),
                        1 => " (it waits for that through one other term that waits)".to_string(),
                        n => format!(" (it waits for that through {n} other terms that wait)"),
                    };
                    // what the user can DO, where there is such a thing
                    let act = match origin {
                        meta::Origin::Hole { .. } => Some("fill the hole".to_string()),
                        meta::Origin::Placeholder { .. } => {
                            Some("put a term in place of the `_`".to_string())
                        }
                        meta::Origin::Implicit { .. } => {
                            Some(format!("write out {}", self.described(root)))
                        }
                        _ => None,
                    };
                    // (the sentence up to the place, and from it on)
                    let (said, then) = match act {
                        Some(act) => (
                            format!("which waits: {act} "),
                            format!(". Until then {cannot_tell}{through}, {nothing}"),
                        ),
                        None => (
                            format!("which waits for {} ", self.described(root)),
                            format!(". Until that is determined {cannot_tell}{through}, {nothing}"),
                        ),
                    };
                    let place = crate::report::WaitedFor {
                        site: origin.site(),
                        in_the_header: self.metas.entry(root).made_in.header,
                        what: there,
                        then,
                    };
                    (said, Some(place))
                }
                S::WaitsForLevels => (
                    format!(
                        "which waits: while a universe level is undetermined {cannot_tell}, {nothing}"
                    ),
                    None,
                ),
                S::Left if refused_at.is_some_and(|at| r.span.covers(at)) => {
                    ("which is refused: the error in it says why.".to_string(), None)
                }
                S::Left => ("which still waited when the elaboration of this declaration ended: antt could not yet tell whether it has the type expected here. Fix the declaration's other errors, or write out its `_` and omitted arguments, and check again.".to_string(), None),
                S::Failed => ("which does NOT have the type expected here.".to_string(), None),
                S::LetThrough => (
                    format!(
                        "which antt accepted after the goal that shows ?{n} was printed: read ?{n} as that term.",
                        n = self.metas.number(r.id)
                    ),
                    None,
                ),
            };
            waiting.push(crate::report::Waits {
                n: self.metas.number(r.id),
                at: r.span,
                said: crate::report::waiting_note_text(self.metas.number(r.id), &what, &said),
                place,
            });
        }
        self.waiting.extend(waiting);
    }

    /// Whose the unsolved metavariable `m` is, "the implicit argument {A} of `f`": a pruned, split
    /// or refined one is described by what it came from, "a part of …".
    pub fn described(&self, m: antt_terms::syntax::MetaId) -> String {
        let own = &self.metas.entry(m).origin;
        let mut root = own;
        while let meta::Origin::Pruned { from, .. }
        | meta::Origin::Refined { from, .. }
        | meta::Origin::Projected { from, .. } = root
        {
            root = &self.metas.entry(*from).origin;
        }
        if std::ptr::eq(own, root) {
            self.describes(own)
        } else {
            format!("a part of {}", self.describes(root))
        }
    }

    /// [`meta::Origin::describe`], with the head as the text has it.
    pub(crate) fn describes(&self, origin: &meta::Origin) -> String {
        origin.described_under(self.head_in_the_text(origin).as_deref())
    }

    /// [`meta::MetaCxt::level_meta_legend`], with the item as the text has it.
    pub(super) fn level_legend(&self, p: antt_terms::level::LevelParam) -> meta::LevelLegend {
        let node = self.metas.level_origin(p).item.and_then(|item| item.node);
        let written = node.and_then(|node| self.name_in_the_text(node));
        self.metas.level_meta_legend_under(p, written)
    }

    /// The head of the application that an implicit argument or field was left out of, if the text has it. A description names any other head as it was declared.
    fn head_in_the_text(&self, origin: &meta::Origin) -> Option<String> {
        let node = match origin {
            meta::Origin::Implicit { applied, .. } if applied.projection => applied.opened,
            meta::Origin::Implicit { applied, .. } => applied.item?.node,
            meta::Origin::Field { item, .. } => (*item)?.node,
            _ => None,
        };
        self.name_in_the_text(node?)
    }

    fn tell_at_the_horizon(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        guessed: Vec<antt_terms::syntax::MetaId>,
    ) -> EResult<Vec<meta::Unsolved>> {
        self.note_reads(st);
        // (With nothing open, no failure and no goal, what follows reports nothing, yet it walks every metavariable of the task, and a match comes here once for each case.)
        if (self.metas.all_is_solved() && guessed.is_empty())
            && (self.woken_failures.is_empty() && self.goals.is_empty())
        {
            self.goals_changed_from(0);
            return Ok(Vec::new());
        }
        // names for printing: the declaration's level parameters, then the level metavariables, a
        // solved one named by its solution where that can be a name (`level_names_as_solved`):
        // substituting levels in the values printed here would walk them and count as steps
        let levels = self.metas.level_names_as_solved(&self.level_names);
        // (stops at a message's cap: a side or a face's value can be a compiled case)
        #[expect(
            clippy::disallowed_methods,
            reason = "Seen::printed is called beside each copy"
        )]
        let printer_at = |place: &Place| {
            (self.seen.at_place(self.seen.copier(), place))
                .with_written_levels(levels.clone())
                .with_output_cap(crate::report::PRINT_CAP)
        };
        // (what stands in a term that was read for a host is printed by the names that are lent to that term)
        let arenas = (self.arenas.iter().chain(&self.where_arenas)).chain([&self.ast]);
        let guests: Map<_, _> = (arenas
            .flat_map(|ast| ast.guests().iter().map(|it| (ast.tree(), it))))
        .map(|(tree, it)| ((tree, it.from), (it, std::cell::OnceCell::new())))
        .collect();
        let (place, of_the_group) = (self.place(), self.opened.clone());
        let (outside, within) = (std::cell::OnceCell::new(), std::cell::Cell::new(None));
        let printer = || {
            let (guest, its) = guests.get(&within.get()?)?;
            let made = || {
                let opened = opened_in(&of_the_group, guest)?;
                let place = place.clone();
                Some(printer_at(&Place { opened, ..place }))
            };
            its.get_or_init(made).as_ref()
        };
        let printer = || printer().unwrap_or_else(|| outside.get_or_init(|| printer_at(&place)));
        let in_hand = self.functions_in_hand_now_or_before();
        // (what a name means where the declaration stands, so that a variable which no text can write is kept off it, as a goal's display keeps it; the printer
        // gives the levels their names first)
        let here = self.brought_here();
        // (each name is asked about once: many blanks under many unnamed binders ask about the same names over and over)
        let asked: std::cell::RefCell<Map<Box<str>, bool>> = Default::default();
        let of_levels = antt_text::print::Names::of_levels(&levels);
        let kept = |name: &str, made: bool| {
            if made && self.seen.the_group_binds_or_labels(name) {
                return true;
            }
            if let Some(&answer) = asked.borrow().get(name) {
                return answer;
            }
            let answer = of_levels.contains(name)
                || display_name_taken(self.seen, name)
                || kept_from_an_unwritable_binder(self.seen, &here, name);
            asked.borrow_mut().insert(name.into(), answer);
            answer
        };
        // (a scope here: the names of a comparison's own context; what stands at the head of each variable's type; [`telescopes_in`]; and
        // [`unify::Constraint::cannot_be_written`], or, for `obligation` below, which variables the text writes)
        type Records<'s> = &'s [Option<antt_text::copy::TypeHead>];
        type Scope<'s> = (&'s [Name], Records<'s>, &'s [Telescope], &'s [bool]);
        // (`ContextNames::parts` of the comparison whose sides are being printed; empty between two)
        let parts = std::cell::RefCell::new(Vec::new());
        // (likewise, of a boundary's comparison: the variables that count as written)
        let of_a_boundary = std::cell::RefCell::new(None);
        let copied = |(names, records, telescopes, unwritable): Scope<'_>, t: TmId| {
            let written: Vec<bool> = (of_a_boundary.borrow().clone())
                .unwrap_or_else(|| unwritable.iter().map(|it| !it).collect());
            let known = antt_text::copy::ByLevel {
                parts: &parts.borrow(),
                written: &written,
                records,
                telescopes,
                unwritable,
                ..Default::default()
            };
            self.seen.printed(t);
            printer().term_of_a_context_leaving_out(names, known, t)
        };
        // (Strings, of which words are made and chosen below and after the task: so the plain print, as of a part that is made into a string)
        let printed =
            |scope: Scope<'_>, t: TmId| crate::message::antt_syntax::term(copied(scope, t).plain());
        // (the net of `Part::tell_apart` for two sides that are printed here: `one` and `other` are the prints of `terms`)
        let told_apart = |scope: Scope<'_>, terms: [TmId; 2], one: String, other: String| {
            let full = terms.map(|t| {
                let term = copied(scope, t).with_every_implicit_written();
                crate::message::antt_syntax::term(term.plain())
            });
            match one == other && full[0] != full[1] {
                true => full,
                false => [one, other],
            }
        };
        // A term that a late refusal quotes, as a part of its message: so the report lists it among the sentence's terms, and another front end prints it its own
        // way. It shows a stuck eliminator as the call that left it, as every other refusal's terms do, and its plain
        // reading is the text of the strings here ([`Part::plain`]). `full`: with nothing left out, as `told_apart` prints.
        let quoted_part = |scope: Scope<'_>, t: TmId, full: bool| -> Part {
            let term = copied(scope, t);
            match full {
                true => term.with_every_implicit_written().into(),
                false => term.into(),
            }
        };
        // The names of the variables of the context at a blank's place, by level, as the text at the blank writes them: [`unify::named_as_the_text_does`], as a comparison that
        // waited names its own. A variable that no text there can write is kept off whatever its binder's name would mean there. With each name:
        // whether the lines are to say that the variable is out of scope, and whether the text writes it. `root`: the metavariable that was made for the blank. None if it stands for no blank.
        // Then the names that are left for the telescope's proofs, in their order: no term shows one, but the printer must not give a proof a name that a variable has.
        // Last, the names that the text writes there for what the telescope leaves out, a `let` above all: in what is shown each hides whatever else is so spelled.
        type AtThePlace = (
            Map<u32, (Name, [bool; 2])>,
            Vec<Name>,
            Vec<std::sync::Arc<str>>,
            Rc<[meta::Writable]>,
        );
        let names_at_the_place = |root: &meta::MetaEntry| -> Option<AtThePlace> {
            let (made, ts) = (root.made_at.as_deref()?, self.seen.terms());
            let writable = made.reach.writable_in(ts, made.depth);
            let (mut variables, mut rest) = (Vec::with_capacity(made.at.len()), root.ty_tm());
            for at in made.at.iter() {
                let Tm::Pi(hint, _, codomain) = ts.get(rest) else {
                    return None;
                };
                variables.push(match (*at, writable.get(*at as usize)) {
                    (meta::MadeAt::A_PROOF, _) => unify::Variable::Nameless,
                    (_, Some(Some((name, _)))) => unify::Variable::Written(*name),
                    (_, Some(None)) => unify::Variable::Unwritable(hint),
                    (_, None) => unify::Variable::AsItIs(hint),
                });
                rest = codomain;
            }
            // (what the text writes there and the telescope leaves out, a `let` above all, holds its name too)
            let mut all: Vec<Name> = writable.iter().flatten().map(|w| w.0).collect();
            all.extend(made.reach.bound_with_no_entry());
            let gives_way = |k: usize, name| made.reach.gives_way(Lvl(made.at[k]), name);
            let names = unify::named_as_the_text_does(ts, &variables, &all, &kept, &gives_way);
            // (Nothing is said of an induction hypothesis that no pattern has named: the text has no place to name it, and a late refusal says nothing of one either.)
            let told = |v: &unify::Variable, at: u32| {
                matches!(v, unify::Variable::Unwritable(_))
                    && !made.reach.is_an_unnamed_hypothesis(Lvl(at))
            };
            let a_proof = |at: &u32| *at == meta::MadeAt::A_PROOF;
            let named = || made.at.iter().zip(names.iter().copied());
            let by_level = (named().zip(&variables))
                .filter(|((at, _), _)| !a_proof(at))
                .map(|((at, name), v)| {
                    let written = matches!(v, unify::Variable::Written(_));
                    (*at, (name, [told(v, *at), written]))
                })
                .collect();
            let proofs = (named().filter(|(at, _)| a_proof(at)).map(|(_, name)| name)).collect();
            let in_the_telescope: Set<Name> = (variables.iter())
                .filter_map(|v| match v {
                    unify::Variable::Written(name) => Some(*name),
                    _ => None,
                })
                .collect();
            let beside = (all.iter().filter(|name| !in_the_telescope.contains(*name)))
                .map(|name| ts.name_str(*name))
                .collect();
            Some((by_level, proofs, beside, writable.into()))
        };
        // The closed type `t` of `e`, with the binders of its telescope named so; and the names of those that are out of scope at the blank. A metavariable that was pruned or
        // split off the blank's goes by the names of the blank's own, so all the lines on one blank agree. One that stands for no blank keeps its binders' names.
        let last_place: std::cell::RefCell<Option<(*const meta::MetaEntry, Option<AtThePlace>)>> =
            Default::default();
        type Placed = (TmId, Vec<Name>, Vec<std::sync::Arc<str>>, Vec<bool>);
        let at_its_place = |e: &meta::MetaEntry, t: TmId| -> Placed {
            within.set((self.metas.root_of(e).made_at.as_ref()).and_then(|it| it.reach.guest()));
            let as_it_is = (t, Vec::new(), Vec::new(), Vec::new());
            let (Some(made), ts) = (e.made_at.as_deref(), self.seen.terms()) else {
                return as_it_is;
            };
            // (a blank's two lines ask one after the other)
            let root = self.metas.root_of(e);
            let mut last = last_place.borrow_mut();
            if !matches!(&*last, Some((of, _)) if std::ptr::eq(*of, root)) {
                *last = Some((root, names_at_the_place(root)));
            }
            let Some((_, Some((names, proofs, beside, _)))) = &*last else {
                return as_it_is;
            };
            let mut proofs = proofs.iter().copied();
            let (mut binders, mut body) = (Vec::with_capacity(made.at.len()), t);
            for at in made.at.iter() {
                let Tm::Pi(hint, domain, rest) = ts.get(body) else {
                    return as_it_is;
                };
                let (name, told) = match (*at, names.get(at)) {
                    (meta::MadeAt::A_PROOF, _) => (proofs.next().unwrap_or(hint), [false; 2]),
                    (_, None) => (hint, [false; 2]),
                    (_, Some(known)) => *known,
                };
                binders.push((name, domain, told));
                body = rest;
            }
            let out_of_scope = (binders.iter().filter(|b| b.2[0]).map(|b| b.0)).collect();
            let written = binders.iter().map(|b| b.2[1]).collect();
            let named = (binders.iter().rev()).fold(body, |rest, (name, domain, _)| {
                ts.add(Tm::Pi(*name, *domain, rest))
            });
            (named, out_of_scope, beside.clone(), written)
        };
        // `at_its_place` without what is unfolded there, and also: how many binders are left, how many of those are the context's first variables, and the binders' levels
        let as_it_is_shown = |e: &meta::MetaEntry, t: TmId| {
            let (t, out_of_scope, beside, mut written) = at_its_place(e, t);
            let (ts, stack) = (self.seen.terms(), self.seen.stack());
            let (t, gone) = without_the_unfoldings(ts, stack, t, e.arity);
            let mut stays = (0..).map(|k| !gone.contains(&k));
            written.retain(|_| stays.next() == Some(true));
            let (leading, levels) = e.but_for(&gone);
            let binders = (e.arity - gone.len() as u32, leading);
            ((t, out_of_scope, beside, written), binders, levels)
        };
        let for_a_note = std::cell::Cell::new(false);
        let by_name = std::cell::RefCell::new(Vec::new());
        // (a metavariable's types stand over its telescope, which may have lost variables of the context; with the text, the variables that it shows)
        let obligation = |(scope, records, telescopes, written): Scope<'_>,
                          beside: &[std::sync::Arc<str>],
                          (context, leading): (u32, u32),
                          t: TmId| {
            let known = antt_text::copy::ByLevel {
                written,
                records,
                telescopes,
                ..Default::default()
            };
            self.seen.printed(t);
            let term = printer().term_over_a_telescope(scope, known, beside, context, leading, t);
            let shown = antt_text::show::variables_shown(antt_text::show::Syntax::Surface, &term);
            let whole = for_a_note.get() && term.supposes_a_line();
            let term = if whole { term.plain() } else { &term };
            let text = crate::report::Shown::text(crate::message::antt_syntax::term(term));
            (text, shown)
        };
        // a constraint's two sides printed in its own context and branch
        use crate::report::ConstraintKind as CK;
        // (and, when asked, the unsolved metavariables and level metavariables the two sides show,
        // left side first, and the two sides of a comparison of values as parts of a message)
        // (a level with the level metavariables solved since substituted, so a failure reads false)
        let shown_level = |l: &antt_terms::level::Level| {
            self.metas
                .zonk_level(l)
                .show_with(&|p| match levels.get(p.0 as usize) {
                    Some(n) => n.to_string(),
                    None => format!("?ℓ{}", p.0),
                })
        };
        // A comparison's place, and a term of its context with what the text there writes put for what it cannot write (matches §20.7a).
        let place_of = |c: &unify::Constraint| {
            within.set(c.guest());
            WrittenAt {
                written: c.written_list().clone(),
                context: c.cx.clone(),
                env: None,
            }
        };
        let of = (self.seen, &self.metas);
        let put = |el: &Self,
                   st: &mut Reader<'_, '_>,
                   (place, written): &(WrittenAt, WrittenHere),
                   t: TmId| {
            let depth = place.context.lvl().0;
            let t = place.asking(of, st, in_hand.iter(), |at, st| {
                written.put(at, st, depth, t)
            });
            let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
            (written.forms.get()).map_or(t, |forms| forms.put(el, (depth, t), is, cap))
        };
        let written_at = |el: &Self, c: &unify::Constraint| {
            let forms = Box::new(c.forms(el)).into();
            let here = WrittenHere {
                forms,
                ..Default::default()
            };
            (place_of(c), here)
        };
        // Sets `parts` for `c`, and gives the variables that the text cannot write. Of a boundary's comparison only those that a pattern takes apart are told. The compiler of matches holds a case
        // against its boundary in its own context, outside the clause's scope, where more would be untrue of the clause's own variables.
        let unwritable_at = |st: &Reader<'_, '_>, c: &unify::Constraint| {
            let defined =
                |l: u32| (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx));
            let all = c.cannot_be_written(st, self.seen.terms(), &defined);
            parts.replace(c.parts(self.seen.terms(), &all));
            if c.kind != ElabErrorKind::BoundaryMismatch {
                return all;
            }
            let (levels, its) = (0..all.len() as u32, parts.borrow());
            let named = |l| !all[l as usize] && its.iter().any(|it| it.0 == l);
            of_a_boundary.replace(Some(levels.clone().map(named).collect()));
            levels.map(|l| its.iter().any(|it| it.1.0 == l)).collect()
        };
        let printed_all = || (parts.take(), of_a_boundary.take());
        let sides = |el: &Self,
                     st: &mut Reader<'_, '_>,
                     c: &unify::Constraint,
                     shown: Option<&mut ShownMetas>|
         -> (CK, String, String, Option<[Part; 2]>) {
            match &c.problem {
                unify::Problem::Value { ty, lhs, rhs } => {
                    let ql = read_back_to_show_in(&c.cx, st, *ty, *lhs, &[]);
                    let qr = read_back_to_show_in(&c.cx, st, *ty, *rhs, &[]);
                    el.note_reads(st);
                    // (printed as recorded below: the legend lists the level metavariables as
                    // printed, one solved to a compound level with what it was solved to)
                    let terms = self.seen.terms();
                    let telescopes = telescopes_in(&in_hand, st, &c.cx);
                    let written = written_at(el, c);
                    let [mut ql, mut qr] = [ql, qr].map(|q| q.map(|q| put(el, st, &written, q)));
                    if let (Some(l), Some(r)) = (&mut ql, &mut qr) {
                        let stack = self.seen.stack();
                        [*l, *r] = shown_as_variables::spelled_alike(terms, stack, [*l, *r]);
                    }
                    let defined = |l: u32| {
                        (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx))
                    };
                    let names = c.names(st, terms, &defined, &kept);
                    let records = c.records(st, &self.metas, terms);
                    let unwritable = unwritable_at(st, c);
                    let mut shown = shown;
                    let context = shown.is_some().then(|| {
                        let names = (names.iter())
                            .map(|n| self.seen.terms().name_str(*n).to_string())
                            .collect::<Vec<_>>();
                        ContextNames {
                            written: (of_a_boundary.borrow().clone()).unwrap_or_else(|| {
                                (0..names.len())
                                    .map(|l| unwritable.get(l) == Some(&false))
                                    .collect()
                            }),
                            names,
                            records: records.clone(),
                            unwritable: unwritable.clone(),
                            kinds: Vec::new(),
                            instances: Vec::new(),
                            other_instances: Default::default(),
                            found_again: Default::default(),
                            faces_bear: false,
                            under_a_face: Vec::new(),
                            telescopes: telescopes.clone(),
                            variables: Default::default(),
                            unnameable: Default::default(),
                            helpers: Default::default(),
                            too_large: Default::default(),
                            written_elsewhere: Default::default(),
                            parts: parts.borrow().clone().into(),
                        }
                    });
                    if let (Some(shown), Some(context)) = (shown.as_deref_mut(), &context) {
                        for q in [ql, qr].into_iter().flatten() {
                            shown.note_as_recorded(&self.metas, self.seen.terms(), q);
                            shown.printed.push((q, context.clone()));
                        }
                        shown.note_solutions(&self.metas);
                    }
                    let scope = (&names[..], &records[..], &telescopes[..], &unwritable[..]);
                    let side = |q: Option<TmId>| match q {
                        Some(q) => printed(scope, q),
                        None => NOT_SHOWN.to_string(),
                    };
                    let (one, other) = (side(ql), side(qr));
                    let alike = one == other;
                    let [l, r] = match (ql, qr) {
                        (Some(l), Some(r)) => told_apart(scope, [l, r], one, other),
                        _ => [one, other],
                    };
                    // (they were alike, and are not: the fuller prints were taken)
                    let full = alike && l != r;
                    let quoted = [ql, qr].map(|q| match q {
                        Some(q) => quoted_part(scope, q, full),
                        None => crate::message::words(NOT_SHOWN),
                    });
                    printed_all();
                    if let Some((shown, context)) = shown.zip(context) {
                        // (The variables that the two sides show and no text can write are noted as [`Elab::shown`] notes them. Which of them a nested action gave is not
                        // known here.)
                        let made_for = |l: Lvl| {
                            let function = (in_hand.iter()).find(|f| f.0 == l && defined(l.0));
                            (function.map(|f| MadeFor::AFunction(f.1))).or(c.made_for(l))
                        };
                        for part in &quoted {
                            (shown.not_in_scope).extend(context.not_in_scope_in(
                                part,
                                &made_for,
                                &|l| c.blank_that_binds(self.seen.terms(), l),
                            ));
                        }
                        let hypotheses: Vec<String> = (c.unnamed_hypotheses().into_iter())
                            .map(|l| context.names[l as usize].clone())
                            .collect();
                        shown.unnamed_hyps.extend(hypotheses.into());
                    }
                    (CK::Value, l, r, Some(quoted))
                }
                unify::Problem::Level { lhs, rhs } => {
                    if let Some(shown) = shown {
                        shown.note_level(&self.metas, lhs);
                        shown.note_level(&self.metas, rhs);
                    }
                    (CK::Level, shown_level(lhs), shown_level(rhs), None)
                }
                unify::Problem::Sort { meta, level, .. } => {
                    // (`meta` itself is solved, and a failed universe obligation's reason always
                    // says whose it is: only the level is noted)
                    if let Some(shown) = shown {
                        shown.note_level(&self.metas, level);
                    }
                    let l = shown_level(level);
                    let universe = if l.contains(' ') {
                        format!("Type ({l})")
                    } else {
                        format!("Type {l}")
                    };
                    (CK::Universe, self.metas.shown(*meta), universe, None)
                }
            }
        };
        // The written `_` whose decided values `v` shows, for a late refusal's legend: a second,
        // counted read-back that keeps only those as metavariables, as `Elab::shown` makes for the
        // other refusals (s5 §5.10). Nothing to do while no `_` has been decided.
        let decided_in =
            |st: &mut Reader<'_, '_>, c: &unify::Constraint, v: Val, shown: &mut ShownMetas| {
                let kept = self.metas.decided_placeholders();
                for (_, m) in self.decided_as_told.iter().filter(|it| it.0 == c.site) {
                    if !shown.decided.contains(m) {
                        shown.decided.push(*m);
                    }
                }
                if !kept.is_empty()
                    && let Some(through) = read_back_to_show_in(&c.cx, st, None, v, kept)
                {
                    (self.metas).decided_placeholders_in(
                        self.seen.terms(),
                        through,
                        &mut shown.decided,
                    );
                }
            };
        // (types zonked: a metavariable split or pruned from another is typed at its siblings,
        // which may be solved by now)
        let metas = &self.metas;
        let ts = self.seen.terms();
        let of_holes = self.of_holes_as_told.clone();
        // `t`, a type or a term closed by Πs over the telescope of `e`, under that telescope: its leading Π binders are peeled (one per
        // spine entry), and the rest is printed by their names
        let under_the_telescope = |st: &mut Reader<'_, '_>, e: &meta::MetaEntry, t: TmId| {
            let ((t, unwritable, beside, written_there), (arity, leading), at) =
                as_it_is_shown(e, t);
            let (mut names, mut records) = (Vec::<Name>::new(), Vec::new());
            let mut body = t;
            while (names.len() as u32) < arity {
                match ts.get(body) {
                    Tm::Pi(n, domain, cod) => {
                        names.push(n);
                        records.push(antt_text::copy::record_head(ts, domain));
                        body = cod;
                    }
                    _ => break,
                }
            }
            if names.len() as u32 == arity {
                // (With what the text at the blank writes put for what it cannot write: matches §20.7a. No telescope holds a function in hand, so those stand after it. One
                // that a name of the place hides is shown by another name, and told of as out of scope.)
                let (mut telescopes, mut unwritable) = (vec![None; names.len()], unwritable);
                let (mut over, mut beside, mut written_there) = (at.clone(), beside, written_there);
                if let Some(made) = e.made_at.as_deref()
                    && let Some(place) = &made.written
                {
                    // (each once: a function whose clauses were read twice is listed twice)
                    let mut met: Set<Lvl> = Set::default();
                    let functions: Vec<_> = (in_hand.iter())
                        .filter(|f| is_a_variable_of(f, st, &place.context) && met.insert(f.0))
                        .collect();
                    let levels: Vec<u32> = (at.iter().copied())
                        .chain(functions.iter().map(|f| f.0.0))
                        .collect();
                    let mut named = Vec::new();
                    derived::free_levels(ts, body, arity, &mut |l| {
                        named.extend(levels.get(l as usize))
                    });
                    let shown = functions.iter().copied();
                    let written = place.asking(of, st, shown, |at, st| {
                        let asked = WrittenHere::default();
                        match asked.may_stand_in(at, st, &named) {
                            true => asked.all(at, st),
                            false => WrittenNow::default(),
                        }
                    });
                    let written = written.over_the_variables(ts, &levels);
                    let uncounted = &mut termmap::Uncounted::in_a_task(self.seen.stack());
                    let more = functions.len() as u32;
                    let plain = termmap::shift_a_graph(ts, uncounted, body, more);
                    let put = written.put((ts, self.seen.stack()), levels.len() as u32, plain);
                    if put != plain {
                        body = put;
                        let mut taken: Vec<Name> = names.clone();
                        taken.extend(beside.iter().map(|name| ts.name(name)));
                        let variables: Vec<unify::Variable> = (functions.iter())
                            .map(|f| match taken.contains(&f.1) {
                                true => unify::Variable::Unwritable(f.1),
                                false => unify::Variable::Written(f.1),
                            })
                            .collect();
                        let shown = unify::named_as_the_text_does(
                            ts,
                            &variables,
                            &taken,
                            &kept,
                            &|_, _| false,
                        );
                        let hidden = (shown.iter().zip(&functions)).filter(|(as_, f)| **as_ != f.1);
                        unwritable.extend(hidden.map(|(shown_as, _)| *shown_as));
                        names.extend(shown);
                        telescopes.extend(functions.iter().map(|f| f.3.clone()));
                        over = levels;
                    }
                }
                // (a telescope holds no `let`, so the `let`s that `body` names stand after it)
                let last = last_place.borrow();
                if let Some((of, Some((.., writable)))) = &*last
                    && std::ptr::eq(*of, metas.root_of(e))
                    && over.len() == names.len()
                    && let Some((named, lets)) = self.by_the_lets_at_a_blank(
                        (e, &by_name.borrow()),
                        writable,
                        (&over, &written_there),
                        body,
                    )
                {
                    body = named;
                    beside.retain(|name| !lets.iter().any(|it| ts.name_str(*it) == *name));
                    written_there.resize(names.len(), false);
                    written_there.resize(names.len() + lets.len(), true);
                    names.extend(lets);
                }
                let scope = (
                    &names[..],
                    &records[..],
                    &telescopes[..],
                    &written_there[..],
                );
                let (text, shown) = obligation(scope, &beside, (0, leading), body);
                let sections_places: Vec<Name> = (e.made_at.as_deref().into_iter())
                    .flat_map(|made| at.iter().map(move |at| made.reach.made_for(Lvl(*at))))
                    .zip(&names)
                    .filter_map(|(made, name)| {
                        matches!(made, Some(MadeFor::ASection)).then_some(*name)
                    })
                    .collect();
                let among =
                    |names: &[Name], name: &str| names.iter().any(|it| *ts.name_str(*it) == *name);
                // (as a goal's line says "(not in scope)")
                let (places, others): (Vec<_>, Vec<_>) = (shown.into_iter())
                    .filter(|name| among(&unwritable, name))
                    .partition(|name| among(&sections_places, name));
                let note = crate::report::out_of_scope_at_a_blank(&others, &places);
                (text, note)
            } else {
                (obligation((&[], &[], &[], &[]), &beside, (0, 0), t).0, None)
            }
        };
        let covered_by = |e: &meta::MetaEntry| {
            let place = e.made_at.as_deref()?.written.as_ref()?;
            place.written.defined.borrow().0
        };
        let mut told: Set<_> = Set::default();
        // (a text that is read more than once has a blank for each reading, and some needed no guess)
        let sites: Set<(Span, String)> = (guessed.iter())
            .map(|&m| &metas.root_of(metas.entry(m)).origin)
            .map(|origin| (origin.site(), origin.describe()))
            .collect();
        let places: Set<Span> = (guessed.iter())
            .map(|&m| metas.root_of(metas.entry(m)).origin.site())
            .collect();
        let of_a_guess = |origin: &meta::Origin| {
            places.contains(&origin.site()) && sites.contains(&(origin.site(), origin.describe()))
        };
        let read_again = (0..metas.len() as u32)
            .take_while(|_| !sites.is_empty())
            .map(antt_terms::syntax::MetaId)
            .filter(|&m| of_a_guess(&metas.entry(m).origin));
        for mut m in (guessed.into_iter().chain(read_again)).filter(|&m| metas.is_solved(m)) {
            // (the text can write a blank only whole)
            while let meta::Origin::Projected { from, .. }
            | meta::Origin::Pruned { from, .. }
            | meta::Origin::Refined { from, .. } = metas.entry(m).origin
            {
                m = from;
            }
            // (what stands for a written term is no blank)
            if !told.insert(m) || matches!(metas.entry(m).origin, meta::Origin::Guarded { .. }) {
                continue;
            }
            // (the solution's body in the place of the type's)
            let e = metas.entry(m);
            let (mut binders, mut ty) = (Vec::new(), metas.zonk_to_show(ts, st, e.ty_tm()));
            let mut body = metas.zonk_to_show(ts, st, ts.add(Tm::Meta(m)));
            let mut lambdas = Vec::new();
            while (binders.len() as u32) < e.arity
                && let Tm::Pi(x, domain, rest) = ts.get(ty)
                && let lambda @ (Tm::Lam(_, inside)
                | Tm::ILam(_, inside)
                | Tm::CLam(_, inside)
                | Tm::LamP(_, inside)) = ts.get(body)
            {
                binders.push((x, domain));
                lambdas.push(lambda);
                (ty, body) = (rest, inside);
            }
            if metas.first_undetermined_in(ts, body, true).is_some() {
                continue;
            }
            let mut writable = binders.len() as u32 == e.arity;
            if let Some(made) = e.made_at.as_deref() {
                derived::free_levels(ts, body, binders.len() as u32, &mut |l| {
                    let at = made.at.get(l as usize);
                    writable &= !at.is_some_and(|&at| made.reach.is_out_of_reach(Lvl(at)));
                });
            }
            let has_the_type = |st: &mut Reader<'_, '_>, whole: TmId| {
                let (root, line) = (
                    KCxt::empty(),
                    Vec::from_iter(self.body_symbols.borrow().iter().copied()),
                );
                let under = symbols(ts, &line).and_then(|line| {
                    let line = root.cof(st, line);
                    root.split(st, line)?.pop()
                });
                let root = under.map_or(root, |it| it.1);
                let term = (lambdas.iter().rev()).fold(whole, |t, lambda| {
                    ts.add(match *lambda {
                        Tm::ILam(x, _) => Tm::ILam(x, t),
                        Tm::CLam(x, _) => Tm::CLam(x, t),
                        Tm::LamP(phi, _) => Tm::LamP(phi, t),
                        Tm::Lam(x, _) => Tm::Lam(x, t),
                        _ => unreachable!("one of the four abstractions"),
                    })
                });
                let ty = metas.zonk_to_show(ts, st, e.ty_tm());
                let ty = root.eval(st, ty);
                root.check(st, term, ty).is_ok()
            };
            // (`record { f = t.f; … }` is told as `t`, if the kernel takes `t` at the blank's type)
            let same = &mut |st: &mut Reader<'_, '_>, a, b| termmap::alike_where_read(ts, st, a, b);
            if writable
                && let Some(whole) =
                    what_it_projects(ts, st, same, &mut |_, t| t, |_, _| true, body)
                && has_the_type(st, whole)
            {
                body = whole;
            }
            let closed = (binders.iter().rev()).fold(body, |t, &(x, a)| ts.add(Tm::Pi(x, a, t)));
            let told_as = |st: &mut Reader<'_, '_>| {
                let (text, unwritable) = under_the_telescope(st, e, closed);
                (unwritable.is_none()
                    && !text.glued.ends_with(antt_text::print::CUT_MARKER)
                    && !text.glued.contains(antt_text::show::NOT_REACHED)
                    && !crate::report::marks_in(&text.glued).folded
                    && crate::report::line_on_a_forms_constant(&text.glued).is_none())
                .then_some(text.glued)
            };
            for_a_note.set(true);
            let mut terms = Vec::new();
            for nearest_first in [true, false].into_iter().filter(|_| writable) {
                if let Some((names, typed)) = self.defined_at_a_blank(e, body, nearest_first)
                    && has_the_type(st, typed)
                {
                    by_name.replace(names);
                    terms.extend(told_as(st));
                    by_name.take();
                }
            }
            // (a case's own term serves that case alone, so there the names come first)
            let first = if covered_by(e).is_some() {
                terms.len()
            } else {
                0
            };
            terms.splice(first..first, writable.then(|| told_as(st)).flatten());
            for_a_note.set(false);
            metas.it_fits(m, terms);
        }
        let mut under_goals = Vec::new();
        let mut first_of_its_clause: Map<Span, Span> = Map::default();
        let mut out = metas.unsolved(
            st,
            (&of_holes, self.in_a_trial || !self.woken_failures.is_empty()),
            &mut under_goals,
            &self.level_names,
            &mut |st, e| {
                let t = metas.zonk_to_show(ts, st, e.ty_tm());
                let ((t, _, beside, written), binders, _) = as_it_is_shown(e, t);
                let branch = e.theory.clone();
                let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
                let t = unfold::HeldByLets::none(&branch).put(self, (0, t), is, cap);
                obligation((&[], &[], &[], &written), &beside, binders, t).0
            },
            &mut |st, e| {
                let t = metas.zonk_to_show(ts, st, e.ty_tm());
                let (shown, note) = under_the_telescope(st, e, t);
                let clause = covered_by(e);
                let site = e.origin.site();
                let first = |clause| *first_of_its_clause.entry(clause).or_insert(site) == site;
                let more = clause.is_some_and(first).then_some("this text is checked in each case that a name or `_` on the left covers, so one term must serve them all; or give a case a clause of its own");
                let both: Vec<&str> = note.as_deref().into_iter().chain(more).collect();
                (shown, (!both.is_empty()).then(|| both.join("; ")))
            },
            &mut |st, c, hole| {
                let stuck = match &c.state {
                    unify::ConstraintState::Blocked { reason, .. } => reason.stuck(),
                    // (never observed: only waiting constraints are described)
                    unify::ConstraintState::Failed => crate::report::Stuck::Deferred,
                };
                let (kind, lhs, rhs, as_shown) = sides(self, st, c, None);
                // (a stuck eliminator is shown as the call that it came from, unless the two sides then read alike)
                let text = |part| crate::message::antt_syntax::part(&part).into_owned();
                let as_shown = as_shown.map(|both| both.map(text));
                let [lhs, rhs] = as_shown.filter(|[l, r]| l != r).unwrap_or([lhs, rhs]);
                let mut at_the_hole = (self.binders_at_holes.iter()).filter(|it| Some(it.0) == hole);
                crate::report::ConstraintRef {
                    under_other_binders: at_the_hole.any(|it| !c.has_the_binders_of(&it.1)),
                    ..crate::report::ConstraintRef::new(kind, lhs, rhs, c.site, stuck)
                }
            },
            &|origin| self.head_to_write(origin),
            &|item| self.item_to_write(item),
        );
        let blanks = (out.iter_mut()).chain(under_goals.iter_mut().map(|(_, blank)| blank));
        let arguments = std::cell::LazyCell::new(|| self.names_that_are_arguments());
        for it in blanks.flat_map(|blank| &mut blank.decided_by) {
            let of_an_argument =
                || it.edit.starts_with(self.written_at(it.at)) && arguments.contains(&it.at);
            if it.edit != "▢" && (self.a_projection_follows(it.at) || of_an_argument()) {
                it.edit = format!("({})", it.edit);
            }
        }
        // the texts whose check waits for a hole stand with its goal (§5.2). (Set, not added to: a
        // task comes here once for a signature and again for the body)
        let waiting = self.metas.waiting_for_holes(self.terms());
        for g in &mut self.goals {
            let mut sites = waiting.get(&g.span).cloned().unwrap_or_default();
            sites.sort();
            sites.dedup();
            // (not the hole's own place)
            sites.retain(|s| !(g.span.start <= s.start && s.end <= g.span.end));
            g.waiting = (sites.iter())
                .map(|site| crate::report::Waiting::at(self.src, *site))
                .collect();
            // (likewise set: the blanks that belong to the hole; a hole that is reported once for each branch has them under the first)
            g.decides = Vec::new();
            under_goals.retain(|(hole, blank)| {
                let here = *hole == g.span;
                if here {
                    g.decides.push(blank.clone());
                }
                !here
            });
        }
        self.goals_changed_from(0);
        // (a hole of which no goal is reported: its blanks are the declaration's)
        out.extend(under_goals.into_iter().map(|(_, blank)| blank));
        // the comparisons that waited and then failed: each a located error, one for a place, in the order of the text (the unsolved list is
        // moot once the declaration is rejected)
        let mut failed = std::mem::take(&mut self.woken_failures);
        // Some failures are no last word on the text ([`ElabError::is_a_last_word_on_the_text`]), and the session goes by the first error. Where there is such
        // a one, the first in time is worded and told alone, as ever.
        let no_last_word = |&(id, _): &(meta::ConstraintId, unify::UnifyError)| {
            let c = self.metas.constraint(id);
            !ElabError::new(c.kind.clone(), c.site, String::new()).is_a_last_word_on_the_text()
        };
        if failed.iter().any(no_last_word) {
            failed.truncate(1);
        }
        let mut told: Vec<(ElabError, Option<Later>)> = Vec::new();
        let mut noted: Option<DecidingGuard> = None;
        for (id, e) in failed {
            let c = self.metas.constraint(id).clone();
            if told.iter().any(|(earlier, _)| earlier.span == c.site) {
                continue;
            }
            let mut pair_metas = ShownMetas::default();
            // (The message opens by saying where its two sides first differ as printed. These are the two sides that clause is made of, each as the part that the sentence shows it
            // by; none for a universe's pair, of which nothing is said.)
            use crate::matter::{Compared, SideIs};
            let mut in_front: Option<(Compared, [(SideIs, Part); 2])> = None;
            // (the two sides of a comparison of values as the message quotes them)
            let mut quoted = None;
            // (The binders that conversion went under on its way to the pair, if one of them stands in the pair. No text binds any of them where the refusal stands, so it says
            // that the pair stands beneath them.)
            let mut beneath: Vec<(String, bool)> = Vec::new();
            use crate::matter::clauses::SidesThatWaited;
            let sides_as_data = match sides(self, st, &c, Some(&mut pair_metas)) {
                (CK::Universe, m, _, _) => {
                    let unify::Problem::Sort { level, .. } = &c.problem else {
                        unreachable!("`sides` says so of no other problem")
                    };
                    SidesThatWaited::Universe {
                        of: crate::matter::MetaName::shown_as(m),
                        level: crate::matter::ShownLevel::as_printed(shown_level(level)),
                    }
                }
                (kind, lhs, rhs, parts) => {
                    // (two levels are no terms: each goes as its text)
                    let [l, r] =
                        (parts.clone()).unwrap_or_else(|| [lhs.clone().into(), rhs.clone().into()]);
                    in_front = Some((Compared::Sides, [(SideIs::Left, l), (SideIs::Right, r)]));
                    if let (Some(_), [(l, _), (r, _)]) = (&parts, &pair_metas.printed[..]) {
                        let terms = self.seen.terms();
                        let defined = |l: u32| {
                            (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx))
                        };
                        let names = c.names(st, terms, &defined, &kept);
                        let own = c.conversions_own(st);
                        let stands = |ix: u32| {
                            ([*l, *r].into_iter()).any(|t| antt_text::print::occurs(terms, t, ix))
                        };
                        if own.iter().any(|(ix, _)| stands(*ix)) {
                            let written = |ix: u32| {
                                let name = terms.name_str(names[names.len() - 1 - ix as usize]);
                                crate::names::written(&name).into_owned()
                            };
                            beneath =
                                (own.iter().map(|(ix, dimension)| (written(*ix), *dimension)))
                                    .collect();
                        }
                    }
                    let level = |l: &str| crate::matter::ShownLevel::as_printed(l.to_string());
                    let as_data = match &parts {
                        Some([l, r]) => SidesThatWaited::Values {
                            left: crate::matter::ShownTerm::of(l),
                            right: crate::matter::ShownTerm::of(r),
                        },
                        // (`sides` gives the two as parts whenever they are values and it is asked what they show)
                        None => SidesThatWaited::Levels {
                            left: level(&lhs),
                            right: level(&rhs),
                        },
                    };
                    if kind != CK::Level {
                        quoted = Some([lhs, rhs]);
                    }
                    as_data
                }
            };
            // with the reason recorded when the retried comparison failed, if it still speaks to
            // something the reader can see; then what each unsolved `?N` shown stands for that the
            // reason has not named
            // (as a clause: it is taken apart here, and what is said of the definitions shown is added below)
            // (a variable by the name that the pair shows it under)
            let mut e = e;
            if let (
                unify::UnifyError::Scope {
                    variable: (name, level),
                    ..
                },
                Some((_, by)),
            ) = (&mut e, pair_metas.printed.first())
                && let Some(shown) = by.names.get(*level as usize)
            {
                name.clone_from(shown);
            }
            let why = self.the_solvers_reason(&e);
            let named: Vec<String> = why.names().map(str::to_owned).collect();
            let no_reason = why.is_empty();
            let (the_solvers, mut places) = why.into_reason();
            // (a boundary obligation is told in its maker's words below, without the pair)
            if c.about.is_some() && matches!(c.problem, unify::Problem::Value { .. }) {
                beneath.clear();
            }
            let beneath_as_data = |binders: &[(String, bool)]| {
                use crate::matter::clauses::{Beneath, UnwrittenBinder};
                (!binders.is_empty()).then(|| {
                    let one = |(name, dimension): &(String, bool)| UnwrittenBinder {
                        name: self.named_so(name, None),
                        dimension: *dimension,
                    };
                    Box::new(Beneath(binders.iter().map(one).collect()))
                })
            };
            let pair_as_data = Box::new(crate::matter::clauses::PairThatWaited {
                beneath: beneath_as_data(&beneath),
                sides: sides_as_data,
            });
            // (called for the related place that it adds to `places`; the words are the finding's)
            error::beneath_unwritten(&beneath, &mut places);
            // (the decided `_` behind the pair's two sides, for the wordings that print `pair`:
            // looked for only when the solver gave no reason: with a reason the clause is written
            // without them, so that no read-back is added)
            let pair_decided = |st: &mut Reader<'_, '_>, pair_metas: &mut ShownMetas| {
                if let (true, unify::Problem::Value { lhs, rhs, .. }) = (no_reason, &c.problem) {
                    decided_in(st, &c, *lhs, pair_metas);
                    decided_in(st, &c, *rhs, pair_metas);
                }
            };
            // (what each metavariable shown stands for, except those the reason has named: their
            // places are already in `places`)
            let whose = |shown: &ShownMetas, places: &mut Vec<error::Related>| {
                let named: Vec<&str> = named.iter().map(String::as_str).collect();
                let (closing, more) = self.whose(&self.not_named(&named, shown)).into_reason();
                places.extend(more);
                closing
            };
            // (the terms that the message shows, for what is said of their definitions below)
            let mut shown_terms: Vec<TmId> = Vec::new();
            // (the finding, once it is known what is said after the remark on the wait: it is made twice, below)
            type Found<'f> =
                Box<dyn Fn(Box<crate::matter::clauses::Waited>) -> crate::matter::Matter + 'f>;
            use crate::matter::boundary_mismatch::Finding as OfABoundary;
            use crate::matter::reason::Reason;
            let (shown_as_data, found): (Reason, Found<'_>) = if let Some(about) = &c.about
                && matches!(c.problem, unify::Problem::Value { .. })
            {
                // a boundary obligation, in its maker's words: the face and the two sides as the
                // maker had them, read back in the constraint's context (conversion's, at the
                // point it waited: the maker's extended by whatever binders conversion went under)
                // — only for a VALUE problem: a level or universe equation met under the boundary
                // is recorded against the empty context and keeps the generic wording below
                // (the sides under the face's theory, as the maker compared them — a binder INSIDE
                // a side may print primed against a binder conversion went under; a cofibration or
                // an interval under no assumption over the same interval variables, as the
                // maker's own message shows them — under the face's theory `k` would read `0`)
                let terms = self.seen.terms();
                let telescopes = telescopes_in(&in_hand, st, &c.cx);
                let defined =
                    |l: u32| (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx));
                let names = c.names(st, terms, &defined, &kept);
                let records = c.records(st, &self.metas, terms);
                let unwritable = unwritable_at(st, &c);
                let names: Scope<'_> = (&names, &records, &telescopes, &unwritable);
                // (each piece shown in the order its sentence has it, so that the message's ending
                // lists the metavariables in the order the reader meets them)
                let mut shown = ShownMetas::default();
                // (what is read back to be shown, for [`Self::holed_among_these`])
                let read_back = std::cell::RefCell::new(Vec::new());
                // (the two sides are terms, and are read back at their type)
                let sides_ty = Some(about.ty);
                let written = written_at(self, &c);
                let show_at = |st: &mut Reader<'_, '_>,
                               ty: Option<Option<Val>>,
                               v: Val,
                               shown: &mut ShownMetas| {
                    let read = match ty {
                        Some(ty) => read_back_to_show_in(&c.cx, st, ty, v, &[]),
                        None => Some(st.quote_cof(c.cx.q(), v)),
                    };
                    let Some(q) = read else {
                        return (NOT_SHOWN.to_string(), None);
                    };
                    self.note_reads(st);
                    let q = put(self, st, &written, q);
                    read_back.borrow_mut().push(q);
                    // (of a text the printer cut, only what is printed goes into the legend)
                    let mut here = ShownMetas::default();
                    here.note_as_recorded(&self.metas, self.seen.terms(), q);
                    let s = printed(names, q);
                    here.keep_printed(&self.metas.numbers(), &s, |p| {
                        self.metas.level_meta_legend(*p).name.to_string()
                    });
                    // (after the cut: a solution's open ones are named by the clause, not the text)
                    here.note_solutions(&self.metas);
                    shown.extend(here);
                    (s, Some(q))
                };
                // (a formula or a point of the interval: its text, and itself as a part of the message)
                let show = |st: &mut Reader<'_, '_>, v: Val, shown: &mut ShownMetas| {
                    let (text, term) = show_at(st, None, v, shown);
                    let part: Part = match term {
                        Some(term) => quoted_part(names, term, false),
                        None => crate::message::words(NOT_SHOWN),
                    };
                    (text, part)
                };
                let (face, face_part) = show(st, about.face, &mut shown);
                let (got, got_term) = show_at(st, Some(sides_ty), about.got, &mut shown);
                // (a face or an interval point reads back with no metavariable in it: only the two
                // sides are searched for decided `_`, and only when the solver gave no reason)
                if no_reason {
                    decided_in(st, &c, about.got, &mut shown);
                }
                // what stands between the two sides in the tube and face sentences
                let (between, between_part) = match &about.kind {
                    unify::AboutKind::Ext { .. } | unify::AboutKind::Sub => {
                        (String::new(), String::new().into())
                    }
                    unify::AboutKind::TubeCap { r, binder, .. } => {
                        // (The binder is named only where this print shows it by its own name. Where it shows `j'`, something else has the name, and the point alone is said.)
                        let named = binder.and_then(|(j, name)| {
                            let at = st.m.cof_eq(j, *r);
                            let said = show(st, at, &mut ShownMetas::default());
                            let own =
                                format!("{} = ", crate::names::written(&terms.name_str(name)));
                            said.0.starts_with(&own).then_some(said)
                        });
                        let point = show(st, *r, &mut shown);
                        named.unwrap_or(point)
                    }
                    unify::AboutKind::Overlap { earlier, .. } => show(st, *earlier, &mut shown),
                };
                let (want, want_term) = show_at(st, Some(sides_ty), about.want, &mut shown);
                if no_reason {
                    decided_in(st, &c, about.want, &mut shown);
                }
                (shown.not_in_scope).extend(pair_metas.not_in_scope.clone());
                let closing = whose(&shown, &mut places);
                shown_terms.clone_from(&read_back.borrow());
                // (read back once more only where neither was written out)
                let again = match [got_term, want_term] {
                    [None, None] => Some([about.got, about.want].map(|v| {
                        read_back_to_show_in(&c.cx, st, sides_ty, v, &[])
                            .map(|q| put(self, st, &written, q))
                    })),
                    both => (got == want).then_some(both),
                };
                let [got, want] = match again {
                    Some([Some(g), Some(w)]) => told_apart(names, [g, w], got, want),
                    _ => [got, want],
                };
                // (Neither could be written out at first, so that they read alike; and read back once more both could, since the first reading had forced what took the steps. Then the two
                // are shown, and the terms are those of the second reading. Where their prints are alike too, `told_apart` has left the words that stand for them.)
                let [got_term, want_term] = match again {
                    Some([Some(g), Some(w)]) if got != NOT_SHOWN => {
                        [got_term.or(Some(g)), want_term.or(Some(w))]
                    }
                    _ => [got_term, want_term],
                };
                // (the two as parts; they read alike, and do not now: the fuller prints were taken)
                let full = again.is_some() && got != want;
                let as_part = |term: Option<TmId>| match term {
                    Some(term) => quoted_part(names, term, full),
                    None => crate::message::words(NOT_SHOWN),
                };
                let (got_part, want_part) = (as_part(got_term), as_part(want_term));
                printed_all();
                in_front = Some((
                    Compared::Values,
                    [
                        (SideIs::Found, got_part.clone()),
                        (SideIs::Required, want_part.clone()),
                    ],
                ));
                // (the same as data; no induction hypothesis is told of where a comparison waited)
                use crate::matter::ShownTerm;
                let unnamed = || crate::matter::clauses::UnnamedHypotheses(Vec::new());
                let (face_shown, got_shown, want_shown) = (
                    ShownTerm::of(&face_part),
                    ShownTerm::of(&got_part),
                    ShownTerm::of(&want_part),
                );
                let reason = the_solvers.clone();
                match &about.kind {
                    unify::AboutKind::Ext { what } => {
                        let binders: Vec<(String, bool)> = (about.unwritten.iter())
                            .map(|v| {
                                let name = show(st, *v, &mut shown).0;
                                (name, kind_of(st, *v) == LevelKind::Dim)
                            })
                            .collect();
                        let beneath = beneath_as_data(&binders);
                        let what_meets_it = Box::new(what_meets_a_boundary(what));
                        let found: Found<'_> = Box::new(move |waited| {
                            OfABoundary::DiffersFromTheBoundaryOfItsExtensionType {
                                beneath: beneath.clone(),
                                face: face_shown.clone(),
                                what: what_meets_it.clone(),
                                got: got_shown.clone(),
                                want: want_shown.clone(),
                                unnamed: unnamed(),
                                reason: reason.clone(),
                                waited: Some(waited),
                            }
                            .into()
                        });
                        // (called for the related place that it adds to `places`; the words are the finding's)
                        error::beneath_unwritten(&binders, &mut places);
                        (closing, found)
                    }
                    unify::AboutKind::Sub => {
                        let found: Found<'_> = Box::new(move |waited| {
                            OfABoundary::DiffersFromTheFacesOfItsSubtype {
                                face: face_shown.clone(),
                                got: got_shown.clone(),
                                want: want_shown.clone(),
                                unnamed: unnamed(),
                                reason: reason.clone(),
                                waited: Some(waited),
                            }
                            .into()
                        });
                        (closing, found)
                    }
                    unify::AboutKind::TubeCap { former, .. } => {
                        let (of, start) = (
                            cubical::former_as_data(*former),
                            ShownTerm::of(&between_part),
                        );
                        let found: Found<'_> = Box::new(move |waited| {
                            OfABoundary::TubeDoesNotStartAtTheCap {
                                former: of.clone(),
                                face: face_shown.clone(),
                                got: got_shown.clone(),
                                start: start.clone(),
                                want: want_shown.clone(),
                                unnamed: unnamed(),
                                reason: reason.clone(),
                                waited: Some(waited),
                            }
                            .into()
                        });
                        (closing, found)
                    }
                    unify::AboutKind::Overlap { former, .. } => {
                        // (the context it was compared in is gone. An equation that it decided prints
                        // with one text on both sides: `0 = 0`, `1 = 1`, `i = i`. A cofibration variable
                        // or a disjunction that it gave is still shown)
                        let unless_given = |f: &str, part: Part| -> Option<Part> {
                            let holds = |c: &str| c.split_once(" = ").is_some_and(|(l, r)| l == r);
                            (!f.split(" ∧ ").all(holds)).then_some(part)
                        };
                        let face = unless_given(&face, face_part);
                        let earlier = unless_given(&between, between_part);
                        let face_shown = face.as_ref().map(ShownTerm::of);
                        let of = cubical::former_as_data(*former);
                        let found: Found<'_> = match (former, earlier.as_ref().map(ShownTerm::of)) {
                            (unify::Former::Partial, Some(earlier)) => Box::new(move |waited| {
                                OfABoundary::TextDiffersBetweenAlternatives {
                                    face: face_shown.clone(),
                                    earlier: earlier.clone(),
                                    got: got_shown.clone(),
                                    want: want_shown.clone(),
                                    unnamed: unnamed(),
                                    reason: reason.clone(),
                                    waited: Some(waited),
                                }
                                .into()
                            }),
                            (_, earlier) => Box::new(move |waited| {
                                OfABoundary::PartsDisagree {
                                    former: of.clone(),
                                    face: face_shown.clone(),
                                    earlier: earlier.clone(),
                                    got: got_shown.clone(),
                                    want: want_shown.clone(),
                                    unnamed: unnamed(),
                                    reason: reason.clone(),
                                    waited: Some(waited),
                                }
                                .into()
                            }),
                        };
                        (closing, found)
                    }
                }
            } else if c.kind == ElabErrorKind::BoundaryMismatch {
                // (a boundary obligation whose maker gave no description)
                pair_decided(st, &mut pair_metas);
                let (pair, reason) = (pair_as_data, the_solvers.clone());
                let found: Found<'_> = Box::new(move |waited| {
                    OfABoundary::BoundaryConditionFailedAfterWaiting {
                        pair: pair.clone(),
                        reason: reason.clone(),
                        waited,
                    }
                    .into()
                });
                (whose(&pair_metas, &mut places), found)
            } else {
                pair_decided(st, &mut pair_metas);
                let (pair, reason) = (pair_as_data, the_solvers.clone());
                let found: Found<'_> = Box::new(move |waited| {
                    crate::matter::type_mismatch::Finding::ComparisonFailedAfterWaiting {
                        pair: pair.clone(),
                        reason: reason.clone(),
                        waited,
                    }
                    .into()
                });
                (whose(&pair_metas, &mut places), found)
            };
            if c.about.is_none() {
                shown_terms.extend(pair_metas.printed.iter().map(|(t, _)| *t));
            }
            // What the two sides compute to, and what stands between them, is asked after the task as for a comparison that failed at
            // once. Only where the message quotes the pair, and where the comparison was made in this context's own branch: the
            // constraint keeps its branch, not the faces as terms, so a later task could not assume what was assumed since.
            let later = match (quoted, &c.about, &c.problem) {
                (Some(quoted), None, unify::Problem::Value { lhs, rhs, .. })
                    if c.cx.assumes_as(&cx.k) =>
                {
                    let n = c.cx.lvl().0;
                    let kinds = (0..n)
                        .map(|l| kind_of(st, c.cx.value(st, n - 1 - l)))
                        .collect();
                    Some(Later {
                        deeper: (kinds, c.forms(self)),
                        quoted,
                        printed: std::mem::take(&mut pair_metas.printed),
                        values: [*lhs, *rhs],
                        guest: c.guest(),
                    })
                }
                _ => None,
            };
            // (with the notes on definitions that have holes or do not unfold here, of the terms that the message shows alone: they cost no step, so they are part of what is kept below)
            let noting = |stuck_on: &[DefId]| {
                let mut holed = self.holed_among_these(None, &shown_terms, stuck_on);
                if let (None, unify::Problem::Value { .. }) = (&c.about, &c.problem) {
                    holed = holed.then(self.shut_here((cx, c.cx.theory()), &shown_terms, false));
                }
                let waited = Box::new(crate::matter::clauses::Waited {
                    shown: shown_as_data.clone(),
                    holed: holed.into_reason().0,
                });
                let mut noted = ElabError::of(c.site, found(waited));
                // (the kind under which the comparison was made, which need not be the finding's own: [`ElabError::reclassed`])
                noted.kind = c.kind.clone();
                let noted = match &in_front {
                    Some((compared, [one, other])) => noted.beginning_with_where_they_differ(
                        compared.clone(),
                        [(one.0.clone(), &one.1), (other.0.clone(), &other.1)],
                    ),
                    None => noted,
                };
                let mut noted = noted.with_related(places.clone());
                self.say_so_by(&c.forms(self), None, &mut noted);
                noted
            };
            told.push((noting(&[]), later));
            // (a limit that is met while the others are worded leaves the first as the declaration's refusal)
            if noted.is_none() {
                noted = Some(self.deciding(|| {
                    let first = told[0].0.clone();
                    Deciding::Finished(Box::new(first))
                }));
            }
            // What the two sides are stuck on is sought in a second run of the task, as in [`Self::noting_what_has_holes`]. What is compared once more is the constraint's own
            // two sides, where conversion had stopped to wait. A constraint keeps no `Cx`, so a variable that hides the name is not seen.
            if let unify::Problem::Value { ty, lhs, rhs } = &c.problem
                && self.seen.something_stands_by_its_signature()
                && self.seeks
            {
                let stuck_on = self.assumed_where_they_differ(c.cx.lvl(), st, *ty, [*lhs, *rhs]);
                told.last_mut().expect("pushed above").0 = noting(&stuck_on);
            }
            // (Sides that get no job, as under a face or a bound dimension, ask for what their values are stuck on. That is sought in the second run too, if they show a definition.)
            let mut a_definition = false;
            (self.terms()).for_each_reachable(&shown_terms, |_, node| {
                a_definition |= matches!(node, Tm::Def(..));
            });
            if let (unify::Problem::Value { lhs, rhs, .. }, Some((failure, None)), true) =
                (&c.problem, told.last_mut(), a_definition)
                && self.seeks
            {
                let stuck = [*lhs, *rhs].map(|v| self.stuck_at(c.cx.theory(), st, v));
                let mut stuck = Vec::from_iter(stuck.into_iter().flatten());
                stuck.dedup();
                // (a native operation, which no line can name, only if there is nothing else)
                let native = |d: &DefId| self.metas.natives().ops.contains(d);
                if !stuck.iter().all(native) {
                    stuck.retain(|d| !native(d));
                }
                let named = stuck.iter().filter_map(|d| self.def_read(*d));
                let mut named = Vec::from_iter(named.map(|it| it.name.to_string()));
                // (else what the hint advises, as for sides that get a job; or what it would, had the text mentioned all that is shown)
                if stuck.iter().all(native) {
                    let hinted = failure.message.advised_to_unfold();
                    let hinted = Vec::from_iter(hinted.into_iter().map(str::to_string));
                    let shown = || {
                        let shut = self.shut_in_terms(c.cx.theory(), &shown_terms, |_| true);
                        let may = self.shut_among(cx, &shut).1.into_iter();
                        Vec::from_iter(may.filter_map(|d| Some(self.def_read(d)?.name.to_string())))
                    };
                    let few = |it: &Vec<String>| (1..=TRIED_AT_MOST).contains(&it.len());
                    let more = Some(hinted)
                        .filter(few)
                        .or_else(|| Some(shown()).filter(few));
                    named = more.unwrap_or(named);
                }
                let asked = |definition| error::Related::Abstract { definition };
                failure.related.extend(named.into_iter().map(asked));
            }
        }
        drop(noted);
        told.sort_by_key(|(failure, _)| failure.span.start);
        let mut told = told.into_iter();
        if let Some((first, later)) = told.next() {
            // (of the failures, the first alone gets jobs)
            if let Some(later) = later {
                let [l, r] = &later.quoted;
                let there = later.guest.and_then(|it| guests.get(&it));
                let there = there.and_then(|it| opened_in(&of_the_group, it.0));
                let here = self.amb.opened_in_a_guest.clone();
                self.amb.opened_in_a_guest = there.or(here.clone());
                self.compute_sides_later_over(
                    cx,
                    Some(later.deeper),
                    st,
                    first.span,
                    crate::matter::Compared::Sides.words(),
                    [
                        (crate::matter::SideIs::Left.words(), l.as_str()),
                        (crate::matter::SideIs::Right.words(), r.as_str()),
                    ],
                    &later.printed,
                    later.values,
                );
                self.amb.opened_in_a_guest = here;
                self.the_sides_are(
                    crate::matter::Compared::Sides,
                    [crate::matter::SideIs::Left, crate::matter::SideIs::Right],
                );
            }
            return Err(first.and_also(told.map(|(failure, _)| failure)));
        }
        Ok(out)
    }

    /// The names at the place of the blank `e` that a match has defined (a case's value is one such), each with its level and its value; and `t`, a term over the telescope of `e`, with the name's type ascribed to each
    /// such value: a name may be written for it if that term has the blank's type. Of two names of one value the first counts; `nearest_first` says which end of the list comes first.
    /// `None`: `t` holds no such value.
    fn defined_at_a_blank(
        &self,
        e: &meta::MetaEntry,
        t: TmId,
        nearest_first: bool,
    ) -> Option<(Vec<(u32, TmId)>, TmId)> {
        let (made, ts) = (e.made_at.as_deref()?, self.terms());
        let (_, mut defined) = made.written.as_ref()?.written.defined.borrow().clone();
        if nearest_first {
            defined.reverse();
        }
        let writable = (!defined.is_empty()).then(|| made.reach.writable_in(ts, made.depth))?;
        let (mut names, mut typed) = (Vec::new(), WrittenNow::over(e.arity));
        for (Lvl(name), [ty, value]) in defined {
            let mut one = WrittenNow::over(name);
            one.note(ts, [value, ts.add(Tm::The(ty, value))], 0, false);
            let there = one.over_the_variables(ts, &made.at).pairs;
            if !there.is_empty()
                && matches!(writable.get(name as usize), Some(Some(_)))
                && !made.reach.is_out_of_reach(Lvl(name))
            {
                typed.pairs.extend(there);
                names.push((name, value));
            }
        }
        let typed = typed.put((ts, self.seen.stack()), e.arity, t);
        (typed != t).then_some((names, typed))
    }

    /// `t`, a term over the variables at `levels` of the place of the blank `e`, as the text there writes it: a part of a variable that has no name by the name that a pattern gives it, and the
    /// constant of an `unfold … in` as [`unfold::HeldByLets`] says. It stands over those variables and then the `let`s that it names, whose names come with it. `written`: which of the variables the text
    /// writes. `writable`: of the place. `defined`: names to write for their values ([`Self::defined_at_a_blank`]). `None`: `t` stays as it is.
    fn by_the_lets_at_a_blank(
        &self,
        (e, defined): (&meta::MetaEntry, &[(u32, TmId)]),
        writable: &Rc<[meta::Writable]>,
        (levels, written): (&[u32], &[bool]),
        t: TmId,
    ) -> Option<(TmId, Vec<Name>)> {
        let (made, ts, stack) = (e.made_at.as_deref()?, self.terms(), self.seen.stack());
        let (depth, over) = (made.depth, levels.len() as u32);
        let (mut known, mut unwritten, mut a_form) = (true, false, false);
        derived::free_levels(ts, t, over, &mut |l| {
            known &= levels[l as usize] < depth;
            unwritten |= written.get(l as usize) != Some(&true);
        });
        ts.for_each_reachable(&[t], |_, node| {
            a_form = a_form || matches!(node, Tm::Def(d, _) if self.a_forms_type(d).is_some());
        });
        (known && (unwritten || a_form || !defined.is_empty())).then_some(())?;
        let variable = |over: u32, level: u32, under: u32| {
            ts.add(Tm::Var(antt_terms::syntax::Ix(over + under - 1 - level)))
        };
        let moved = |t: TmId, [from, to]: [u32; 2], level: &dyn Fn(u32) -> u32| {
            let uncounted = &mut termmap::Uncounted::in_a_task(stack);
            termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, under, i| {
                let free = i.0.checked_sub(under)?;
                Some(variable(to, level(from - 1 - free), under))
            })
        };
        let (mut parts, unwritable) = (WrittenNow::over(depth), |l: usize| writable[l].is_none());
        for &(l, value) in defined {
            let both = [
                crate::elab::termmap::shifted(ts, value, 0, depth - l),
                variable(depth, l, 0),
            ];
            parts.note(ts, both, 0, false);
        }
        let definitions = unwritten.then(|| made.reach.definitions(depth));
        for (l, part) in (0..depth).zip(definitions.unwrap_or_default()).rev() {
            if let Some(part) = part.filter(|_| !unwritable(l as usize))
                && antt_text::copy::as_a_part(ts, (part, l as usize), unwritable).is_some()
            {
                let both = [
                    crate::elab::termmap::shifted(ts, part, 0, depth - l),
                    variable(depth, l, 0),
                ];
                parts.note(ts, both, 0, false);
            }
        }
        let there = (a_form || !parts.pairs.is_empty())
            .then(|| moved(t, [over, depth], &|l| levels[l as usize]))?;
        let branch = e.theory.clone();
        let mut named = parts.put((ts, stack), depth, there);
        if a_form {
            let forms = unfold::HeldByLets::among(self, &made.reach, &|| writable.clone(), &branch);
            let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
            named = forms.put(self, (depth, named), is, cap);
        }
        let mut all = levels.to_vec();
        derived::free_levels(ts, named, depth, &mut |l| {
            if !all.contains(&l) {
                all.push(l);
            }
        });
        let name = |l: &u32| Some(writable[*l as usize]?.0);
        let lets = (all[levels.len()..].iter().map(name)).collect::<Option<_>>()?;
        let back = |l| (all.iter().position(|it| *it == l)).expect("listed above") as u32;
        (named != there).then(|| (moved(named, [depth, all.len() as u32], &back), lets))
    }

    /// A term printed with the names in scope in `cx` and the declaration's level names (and
    /// its level metavariables' — `?ℓk`).
    pub fn show_tm(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> Part {
        let t = self.as_shown_in(cx, st, t);
        // by the names a goal here would use (the binders the body can write as written, the
        // rest primed around them); inside the elaboration task (we hold its store): a term read
        // back from a deep value prints under the task's stack budget, caught with the task
        cx.show_term(st, self, t)
    }

    /// [`Elab::show_tm`], with the variables that the print shows and the source cannot name, and with what a later task needs of the print.
    fn shown_tm(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        t: TmId,
    ) -> (Part, Few<NotInScope>, Printed) {
        let t = self.as_shown_in(cx, st, t);
        let (mut texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
        let (text, _) = texts.pop().expect("a text for the term");
        let unnamed = names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
            cx.blank_that_binds(self.terms(), l)
        });
        let quoted = text.print().into_text();
        let print = Printed {
            quoted,
            term: t,
            names,
            told_computed: false,
            a_part: None,
        };
        (text, unnamed, print)
    }

    /// [`Elab::show_tm`], with each node of `t` that `texts` lists shown as the text beside it (`antt_text::copy::Copier::showing_as_written`). Such a
    /// node must be a closed leaf that the caller added for that place alone: the passes that make a term fit to show hand such a leaf back as it is.
    /// The texts are counted all the same: `None` if the copy does not hold one for each listed node of `t`, or if `t` is too large to count them. With none listed, a large `t` is cut at [`crate::report::TERM_CAP`].
    /// `of`: the type that `t` is to be checked against, if it is. No step is counted, so an answer of the display may have chosen `t`: solutions are filled in within a bound,
    /// and what the text writes is shown as far as `asked` has read it ([`Elab::what_the_text_writes`]).
    pub fn show_tm_with_texts(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (t, asked): (TmId, &WrittenHere),
        of: Option<&Val>,
        texts: antt_text::copy::Texts,
    ) -> Option<Part> {
        let ready = (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        let ready = cx.put_as_far_as_read(self, st, asked, ready);
        let none = texts.is_empty();
        // (as a tree it may be of any size)
        let small = |t| termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize).is_some();
        if !(small(t) && small(ready)) {
            let cap = Some(crate::report::TERM_CAP);
            let begun = || cx.show_term_with_texts(st, self, (ready, of), texts, cap);
            return none.then(begun).map(|it| it.as_a_beginning().into());
        }
        // (the places of `t`, as a tree, at which a listed node stands)
        let (mut places, mut todo) = (0, Vec::from_iter((!none).then_some(t)));
        while let Some(node) = todo.pop() {
            match texts.iter().any(|(at, _)| *at == node) {
                true => places += 1,
                false => self.terms().each_child(node, &mut |part| todo.push(part)),
            }
        }
        let term = cx.show_term_with_texts(st, self, (ready, of), texts, None);
        let written =
            |node: &&antt_text::show::Node| matches!(node, antt_text::show::Node::Written(_));
        // (the copier writes such nodes of its own too, `_` for one)
        (none || term.nodes().filter(written).count() == places).then(|| term.into())
    }

    /// What the text at `cx` writes for what it cannot name, such as a recursive call for its hypothesis, as far as a print of `t` needs it. It may read values back, which counts steps.
    pub fn what_the_text_writes(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> WrittenHere {
        let asked = WrittenHere::default();
        let t = (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        cx.asking(self, false, |at| {
            if !asked.put_as_built(at, st, (cx.k.lvl().0, t)).1 {
                asked.read(at, st);
            }
        });
        asked
    }

    /// [`Elab::show_tm`], with the unsolved metavariables and level metavariables the printed
    /// term shows, in its child order: read off the term as it is printed (solved metavariables
    /// are their solutions by then), which costs no step beyond `show_tm`'s own.
    pub fn show_tm_metas(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> (Part, ShownMetas) {
        let (t, written) = (self.as_shown(st, t), WrittenHere::default());
        let t = cx.put(self, st, &written, false, (cx.k.lvl().0, t));
        let mut found = ShownMetas::default();
        found.note(&self.metas, self.terms(), t);
        found.form = self.form_shown(cx, &written, t);
        (cx.show_term(st, self, t), found)
    }

    /// [`Self::as_shown`] of a term of `cx`, with what the text writes put for what it cannot write (matches §20.7a).
    fn as_shown_in(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let t = self.as_shown(st, t);
        cx.as_the_text_writes(self, st, t)
    }

    /// `t` as [`Elab::show_tm`] prints it: a term that the elaborator built keeps solved metavariables folded (`KCxt::quote`); shown, they are their solutions.
    pub(crate) fn as_shown(&self, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        let t = self.metas.zonk_to_show(self.terms(), st, t);
        match termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize) {
            Some(_) => t,
            None => the_first_nodes_of(self, t, SHOWN_STEPS as usize, true),
        }
    }
}

/// The beginning of `so_far`, a type as far as a grant of steps wrote it out ([`read_back_as_far_as_it_goes`]): its first [`BEGINNING_NODES`] nodes in the order of the print,
/// and what comes after them left out like what the steps did not reach (`antt_terms::quote::LEFT_OUT`, printed "…[not reached]", as in a goal's computed form).
/// Nothing is evaluated and no step is counted. (Cut down, since the term is as large as its grant, and a record with so long a text is printed otherwise
/// throughout: `LiveScope::print_prefixes`.) For the display alone: such a term is copied and printed. None of its metavariables is looked up, and it goes into no
/// record's terms and no job.
fn the_beginning_of(el: &Elab<'_>, so_far: TmId) -> TmId {
    the_first_nodes_of(el, so_far, BEGINNING_NODES, false)
}

/// `is_read`: it may be evaluated.
fn the_first_nodes_of(el: &Elab<'_>, so_far: TmId, most: usize, is_read: bool) -> TmId {
    let ts = el.terms();
    let left_out = ts.add(Tm::Meta(antt_terms::quote::LEFT_OUT));
    let mut met = 0;
    // (uncounted: the walk enters `most` nodes, and is turned back at the others that stand beside them)
    let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
    termmap::map_nodes(ts, uncounted, so_far, 0, false, &mut |_, _, node| {
        met += 1;
        // (a face and a point of the interval are read by their forms)
        let stays = matches!(
            ts.get(node),
            Tm::Var(_) | Tm::I0 | Tm::I1 | Tm::CofTop | Tm::CofBot | Tm::CofSym(_)
        ) || matches!(ts.get(node), Tm::CofEq(..) | Tm::CofAnd(..) | Tm::CofOr(..));
        (met > most && !(stays && is_read)).then_some(left_out)
    })
}

/// `v` read back to be SHOWN, with definitions folded and solutions read through (of the solved metavariables those in
/// `kept` stay folded), or `None` if that takes more than [`SHOWN_STEPS`] steps. Read-back walks a
/// shared part of a value once for each mention, so with no bound the words for a refusal, or for
/// a hole's goal, could cost any number of steps, and the declaration would be told the limit.
/// A term that was cut is dropped whole: what is done with a shown term
/// evaluates parts of it and looks every metavariable up, and what stands for a part that was left
/// out (`antt_terms::quote::LEFT_OUT`) has no entry.
pub(crate) fn read_back_to_show(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    v: Val,
    kept: &[antt_terms::syntax::MetaId],
) -> Option<TmId> {
    read_back_to_show_in(k, st, None, v, kept)
}

/// [`read_back_to_show`] of a term `v : ty`. Read-back is directed by the type, so that a variable that it binds under a λ has its
/// type, and a face fires on it. A type needs none of this: its binders state their domains. `lets` are shown by their names.
fn read_back_to_show_at(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    ty: Val,
    v: Val,
    lets: Option<&meta::NamedLets>,
) -> Option<TmId> {
    let lets = (lets, k.lvl().0);
    read_back_to_show_naming(k, st, (Some(ty), v), &[], lets, SHOWN_STEPS).ok()
}

/// [`read_back_as_far_as_it_goes`], but that the value of one of `lets` that stands below the context level `below` is written as that `let`'s variable.
fn read_back_to_show_naming(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    (ty, v): (Option<Val>, Val),
    kept: &[antt_terms::syntax::MetaId],
    (lets, below): (Option<&meta::NamedLets>, u32),
    steps: u64,
) -> Result<TmId, TmId> {
    // (each node is also tidied, copied and printed)
    let until = st.steps().saturating_add(steps * 3 / 7);
    let (ty, v) = (ty.map(|ty| k.here(st, ty)), k.here(st, v));
    let fit = |level| level < below;
    let lets = lets.map(|it| {
        Variables::OfLets(LetsHere {
            lets: it.by_node(),
            fit: &fit,
        })
    });
    let before = std::mem::replace(&mut st.has_a_share, true);
    let t = st.quote_folded(k.q().until(until), (ty, v), Some(kept), lets);
    st.has_a_share = before;
    if st.steps() <= until { Ok(t) } else { Err(t) }
}

/// The type `v` read back to be shown as the graph that it is in memory: a node of the store that is met again is written once. Read as a tree the term is to the letter
/// [`read_back_to_show`]'s ([`Reader::quote_to_the_letter`]). So the `steps` that it is granted are the graph's, and the tree can be of any size: of
/// a nest of ten calls whose implicit arguments hold one another there are 508 nodes, and 590,488 in the tree. It is for a caller all of whose walks
/// remember the nodes that they have met, or stop at a bound of their own. `names_through`: the definitions whose calls are read through, and
/// not written as calls. `lets` are shown by their names.
fn read_back_a_graph_to_show(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    v: Val,
    kept: &[antt_terms::syntax::MetaId],
    (names_through, lets): (Option<&dyn Fn(DefId) -> bool>, Option<LetsHere<'_>>),
    steps: u64,
) -> Option<TmId> {
    let (until, v) = (st.steps().saturating_add(steps), k.here(st, v));
    let t = st.quote_to_the_letter(k.q().until(until), v, kept, (names_through, lets));
    (st.steps() <= until).then_some(t)
}

/// [`read_back_to_show`]; at `ty`, if `v` is a term whose type the caller has ([`read_back_to_show_at`]).
fn read_back_to_show_in(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    ty: Option<Val>,
    v: Val,
    kept: &[antt_terms::syntax::MetaId],
) -> Option<TmId> {
    read_back_to_show_in_steps(k, st, ty, v, kept, SHOWN_STEPS)
}

/// [`read_back_to_show_in`], within `steps` steps in place of [`SHOWN_STEPS`].
fn read_back_to_show_in_steps(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    ty: Option<Val>,
    v: Val,
    kept: &[antt_terms::syntax::MetaId],
    steps: u64,
) -> Option<TmId> {
    const SOON: u64 = 1024;
    let soon = read_back_as_far_as_it_goes(k, st, ty, v, kept, steps.min(SOON));
    if soon.is_ok() || steps <= SOON {
        return soon.ok();
    }
    // (a tree that doubles is found too large by its graph)
    let how = How {
        solved_except: Some(kept),
        ..Unfolding::Nothing.into()
    };
    let (until, here) = (st.steps() + steps / 4, k.here(st, v));
    let (graph, mut sizes) = (
        st.quote_as_a_graph(k.q().until(until), here, how),
        Map::<_, u64>::default(),
    );
    let mut todo = vec![graph];
    while let Some(&t) = todo.last() {
        let (before, mut size) = (todo.len(), 1u64);
        st.ts.each_child(t, &mut |part| match sizes.get(&part) {
            Some(its) => size = size.saturating_add(*its),
            None => todo.push(part),
        });
        if todo.len() == before {
            sizes.insert(t, size);
            todo.pop();
        }
    }
    (sizes[&graph] <= 4 * steps).then_some(())?;
    read_back_as_far_as_it_goes(k, st, ty, v, kept, steps).ok()
}

/// [`read_back_to_show_in_steps`]; `Err`: the term as far as the steps wrote it out, with what they did not reach left out (`antt_terms::quote::LEFT_OUT`). Such a term is
/// for the display alone, as [`the_beginning_of`] a type is.
fn read_back_as_far_as_it_goes(
    k: &KCxt,
    st: &mut Reader<'_, '_>,
    ty: Option<Val>,
    v: Val,
    kept: &[antt_terms::syntax::MetaId],
    steps: u64,
) -> Result<TmId, TmId> {
    read_back_to_show_naming(k, st, (ty, v), kept, (None, 0), steps)
}

/// The elaboration context: the kernel's typing context (which carries the evaluator at the
/// current branch, the environment and the variables' types) plus the map from the written
/// binders' ids to the kernel's levels. The two differ because an anonymous surface binder
/// — exactly the domain of the arrow sugar `A → B` and an unnamed `×` component, whose AST
/// binder has no name; a written `_` does take a surface slot — takes a kernel slot but no
/// surface one (spec §3.4 (1)).
///
/// The two parts that grow at every binder, `k` and `surface`, are persistent — cloning the
/// context or extending it is O(1) and shares what was there — because the rules clone it at
/// every binder and each enclosing rule holds its own while the body below is elaborated:
/// anything copied per binder is quadratic in nesting depth, in time and in live memory.
/// (But `assumed`, an entry per enclosing cofibration split, and the branch inside `k` ARE copied: n nested faces cost n².)
#[derive(Clone)]
pub struct Cx {
    pub k: KCxt,
    /// the clauses assumed on the way here (a goal under `i = 0` says so): each cofibration read
    /// back where it was assumed, with that depth, printed with the goal by the goal's names
    pub assumed: Vec<(TmId, u32)>,
    /// the kernel level and written name of each surface local (and, for a `let`, the term
    /// written for its value, shown in goals as written rather than read back), by its binder's
    /// id; `None` for a surface binder with no kernel counterpart here
    /// (a recursive field while a later field's type is elaborated: the kernel scopes that type
    /// without it, R1)
    surface: surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    /// how a goal's context is displayed here ([`Self::displaying`]): kernel levels left out —
    /// binders that a match has superseded (a matched variable now standing as its
    /// constructor, an entry re-bound by a motive or by an index equation's eliminator, an
    /// equation already used), still in the kernel context, which nothing is ever removed from,
    /// but denoting nothing the body can name or needs to see; and what else is told of the entries by their levels, `simp`'s order among it
    display: Rc<Display>,
    /// how this context was built, newest step first (`None`: empty, or built wholesale): what
    /// the live display scope replays to name its binders ([`LiveNames`])
    lin: Option<Rc<Lin>>,
    /// the checks that wait around here
    pub(crate) postponed: Rc<Postponed>,
    /// What the text writes for some values that stand here and that no text can write as they stand ([`WrittenAs`]; matches §20.7a): each value, with what is written for it. One list for all
    /// the contexts of one leaf of a match ([`Self::at_a_leaf`]), which grows as the leaf's body is read. For display alone.
    written: WrittenList,
}

/// [`Cx`]'s `written`. A comparison that waits keeps it, beside its [`Reach`], so that a late refusal shows what the text writes as one at the place would.
pub(crate) type WrittenList = Rc<WrittenAtALeaf>;

/// What is noted at one leaf of a match ([`Cx`]'s `written`). A pair is noted at EVERY recursive call of every text, and a body can hold tens of thousands: so to note one, and to begin a leaf, costs the
/// same whatever is noted already; and who reads takes the newest few ([`MOST_PAIRS_READ`]).
#[derive(Default)]
pub(crate) struct WrittenAtALeaf {
    /// the newest last
    noted: std::cell::RefCell<Vec<WrittenFor>>,
    /// the calls among `noted`, of all the leaves of the task
    calls: Rc<std::cell::RefCell<Vec<WrittenFor>>>,
    /// the names that a goal lists without a value: those among `noted` ([`WrittenAs::Name`]), at most one for each hypothesis that the leaf's patterns name, and those of [`Cx::holds_in_private`]
    names: std::cell::RefCell<Vec<Lvl>>,
    /// the variables that the text writes as a name or a projection of one, each with that term ([`Cx::is_written_as_a_part`])
    parts: std::cell::RefCell<Vec<TermFor>>,
    /// the variables at private fields, each with its projection ([`Cx::holds_in_private`])
    in_private: std::cell::RefCell<Vec<TermFor>>,
    /// the names through which a constructor's value is written, each with its own value ([`Cx::defines`])
    opened: std::cell::RefCell<Vec<TermFor>>,
    /// the same names, each with what is written through it ([`WrittenAs::Whole`])
    wholes: std::cell::RefCell<Vec<TermFor>>,
    /// In a case that a name or `_` covers, the place of the nearest such clause. And the last eight names that a match has defined, in this leaf and those around it, each with its type and
    /// value as terms over the levels below it. Eight bounds the cost of a note.
    #[allow(clippy::type_complexity)]
    defined: std::cell::RefCell<(Option<Span>, Vec<(Lvl, [TmId; 2])>)>,
    /// the nearest enclosing leaf that had found something when this one began: what it holds, holds here too
    outer: Option<WrittenList>,
    /// the hypotheses of the functions by clauses in whose leaves this one lies, the innermost first
    hypotheses: std::cell::RefCell<Option<Rc<HypothesesAbove>>>,
    /// false of the list that a context has outside every match
    is_a_leafs: bool,
}

/// [`WrittenAtALeaf`]'s `hypotheses`.
struct HypothesesAbove {
    these: crate::elab::shows::matches_sem::given::Hypotheses,
    noted_in: KCxt,
    outer: Option<Rc<HypothesesAbove>>,
}

/// (By a loop, as [`WrittenAtALeaf`].)
impl Drop for HypothesesAbove {
    fn drop(&mut self) {
        let mut next = self.outer.take();
        while let Some(Ok(mut above)) = next.map(Rc::try_unwrap) {
            next = above.outer.take();
        }
    }
}

impl WrittenAtALeaf {
    fn is_empty(&self) -> bool {
        self.outer.is_none() && self.noted.borrow().is_empty() && self.hypotheses.borrow().is_none()
    }

    /// [`Self::is_empty`], and nothing was left behind. (Where a call runs does not turn on that.)
    fn tells_nothing(&self) -> bool {
        self.is_empty()
    }

    /// The newest of what is noted here and at the enclosing leaves that `says_something`: at most `most`, of the newest `looked_at`.
    fn the_newest(
        &self,
        most: usize,
        looked_at: usize,
        says_something: &mut dyn FnMut(&WrittenFor) -> bool,
    ) -> Vec<WrittenFor> {
        let (mut found, mut seen, mut at) = (Vec::new(), 0, Some(self));
        while let Some(leaf) = at {
            // (a leaf counts too, so that a long chain of leaves with little in each ends the search as well)
            if seen == looked_at {
                return found;
            }
            seen += 1;
            for w in leaf.noted.borrow().iter().rev() {
                if found.len() == most || seen == looked_at {
                    return found;
                }
                seen += 1;
                if says_something(w) {
                    found.push(w.clone());
                }
            }
            at = leaf.outer.as_deref();
        }
        found
    }

    /// Whether `level` is one of the names, here or at one of the nearest [`MOST_LEAVES_ASKED`] leaves around. (It is asked for each line of a goal.)
    fn names(&self, level: Lvl) -> bool {
        (self.nearest(MOST_LEAVES_ASKED)).any(|leaf| leaf.names.borrow().contains(&level))
    }

    /// The entry of `in_private` for `level`, sought as [`Self::names`] seeks.
    fn private_part(&self, level: Lvl) -> Option<TermFor> {
        (self.nearest(MOST_LEAVES_ASKED)).find_map(|leaf| {
            (leaf.in_private.borrow().iter())
                .find(|part| part.0 == level)
                .copied()
        })
    }

    /// The entry of `parts` for `level`, sought as [`Self::names`] seeks.
    fn part(&self, level: Lvl) -> Option<TermFor> {
        (self.nearest(MOST_LEAVES_ASKED)).find_map(|leaf| {
            (leaf.parts.borrow().iter())
                .find(|part| part.0 == level)
                .copied()
        })
    }

    /// This leaf and those around it, `most` in all.
    fn nearest(&self, most: usize) -> impl Iterator<Item = &Self> {
        std::iter::successors(Some(self), |leaf| leaf.outer.as_deref()).take(most)
    }

    /// [`NfSpec::opened`] and [`NfSpec::wholes`] for `goal`, a term over `n` variables, and the `lets` that it names.
    fn opened_in(
        &self,
        ts: &Terms,
        lets: &[(TmId, u32)],
        (goal, n): (TmId, u32),
    ) -> (Vec<(TmId, u32)>, Vec<TmId>) {
        let mut opened: Map<u32, (TmId, u32)> = (self.nearest(MOST_PAIRS_LOOKED_AT))
            .flat_map(|leaf| leaf.opened.borrow().clone())
            .map(|(name, value, over)| (name.0, (value, over)))
            .collect();
        let mut named = Vec::new();
        for (t, over) in lets.iter().copied().chain([(goal, n)]) {
            if opened.is_empty() {
                break;
            }
            derived::free_levels(ts, t, over, &mut |l| {
                named.extend((opened.remove(&l)).map(|(value, over)| {
                    (crate::elab::termmap::shifted(ts, value, 0, n - over), l)
                }))
            });
        }
        let wholes = (self.nearest(MOST_PAIRS_LOOKED_AT))
            .flat_map(|leaf| leaf.wholes.borrow().clone())
            .filter(|(name, ..)| named.iter().any(|(_, l)| *l == name.0))
            .map(|(_, written, over)| crate::elab::termmap::shifted(ts, written, 0, n - over));
        let wholes = wholes.collect();
        (named, wholes)
    }
}

/// (By a loop: a nest of leaves is as deep as the text nests them, and the drop that Rust generates would recurse along it.)
impl Drop for WrittenAtALeaf {
    fn drop(&mut self) {
        let mut next = self.outer.take();
        while let Some(Ok(mut leaf)) = next.map(Rc::try_unwrap) {
            next = leaf.outer.take();
        }
    }
}

/// An entry of [`Cx`]'s `written`.
#[derive(Clone)]
pub(crate) struct WrittenFor {
    value: Val,
    written: WrittenAs,
    /// Of a call: what was served and the call, as the elaborator built them. A print of a term that it built, such as a `let`'s value, holds the first of these, and not the value read back.
    as_built: Option<[TmId; 2]>,
    /// The context in which the two were noted. The list is shared by all the contexts of a leaf, and a call can stand under a binder of
    /// the body, `λ y. g n y`, that does not stand where something is shown ([`WrittenFor::shares`]).
    noted_in: KCxt,
}

/// A place in a leaf of a match, kept for what is printed of it when the declaration ends: a goal that is filled in, a blank that was not determined ([`WrittenAt::asking`]).
#[derive(Clone)]
pub(crate) struct WrittenAt {
    written: WrittenList,
    context: KCxt,
    /// its environment; a comparison's own context has none
    env: Option<Env>,
}

impl WrittenFor {
    /// Whether each name in `call` that a `let` or a match defines, where the call was noted, stands at the place with the value that it had. What was served for the call has read through such a
    /// name, so it is not the call at another binder of that level, or at another term.
    fn its_defined_names_stand(
        &self,
        at: &Asking<'_>,
        st: &Reader<'_, '_>,
        (call, shared): (TmId, u32),
    ) -> bool {
        let (noted, mut stand) = (self.noted_in.lvl().0, true);
        derived::free_levels(at.ts, call, noted, &mut |level| {
            let had = definition_in(st, self.noted_in.env(), noted, level);
            let here = || definition_in(st, at.env?, at.cx.lvl().0, level);
            stand &= had.is_none() || (level < shared && here() == had);
        });
        stand
    }

    /// The level of the variable at the head of the value, or of its first field if it is a record or a constructor's, if that shows without computing: of a call, the hypothesis.
    fn head(&self, ts: &Terms, st: &Reader<'_, '_>) -> Option<u32> {
        let Some([mut served, _]) = self.as_built else {
            let mut value = self.value;
            loop {
                value = match st.m.view(st.peek(value)) {
                    Form::Rec(_, parts) | Form::Con(_, parts) if !parts.is_empty() => parts.get(0),
                    _ => return st.head_variable(value).map(|level| level.0),
                };
            }
        };
        let mut depth = self.noted_in.lvl().0;
        loop {
            served = match ts.get(served) {
                Tm::Var(i) => return depth.checked_sub(1 + i.0),
                Tm::App(of, _) | Tm::Proj(of, _) | Tm::The(_, of) => of,
                Tm::ExtApp(run) => ts.arg(run, 0),
                Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) => {
                    depth += 1;
                    body
                }
                _ => return None,
            };
        }
    }

    /// How many variables, the outermost, the context in which the two were noted has in common with `cx`. `None` if it has more than [`MOST_BINDERS_LEFT_OPEN`] others.
    ///
    /// A binder is known by its level, its name and its type. So another binder of that level, name
    /// and type can be taken for it, and the count is then too high. What is shown is the call at THAT variable, for which the served term at it stands as well ([`WrittenNow`]),
    /// unless one of the two is defined ([`Self::its_defined_names_stand`]).
    fn shares(&self, st: &Reader<'_, '_>, cx: &KCxt) -> Option<u32> {
        let (noted, here) = (self.noted_in.lvl().0, cx.lvl().0);
        let is_in_both = |shared: u32| self.noted_in.has_the_binder_of(st, cx, shared);
        // (by halves: every count up to the true one says yes)
        let (mut yes, mut no) = (0, noted.min(here));
        if is_in_both(no) {
            yes = no;
        }
        while yes + 1 < no {
            let between = yes + (no - yes) / 2;
            match is_in_both(between) {
                true => yes = between,
                false => no = between,
            }
        }
        (noted - yes <= MOST_BINDERS_LEFT_OPEN).then_some(yes)
    }
}

/// What the text writes for a value ([`Cx`]'s `written`).
#[derive(Clone, Copy)]
pub(crate) enum WrittenAs {
    /// A recursive call, as the elaborator read it: the variable that stands for the function, applied to what the call writes. The value is what the compiler of matches served for it: an
    /// induction hypothesis, or a component of the recursion's memo, at the arguments that the recursion carries. With it, the level of that variable.
    Call(Val, Lvl),
    /// The name that a pattern gives an induction hypothesis, `(xs → h)`: the variable at this level, which is defined as the value.
    Name(Lvl),
    /// A projection of a variable that the compiler of matches has opened, `a.left`: a term of the context of that many binders. The value is the component that the opening made.
    Term(TmId, Lvl),
    /// The same at a private field, which no text can write: the projection is shown in a mark.
    InAMark(TmId, Lvl),
    /// A name that the match has defined as the value, which is a constructor's or a record with a private field, or a projection of a name, where the projection has this value: a term as for
    /// `Term`. Only a goal shows a constructor's value so: its name has a line that says what it stands for. A record's name has none, since no text can write that, and a refusal shows it too.
    Whole(TmId, Lvl, TypeTold),
}

/// What a term is in a goal's record ([`WrittenHere::put_in_a_record`]).
#[derive(Clone, Copy)]
pub(crate) enum InARecord {
    Type,
    /// the value of the variable at this level
    ValueOf(u32),
    /// A face's value. It is well typed under its face alone, so it is evaluated only where the place assumes the face: then its type is given.
    Face(Option<Val>),
}

impl InARecord {
    /// The level from which no name is written for its value. A name's own line shows the value, through earlier names alone: two names of one value would each be shown as the other.
    fn names_end_at(self, at: &Asking<'_>) -> Option<u32> {
        let InARecord::ValueOf(name) = self else {
            return None;
        };
        let lists = |leaf: &WrittenAtALeaf| leaf.wholes.borrow().iter().any(|w| w.0.0 == name);
        (at.written.nearest(MOST_PAIRS_LOOKED_AT).any(lists)).then_some(name)
    }
}

/// How a term that has been read back is tidied ([`tidy::tidy`], in some context).
type Tidies<'a> = dyn Fn(&mut Reader<'_, '_>, TmId) -> TmId + 'a;

/// A place at which something is to be shown, for [`WrittenHere`]. `cx` may be a comparison's own context.
struct Asking<'a> {
    seen: seen::Seen<'a>,
    ts: &'a Terms,
    metas: &'a meta::MetaCxt,
    stack: antt_terms::StackBudget,
    cx: &'a KCxt,
    /// [`WrittenAt`]'s
    env: Option<Env>,
    /// how the terms that are shown have been tidied: what is read back is tidied the same way
    tidied: Option<&'a Tidies<'a>>,
    /// whether the variable of `cx` at a level stands for a function that is being defined
    is_a_function: &'a dyn Fn(Lvl) -> bool,
    written: &'a WrittenList,
}

/// What the text at one place writes for what it cannot write, worked out only as far as the terms that are shown there need it. Every print of a term that stands at the place, further out or
/// beneath it, asks one of these first (matches §20.7a). One of these is for one place.
#[derive(Default)]
pub struct WrittenHere {
    /// the place's environment, if the terms are values of the place that were read back there: then [`WrittenAs::Whole`] is put
    env: Option<Env>,
    /// the terms are those of a goal's record
    of_a_goal: bool,
    noted: std::cell::OnceCell<NotedHere>,
    /// the calls as the elaborator built them, with the solutions of now: no step is counted
    built: std::cell::OnceCell<WrittenNow>,
    /// every pair as values, read back now, which counts steps; then those of `built`
    read: std::cell::OnceCell<WrittenNow>,
    /// the pairs of [`TypeTold::ByThePlace`], which `read` does not hold, each with the value's type
    by_place: std::cell::OnceCell<Vec<(WrittenPair, Val)>>,
    /// the steps that [`Self::by_their_places`] has taken
    spent: std::cell::Cell<u64>,
    /// the `let`s here that hold the constant of an `unfold … in`
    forms: std::cell::OnceCell<Box<unfold::HeldByLets>>,
    /// where to look for them when the declaration ends: [`unfold::HeldByLets::within`]'s place
    kept: Option<Box<(Reach, u32, Theory)>>,
}

/// The entries of a [`WrittenList`] that say something at a place.
struct NotedHere {
    /// each with how many variables the context in which it was noted shares with the place's
    entries: Vec<(WrittenFor, u32)>,
    /// the hypotheses that were noted where all the variables stand at the place
    hypotheses: Vec<Rc<HypothesesAbove>>,
    /// Of each value, [`WrittenFor::head`]: a term that names none of these variables holds no such value. `None` if some value has none.
    heads: Option<Set<u32>>,
}

impl WrittenHere {
    /// For the record of a goal whose context has the environment `env`.
    pub(crate) fn of_a_goal(env: Env) -> WrittenHere {
        WrittenHere {
            of_a_goal: true,
            ..Self::of_values(env)
        }
    }

    /// For values that a refusal shows in a context with the environment `env`.
    fn of_values(env: Env) -> WrittenHere {
        WrittenHere {
            env: Some(env),
            ..Default::default()
        }
    }

    /// `cx`: the context of the place.
    pub(crate) fn forms(&self, cx: &Cx, el: &Elab<'_>) -> &unfold::HeldByLets {
        (self.forms).get_or_init(|| unfold::HeldByLets::at(cx, el).into())
    }

    /// For the terms that are filled in when the declaration ends. `cx`: the context of the place.
    pub(crate) fn keep_the_place(&mut self, cx: &Cx) {
        self.kept = Some((cx.reach(), cx.lvl().0, cx.k.theory().clone()).into());
    }

    /// The `let`s that hold a stuck constant by then. (The goal's jobs are fixed, and do not know the value of a `let` that only the filled term names.)
    fn forms_at_the_end(&self, el: &Elab<'_>) -> Option<&unfold::HeldByLets> {
        let (reach, depth, at) = self.kept.as_deref()?;
        let held = || unfold::HeldByLets::within(el, reach, *depth, at).that_are_stuck();
        Some(self.forms.get_or_init(|| held().into()))
    }

    /// `t`, a term over `over` variables, with what the text writes put for each value that it cannot write ([`WrittenNow::put`]).
    fn put(&self, at: &Asking<'_>, st: &mut Reader<'_, '_>, over: u32, t: TmId) -> TmId {
        self.put_in_a_record(at, st, (over, t), InARecord::Type)
    }

    /// [`Self::put`], told which part of a goal's record the term is.
    fn put_in_a_record(
        &self,
        at: &Asking<'_>,
        st: &mut Reader<'_, '_>,
        (over, t): (u32, TmId),
        is: InARecord,
    ) -> TmId {
        let (as_built, serves) = self.put_as_built(at, st, (over, t));
        // (If the calls as built do not serve for all of `t`, it is gone through anew: an inner call that has been put would hide the value around it.)
        if serves {
            return as_built;
        }
        let t = self.past_the_numbered(at, st, (over, t));
        let (by, read) = ((at.ts, at.stack), self.read(at, st));
        let earlier = is.names_end_at(at).map(|name| read.below(at.ts, name));
        let put = earlier.as_ref().unwrap_or(read).put(by, over, t);
        match over == read.depth {
            true => self.by_their_places(at, st, put, is).unwrap_or(put),
            false => put,
        }
    }

    /// `t` with each call computed that gives a hypothesis to a definition which antt has numbered: that is printed as its body, where the hypothesis is used.
    fn past_the_numbered(
        &self,
        at: &Asking<'_>,
        st: &mut Reader<'_, '_>,
        (over, mut t): (u32, TmId),
    ) -> TmId {
        let all = self
            .noted(at, st)
            .hypotheses
            .iter()
            .flat_map(|it| &it.these.levels);
        let (ts, levels) = (at.ts, Vec::from_iter(all.filter(|_| over == at.cx.lvl().0)));
        let passes = |call: TmId| {
            let (mut head, mut names) = (call, false);
            while let Tm::App(it, _) | Tm::Proj(it, _) = ts.get(head) {
                head = it;
            }
            if matches!(ts.get(head), Tm::Def(d, _) if at.seen.numbered_by_antt(d)) {
                derived::free_levels(ts, call, over, &mut |l| names |= levels.contains(&&l));
            }
            names
        };
        for _ in (0..8).filter(|_| !levels.is_empty()) {
            let before = t;
            t = termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |st, under, call| {
                (under == 0 && passes(call)).then_some(())?;
                let v = at.cx.eval(st, call);
                let v = st.in_a_share(|st| st.through_the_numbered(v))?;
                read_back_to_show_in(at.cx, st, None, v, &[])
            });
            if t == before {
                break;
            }
        }
        t
    }

    /// [`Self::put`] of the calls as the elaborator built them, at no step; and whether nothing more can be put.
    fn put_as_built(
        &self,
        at: &Asking<'_>,
        st: &Reader<'_, '_>,
        (over, t): (u32, TmId),
    ) -> (TmId, bool) {
        let holds_one = |t: TmId| {
            let (mut named, shared) = (Vec::new(), over.min(at.cx.lvl().0));
            derived::free_levels(at.ts, t, over, &mut |l| {
                named.extend((l < shared).then_some(l))
            });
            self.may_stand_in(at, st, &named)
        };
        if at.written.tells_nothing() || !holds_one(t) {
            return (t, true);
        }
        let as_built = self.built(at, st).put((at.ts, at.stack), over, t);
        (as_built, !holds_one(as_built))
    }

    /// `t`, a term of the place, with what the text writes put for each value of [`TypeTold::ByThePlace`] that stands at the type which it has where it is defined. `None`: `t` stays as it is.
    ///
    /// A variable of that type is put for each such value, and the term is evaluated and read back, which tells each place's type. The variable computes nothing, so two types that are
    /// equal with it are equal with the value too.
    fn by_their_places(
        &self,
        at: &Asking<'_>,
        st: &mut Reader<'_, '_>,
        t: TmId,
        is: InARecord,
    ) -> Option<TmId> {
        use antt_terms::syntax::Ix;
        let (ts, by, depth) = (at.ts, (at.ts, at.stack), at.cx.lvl().0);
        let (env, read) = (self.env?, self.read(at, st));
        let ty = match is {
            InARecord::Type => None,
            InARecord::ValueOf(name) => Some(at.cx.lookup(st, depth - 1 - name)?.ty),
            InARecord::Face(ty) => Some(ty?),
        };
        let entries = &self.noted(at, st).entries;
        let asks = |(one, _): &(WrittenFor, u32)| {
            matches!(one.written, WrittenAs::Whole(.., TypeTold::ByThePlace))
        };
        if !entries.iter().any(asks) || self.spent.get() > SHOWN_STEPS {
            return None;
        }
        // (granted as [`tidy`]'s rewriting is: by the term's size, and no more than a sixteenth of what the declaration has left)
        let size = termmap::size_at_most(ts, t, SHOWN_STEPS as usize)?;
        let left = 8 * size as u64 + LINE_GRANTS[1];
        if at.seen.max_steps().saturating_sub(st.steps()) / 16 < left {
            at.seen.limit_felt(error::Limit::Steps);
            return None;
        }
        (st.steps_left() / 16 >= left).then_some(())?;
        let end = is.names_end_at(at).unwrap_or(depth);
        let pairs: Vec<(WrittenPair, Val)> = (self.by_place(at, st, env).iter().copied())
            .filter(|(pair, _)| pair.through(ts, depth).is_none_or(|name| name < end))
            .collect();
        // Pair `k` has two new variables, its marks: the one at level `depth + k` is put for its value, and the one at `depth + n + k` is read back where the place has another type.
        let n = pairs.len() as u32;
        let variable = |level: u32, around: u32| ts.add(Tm::Var(Ix(around - 1 - level)));
        let mut marks = WrittenNow::over(depth + 2 * n);
        for (k, (pair, _)) in (0..).zip(&pairs) {
            let mark = variable(depth + k, marks.depth);
            marks.note(
                ts,
                [
                    crate::elab::termmap::shifted(ts, pair.value, 0, 2 * n),
                    mark,
                ],
                0,
                false,
            );
        }
        let marked = marks.put(
            by,
            marks.depth,
            crate::elab::termmap::shifted(ts, t, 0, 2 * n),
        );
        // (A name that the context defines is read as a variable too, so that it comes back as it stands. It is bound beneath the marks.)
        let (mut named, mut any) = (Vec::new(), false);
        derived::free_levels(ts, marked, marks.depth, &mut |level| match level < depth {
            true if !named.contains(&level) => named.push(level),
            true => {}
            false => any = true,
        });
        if !any {
            return None;
        }
        named.retain(|&level| definition_in(st, env, depth, level).is_some());
        let more = named.len() as u32;
        let moved = ts.rebuild_free_vars::<()>(marked, &mut |ts, _, i, bound| {
            let nth = (named.iter()).position(|level| *level == marks.depth - 1 - i);
            let index = nth.map_or(i + more, |nth| more - 1 - nth as u32);
            Ok(ts.add(Tm::Var(Ix(index + bound))))
        });
        let mut beneath = env;
        for k in 0..2 * n {
            let mark = st.m.var((depth + k) as usize, pairs[(k % n) as usize].1);
            beneath = st.m.push_on(beneath, mark);
        }
        for level in named {
            let ty = at.cx.lookup(st, depth - 1 - level)?.ty;
            let name = st.m.var(level as usize, ty);
            beneath = st.m.push_on(beneath, name);
        }
        let tree = |t: TmId| {
            let (numbered, named) = (&unify::ByNumber, &crate::fillings::tree::unrenamed);
            crate::fillings::tree::Walk::over(ts, numbered, named).term(t)
        };
        let alike = |both: [TmId; 2], around: u32| {
            let [one, other] = both.map(|ty| tree(read.put(by, around, ty)));
            one == other
        };
        let written = |level: u32, around: u32, fits: bool| {
            variable(if fits { level } else { level + n }, around)
        };
        let began = st.steps();
        let q = Q::new(depth + 2 * n).until(began.saturating_add(left));
        let value = st.eval(beneath, moved.ok()?);
        let places = ByPlaces {
            levels: depth..depth + n,
            alike: &alike,
            written: &written,
        };
        let found = st.quote_folded(q, (ty, value), None, Some(Variables::ByPlaces(&places)));
        self.spent.set(self.spent.get() + (st.steps() - began));
        if st.steps() - began > left {
            return None;
        }
        let put = ts.rebuild_free_vars::<()>(found, &mut |ts, _, i, bound| {
            if let Some(i) = i.checked_sub(2 * n) {
                return Ok(ts.add(Tm::Var(Ix(i + bound))));
            }
            let k = 2 * n - 1 - i;
            let pair = pairs[(k % n) as usize].0;
            let put = if k < n { pair.written } else { pair.value };
            Ok(crate::elab::termmap::shifted(ts, put, 0, bound))
        });
        put.ok()
    }

    /// The pairs of [`TypeTold::ByThePlace`], worked out once. A value's type is that of its name, or of the field that the projections reach.
    fn by_place(
        &self,
        at: &Asking<'_>,
        st: &mut Reader<'_, '_>,
        env: Env,
    ) -> &[(WrittenPair, Val)] {
        let (entries, read) = (&self.noted(at, st).entries, self.read(at, st));
        self.by_place.get_or_init(|| {
            let (ts, depth) = (at.ts, at.cx.lvl().0);
            let (mut pairs, mut types) = (WrittenNow::over(depth), Vec::new());
            let until = st.steps().saturating_add(LINE_GRANTS[1]);
            for (one, _) in entries {
                let WrittenAs::Whole(written, under, TypeTold::ByThePlace) = one.written else {
                    continue;
                };
                let written = crate::elab::termmap::shifted(ts, written, 0, depth - under.0);
                let typed = |st: &mut Reader<'_, '_>| {
                    let (index, labels) = path_from_a_variable(ts, written)?;
                    let mut ty = at.cx.lookup(st, index.0)?.ty;
                    let mut whole = st.m.at_index(env, index.0);
                    for label in labels {
                        let record = st.through_solutions(whole).v;
                        matches!(st.m.view(record), Form::Rec(..)).then_some(())?;
                        ty = st.field_type(ty, record, label)?;
                        whole = st.proj(record, label);
                    }
                    let left = until.checked_sub(st.steps())?;
                    let value = read_back_to_show_in_steps(at.cx, st, None, whole, &[], left)?;
                    let value = at.tidied.map_or(value, |tidied| tidied(st, value));
                    Some((read.put((ts, at.stack), depth, value), ty))
                };
                if let Some((value, ty)) = typed(st)
                    && names_a_variable(ts, value, depth)
                {
                    pairs.note(ts, [value, written], 0, false);
                    types.push(ty);
                }
            }
            pairs.pairs.into_iter().zip(types).collect()
        })
    }

    /// Whether a term that names the variables of the place at the levels `named` can hold a value for which the text writes something.
    fn may_stand_in(&self, at: &Asking<'_>, st: &Reader<'_, '_>, named: &[u32]) -> bool {
        let heads = self.noted(at, st).heads.as_ref();
        heads.is_none_or(|heads| named.iter().any(|l| heads.contains(l)))
    }

    /// All of it, for prints that are made when the store is not at hand.
    fn all(self, at: &Asking<'_>, st: &mut Reader<'_, '_>) -> WrittenNow {
        self.read(at, st);
        self.so_far()
    }

    /// What the terms that were shown have needed, for a later print of the same message.
    fn so_far(self) -> WrittenNow {
        (self.read.into_inner().or(self.built.into_inner())).unwrap_or_default()
    }

    fn noted(&self, at: &Asking<'_>, st: &Reader<'_, '_>) -> &NotedHere {
        self.noted.get_or_init(|| {
            let newest = |standing: bool| {
                (at.written).the_newest(MOST_PAIRS_READ, MOST_PAIRS_LOOKED_AT, &mut |w| {
                    let Some(shared) = w.shares(st, at.cx) else {
                        return false;
                    };
                    (shared == w.noted_in.lvl().0) == standing
                        && match w.written {
                            WrittenAs::Call(_, function) => {
                                function.0 < shared
                                    && (at.is_a_function)(function)
                                    // (what was served for it has read its dimensions through what was assumed there)
                                    && (w.noted_in.theory()).holds_in(st, at.cx.theory(), shared)
                            }
                            WrittenAs::Name(_) | WrittenAs::Term(..) | WrittenAs::InAMark(..) => {
                                standing
                            }
                            WrittenAs::Whole(..) => {
                                let a_record =
                                    || matches!(st.m.view(st.peek(w.value)), Form::Rec(..));
                                standing && (self.of_a_goal || self.env.is_some() && a_record())
                            }
                        }
                })
            };
            // (first what was noted where all its variables stand: it says to the letter what the text here has written)
            let entries: Vec<(WrittenFor, u32)> = ([newest(true), newest(false)].concat())
                .into_iter()
                .filter_map(|one| one.shares(st, at.cx).map(|shared| (one, shared)))
                .collect();
            let stands = |noted_in: &KCxt| {
                let all = noted_in.lvl().0;
                all <= at.cx.lvl().0 && noted_in.has_the_binder_of(st, at.cx, all)
            };
            let innermost = at.written.hypotheses.borrow().clone();
            let hypotheses: Vec<Rc<HypothesesAbove>> =
                std::iter::successors(innermost, |above| above.outer.clone())
                    .take(MOST_LEAVES_ASKED)
                    .filter(|above| {
                        stands(&above.noted_in) && (at.is_a_function)(above.these.function())
                    })
                    .collect();
            let heads: Option<Set<u32>> = (entries.iter())
                .map(|(one, _)| one.head(at.ts, st))
                .chain(
                    (hypotheses.iter())
                        .flat_map(|above| above.these.levels.iter().copied().map(Some)),
                )
                .collect();
            NotedHere {
                entries,
                hypotheses,
                heads,
            }
        })
    }

    fn built(&self, at: &Asking<'_>, st: &Reader<'_, '_>) -> &WrittenNow {
        self.built.get_or_init(|| {
            let (ts, mut now) = (at.ts, WrittenNow::over(at.cx.lvl().0));
            for (one, shared) in &self.noted(at, st).entries {
                let open = one.noted_in.lvl().0 - shared;
                let built = |t: TmId| {
                    let t = at.metas.zonk_to_show_what_the_kernel_shows(ts, t);
                    termmap::size_at_most(ts, t, SHOWN_STEPS as usize).map(|_| t)
                };
                if let Some([Some(value), Some(call)]) = one.as_built.map(|both| both.map(built))
                    && one.its_defined_names_stand(at, st, (call, *shared))
                {
                    let both = [value, call]
                        .map(|t| crate::elab::termmap::shifted(ts, t, open, now.depth - shared));
                    now.note(ts, both, open, true);
                }
            }
            now
        })
    }

    /// Each value, and each call, is read back at the place if it was noted there or further out, and else where it was noted.
    fn read(&self, at: &Asking<'_>, st: &mut Reader<'_, '_>) -> &WrittenNow {
        use antt_terms::syntax::Ix;
        let (entries, built) = (&self.noted(at, st).entries, self.built(at, st));
        self.read.get_or_init(|| {
            let (ts, depth) = (at.ts, at.cx.lvl().0);
            let mut now = WrittenNow::over(depth);
            // (no further than a shown term's own grant in all. What is not read is not put)
            let until = st.steps().saturating_add(SHOWN_STEPS);
            for (one, shared) in entries {
                if st.steps() > until {
                    break;
                }
                let open = one.noted_in.lvl().0 - shared;
                let read = |st: &mut Reader<'_, '_>, v: Val| {
                    // (a name's value is read where it was defined: under a face that was assumed since, it may tell less of its type)
                    if open == 0 && !matches!(one.written, WrittenAs::Whole(..)) {
                        let t = read_back_to_show_in(at.cx, st, None, v, &[])?;
                        return Some(at.tidied.map_or(t, |tidied| tidied(st, t)));
                    }
                    let t = read_back_to_show_in(&one.noted_in, st, None, v, &[])?;
                    // (the further binders are put beneath the place's own, and bound while the term is tidied there)
                    let t = crate::elab::termmap::shifted(ts, t, open, depth - shared);
                    let Some(tidied) = at.tidied else {
                        return Some(t);
                    };
                    let bound = (0..open).fold(t, |t, _| ts.add(Tm::Lam(ts.name("_"), t)));
                    (0..open).try_fold(tidied(st, bound), |t, _| match ts.get(t) {
                        Tm::Lam(_, body) => Some(body),
                        _ => None,
                    })
                };
                let written = match one.written {
                    WrittenAs::Call(call, ..) => read(st, call),
                    WrittenAs::Name(l) => Some(ts.add(Tm::Var(Ix(depth - 1 - l.0)))),
                    WrittenAs::Whole(.., TypeTold::ByThePlace) => continue,
                    WrittenAs::Term(t, under)
                    | WrittenAs::InAMark(t, under)
                    | WrittenAs::Whole(t, under, _) => {
                        Some(crate::elab::termmap::shifted(ts, t, 0, depth - under.0))
                    }
                };
                if let (Some(written), Some(value)) = (written, read(st, one.value)) {
                    let is_a_call = matches!(one.written, WrittenAs::Call(..));
                    let pair = now.note(ts, [value, written], open, is_a_call);
                    pair.stays_at_a_blank = matches!(one.written, WrittenAs::InAMark(..));
                }
            }
            now.pairs.extend(&built.pairs);
            for above in &self.noted(at, st).hypotheses {
                let as_noted = above.noted_in.assumes_as(at.cx);
                for (both, open) in above.these.as_calls(ts, depth) {
                    let here = |t| {
                        if as_noted {
                            t
                        } else {
                            under_the_faces(at.cx, st, (t, open))
                        }
                    };
                    now.note(ts, both.map(here), open, true);
                }
            }
            now
        })
    }
}

/// `t`, a term under `open` binders more than `k` has, with each part that names a dimension which a face has fixed as it reads in `k`.
fn under_the_faces(k: &KCxt, st: &mut Reader<'_, '_>, (t, open): (TmId, u32)) -> TmId {
    let (ts, depth) = (st.ts, k.lvl().0);
    termmap::map_nodes(ts, st, t, open, false, &mut |st, under, node| {
        let (outer, mut fixed) = (matches_sem::given::outside(ts, node, under)?, false);
        derived::free_levels(ts, outer, depth, &mut |l| {
            let it = k.value(st, depth - 1 - l);
            fixed |= kind_of(st, it) == LevelKind::Dim && it != Val::dim(l);
        });
        let read = fixed.then(|| k.eval(st, outer));
        let read = read.and_then(|v| read_back_to_show_in(k, st, None, v, &[]));
        Some(read.map_or(node, |it| crate::elab::termmap::shifted(ts, it, 0, under)))
    })
}

impl WrittenAt {
    /// `ask`, handed this place as an [`Asking`] for a print that can show the calls of `functions`.
    fn asking<'f, R>(
        &self,
        (seen, metas): (seen::Seen<'_>, &meta::MetaCxt),
        st: &mut Reader<'_, '_>,
        functions: impl Iterator<Item = &'f FunctionInHand>,
        ask: impl FnOnce(&Asking<'_>, &mut Reader<'_, '_>) -> R,
    ) -> R {
        let cx = &self.context;
        let here: Vec<Lvl> = (functions.filter(|f| is_a_variable_of(f, st, cx)))
            .map(|f| f.0)
            .collect();
        let at = Asking {
            seen,
            ts: seen.terms(),
            metas,
            stack: seen.stack(),
            cx,
            env: self.env,
            tidied: None,
            is_a_function: &|level| here.contains(&level),
            written: &self.written,
        };
        ask(&at, st)
    }
}

/// A function whose name is an ordinary variable while its clauses' bodies are read ([`AmbientShared::opaque_fns`]): the name's token, the variable's level, the signature's implicit
/// skeleton, the context that ends in the variable, and which explicit position tells each implicit one.
pub type OpaqueFn = (
    TokIx,
    Lvl,
    Vec<Option<ImplicitBinder>>,
    antt_values::Cx,
    Vec<determined::Told>,
);

/// A function that is being defined, where it is a variable: its level, its name, the context that ends in it, and [`telescope_in_hand`].
type FunctionInHand = (Lvl, Name, antt_values::Cx, Telescope);

/// Each of `functions` at its level, or at its place among `entries`.
fn placed(
    functions: &[FunctionInHand],
    entries: Option<&[(u32, usize)]>,
) -> Vec<(Lvl, Name, Telescope)> {
    let one = |(lvl, name, _, telescope): &FunctionInHand| {
        let at = match entries {
            None => *lvl,
            Some(entries) => Lvl(entries.iter().find(|(l, _)| *l == lvl.0)?.1 as u32),
        };
        Some((at, *name, telescope.clone()))
    };
    functions.iter().filter_map(one).collect()
}

/// By level, for a print of a term over `cx`, a comparison's own context: the telescope of each of `functions` that is a variable there
/// (`antt_text::copy::Variables::telescope`). The list ends at the last function that is found.
fn telescopes_in(functions: &[FunctionInHand], st: &Reader<'_, '_>, cx: &KCxt) -> Vec<Telescope> {
    by_level(
        (functions.iter())
            .filter(|function| is_a_variable_of(function, st, cx))
            .map(|(lvl, _, _, telescope)| (*lvl, telescope.clone())),
    )
}

/// Whether `function` is a variable of `cx`, a comparison's own context.
fn is_a_variable_of((.., its, _): &FunctionInHand, st: &Reader<'_, '_>, cx: &KCxt) -> bool {
    st.m.is_made_from(cx.entries(), *its)
}

impl Cx {
    pub fn new(k: KCxt) -> Cx {
        Cx {
            k,
            assumed: Vec::new(),
            surface: surface::Surface::default(),
            display: Rc::default(),
            lin: None,
            postponed: Rc::default(),
            written: Rc::default(),
        }
    }

    fn step(&self, ev: LinEv) -> Option<Rc<Lin>> {
        self.step_defining(ev, AsElaborated::default())
    }

    /// A number that no context with other entries or another branch has, among those built from one context, for as long as the second part is held: whatever changes `k` makes a step ([`Lin`]).
    pub(crate) fn identity(&self) -> (usize, Held) {
        let number = (self.lin.as_ref()).map_or(0, |last| Rc::as_ptr(last) as usize);
        (number, Held(self.lin.clone()))
    }

    /// [`Self::step`] for the `Bind` of an entry for which something was elaborated.
    fn step_defining(&self, ev: LinEv, elaborated: AsElaborated) -> Option<Rc<Lin>> {
        let parent = self.lin.as_deref();
        let before = parent.map_or((0, true), |p| (p.binds, p.one_by_one));
        let (binds, one_by_one) = match ev {
            LinEv::Bind { lvl, .. } => (lvl.0 + 1, before.1 && lvl.0 == before.0),
            // (a `Kernel` step at the empty context with nothing before it brings no entry, only what its branch assumes.
            // The symbols of an `unfolding` line come in this way, §4.14)
            LinEv::Kernel { depth } => (depth, depth == 0 && before == (0, true)),
            _ => before,
        };
        Some(Rc::new(Lin {
            len: parent.map_or(0, |p| p.len) + 1,
            jump: Lin::jump_of_a_step_after(self.lin.as_ref()),
            binds,
            one_by_one,
            ev,
            parent: self.lin.clone(),
            closed: std::cell::OnceCell::new(),
            elaborated,
            determined: std::cell::Cell::new(false),
        }))
    }

    /// For a caller that has just seen that nothing of the task, or of this context, is open. No solution is taken back, so the types and values of this context's entries hold nothing open from now on.
    pub(crate) fn note_that_nothing_is_open(&self) {
        if let Some(newest) = &self.lin {
            newest.determined.set(true);
        }
    }

    /// Every entry below this level was in a context with such a note. 0 if there has been no note since the last `Kernel` step, which may have replaced any entry.
    pub(crate) fn determined_below(&self) -> Lvl {
        let mut steps = std::iter::successors(self.lin.as_deref(), |step| step.parent.as_deref());
        let last =
            steps.find(|step| step.determined.get() || matches!(step.ev, LinEv::Kernel { .. }));
        let noted = last.filter(|step| step.determined.get());
        Lvl(noted.map_or(0, |step| step.binds))
    }

    /// This context inside a branch assuming the cofibration `clause` (read back in THIS
    /// context, the one outside the branch; printed with the goals under it).
    pub fn assuming(&self, k: KCxt, clause: TmId) -> Cx {
        let depth = k.lvl().0;
        let mut assumed = self.assumed.clone();
        assumed.push((clause, self.k.lvl().0));
        Cx {
            k,
            assumed,
            surface: self.surface.clone(),
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step(LinEv::Kernel { depth }),
        }
    }

    pub fn lvl(&self) -> Lvl {
        self.k.lvl()
    }

    /// `Γ, x : A` for a binder no written variable can name (a binder of a value being read
    /// back, say): a kernel slot and nothing kept of a surface slot.
    pub fn bind_unwritten(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> Cx {
        self.bind_id(st, name, BinderId::NONE, ty)
    }

    /// `Γ, x : A` for a binder of the scoped tree (a written or given name, `_`, or a generated
    /// name), whose id is `id`: a kernel slot and a surface slot. THE RULE for this type: only a binder
    /// that text can name ([`BinderId::nameable`]) is told to the display as one that the body can
    /// write; a generated one is shown by its hint, like a binder of a value read back.
    pub fn bind_id(&self, st: &mut Reader<'_, '_>, name: Name, id: BinderId, ty: Val) -> Cx {
        // one step for each local bound: extending a
        // context is the elaborator's own work, and a binder whose type costs the kernel nothing
        // (`Type 0`, `𝕀`) would otherwise be free. THE RULE for this type: every function of `Cx`
        // that adds a kernel binder (`k.bind`, `k.define`) starts with one step
        st.step();
        let lvl = self.k.lvl();
        let surface = self.surface.cons(id, Some((lvl, name, None)));
        Cx {
            k: self.k.bind(st, name, ty),
            assumed: self.assumed.clone(),
            surface,
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step(LinEv::Bind {
                lvl,
                name,
                surface: self.display.written_by(id, name),
            }),
        }
    }

    /// `Γ, x : A` for a binder written `written` (a `_`, usually) whose kernel binder is to be
    /// called `shown` — the signature's name for the position — so that goals list it by a name
    /// that means something; only `written` counts for what the body can write. `annotated`: the binder's written type as elaborated, a
    /// term of this context that the caller has unified with `ty`; the second check of dropped text binds the entry at it
    /// ([`AsElaborated`]).
    pub fn bind_written(
        &self,
        st: &mut Reader<'_, '_>,
        written: Name,
        id: BinderId,
        shown: Name,
        ty: Val,
        annotated: Option<TmId>,
    ) -> Cx {
        st.step(); // (as `bind_id`)
        let lvl = self.k.lvl();
        let surface = self.surface.cons(id, Some((lvl, written, None)));
        Cx {
            k: self.k.bind(st, shown, ty),
            assumed: self.assumed.clone(),
            surface,
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step_defining(
                LinEv::Bind {
                    lvl,
                    name: shown,
                    surface: self.display.written_by(id, written),
                },
                AsElaborated {
                    ty: annotated,
                    definition: None,
                },
            ),
        }
    }

    /// The variables of this context that stand for what a nested action `(← t)` of a `do` statement gave, each with the action's words.
    /// It is for a goal or a message: it goes through every binder in scope.
    pub(crate) fn nested_actions(&self, el: &Elab<'_>) -> Vec<(Lvl, String)> {
        (self.surface.innermost_first_by_id().into_iter())
            .filter(|(id, _)| id.is_generated())
            .filter_map(|(id, slot)| {
                let made = el.toks.nth_generated(id.unwritten_number()?)?;
                let action = crate::scope::nested_action_of(&made.by)?;
                Some((slot?.0, action.to_string()))
            })
            .collect()
    }

    /// The words of the nested action, if the variable at `lvl` stands for what one gave ([`Self::nested_actions`]).
    pub(crate) fn nested_action_at(&self, el: &Elab<'_>, lvl: Lvl) -> Option<String> {
        let found = self
            .nested_actions(el)
            .into_iter()
            .find(|(at, _)| *at == lvl);
        found.map(|(_, action)| action)
    }

    /// This context, told that the variable at `lvl` is the open place of a section.
    fn has_a_sections_place(&self, lvl: Lvl) -> Cx {
        let mut d = Display::clone(&self.display);
        d.sections_places.add(lvl);
        Cx {
            display: Rc::new(d),
            ..self.clone()
        }
    }

    /// What the elaborator made the variable at `lvl` for, if no binder of the text stands for it.
    pub(crate) fn made_for(&self, el: &Elab<'_>, lvl: Lvl) -> Option<MadeFor> {
        (self.display.made_for(lvl))
            .or_else(|| self.nested_action_at(el, lvl).map(MadeFor::AnAction))
            .or_else(|| self.display.a_hosts_own(lvl))
    }

    /// Where the text binds the variable at `lvl` as `_`: the place of that `_`, if the variable's innermost binder in scope is one that is written so. None for a variable
    /// that was bound with no binder of the text's ([`Self::bind_hidden`]), and for a binder that stands in no text. And the place that [`Self::passing_over`] was told.
    pub(crate) fn blank_that_binds(&self, terms: &Terms, lvl: Lvl) -> Option<Span> {
        blank_that_binds(&self.surface, &self.display, terms, lvl)
    }

    /// The innermost few variables that the text binds as `_` and by no name, the outermost first, each with [`Self::blank_that_binds`].
    pub(crate) fn bound_as_blanks(&self, terms: &Terms, few: usize) -> Vec<(Lvl, Span)> {
        let (named, blank) = (self.writable_or_generated_in(terms, true), terms.name("_"));
        let slots = self.surface.numbered().into_iter().filter_map(|it| it.2);
        let mut levels = Vec::from_iter(slots.filter(|it| it.1 == blank).map(|it| it.0.0));
        levels.extend(self.display.passed_over.iter().map(|it| it.0.0));
        levels
            .retain(|&l| named.get(l as usize) == Some(&None) && !self.display.hidden.has(Lvl(l)));
        levels.sort_unstable();
        levels.dedup();
        let few = levels.iter().skip(levels.len().saturating_sub(few));
        few.filter_map(|&l| Some((Lvl(l), self.blank_that_binds(terms, Lvl(l))?)))
            .collect()
    }

    /// The context, told that a `_` in a pattern of the text, at the place given, passes over the variable at each of these levels. It is kept in the display, not in the
    /// surface: a binder there counts for more than words. Only words read it.
    pub(crate) fn passing_over(&self, blanks: impl Iterator<Item = (Lvl, Span)>) -> Cx {
        let mut d = Display::clone(&self.display);
        d.passed_over.extend(blanks);
        Cx {
            display: Rc::new(d),
            ..self.clone()
        }
    }

    /// The context, told whose induction hypothesis the variable at each of these levels is: its field's name, or none for the record of hypotheses. `nameable`: a pattern can name a field's here. For display alone.
    pub(crate) fn with_the_hypotheses_of(
        &self,
        whose: Vec<(Lvl, Option<Name>)>,
        nameable: bool,
    ) -> Cx {
        if whose.is_empty() {
            return self.clone();
        }
        let mut d = Display::clone(&self.display);
        let one = |(l, field): (Lvl, Option<Name>)| (l, field, nameable && field.is_some());
        d.hypotheses_of.extend(whose.into_iter().map(one));
        Cx {
            display: Rc::new(d),
            ..self.clone()
        }
    }

    /// `Γ, _ : A` for an anonymous binder: a kernel slot that no written name finds.
    pub fn bind_hidden(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> Cx {
        st.step(); // (as `bind_id`)
        Cx {
            k: self.k.bind(st, name, ty),
            assumed: self.assumed.clone(),
            surface: self.surface.clone(),
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step(LinEv::Bind {
                lvl: self.k.lvl(),
                name,
                surface: None,
            }),
        }
    }

    /// `Γ, f : A` for a function being defined, while a clause of it is read with the function a variable. As [`Self::bind_hidden`], but the display is told that the text
    /// writes the binder by `name`, and only applied ([`crate::live_scope::LiveBinder::applied_only`]), and which arguments it writes in braces or leaves out: `skeleton` and `told` are
    /// [`telescope_in_hand`]'s. So a refusal shows a recursive call as it is written, `f p`, or `f {n = 0} (qa 0)` where no printed argument tells `n`.
    pub fn bind_function(
        &self,
        st: &mut Reader<'_, '_>,
        name: Name,
        ty: Val,
        skeleton: &[Option<ImplicitBinder>],
        told: &[determined::Told],
    ) -> Cx {
        let (lvl, surface) = (self.k.lvl(), Some(name));
        let lin = self.step(LinEv::Bind { lvl, name, surface });
        let bound = Cx {
            lin,
            ..self.bind_hidden(st, name, ty)
        };
        Cx {
            lin: bound.step(LinEv::AppliedOnly(lvl, telescope_in_hand(skeleton, told))),
            ..bound
        }
    }

    /// A surface binder, written `name`, that denotes a variable ALREADY in the kernel context (a
    /// clause's pattern variable standing for a field or argument the eliminator's method
    /// bound): a surface slot for level `lvl`, no kernel binder.
    pub fn alias(&self, lvl: Lvl, name: Name, id: BinderId) -> Cx {
        assert!(
            lvl.0 < self.k.lvl().0,
            "alias of a level not in the context"
        );
        let surface = self.surface.cons(id, Some((lvl, name, None)));
        Cx {
            k: self.k.clone(),
            assumed: self.assumed.clone(),
            surface,
            display: self.display.clone(),
            // (a generated name is no name to write the variable by: it keeps the one it is shown by)
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: match self.display.written_by(id, name) {
                Some(name) => self.step(LinEv::Alias { lvl, name }),
                None => self.lin.clone(),
            },
        }
    }

    /// `Γ, x : A ≔ v` with no surface slot (a definition the surface language names another
    /// way — the function being defined, while its clauses are confirmed).
    pub fn define_hidden(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val, v: Val) -> Cx {
        self.define_hidden_as(st, name, ty, v, AsElaborated::default())
    }

    /// [`Self::define_hidden`], recording `elaborated`: terms of `self` that a rule elaborated for the entry.
    pub(crate) fn define_hidden_as(
        &self,
        st: &mut Reader<'_, '_>,
        name: Name,
        ty: Val,
        v: Val,
        elaborated: AsElaborated,
    ) -> Cx {
        st.step(); // (as `bind_id`)
        Cx {
            k: self.k.define(st, name, ty, v),
            assumed: self.assumed.clone(),
            surface: self.surface.clone(),
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step_defining(
                LinEv::Bind {
                    lvl: self.k.lvl(),
                    name,
                    surface: None,
                },
                elaborated,
            ),
        }
    }

    /// A surface binder the kernel context must not see: referring to it is an error.
    /// `name`: its name, unless that is `_`. In what is printed it hides whatever else is so spelled.
    pub fn bind_phantom(&self, id: BinderId, name: Option<Name>) -> Cx {
        let mut cx = self.clone();
        cx.surface = self.surface.cons(id, None);
        if let Some(name) = name.and_then(|name| self.display.written_by(id, name)) {
            (Rc::make_mut(&mut cx.display).no_entry).push((id, name, self.lvl().0));
        }
        cx
    }

    /// [`Elab::place`], with the names that have no entry here among its `where_names`: for a text that is printed without the live names.
    fn place(&self, el: &Elab<'_>) -> Place {
        let (mut place, more) = (el.place(), self.reach().bound_with_no_entry());
        if !more.is_empty() {
            let more = more.into_iter().map(|name| el.terms().name_str(name));
            place.where_names = place.where_names.iter().cloned().chain(more).collect();
        }
        place
    }

    /// `Γ, x : A ≔ v`, with a surface slot.
    pub fn define(&self, st: &mut Reader<'_, '_>, name: Name, id: BinderId, ty: Val, v: Val) -> Cx {
        self.define_as(st, name, id, ty, v, AsElaborated::default())
    }

    /// `Γ, x : A ≔ v` for a written `let x : A = t` (`v` is `KCxt::lazy` of `t`): goals under it
    /// show the value as `t`, the term written, not as the environment holds it. `ty_tm`: the term elaborated for `A`, if it is written.
    #[allow(clippy::too_many_arguments)]
    pub fn define_shown(
        &self,
        st: &mut Reader<'_, '_>,
        name: Name,
        id: BinderId,
        ty: Val,
        v: Val,
        t: TmId,
        ty_tm: Option<TmId>,
    ) -> Cx {
        let elaborated = AsElaborated {
            ty: ty_tm,
            definition: Some(t),
        };
        self.define_as(st, name, id, ty, v, elaborated)
    }

    fn define_as(
        &self,
        st: &mut Reader<'_, '_>,
        name: Name,
        id: BinderId,
        ty: Val,
        v: Val,
        elaborated: AsElaborated,
    ) -> Cx {
        st.step(); // (as `bind_id`)
        let lvl = self.k.lvl();
        let surface = self
            .surface
            .cons(id, Some((lvl, name, elaborated.definition)));
        Cx {
            k: self.k.define(st, name, ty, v),
            assumed: self.assumed.clone(),
            surface,
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step_defining(
                LinEv::Bind {
                    lvl,
                    name,
                    surface: self.display.written_by(id, name),
                },
                elaborated,
            ),
        }
    }

    /// These written binders over another kernel context (a branch of a cofibration split the
    /// kernel's `under_cof` hands back).
    pub fn with_kernel(&self, k: KCxt) -> Cx {
        let depth = k.lvl().0;
        Cx {
            k,
            assumed: self.assumed.clone(),
            surface: self.surface.clone(),
            display: self.display.clone(),
            postponed: self.postponed.clone(),
            written: self.written.clone(),
            lin: self.step(LinEv::Kernel { depth }),
        }
    }

    /// Per kernel level of this context: what was elaborated for the entry, if a rule defined it from text and this context's steps
    /// reach back to it.
    pub(crate) fn as_elaborated(&self) -> Vec<AsElaborated> {
        let mut out = vec![None; self.k.lvl().0 as usize];
        let mut at = self.lin.as_deref();
        while let Some(l) = at {
            // (the steps come newest first: were a level ever bound twice, the newer step would be the entry's)
            if let LinEv::Bind { lvl, .. } = l.ev
                && let Some(slot @ None) = out.get_mut(lvl.0 as usize)
            {
                *slot = Some(l.elaborated);
            }
            at = l.parent.as_deref();
        }
        out.into_iter().map(Option::unwrap_or_default).collect()
    }

    /// The level and the entry of each written `let`, as [`meta::LiveLets::held`] gives them, by a pass over the context.
    pub(super) fn written_lets(&self, st: &Reader<'_, '_>) -> Vec<(u32, Val)> {
        let (n, elaborated) = (self.k.lvl().0, self.as_elaborated());
        let lets = (0..n).filter(|l| elaborated[*l as usize].definition.is_some());
        lets.map(|l| (l, self.k.value(st, n - 1 - l))).collect()
    }

    /// The entry at `level` is a tuple that a `let` takes apart.
    pub(crate) fn with_the_whole(&self, level: Lvl, whole: TmId) -> Cx {
        let mut display = Display::clone(&self.display);
        display.wholes.push((level, whole));
        Cx {
            display: Rc::new(display),
            ..self.clone()
        }
    }

    /// This context with the binders at `hidden` left out of printed goal contexts, those at
    /// `matched` marked as an enclosing `elim`'s scrutinee and those at `unnamed_hyps` left out of
    /// holes' spines (see [`Display`]); earlier such marks stay.
    pub fn displaying(
        &self,
        hidden: impl IntoIterator<Item = Lvl>,
        matched: impl IntoIterator<Item = Lvl>,
        unnamed_hyps: impl IntoIterator<Item = Lvl>,
    ) -> Cx {
        self.displaying_a_clause(hidden, matched, unnamed_hyps, Default::default())
    }

    /// [`Self::displaying`], at a leaf of a function's match. `arguments`: what the signature calls each, and the variable that it is here, if it is one. `so_named`: the variables in view that have
    /// one of those names.
    pub(crate) fn displaying_a_clause(
        &self,
        hidden: impl IntoIterator<Item = Lvl>,
        matched: impl IntoIterator<Item = Lvl>,
        unnamed_hyps: impl IntoIterator<Item = Lvl>,
        (arguments, so_named): ArgumentsAtALeaf,
    ) -> Cx {
        let mut d = Display::clone(&self.display);
        let mut hidden = hidden.into_iter().peekable();
        let nothing = hidden.peek().is_none();
        let newly: Vec<Lvl> = hidden.filter(|l| d.hidden.add(*l)).collect();
        let here = self.lvl();
        for (name, is) in arguments {
            // (If nothing is hidden, each argument still is its first binder, and counts as told there. So no step is wanted, which could move the count of steps.)
            let told = is.filter(|_| nothing).unwrap_or(here);
            d.claimed.push(Claimed { name, is, told });
        }
        let turned = |(l, name)| {
            let now = d.gives_way(l, name, here);
            (now != self.display.gives_way(l, name, here)).then_some((l, Some(now)))
        };
        let turned: Vec<_> = so_named.into_iter().filter_map(turned).collect();
        let run = (unnamed_hyps.into_iter())
            .filter(|l| d.unnamed.add(*l))
            .collect();
        d.unnamed_hyps.extend(run);
        for l in matched {
            d.matched.add(l);
        }
        Cx {
            display: Rc::new(d),
            lin: if newly.is_empty() && turned.is_empty() {
                self.lin.clone()
            } else {
                let hidden = newly.into_iter().map(|l| (l, None));
                self.step(LinEv::Hide(hidden.chain(turned).collect()))
            },
            ..self.clone()
        }
    }

    /// This context, before a match binds arguments that are called `names`: only a leaf knows which variables they are.
    pub(crate) fn before_a_match(&self, names: impl Iterator<Item = Name>) -> Cx {
        let claimed = |name: &Name| self.display.claimed.iter().any(|it| it.name == *name);
        self.claiming(names.filter(claimed), Claimed::NOT_KNOWN)
    }

    /// This context, before it binds the argument that the signature in hand calls `name`.
    pub(crate) fn before_the_argument(&self, name: Name) -> Cx {
        self.claiming([name], Some(self.lvl()))
    }

    /// This context, told that `names` are [`Claimed`].
    pub(crate) fn claiming(&self, names: impl IntoIterator<Item = Name>, is: Option<Lvl>) -> Cx {
        let (mut cx, told) = (self.clone(), self.lvl());
        let d = Rc::make_mut(&mut cx.display);
        (names.into_iter()).for_each(|name| d.claimed.push(Claimed { name, is, told }));
        cx
    }

    /// This context with the binders at `own` marked as left behind by what is made beneath (see [`Display`]); earlier marks stay.
    pub(crate) fn leaving_behind(&self, own: impl IntoIterator<Item = Lvl>) -> Cx {
        let mut d = Display::clone(&self.display);
        for l in own {
            d.leaves_some_behind |= d.left_behind.add(l);
        }
        Cx {
            display: Rc::new(d),
            ..self.clone()
        }
    }

    /// Whether what is made here leaves the entry at `level` behind ([`Display`]).
    pub(crate) fn leaves_behind(&self, level: Lvl) -> bool {
        self.display.left_behind.has(level)
    }

    /// A flag per level: `false` at the entries that what is made here leaves behind ([`Display`]). `None` if there are none.
    pub(crate) fn but_left_behind(&self) -> Option<Vec<bool>> {
        (self.display.leaves_some_behind).then(|| {
            (0..self.k.lvl().0)
                .map(|l| !self.display.left_behind.has(Lvl(l)))
                .collect()
        })
    }

    /// The surface slot of the written variable bound by `id` (`None`: no such binder is in scope
    /// here. A checked file's or an entry's groups are refused for that before they are elaborated,
    /// `session/entry.rs` `check_group`; for a module elaborated as an import `kernel_ix`'s `expect`
    /// is what stands there, inside the declaration's task: that one declaration's internal error).
    fn slot(&self, id: BinderId) -> Option<Option<(Lvl, Name, Option<TmId>)>> {
        self.surface.by_id(id)
    }

    /// The kernel index of surface variable `ix`, or `None` for a phantom.
    pub fn kernel_ix(&self, ix: BinderId) -> Option<antt_terms::syntax::Ix> {
        let (lvl, _, _) = self
            .slot(ix)
            .expect("a scoped variable has a surface slot")?;
        Some(antt_terms::syntax::Ix(self.k.lvl().0 - 1 - lvl.0))
    }

    /// Each binder of the text that is in scope and has an entry, with that entry's level.
    pub(crate) fn names_by_level(&self) -> Vec<(u32, BinderId)> {
        (self.surface.innermost_first_by_id().into_iter())
            .filter_map(|(id, slot)| Some((slot?.0.0, id)))
            .collect()
    }

    /// What the text here can write, to be asked about later.
    pub(crate) fn reach(&self) -> Reach {
        Reach {
            surface: self.surface.clone(),
            display: self.display.clone(),
        }
    }

    /// The kernel index and type of surface variable `ix`, or `None` for a phantom.
    pub fn local(
        &self,
        st: &Reader<'_, '_>,
        ix: BinderId,
    ) -> Option<(antt_terms::syntax::Ix, Val)> {
        let i = self.kernel_ix(ix)?;
        let ty = self
            .k
            .lookup(st, i.0)
            .expect("a scoped variable is bound in the context")
            .ty;
        Some((i, ty))
    }

    /// A goal's record of this context: its binders, what is assumed here (`given i = 0`), a
    /// path case's prescribed boundary, and `goal` (a type here, if one is given) printed by the
    /// same names — so that a binder the context lists as `xs` is `xs` in the goal too.
    pub fn show_goal(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        goal: Option<Val>,
        faces: &[GoalFace],
        hole: Span,
    ) -> Rendered {
        let _of_it = el.seen.printing_a_goal(hole);
        self.render(st, el, goal, faces, hole)
    }

    /// Per kernel level, the name the body here can WRITE that binder by, if any: the name of
    /// its innermost surface slot (§3.4), unless an inner surface binder has the same name
    /// (shadowed), it is `_`, or a goal here leaves the binder out (a matched variable the cases
    /// may not use). A binder with none — an argument this clause's pattern does not name, an
    /// unnamed hypothesis or constructor field, an implicit the body did not bind, the compiler's
    /// own definitions — is out of the body's reach.
    pub(crate) fn writable(&self, el: &Elab<'_>) -> Vec<Option<Name>> {
        let all = self.reach().writable_in(el.terms(), self.k.lvl().0);
        all.into_iter().map(|w| w.map(|(name, _)| name)).collect()
    }

    /// What [`Self::writable_in`] gives at each of `levels` (`None` is a proof, which has no name). If the context notes names
    /// ([`Elab::root`]), only those levels are looked at; if [`surface::Surface::named_at`] cannot tell one of them, `writable_in` answers
    /// for all.
    pub(crate) fn writable_at_levels(
        &self,
        terms: &Terms,
        levels: &[Option<u32>],
    ) -> Vec<Option<(Name, BinderId)>> {
        let (n, blank) = (self.k.lvl().0, terms.name("_"));
        let through_every_binder = || {
            let all = self.writable_in(terms);
            let at = |l: u32| all.get(l as usize).copied().flatten();
            levels.iter().map(|l| l.and_then(at)).collect::<Vec<_>>()
        };
        let at = |l: &Option<u32>| match *l {
            None => Some(None),
            Some(l) => {
                let shown = l < n && !self.display.hidden.has(Lvl(l));
                Some(self.surface.named_at(l, n, blank)?.filter(|_| shown))
            }
        };
        let noted: Option<Vec<_>> = levels.iter().map(at).collect();
        #[cfg(test)]
        crate::elab::count_the_way(noted.as_ref().map(|noted| *noted == through_every_binder()));
        noted.unwrap_or_else(through_every_binder)
    }

    /// The name of a definition of this context that the text here can write and whose value is the variable at `level` itself, the innermost such: `n ≔ k`, which is what a match
    /// makes of a pattern's name whose own binder has gone (matches §20.7a). Written where `k` is wanted, it is `k`.
    pub(crate) fn written_by_a_definition(
        &self,
        st: &mut Reader<'_, '_>,
        level: u32,
    ) -> Option<(Name, BinderId)> {
        let n = self.k.lvl().0;
        let names = self.writable_in(st.ts);
        (level + 1..n).rev().find_map(|defined| {
            let name = names.get(defined as usize).copied().flatten()?;
            let value = st.force(self.k.value(st, n - 1 - defined)).v;
            (st.var_lvl(value) == Some(Lvl(level))).then_some(name)
        })
    }

    /// [`Self::writable`] by the binders' own names, whatever a host lends them under; with each name, its binder's id.
    pub(crate) fn writable_in(&self, terms: &Terms) -> Vec<Option<(Name, BinderId)>> {
        self.writable_or_generated_in(terms, false)
    }

    /// [`Self::writable_in`]; `also_generated`: with the binders whose names a front end generated. No text writes such a name, but whoever built the tree can cite the binder:
    /// so it is in a tactic's reach.
    pub(crate) fn writable_or_generated_in(
        &self,
        terms: &Terms,
        also_generated: bool,
    ) -> Vec<Option<(Name, BinderId)>> {
        let n = self.k.lvl().0;
        let who = match also_generated {
            true => Who::ItsBuilder,
            false => Who::TheTree,
        };
        writable_by(&self.surface, &self.display, n, terms, who)
    }

    /// [`Self::show_term`] for a message that holds `terms` against each other: all by ONE assignment of names, as a goal record's
    /// lines are. `capped`: each may be of any size, and is printed no further than a message quotes
    /// ([`crate::report::PRINT_CAP`]), the cut marked. Else as far as a report lists a term ([`crate::report::TERM_CAP`]), as a beginning ([`Beginnings`]). With each text, the names that the print gave to those of `levels` that its
    /// term mentions (a hidden entry has a name only during a print that mentions it or one inside it; this print keeps the names
    /// it settled in its scope, where they are read); then the name of every level of the context after the print. Reads the
    /// terms only; no step is counted.
    pub(crate) fn show_terms_naming(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        terms: &[TmId],
        levels: &[Lvl],
        capped: bool,
    ) -> (Vec<(Part, Vec<String>)>, ContextNames) {
        let most = el.beginnings.get().unwrap_or(crate::report::TERM_CAP);
        let beginnings = (!capped).then_some(most);
        let cap = beginnings.or(capped.then_some(crate::report::PRINT_CAP));
        let (mut shown, names) = self.show_terms_naming_as_far_as(st, el, terms, levels, cap);
        for (text, _) in shown.iter_mut().filter(|_| beginnings.is_some()) {
            *text = match std::mem::replace(text, Part::Words("".into())) {
                Part::Term(term) => std::sync::Arc::unwrap_or_clone(term)
                    .as_a_beginning()
                    .into(),
                other => other,
            };
        }
        (shown, names)
    }

    /// [`Self::show_terms_naming`], each term printed no further than `cap` bytes.
    fn show_terms_naming_as_far_as(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        terms: &[TmId],
        levels: &[Lvl],
        cap: Option<usize>,
    ) -> (Vec<(Part, Vec<String>)>, ContextNames) {
        terms.iter().for_each(|&t| el.seen.printed(t));
        let depth = self.k.lvl().0;
        let shared = read_again::Shared::default();
        let around = (el.look_ups.reads_types_back.take()).then(|| {
            let there = Some(el.at_a_hover(self)).filter(|it| it.is_in_one_case())?;
            el.around((self, st), (&there, &shared), el.ambient_at(self), terms)
        });
        let reader = around.flatten().map(|around| {
            let at = (el.hover_place(), el.metas.level_names(&el.level_names));
            read_again::ReadsAgain::new((el.seen, &shared), around, at)
        });
        let mut pens = self.pens_for(st, (el, el.seen), &el.place());
        if let Some(reader) = &reader {
            pens.copier = pens.copier.asking_of_instances(reader);
        }
        let pens = match cap {
            Some(cap) => pens.with_output_cap(cap),
            None => pens,
        };
        self.by_live_names(st, el, terms, depth, |scope, mentioned| {
            // (the names this print settles stay in the scope, so that they can be read)
            let texts = pens.copy_keeping_the_names(scope, depth, terms, &mentioned);
            if reader.is_some() {
                (el.look_ups.all_were_read).set(!pens.copier.left_one_unread());
            }
            let named = |t: TmId| {
                // (by what the print shows: what is left out of a metavariable's arguments needs no explaining)
                let mut shown: Set<u32> = Set::default();
                let left_out = |l: u32| !scope.writable(l as usize);
                derived::free_levels_shown(el.terms(), t, depth, &left_out, &mut |l| {
                    shown.insert(l);
                });
                let mut named: Vec<String> = Vec::new();
                for l in levels {
                    if shown.contains(&l.0) {
                        let n = scope.name(l.0 as usize).to_string();
                        if !named.contains(&n) {
                            named.push(n);
                        }
                    }
                }
                named
            };
            let shown = (texts.into_iter().zip(terms)).map(|(text, &t)| (text, named(t)));
            let shown = shown.collect();
            let mut names = ContextNames::of(scope, depth as usize);
            names.helpers = el.helpers_for(self, terms);
            (shown, names)
        })
    }

    /// The context levels of the induction hypotheses no pattern has named (see [`Display`]).
    pub(crate) fn unnamed_hyp_levels(&self) -> Vec<Lvl> {
        self.display.unnamed_hyps.in_order()
    }
    /// Per kernel level, `false` at the induction-hypothesis entries no name denotes (see
    /// [`Display`]) and `true` elsewhere: what a hole's placeholder starts from
    /// ([`meta::MetaCxt::hole`]).
    pub(crate) fn but_unnamed_hypotheses(&self) -> Vec<bool> {
        (0..self.k.lvl().0)
            .map(|l| !self.display.unnamed.has(Lvl(l)) && !self.display.left_behind.has(Lvl(l)))
            .collect()
    }

    /// Terms that stand in this context or beneath `beneath`, binders that no text writes (each by its binder's name, with its kind), all shown by ONE assignment of names, the
    /// display's: of each term, how many of `beneath` it stands under. With them the names, of the context's variables and then of `beneath`. Every variable gets its name, as
    /// in a goal, also one that has none until something shows it: so one name is one variable throughout the message that quotes these. No step is counted.
    pub(crate) fn show_beneath(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        beneath: &[(Name, LevelKind)],
        terms: &[(usize, TmId)],
    ) -> (Vec<Part>, ContextNames) {
        terms.iter().for_each(|(_, t)| el.seen.printed(*t));
        let depth = self.k.lvl().0 as usize;
        let (pens, mut names) = self.settle(st, el);
        let pens = pens.with_output_cap(antt_text::print::SHOWN_BYTES);
        let scope = names.scope();
        for (name, kind) in beneath {
            let hint = el.terms().name_str(*name);
            scope.push(&crate::live_scope::LiveBinder {
                // (it gets its name as one that has none of its own does, after the context's variables: so those are shown as a goal at the place shows them)
                proper: false,
                hint,
                written: false,
                hidden: false,
                gives_way: false,
                applied_only: false,
                telescope: None,
                age: 0,
                shadows: Vec::new(),
                record: None,
                waits: false,
                kind: *kind,
                instance: None,
                part_of: None,
            });
        }
        let unnamed: Vec<usize> = (0..scope.depth()).filter(|&l| !scope.shown(l)).collect();
        let asked: Vec<(usize, TmId)> = terms.iter().map(|(k, t)| (depth + k, *t)).collect();
        let shown = scope.show_prefixes_beneath(
            &pens.copier,
            &asked,
            &unnamed,
            depth,
            |names, floor, beside, t| {
                // (a refusal of the kernel's may be about the very thing that a print leaves out, such as a level)
                Part::from(pens.copy(names, floor, beside, t)).of_a_term_that_failed_its_check()
            },
        );
        let mut names = ContextNames::of(scope, depth + beneath.len());
        names.helpers = el.helpers_for(self, &Vec::from_iter(terms.iter().map(|it| it.1)));
        (shown, names)
    }

    /// Display names for this context: its lineage replayed into a fresh [`LiveNames`] (the
    /// procedure hover keeps live, so a binder reads alike in a goal, a message and a hover),
    /// with the printer and the copier to use them with ([`Pens`]).
    fn settle<'e, 'a>(
        &self,
        st: &mut Reader<'_, '_>,
        el: &'e Elab<'a>,
    ) -> (Pens<'e>, LiveNames<'a>) {
        self.settle_at(st, el, &el.place())
    }

    /// [`Self::settle`], with the copier set up for `place`: the declaration's own ([`Elab::place`]), with what one text's place adds to it.
    fn settle_at<'e, 'a>(
        &self,
        st: &mut Reader<'_, '_>,
        el: &'e Elab<'a>,
        place: &Place,
    ) -> (Pens<'e>, LiveNames<'a>) {
        self.settle_for(st, (el, el.seen), place)
    }

    /// [`Self::settle_at`], with the copier of `seen`.
    fn settle_for<'e, 'a>(
        &self,
        st: &mut Reader<'_, '_>,
        (el, seen): (&'e Elab<'a>, seen::Seen<'a>),
        place: &Place,
    ) -> (Pens<'e>, LiveNames<'a>) {
        let pens = self.pens_for(st, (el, seen), place);
        (pens, LiveNames::of(self, st, el))
    }

    /// What `show` makes of the names of this context, to which the names that the last such print had are moved. What it changes is taken back.
    fn by_live_names<'a, R>(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'a>,
        terms: &[TmId],
        depth: u32,
        show: impl FnOnce(&mut crate::live_scope::LiveScope<'a>, Vec<usize>) -> R,
    ) -> R {
        let here = el.brought_here();
        let same = |it: &(seen::Seen<'a>, BroughtHere, _)| {
            it.0.lists_as(el.seen) && std::sync::Arc::ptr_eq(&it.1.words, &here.words)
        };
        let kept = el.names_of_prints.take().filter(same).map(|it| it.2);
        let mut names = kept.unwrap_or_else(|| {
            let levels = el.metas.level_names(&el.level_names);
            LiveNames::new(levels, el.seen, here.clone(), None)
        });
        names.sync(self, st, el);
        debug_assert!(
            self.lvl().0 > 300 || {
                let mut fresh = LiveNames::of(self, st, el);
                let (live, fresh) = (names.scope(), fresh.scope());
                let alike = |l| {
                    live.shown(l) == fresh.shown(l)
                        && (!live.shown(l) || live.name(l) == fresh.name(l))
                };
                (0..self.lvl().0 as usize).all(alike)
            },
            "the names that prints keep live drifted from a fresh replay"
        );
        let (scope, mut records) = (names.scope(), types_at_sight(&self.k, st, terms, depth));
        let before = scope.checkpoint();
        scope.swap_records(&mut records);
        let mentioned = unnamed_mentioned(scope, el.terms(), terms, depth);
        let shown = show(scope, mentioned);
        scope.restore(before);
        scope.swap_records(&mut records);
        el.names_of_prints.set(Some((el.seen, here, names)));
        shown
    }

    fn pens_for<'e, 'a>(
        &self,
        st: &mut Reader<'_, '_>,
        (el, seen): (&'e Elab<'a>, seen::Seen<'a>),
        place: &Place,
    ) -> Pens<'e> {
        el.note_reads(st);
        let levels = el.metas.level_names(&el.level_names);
        #[expect(
            clippy::disallowed_methods,
            reason = "every caller calls Seen::printed on what it prints"
        )]
        let printer = (el.seen.printer().with_level_names(levels.clone()))
            .numbering_the_metavariables(el.metas.numbers());
        #[expect(
            clippy::disallowed_methods,
            reason = "every caller calls Seen::printed on what it copies"
        )]
        let copier = (seen.at_place(seen.copier(), place)).with_level_names(levels);
        let (depth, no_entry) = (self.lvl().0, self.reach().bound_with_no_entry());
        let helpers = std::cell::OnceCell::new();
        let names_them = !(el.where_names.is_empty() || place.untried);
        let copier = copier.naming_local_functions(names_them.then(|| {
            Box::new(move |t, standing| {
                let helpers = helpers.get_or_init(|| el.helpers_in_view(depth, &no_entry));
                shown_helpers::call_of(seen, helpers, (t, standing))
            }) as _
        }));
        Pens { printer, copier }
    }

    /// What stands at the head of the type of this context's variable at `level`, as far as that is known by now
    /// ([`record_of_a_type_by_now`]; `antt_text::copy::Variables::record`).
    fn record_of_the_variable(
        &self,
        st: &Reader<'_, '_>,
        el: &Elab<'_>,
        level: u32,
    ) -> Option<antt_text::copy::TypeHead> {
        let index = self.k.lvl().0.checked_sub(1 + level)?;
        record_of_a_type_by_now(st, &el.metas, el.terms(), self.k.lookup(st, index)?.ty)
    }

    /// What the `open` line of `o` opened, before its projections, as a term of this context, with its type.
    fn opened_head(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        o: &crate::scope::OpenedHere,
    ) -> Option<(TmId, Val)> {
        let (ts, n) = (el.terms(), self.k.lvl().0);
        let var = |level: u32| {
            let index = antt_terms::syntax::Ix(n.checked_sub(1 + level)?);
            Some(ts.add(Tm::Var(index)))
        };
        match o.head {
            crate::scope::OpenedFrom::Lent
            | crate::scope::OpenedFrom::Used(..)
            | crate::scope::OpenedFrom::UsedBehind(_) => None,
            crate::scope::OpenedFrom::Parameter(k) => {
                Some((var(k)?, self.k.lookup(st, n.checked_sub(1 + k)?)?.ty))
            }
            crate::scope::OpenedFrom::Global(g) => {
                let row = el.seen.row(g);
                let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                    return None;
                };
                // (at the blocks' own levels and variables, if it was declared under some of the blocks)
                let shared = row.module.shared_with(&el.place().blocks);
                let (levels, variables) = shared.unwrap_or((0, 0));
                if el.def_read(d)?.level_params != levels {
                    return None;
                }
                let own = |j| ts.level(antt_text::copy::own_level(&el.level_bounds, j));
                let levels: Vec<_> = (0..levels).map(own).collect();
                let head = ts.add(Tm::Def(d, ts.level_args(&levels)));
                let head =
                    (0..variables).try_fold(head, |f, k| Some(ts.add(Tm::App(f, var(k)?))))?;
                Some((head, self.k.infer(st, head).ok()?))
            }
        }
    }

    /// The definition of which `ty` is a call, if its body leads to a record type, declared or not. Bodies are read under λs, `let`s and arguments, from one definition on to the next.
    fn names_a_record(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, ty: Val) -> Option<DefId> {
        let call = Some(st.through_solutions(ty)).filter(|it| it.glued)?;
        let head = st.spine(call.v).head;
        let (d, _) = st.reference(head)?;
        let mut body = el.seen.def_body_read(d)?.term()?;
        loop {
            match el.terms().get(body) {
                Tm::Lam(_, under) | Tm::App(under, _) | Tm::Let(.., under) => body = under,
                Tm::Def(next, _) => body = el.seen.def_body_read(next)?.term()?,
                Tm::RecordTy(..) | Tm::RecTy(_) => return Some(d),
                _ => return None,
            }
        }
    }

    /// The fields of `t : ty` that can be projected here, each with its type at `t`, and the declared record that they are of. `known`: `ty` is known to be a record type, and is computed to that. Else only a
    /// declared record that stands at its head as it is has fields: nothing is unfolded, and a record type with no name shows its own.
    /// `parts`: the parts of a `×` type count as fields too.
    fn fields_of(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        (t, mut ty): (TmId, Val),
        (known, parts): (bool, bool),
    ) -> (Option<RecordId>, Vec<FieldAt>) {
        let (mut tele, declared) = loop {
            let head = match known {
                true => view(st, ty),
                false => view_unless_defined(st, ty),
            };
            match head {
                View::Labeled(tele) if known => break (tele, None),
                View::RecTy(tele) if parts => break (tele, None),
                View::Record { id, app } => {
                    el.record_read(id);
                    break (Tele::of(app.whole), Some(id));
                }
                View::SubTy([of, ..]) => ty = of,
                _ => return (None, Vec::new()),
            }
        };
        let mut fields = Vec::new();
        for k in 0.. {
            let Some((field, ty)) = tele.next(st) else {
                break;
            };
            if !declared.is_some_and(|id| el.field_is_hidden(id, k)) {
                fields.push((field, ty, k));
            }
            let earlier = self.k.lazy(st, el.terms().add(Tm::Proj(t, field)));
            tele = tele.advance(earlier);
        }
        (declared, fields)
    }

    /// The goal record of this context: one entry per binder, outermost first but behind those that its type
    /// names — all entries, the assumed cofibration, the boundary and
    /// the goal by ONE assignment of display names, in which the binders the body can write keep
    /// their names as written and the others (told apart by primes where they would collide) are
    /// marked not in scope; a `let`-bound variable with its value as the context holds it,
    /// `x ≔ v : A` (an index variable that a match has solved is such:
    /// `n ≔ suc m` inside the case that made it so); left out: the binders `display` hides
    /// (superseded by a match) and definitions the body cannot name. A hidden binder is shown
    /// after all when a shown type, value, assumption or the goal mentions it, rather than let a
    /// name dangle; such a definition is shown by its value there, and has a line only where that would be too large.
    /// Types, values and the goal are shown as the elaborator holds them, definitions
    /// folded (`Shown.glued`; the unfolded normal form is not read back: unbounded, it could cost
    /// the declaration its step budget — s7 §7.2 "As built") except the index unifier's toolkit,
    /// which `tidy` computes away where that leaves a smaller term.
    fn render(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        goal: Option<Val>,
        // the faces the term at the hole must extend, each read back already, at this depth,
        // under its face: (cofibration, value), printed by the same names
        faces: &[GoalFace],
        hole: Span,
    ) -> Rendered {
        let n = self.k.lvl().0;
        let terms = el.terms();
        // (legibly: a solved implicit shown as its solution, not as `?m`; an earlier case's hole
        // as the hole, here and in every term below)
        // (how many lines of this goal have lost the whole grant, and a sixteenth)
        let too_large = std::cell::Cell::new([0u32; 2]);
        let writable = self.writable(el);
        // A face's value that names a variable which no text can write (a hypothesis of the recursion, its `Below` record, an equation's proof) cannot be pasted back. Such a face is listed by the
        // function's own call there ([`PFace::call`]), if that names fewer such: `i = 0 ↦ g (n2 (n1 t))` for `λ y. twice ht y` (matches §16.6 (b)). By this record's own means: the walk that decides below who
        // gets a line, and `writable`, by which a line is marked "not in scope". (A definition that no text can name is shown by its value, and is no such variable.)
        // (The function itself stands as a variable meanwhile, with no binder in the text: the text writes it by its own name, unless a nearer binder of that spelling hides it.)
        let stands_for_a_function = |l: u32| el.amb.opaque_fns.iter().any(|f| f.1.0 == l);
        let is_a_function_in_hand = |l: u32| {
            let hidden = |name: &str| {
                (writable.iter().flatten()).any(|written| &*terms.name_str(*written) == name)
            };
            let shown = |f: &OpaqueFn| terms.name_str(el.name_in_hand(f.0));
            (el.amb.opaque_fns.iter()).any(|f| f.1.0 == l && !hidden(&shown(f)))
        };
        let what_no_text_can_write = |st: &mut Reader<'_, '_>, t: TmId| {
            let mut unwritable: Vec<u32> = Vec::new();
            crate::elab::shows::derived::free_levels(terms, t, n, &mut |l| {
                if writable.get(l as usize).is_some_and(Option::is_none)
                    && !is_a_function_in_hand(l)
                {
                    unwritable.push(l);
                }
            });
            unwritable.retain(|&l| st.var_lvl(self.k.value(st, n - 1 - l)) == Some(Lvl(l)));
            unwritable.sort_unstable();
            unwritable.dedup();
            unwritable
        };
        // (The call may itself name such a variable: an implicit argument that the clause passes over, which the value names too. It is listed where it names FEWER: none that the value does not, and
        // not all that the value does.)
        let by_its_call: Vec<bool> = (faces.iter())
            .map(|(_, value, call)| {
                call.is_some_and(|call| {
                    let (of_the_value, of_the_call) = (
                        what_no_text_can_write(st, *value),
                        what_no_text_can_write(st, call),
                    );
                    of_the_call.len() < of_the_value.len()
                        && of_the_call.iter().all(|l| of_the_value.contains(l))
                })
            })
            .collect();
        let faces: Vec<(TmId, TmId)> = (faces.iter().zip(&by_its_call))
            .map(
                |((c, value, call), by_its_call)| match (by_its_call, call) {
                    (true, Some(call)) => (*c, *call),
                    _ => (*c, *value),
                },
            )
            .collect();
        let faces = &faces[..];
        let granted = || {
            let [whole, sixteenth] = too_large.get();
            if whole < MOST_TOO_LARGE && el.lines_too_large.get() < MOST_TOO_LARGE_IN_ALL {
                LINE_GRANTS[0]
            } else if sixteenth < MOST_AT_A_SIXTEENTH {
                LINE_GRANTS[1]
            } else {
                LINE_GRANTS[2]
            }
        };
        let lost = |steps: u64| {
            let [whole, sixteenth] = too_large.get();
            if steps == LINE_GRANTS[0] {
                el.lines_too_large.set(el.lines_too_large.get() + 1);
                too_large.set([whole + 1, sixteenth]);
            } else if steps == LINE_GRANTS[1] {
                too_large.set([whole, sixteenth + 1]);
            }
        };
        // (The graphs of one record have one grant among them: see `shown`. Each type that comes to its graph has lost a try or two at its tree, of
        // [`SHOWN_STEPS`] steps each: so a reading is charged a sixteenth of the grant at the least, and a record with hundreds of such lines does not cost its declaration
        // the step limit.)
        let graphs_steps = std::cell::Cell::new(SHOWN_STEPS);
        // (what the last reading as a tree had written out when its steps were spent: a line shows the beginning of that)
        let so_far: std::cell::Cell<Option<TmId>> = Default::default();
        let or_so_far = |read: Result<TmId, TmId>| read.map_err(|cut| so_far.set(Some(cut))).ok();
        // The written `let`s are shown by their names, as the context's own lines show them (`written_let` below): in a line, those that stand above it.
        let lets = self.lets_to_show(st, &writable, true);
        // A term that is the definition of one is named too.
        let definitions = (lets.as_ref())
            .map(|lets| meta::LetsAsWritten::of(self, st, &el.metas, &|l| lets.has(l)))
            .map(std::cell::RefCell::new);
        let named_in = |st: &mut Reader<'_, '_>, t: TmId, below: u32| match &definitions {
            Some(lets) => {
                (lets.borrow_mut()).named_in((terms, &el.metas), st, (t, n), &|l| l < below)
            }
            None => t,
        };
        let naming = |st: &mut Reader<'_, '_>, v, below: u32, steps: u64| {
            read_back_to_show_naming(&self.k, st, v, &[], (lets.as_ref(), below), steps)
                .map(|t| named_in(st, t, below))
        };
        // (`below`: the level below which `let`s are named; `a_graph`: read as a graph, in which only their definitions are named)
        let read_back =
            |this: &Self, st: &mut Reader<'_, '_>, v: Val, (below, a_graph): (u32, bool)| {
                if !a_graph {
                    return or_so_far(naming(st, (None, v), below, SHOWN_STEPS));
                }
                let (granted, before) = (graphs_steps.get(), st.steps());
                if granted == 0 {
                    return None;
                }
                let graph = read_back_a_graph_to_show(&this.k, st, v, &[], (None, None), granted);
                let charged = (st.steps() - before).max(SHOWN_STEPS / 16);
                graphs_steps.set(granted.saturating_sub(charged));
                let graph = graph.map(|t| named_in(st, t, below))?;
                // (what a blank keeps from being left out is left out beside its variable)
                let bound = |st: &mut Reader<'_, '_>| {
                    let unwritable = Vec::from_iter(writable.iter().map(Option::is_none));
                    let once = &mut blanks_bound_once::Kept::over(terms);
                    el.bound_once(st, once, (graph, n), true, &unwritable)
                };
                match this.is_written_whole(st, el, graph) {
                    true => Some(graph),
                    false => bound(st).filter(|t| this.is_written_whole(st, el, *t)),
                }
            };
        let read_as_a_graph = std::cell::Cell::new(false);
        // A type that is too large with the `let`s named is read as the graph that it is, and the graph is taken if its text is whole. A print costs what it
        // writes: so a type whose size lies in what the text leaves out is shown as one would write it, whatever its tree. Where the text would be
        // cut, what is large is written. After the `let`s: a name that the author wrote says more than what it stands for, and what it stands for may name a variable
        // that a later binder hides. Not under an earlier case or its hole: what makes a term legible there walks it as a tree ([`tidy::tidy`]).
        let shown = |this: &Self, st: &mut Reader<'_, '_>, v: Val, below: u32| {
            read_back(this, st, v, (below, false)).or_else(|| {
                read_as_a_graph.set(true);
                read_back(this, st, v, (below, true))
            })
        };
        // (What the text writes for what it cannot write, as it reads now: asked once for the whole record, when first wanted. Reading it counts steps.)
        let of_a_goal = || WrittenHere::of_a_goal(self.k.env());
        let written_now = of_a_goal();
        let legible_as = |this: &Self, st: &mut Reader<'_, '_>, t: TmId, is: InARecord| {
            let t = tidy::tidy(el, &this.k, st, t);
            this.put_in_a_record(el, st, &written_now, true, (n, t), is)
        };
        let legible = |this: &Self, st: &mut Reader<'_, '_>, t: TmId| {
            legible_as(this, st, t, InARecord::Type)
        };
        let goal_tm: Option<TmId> = match goal.map(|v| (v, shown(self, st, v, n))) {
            // (Too large to write out as a tree, with the written `let`s named too. It is read as the hole's placeholder has it read, with each part that stands at
            // several places bound once by a `let`. The computed form is then made of that term.)
            Some((v, None)) => {
                let shared = with_its_sharing(&self.k, st, v);
                // The reader bounds the term as a graph, not as a tree: a function type or a record type at a type's place gets no `let`, and stands as one node
                // at each of its places. The text writes it at each, and the goal's small tasks evaluate it at each; and that the plain text is not whole has been
                // seen above. So a term that is larger than [`SHOWN_STEPS`] nodes as a tree is not shown. (The record's other walks remember the nodes that they
                // have met, or a graph could not be shown at all.)
                let fits =
                    |t: &TmId| termmap::size_at_most(terms, *t, SHOWN_STEPS as usize).is_some();
                match shared.filter(fits) {
                    Some(shared) => Some(shared),
                    None => return Rendered::not_shown(),
                }
            }
            // (so too one whose plain text would be cut, if that makes it whole)
            Some((v, Some(read)))
                if termmap::size_at_most(terms, read, 1 << 12).is_none()
                    && !self.is_written_whole(st, el, read) =>
            {
                let shared =
                    with_its_sharing(&self.k, st, v).filter(|t| self.is_written_whole(st, el, *t));
                shared.or(Some(read))
            }
            Some((_, read)) => read,
            None => None,
        };
        let goal: Option<TmId> = goal_tm.map(|t| legible(self, st, t));
        struct Line {
            shown: bool,
            /// shown only because something shown mentions it
            if_mentioned: bool,
            anon: bool,
            /// anonymous, and named only because something shown mentions it
            named_if_mentioned: bool,
            kind: EntryKind,
            ty: Option<TmId>,
            /// the value's term and the depth it is scoped at
            value: Option<(TmId, u32)>,
            /// Its type, or else (`true`) its value, took more than so many steps to write out: the line says so, and the rest of the goal is shown.
            too_large: Option<(bool, u64)>,
            /// of a line whose type is too large: [`the_beginning_of`] the type. It is printed, and what it mentions has a line; nothing else is done with it
            begins: Option<TmId>,
        }
        let mut lines: Vec<Line> = Vec::with_capacity(n as usize);
        let binders = (!el.patterns.is_empty()).then(|| self.writable_in(terms));
        for lvl in 0..n {
            let b = self.k.lookup(st, n - 1 - lvl).expect("in range");
            // (where the patterns name a marked definition, a variable of an empty record type that no text can name has a line only if something mentions it)
            let no_line = binders.is_some() && writable[lvl as usize].is_none() && {
                let ty = st.head_in_a_share(b.ty);
                (st.record_tele(ty)).is_some_and(|fields| fields.remaining(st) == 0)
            };
            lines.push(Line {
                // (a function in hand has a line only where something mentions it and it cannot be written: below)
                shown: !self.display.hidden.has(Lvl(lvl))
                    && !no_line
                    && !stands_for_a_function(lvl)
                    && !self.is_shown_as_a_part(Lvl(lvl))
                    && self.written.private_part(Lvl(lvl)).is_none(),
                if_mentioned: false,
                anon: writable[lvl as usize].is_none() && &*terms.name_str(b.name) == "_",
                named_if_mentioned: false,
                kind: EntryKind::Term,
                ty: None,
                value: None,
                too_large: None,
                begins: None,
            });
        }
        // each level's written `let` value (its innermost surface slot's term), in one pass over
        // the slots rather than a search per line, which is quadratic in the depth
        let mut written_let: Vec<Option<TmId>> = vec![None; n as usize];
        for s in self.surface.innermost_first() {
            if let Some((sl, _, Some(t))) = s
                && sl.0 < n
                && written_let[sl.0 as usize].is_none()
            {
                written_let[sl.0 as usize] = Some(t);
            }
        }
        // a shown binder's type, and its value when it is a definition (an entry whose
        // environment slot holds something other than its own variable; dimension, cofibration
        // and proof binders never are), read back in the whole context as the context holds them
        let read = |this: &Self, st: &mut Reader<'_, '_>, lvl: u32, line: &mut Line| {
            if line.ty.is_some() || line.too_large.is_some() {
                return;
            }
            let i = n - 1 - lvl;
            let mut b = this.k.lookup(st, i).expect("in range");
            if let Some((_, x)) = binders.as_ref().and_then(|all| all[lvl as usize]) {
                b.ty = el.as_declared(&this.k, st, x, b.ty).unwrap_or(b.ty);
            }
            let steps = granted();
            so_far.set(None);
            let ty = match steps == LINE_GRANTS[0] {
                true => shown(this, st, b.ty, lvl),
                false => or_so_far(naming(st, (None, b.ty), lvl, steps)),
            };
            let Some(ty) = ty else {
                line.too_large = Some((false, steps));
                // (Of what the lost grant wrote out: it is paid for, and nothing is read or forced anew. Not for a line that was down to the last grant: a goal has at
                // most nine others, and hundreds of beginnings would be more than anybody reads; 400 holes under 300 such lines took four times as long to check.)
                let cut = so_far.take().filter(|_| steps != LINE_GRANTS[2]);
                line.begins = cut.map(|cut| the_beginning_of(el, cut));
                return lost(steps);
            };
            line.ty = Some(legible(this, st, ty));
            line.kind = match view_unless_defined(st, b.ty) {
                View::IType => EntryKind::Dim,
                View::CofType => EntryKind::Cof,
                View::PrfType(_) => EntryKind::Prf,
                _ => EntryKind::Term,
            };
            // (A name of `names` has no value shown. Of a hypothesis's name, `(xs → h)`, the definition is `hxs n Prim.refl`: `h : ℕ`.)
            if this.written.names(Lvl(lvl)) {
                return;
            }
            // a written `let`'s value is its term as written (kept on its surface slot: reading
            // the value back would inline every earlier `let` it mentions)
            if let Some(t) = written_let[lvl as usize] {
                // (solved implicits filled in; an unfinished case's constant in it shown as the case's
                // term, by substitution at the depth the `let` stands at: earlier `let`s stay names)
                let t = el.metas.zonk_to_show(el.terms(), st, t);
                // (with what the text writes put for what it cannot write; the value stands at the `let`'s own depth)
                let is = InARecord::ValueOf(lvl);
                let t = this.put_in_a_record(el, st, &written_now, true, (lvl, t), is);
                line.value = Some((t, lvl));
                line.kind = EntryKind::Def;
                return;
            }
            line.value = match line.kind {
                EntryKind::Dim | EntryKind::Cof | EntryKind::Prf => None,
                _ => {
                    let e = this.k.value(st, i);
                    if st.var_lvl(e) == Some(Lvl(lvl)) {
                        None
                    } else {
                        let steps = granted();
                        let read =
                            read_back_to_show_in_steps(&this.k, st, Some(b.ty), e, &[], steps);
                        let Some(t) = read else {
                            line.too_large = Some((true, steps));
                            return lost(steps);
                        };
                        Some((legible_as(this, st, t, InARecord::ValueOf(lvl)), n))
                    }
                }
            };
            if line.value.is_some() {
                line.kind = EntryKind::Def;
            }
        };
        let blank = || Line {
            shown: false,
            if_mentioned: false,
            anon: false,
            named_if_mentioned: false,
            kind: EntryKind::Term,
            ty: None,
            value: None,
            too_large: None,
            begins: None,
        };
        for lvl in 0..n {
            if lines[lvl as usize].shown {
                let mut line = std::mem::replace(&mut lines[lvl as usize], blank());
                read(self, st, lvl, &mut line);
                // a definition the body cannot name is nobody's to use: leave it out (below puts
                // it back if something shown mentions it)
                let defined_so = line.value.is_some() || matches!(line.too_large, Some((true, _)));
                if defined_so && writable[lvl as usize].is_none() {
                    line.shown = false;
                }
                lines[lvl as usize] = line;
            }
        }
        // A definition that no text here can name is shown by its value: a `_` that the match's index equations solve, a `let` that a nearer binder hides.
        // What is read back from a value has seen through it, so this is for the terms that are kept as terms. `kept` stand at `depth`, and move to the whole depth.
        // It is a print's work: the rewriting costs the declaration no step, and past [`BY_VALUE_NODES`] or [`BY_VALUE_ROUNDS`] the terms stay as they were kept, and the names keep their lines.
        let by_value = |st: &mut Reader<'_, '_>,
                        lines: &mut [Line],
                        kept: &mut [&mut TmId],
                        depth: &mut u32| {
            let as_kept: (Vec<TmId>, u32) = (kept.iter().map(|t| **t).collect(), *depth);
            let small = |t: TmId| termmap::size_at_most(terms, t, BY_VALUE_NODES).is_some();
            // (one round for each link of a chain of such definitions)
            let mut rounds = 0;
            loop {
                if !kept.iter().all(|t| small(**t)) {
                    break;
                }
                let mut named: Vec<u32> = Vec::new();
                for t in kept.iter() {
                    derived::free_levels(terms, **t, *depth, &mut |l| named.push(l));
                }
                named.retain(|l| writable[*l as usize].is_none());
                let read_value = |l: u32| {
                    read(self, st, l, &mut lines[l as usize]);
                    lines[l as usize]
                        .value
                        .filter(|(value, _)| small(*value))
                        .map(|value| (l, value))
                };
                let values: Map<u32, (TmId, u32)> =
                    named.into_iter().filter_map(read_value).collect();
                if values.is_empty() {
                    return;
                }
                if rounds == BY_VALUE_ROUNDS {
                    break;
                }
                rounds += 1;
                // (a call that the rewriting contracts can grow without bound: the visits are counted too)
                let visits = 16 * BY_VALUE_NODES as u64;
                let written_out = termmap::visiting_at_most(el.seen.stack(), visits, |s| {
                    let one = |t: &&mut TmId| {
                        termmap::map_vars(terms, s, **t, 0, &mut |s, under, i| {
                            let level = (*depth + under).checked_sub(i.0 + 1)?;
                            match values.get(&level) {
                                Some((value, at)) => {
                                    Some(termmap::shift(terms, s, *value, n - at + under))
                                }
                                None if level < *depth && *depth < n => Some(
                                    terms.add(Tm::Var(antt_terms::syntax::Ix(i.0 + n - *depth))),
                                ),
                                None => None,
                            }
                        })
                    };
                    kept.iter().map(one).collect::<Vec<TmId>>()
                });
                let Some(written_out) = written_out else {
                    break;
                };
                (kept.iter_mut().zip(written_out)).for_each(|(t, now)| **t = now);
                *depth = n;
            }
            (kept.iter_mut().zip(as_kept.0)).for_each(|(t, was)| **t = was);
            *depth = as_kept.1;
        };
        for lvl in 0..n as usize {
            if let (true, Some((mut value, mut d))) = (lines[lvl].shown, lines[lvl].value) {
                by_value(st, &mut lines, &mut [&mut value], &mut d);
                lines[lvl].value = Some((value, d));
            }
        }
        // The names that `open` lines brought and that the text at the hole can write, each with the head of what was opened and its type.
        let here = self.place(el);
        let in_force = (here.opened.iter().filter(|o| !o.labels.is_empty())).filter(|o| {
            let first = antt_text::show::first_name(&o.name);
            let named = |w: &Option<Name>| w.is_some_and(|w| *terms.name_str(w) == *first);
            let reads = match o.through {
                Some(k) => writable.get(k as usize).is_some_and(named),
                None => !writable.iter().any(named),
            };
            reads && !here.where_names.iter().any(|w| **w == *first)
        });
        // (These lines and the fields' below have one grant among them. A type that takes more than a line's share is shown by its beginning.)
        let spent_at = st.steps() + SHOWN_STEPS;
        let a_part = |st: &mut Reader<'_, '_>, ty: Val| {
            let read = naming(st, (None, ty), n, LINE_GRANTS[1]);
            match read {
                Ok(ty) => legible(self, st, ty),
                Err(cut) => the_beginning_of(el, cut),
            }
        };
        let (mut opened, mut opened_left_out) = (Vec::new(), 0);
        // (many names come of one value: its fields are read once)
        let mut known: crate::hash::Map<TmId, (Option<RecordId>, Vec<FieldAt>)> =
            Default::default();
        // (A type that is shown as a term has no braces, so a line names the field's implicit arguments beside it.)
        // Leading ones at a declared record with no field and no parameter are left out if the rest of the type does not mention them: antt fills them in.
        let a_field = |st: &mut Reader<'_, '_>, (of, k): (Option<RecordId>, usize), ty: Val| {
            let (mut ty, mut left_out) = (a_part(st, ty), 0);
            let binders = of.map_or(Vec::new(), |id| el.binders_of_a_field(id, k));
            while let (Some(Some(next)), Tm::Pi(_, domain, rest)) =
                (binders.get(left_out), terms.get(ty))
                && !next.instance
                && let Tm::RecordTy(unit, _) = terms.get(domain)
                && el.record_read(unit).is_some_and(|it| it.fields.is_empty())
                && let Some(rest) = moved_down(terms, rest, 1)
            {
                (ty, left_out) = (rest, left_out + 1);
            }
            let implicit = binders.into_iter().skip(left_out).flatten();
            (Vec::from_iter(implicit), ty)
        };
        let mut heads: Vec<(&crate::scope::OpenedFrom, Option<(TmId, Val)>)> = Vec::new();
        let mut projected: crate::hash::Map<(TmId, Name), TmId> = Default::default();
        // (the field to which `labels` lead from `head`: the names of its implicit arguments, and its type)
        let mut along = |st: &mut Reader<'_, '_>, head: (TmId, Val), labels: &[String]| {
            let (mut at, mut last) = (head, (None, 0));
            for label in labels {
                let label = terms.name(label);
                let (of, fields) =
                    (known.entry(at.0)).or_insert_with(|| self.fields_of(st, el, at, (true, true)));
                let &(_, ty, k) = fields.iter().find(|(field, ..)| *field == label)?;
                last = (*of, k);
                let part = || terms.add(Tm::Proj(at.0, label));
                at = (*projected.entry((at.0, label)).or_insert_with(part), ty);
            }
            Some(a_field(st, last, at.1))
        };
        for o in in_force {
            let mut read = |st: &mut Reader<'_, '_>| {
                if !heads.iter().any(|(from, _)| **from == o.head) {
                    heads.push((&o.head, self.opened_head(st, el, o)));
                }
                let head = heads.iter().find(|(from, _)| **from == o.head)?.1?;
                let (implicit, ty) = along(st, head, &o.labels)?;
                let named = (o.name.clone(), o.labels.clone(), implicit);
                Some((named, head.0, ty))
            };
            match opened.len() < MOST_OPENED && st.steps() < spent_at {
                // (of a line that was refused there is nothing to show)
                true => opened.extend(read(st)),
                false => opened_left_out += 1,
            }
        }
        // (and the lines of the `where` blocks of the clauses that the hole stands in)
        let around = |o: &&OpenedInAClause| {
            o.clause.start <= hole.start && hole.end <= o.clause.end && o.value.1 <= n
        };
        for o in el.opened_in_clauses.iter().filter(around) {
            let head = crate::elab::termmap::shifted(
                terms,
                el.metas.zonk_to_show(terms, st, o.value.0),
                0,
                n - o.value.1,
            );
            for (name, labels) in o.names.iter().filter(|(_, labels)| !labels.is_empty()) {
                let name = el.text(*name);
                let hidden = |l: usize| writable[l].is_some_and(|w| *terms.name_str(w) == *name);
                if (o.value.1 as usize..n as usize).any(hidden) {
                    continue;
                }
                opened.retain(|((other, ..), ..): &((String, _, _), _, _)| other != name);
                match opened.len() < MOST_OPENED && st.steps() < spent_at {
                    true => {
                        let found = along(st, (head, o.value.2), labels);
                        opened.extend(found.map(|(implicit, ty)| {
                            let named = (name.to_string(), labels.clone(), implicit);
                            (named, head, ty)
                        }));
                    }
                    false => opened_left_out += 1,
                }
            }
        }
        // The fields of each record that the declaration's own text binds, the last first, and of a field that is a record, its own.
        // (none of an instance: most texts come to those by the definitions that take the instance)
        let instances = el.instance_variables(self);
        let of_the_blocks: u32 = here.blocks.blocks.iter().map(|b| b.2).sum();
        // (each with its record's place in `records`)
        let mut fields: Vec<(usize, Vec<Name>, Vec<ImplicitBinder>, TmId)> = Vec::new();
        let mut records: Vec<(u32, (String, String), u32)> = Vec::new();
        // (the places in `fields` of the parents)
        let mut parents: Vec<usize> = Vec::new();
        for lvl in (of_the_blocks..n).rev() {
            let line = &lines[lvl as usize];
            if !line.shown || writable[lvl as usize].is_none() || line.value.is_some() {
                continue;
            }
            let b = self.k.lookup(st, n - 1 - lvl).expect("in range");
            let x = terms.add(Tm::Var(antt_terms::syntax::Ix(n - 1 - lvl)));
            let stated_by = self.names_a_record(st, el, b.ty);
            let (id, own) = self.fields_of(st, el, (x, b.ty), (stated_by.is_some(), false));
            if own.is_empty() {
                continue;
            }
            // (a record type with no name goes by the definition that states it)
            let named = (id.map(|id| el.where_a_record_is_declared(id)))
                .or_else(|| stated_by.map(|d| el.seen.where_a_definition_is_declared(d)));
            if instances.contains(&Lvl(lvl)) {
                records.push((lvl, named.unwrap_or_default(), 0));
                continue;
            }
            let (at, mut left_out) = (records.len(), 0);
            // (and so on behind the parent, whose fields are written as the variable's own)
            let (mut link, mut passed, mut to_come) = ((x, id, own), Vec::new(), Vec::new());
            loop {
                let (x, id, own) = link;
                for (label, ty, k) in own.into_iter().rev() {
                    let part = terms.add(Tm::Proj(x, label));
                    let is_parent = id.is_some_and(|id| el.seen.looks_through(id, k, None));
                    // (a nearer parent of this name is what the name means)
                    let covered = passed.contains(&label);
                    if is_parent {
                        to_come.push((part, ty));
                        passed.push(label);
                    }
                    if covered {
                        continue;
                    }
                    if fields.len() >= MOST_FIELDS || st.steps() >= spent_at {
                        left_out += 1;
                        continue;
                    }
                    let (implicit, shown) = a_field(st, (id, k), ty);
                    fields.push((at, vec![label], implicit, shown));
                    if is_parent {
                        parents.push(fields.len() - 1);
                        continue;
                    }
                    let known = self.names_a_record(st, el, ty).is_some();
                    let (of, beneath) = self.fields_of(st, el, (part, ty), (known, false));
                    for (inner, ty, k) in beneath {
                        match fields.len() < MOST_FIELDS && st.steps() < spent_at {
                            true => {
                                let (implicit, shown) = a_field(st, (of, k), ty);
                                fields.push((at, vec![label, inner], implicit, shown));
                            }
                            false => left_out += 1,
                        }
                    }
                }
                let Some(next) = to_come.pop() else { break };
                if st.steps() >= spent_at {
                    left_out += 1;
                    break;
                }
                let (of, own) = self.fields_of(st, el, next, (true, false));
                link = (next.0, of, own);
            }
            records.push((lvl, named.unwrap_or_default(), left_out));
        }
        let (unfolds, assumed): (Vec<_>, Vec<_>) =
            (self.assumed.iter()).partition(|(t, _)| symbols_of(terms, *t).is_some());
        let unfolding = el.named_for(
            unfolds
                .iter()
                .flat_map(|(t, _)| symbols_of(terms, *t))
                .flatten(),
        );
        // The value of each `let` that a type names, read as the goal is, so that the forms computed after the task see what a match has solved. One grant of steps for all of them.
        let mut values: std::collections::BTreeMap<u32, Option<TmId>> = Default::default();
        let mut todo: Vec<TmId> = (goal_tm.into_iter())
            .chain(lines.iter().flat_map(|l| l.ty))
            .chain(fields.iter().map(|(.., ty)| *ty))
            .filter(|_| lets.is_some())
            .collect();
        let (types, spent_at) = (todo.clone(), st.steps() + SHOWN_STEPS);
        while let Some(t) = todo.pop() {
            let mut named = Vec::new();
            derived::free_levels(terms, t, n, &mut |l| named.push(l));
            for l in named {
                if !lets.as_ref().is_some_and(|lets| lets.has(l)) || values.contains_key(&l) {
                    continue;
                }
                let ty = self.k.lookup(st, n - 1 - l).expect("in range").ty;
                let value = self.definition_at(st, l).and_then(|v| {
                    let left = spent_at.saturating_sub(st.steps());
                    let t = naming(st, (Some(ty), v), l, left).ok()?;
                    // (a field is read by itself: the rest of its record may hold a hole)
                    let t = match path_from_a_variable(terms, t) {
                        Some((of, fields)) if !fields.is_empty() && el.metas.anything_open() => {
                            naming(st, (Some(ty), v), n - 1 - of.0, left).ok()?
                        }
                        _ => t,
                    };
                    let t = el.with_patterns_folded(&self.k, st, t);
                    let is = InARecord::ValueOf(l);
                    Some(self.put_in_a_record(el, st, &written_now, false, (n, t), is))
                });
                todo.extend(value);
                values.insert(l, value);
            }
        }
        let a_tree_is_too_large = read_as_a_graph.get() || {
            let mut nodes: Map<u32, u64> = Map::default();
            let written_out = |t: TmId, nodes: &Map<u32, u64>| {
                let (own, of_lets) = weighed(terms, t, n, nodes);
                own.saturating_add(of_lets)
            };
            for (l, value) in &values {
                nodes.insert(*l, value.map_or(u64::MAX, |t| written_out(t, &nodes)));
            }
            (types.iter()).any(|t| written_out(*t, &nodes) > SHOWN_STEPS)
        };
        // (a type that is a `let`'s name tells the printer what the `let` stands for)
        let through_lets = |mut ty: TmId| {
            while let Tm::Var(x) = terms.get(ty)
                && let Some(Some(value)) = values.get(&(n - 1 - x.0))
            {
                ty = *value;
            }
            ty
        };
        let is_a_let: Vec<bool> = (0..n).map(|l| values.contains_key(&l)).collect();
        let lets_read: Vec<(TmId, u32)> = (values.iter())
            .filter_map(|(l, value)| Some((moved_down(terms, (*value)?, n - l)?, *l)))
            .collect();
        // (what is computed later can show what those values mention)
        let extra: Vec<(TmId, u32)> = [&assumed[..], &lets_read[..]].concat();
        // the terms at full depth whose mentions decide what is shown: the goal, the faces and
        // the shown lines' types
        let full_terms = |lines: &[Line]| -> Vec<TmId> {
            goal.iter()
                .copied()
                .chain(faces.iter().flat_map(|(c, g)| [*c, *g]))
                .chain(opened.iter().flat_map(|(_, head, ty)| [*head, *ty]))
                .chain(fields.iter().map(|(.., ty)| *ty))
                .chain(
                    lines
                        .iter()
                        .filter(|l| l.shown)
                        .flat_map(|l| l.ty.or(l.begins)),
                )
                .collect()
        };
        // a hidden binder that something shown mentions is shown after all, and so is what its type and value mention
        // (each shown term is walked once: asking every hidden binder of every shown term is quadratic in the depth)
        let mut mentioned = vec![false; n as usize];
        let mut fresh: Vec<u32> = Vec::new();
        // (A metavariable's arguments count, also those that the printer leaves out: its solution may come to name them. What only they
        // mention goes when the record is filled in at the declaration's end: [`Elab::record_anew`].)
        // (Nor does the function in hand get a line: the text writes it by its own name, as it writes any declared thing.)
        let mut note = |t: TmId, d: u32, fresh: &mut Vec<u32>| {
            crate::elab::shows::derived::free_levels(terms, t, d, &mut |l| {
                if !is_a_function_in_hand(l)
                    && let Some(seen) = mentioned.get_mut(l as usize)
                    && !std::mem::replace(seen, true)
                {
                    fresh.push(l);
                }
            })
        };
        extra.iter().for_each(|(t, d)| note(*t, *d, &mut fresh));
        full_terms(&lines)
            .into_iter()
            .for_each(|t| note(t, n, &mut fresh));
        (lines.iter().filter(|l| l.shown).flat_map(|l| l.value))
            .for_each(|(t, d)| note(t, d, &mut fresh));
        // (A solution may come to hold what a recursive call gave. That is shown as the call, which wants the line of a function that is hidden here.)
        let may_be_solved = (full_terms(&lines).into_iter())
            .chain(lets_read.iter().map(|it| it.0))
            .any(|t| el.metas.holds_any_metavariable(terms, t));
        while let Some(h) = fresh.pop() {
            if lines[h as usize].shown {
                continue;
            }
            if may_be_solved && (self.display.hypotheses_of.iter()).any(|of| of.0.0 == h) {
                for f in el.amb.opaque_fns.iter().filter(|f| f.1.0 < n) {
                    let function = Tm::Var(antt_terms::syntax::Ix(n - 1 - f.1.0));
                    note(terms.add(function), n, &mut fresh);
                }
            }
            let mut line = std::mem::replace(&mut lines[h as usize], blank());
            line.shown = true;
            line.if_mentioned = true;
            line.anon = false;
            read(self, st, h, &mut line);
            (line.ty.or(line.begins).into_iter()).for_each(|t| note(t, n, &mut fresh));
            line.value
                .into_iter()
                .for_each(|(t, d)| note(t, d, &mut fresh));
            lines[h as usize] = line;
        }
        // [`Entry::value_is_spare`], by level
        let mut spare: Vec<bool> = (written_let.iter().zip(self.as_elaborated()))
            .map(|(written, entry)| written.is_some() || entry.definition.is_some())
            .collect();
        if a_tree_is_too_large {
            let full = full_terms(&lines).into_iter().map(|t| (t, n));
            for (t, d) in full.chain(extra.iter().copied()) {
                derived::free_levels(terms, t, d, &mut |l| spare[l as usize] = false);
            }
        }
        // an anonymous binder nothing mentions prints as `_` (a name is set aside for it all the same if something mentions an
        // unnamed binder inside it: `LiveScope::name_late`)
        for (line, mentioned) in lines.iter_mut().zip(&mentioned) {
            line.named_if_mentioned = line.anon && line.shown && *mentioned;
            line.anon &= !line.named_if_mentioned;
        }
        let in_scope: Vec<bool> = lines.iter().map(|l| l.shown && !l.anon).collect();
        // (Among these an argument of a shown call that nothing tells is chosen. Each has a line in this record, with its name and its type, whether or not
        // something is chosen: so no line comes or goes by a choice.)
        let variables: ContextVariables = (
            n,
            (0..n)
                .zip(&lines)
                .filter(|(l, line)| {
                    let l = *l as usize;
                    in_scope[l] && writable[l].is_some() && line.kind == EntryKind::Term
                })
                // (a case of an `elim` cannot name what the `elim` matches)
                .filter(|(l, _)| !self.display.matched.has(Lvl(*l)))
                .filter(|(_, line)| line.value.is_none())
                .filter_map(|(l, line)| Some((l, line.ty?)))
                .collect(),
        );
        let unnameable: Vec<(u32, TmId)> = (0..n)
            .zip(&lines)
            .filter(|(l, line)| {
                let l = *l as usize;
                in_scope[l] && writable[l].is_none() && line.kind == EntryKind::Term
            })
            .filter(|(_, line)| line.value.is_none())
            .filter_map(|(l, line)| Some((l, line.ty?)))
            .collect();
        let place = Place {
            variables: (n, variables.1[..].into()),
            unnameable: unnameable[..].into(),
            ..el.place()
        };
        let (pens, mut names) = self.settle_at(st, el, &place);
        // every text of a goal record is capped at crate::report::GOAL_CAP: print no further
        // than that (a 100,000-arrow goal type is not printed whole and then cut)
        // (and each is read on its own)
        let printer = (pens.copier.with_output_cap(crate::report::GOAL_PRINT_CAP))
            .with_no_plain_copy()
            .typing_a_lambda_by_its_place()
            .writing_a_blank_for_a_level_that_is_read_blank_by_blank();
        let scope = names.scope();
        // (two derivations of who is writable by what — the surface scope's and the live names'
        // claim model — must agree, or a line's name and its note would describe different
        // binders)
        assert!(
            (0..n as usize).all(|l| scope.writable(l) == writable[l].is_some()),
            "the live names' writable binders differ from the surface scope's: {:?} vs {:?}",
            (0..n as usize)
                .map(|l| scope.writable(l))
                .collect::<Vec<_>>(),
            writable.iter().map(Option::is_some).collect::<Vec<_>>()
        );
        // the lines shown here that the rule leaves unnamed (hidden or anonymous binders that
        // something shown mentions): named for this record, after everything else
        let mentioned: Vec<usize> = (0..n as usize)
            .filter(|&l| in_scope[l] && !scope.shown(l))
            .collect();
        // every term of the record printed in one pass over the scope (linear in its depth, but for what
        // `LiveScope::print_prefixes` says of a text over fewer than all the binders; a
        // term printed on its own copies the settled names, and a line per binder would make that
        // quadratic): the lines' types and the goal at full depth, kept values and assumed
        // cofibrations at the depth they were kept at
        let full = scope.depth();
        let mut reqs: Vec<(usize, TmId)> = Vec::new();
        for line in lines.iter().filter(|l| l.shown) {
            // (of a type that is too large, the beginning)
            let Some(ty) = line.ty.or(line.begins) else {
                continue;
            };
            reqs.push((full, ty));
            if let Some((v, d)) = line.value {
                reqs.push((d as usize, v));
            }
        }
        reqs.extend(assumed.iter().map(|(t, d)| (*d as usize, *t)));
        reqs.extend(goal.map(|g| (full, g)));
        // A kept value is read where its line's type is expected, and a face's value where the goal is: the printer is told so, and finds the record of a literal there.
        // The record's later prints are told the same (`Session::normal_forms`).
        let mut held: Vec<antt_text::copy::Held> = (lines.iter())
            .filter(|l| l.shown)
            .filter_map(|l| Some((l.value?.0, through_lets(l.ty?))))
            .map(|(term, against)| antt_text::copy::Held {
                term,
                against,
                over: full,
            })
            .collect();
        for (c, g) in faces {
            reqs.push((full, *c));
            if let Some(against) = goal.map(through_lets) {
                held.push(antt_text::copy::Held {
                    term: *g,
                    against,
                    over: full,
                });
            }
            reqs.push((full, *g));
        }
        reqs.extend((opened.iter()).flat_map(|(_, head, ty)| [(full, *head), (full, *ty)]));
        reqs.extend(fields.iter().map(|(.., ty)| (full, *ty)));
        // (a goal's text is kept in its group's record: how each constructor in it prints is a recorded
        // read, crate::incr, `ReadKind::ConShared`)
        for (_, t) in &reqs {
            el.seen.printed(*t);
        }
        // A variable that has a line here, with its name and its type, tells that type in every text of the record, whether or not the
        // reader can write it. None where a text of the record
        // is cut short: `print_prefixes` clears the list then. A line that holds a metavariable may be filled in when the
        // declaration ends, and come out cut only then, when the other texts stand: so it is not listed either.
        let mut listed: Vec<bool> = (lines.iter())
            .map(|l| {
                let open = |t| el.metas.holds_any_metavariable(terms, t);
                l.shown && !l.anon && l.ty.is_some_and(|t| !open(t))
            })
            .collect();
        // The whole type of a function, a path, a tuple or a subtype, which has just been read back for its line, is told to every print of this record, the later ones too
        // ([`ContextNames::records`]): a λ that is the function's argument then tells its own variables' types, and what comes of the call tells its record.
        // So is a type with a definition or a declared record at its head: the whole type says what the head said, and the arguments too.
        // (Of no other type: a print asks for a variable's type only where the variable is applied or projected from.)
        for (lvl, line) in lines.iter().enumerate() {
            use antt_text::copy::TypeHead;
            let tells = |ty| match scope.record(lvl) {
                // (if the line shows that very call)
                Some(head @ (TypeHead::Definition(..) | TypeHead::Record(_))) => {
                    antt_text::copy::record_head(terms, ty) == Some(head)
                }
                Some(TypeHead::Whole(..)) => false,
                None => matches!(
                    terms.get(ty),
                    Tm::Pi(..) | Tm::Ext(..) | Tm::RecTy(_) | Tm::SubTy(..)
                ),
            };
            if let Some(ty) = line.ty.map(through_lets).filter(|ty| tells(*ty)) {
                scope.tell_the_record(lvl, TypeHead::Whole(ty, full));
            }
        }
        let printer = printer.holding(held);
        scope.under_a_face = faces.iter().map(|it| it.1).collect();
        let mut printed = scope
            .print_prefixes(&printer, &reqs, &mentioned, &mut listed)
            .into_iter();
        let of_records: Vec<(Name, TmId)> = (records.iter().enumerate())
            .map(|(k, (lvl, ..))| {
                let x = Tm::Var(antt_terms::syntax::Ix(n - 1 - lvl));
                (terms.name(&k.to_string()), terms.add(x))
            })
            .collect();
        let mut records: Vec<crate::report::RecordInScope> = (records.into_iter())
            .map(
                |(lvl, (module, record), left_out)| crate::report::RecordInScope {
                    variable: scope.name(lvl as usize).to_string(),
                    module,
                    record,
                    fields: Vec::new(),
                    left_out,
                    paths: Vec::new(),
                    paths_are_whole: false,
                    lent: (el.lent_behind(scope.name(lvl as usize)))
                        .map(String::from)
                        .collect(),
                },
            )
            .collect();
        // (A type is computed after the task if nothing in it is open. A read-back leaves solved levels as it finds them.)
        let if_closed = |ty: TmId| {
            let open = |ty| el.metas.holds_any_metavariable(terms, ty);
            let ty = match open(ty) {
                true => el.metas.zonk_levels_to_show(terms, ty),
                false => ty,
            };
            (!open(ty)).then_some(ty)
        };
        let mut context = Vec::new();
        // (the lines whose types are computed after the task: those that are too wide, and those that the declaration's own text binds)
        let (mut wide_lines, mut other_lines) = (Vec::new(), Vec::new());
        let actions = self.nested_actions(el);
        // (in the value of the `let` at a level, or of one that it names and no text can, such as the tuple that a pattern takes apart)
        let elaborated = std::cell::OnceCell::new();
        let a_blank_brings_one = |lifts: &unfold::Lifts, level: u32| {
            let elaborated = elaborated.get_or_init(|| self.as_elaborated());
            let (mut todo, mut met) = (vec![level], Set::<u32>::default());
            while let Some(l) = todo.pop() {
                let Some(written) = written_let[l as usize].or(elaborated[l as usize].definition)
                else {
                    continue;
                };
                let filled = el.metas.zonk_to_show_what_the_kernel_shows(terms, written);
                if !lifts.named_in(terms, &[written]) && lifts.named_in(terms, &[filled]) {
                    return true;
                }
                derived::free_levels(terms, written, l, &mut |below| {
                    todo.extend(
                        (writable[below as usize].is_none() && met.insert(below)).then_some(below),
                    )
                });
            }
            false
        };
        let written_at: Map<Name, usize> = (writable.iter().zip(0..))
            .filter_map(|(name, l)| Some(((*name)?, l)))
            .collect();
        let is_hidden = |scope: &crate::live_scope::LiveScope<'_>, l: usize| {
            let own = scope.facts(l);
            let nearer = written_at.get(&terms.name(&own.hint));
            let lost = scope.lost_its_name(l) || own.written && nearer.is_some_and(|it| *it > l);
            // (a new name does not help within a binder group's type, and seldom with what an `elim` matches on)
            lost && !self.display.matched.has(Lvl(l as u32))
        };
        for (lvl, line) in lines.iter().enumerate() {
            if !line.shown {
                continue;
            }
            let written = writable[lvl].map(|w| terms.name_str(w));
            let (name, note, reachable) = if line.anon {
                ("_".to_string(), None, false)
            } else if let Some(w) = &written
                && self.display.matched.has(Lvl(lvl as u32))
            {
                (
                    scope.name(lvl).to_string(),
                    Some(format!(
                        "matched by the enclosing `elim {w}`: in a case, write the pattern for the matched value; `elim {w} as (λ ī x. T) [ … ]`, with `T` the type of the `elim`, lets the cases use `{w}` itself; a recursive call may take it unless a case names its hypothesis",
                        w = crate::names::shown(&w)
                    )),
                    true,
                )
            } else if let Some(w) = written {
                let shown = scope.name(lvl);
                if *shown == *w {
                    (shown.to_string(), None, true)
                } else {
                    // (apart from an item of that exact name, or from something else that holds the name, a level
                    // parameter; asked through the recorder like the scope's own questions, crate::incr)
                    let exact = el.seen.name_taken(&w) || own_item_named(el.seen, &w);
                    let what = if exact {
                        format!("the global `{w}`", w = crate::names::shown(&w))
                    } else {
                        format!("another `{w}` in scope here", w = crate::names::shown(&w))
                    };
                    (
                        shown.to_string(),
                        Some(format!(
                            "the variable written `{w}`, told apart from {what}",
                            w = crate::names::shown(&w)
                        )),
                        true,
                    )
                }
            } else {
                let name = scope.name(lvl).to_string();
                // (what a nested action of a `do` statement gave)
                let action = actions.iter().find(|(at, _)| at.0 as usize == lvl);
                let note = match action {
                    Some((_, action)) => format!(
                        "not in scope: what `{action}` gave; to name it, {}",
                        crate::scope::how_to_name_what_it_gave(&name, action)
                    ),
                    None => {
                        // (an induction hypothesis that no pattern has named: whose it is, and how to come by it)
                        let whose = (self.display.hypotheses_of.iter().rev())
                            .find(|(at, ..)| at.0 as usize == lvl);
                        match whose {
                            Some((_, None, _)) => "not in scope: what the recursion gives at the smaller parts of its argument; the value of a recursive call is read out of it".to_string(),
                            Some((_, Some(field), true)) => format!(
                                "not in scope: the induction hypothesis of `{field}`; name it: `({field} → {name})`",
                                field = crate::names::shown(&terms.name_str(*field)),
                            ),
                            Some((_, Some(field), false)) => format!(
                                "not in scope: what the recursive call on `{field}` gives",
                                field = crate::names::shown(&terms.name_str(*field)),
                            ),
                            // (a function in hand has a line only where a nearer binder of its spelling hides it)
                            None => {
                                match (el.amb.opaque_fns.iter()).find(|f| f.1.0 as usize == lvl) {
                                    Some(function) => format!(
                                        "not in scope: the function `{f}`, which a nearer `{f}` hides here; give the nearer one another name",
                                        f = crate::names::shown(el.text(function.0)),
                                    ),
                                    None if is_hidden(scope, lvl) => format!(
                                        "not in scope: a nearer `{}` hides it; bind that one under another name",
                                        crate::names::shown(&scope.facts(lvl).hint),
                                    ),
                                    None => "not in scope".to_string(),
                                }
                            }
                        }
                    }
                };
                (name, Some(note), false)
            };
            // (the beginning of a type that is too large stands in the line's note, and the record has no type for the line)
            let begins = (line.begins).map(|_| printed.next().expect("a text per beginning"));
            let why = (line.too_large)
                .map(|(value, steps)| line_not_shown(value, steps, begins.as_deref()));
            // (an earlier field of the record that is being declared, or the function being defined: its type is shown with plain binders)
            let implicit = (scope.telescope_of(lvl).iter().flat_map(|all| all.iter()))
                .filter_map(|position| match position {
                    antt_text::copy::Position::Implicit { name, .. } => Some(ImplicitBinder {
                        name: name.name.to_string(),
                        instance: name.instance,
                    }),
                    antt_text::copy::Position::Explicit => None,
                })
                .collect::<Vec<_>>();
            let remarks = [note, why, crate::report::implicit_arguments(&implicit)];
            let note = (remarks.into_iter().flatten()).reduce(|a, b| format!("{a}; {b}"));
            if line.ty.is_none() {
                context.push(Entry {
                    name,
                    kind: EntryKind::Term,
                    ty: None,
                    value: None,
                    ty_lines: None,
                    value_lines: None,
                    value_is_spare: false,
                    in_scope: reachable,
                    note,
                });
                continue;
            }
            let ty = printed.next().expect("a type per shown line");
            // (a hypothesis `[φ]` written variable-first like the faces beside it)
            let ty = Shown::text(match line.kind {
                EntryKind::Prf => as_written(&ty),
                _ => ty,
            });
            let value = line
                .value
                .map(|_| Shown::text(printed.next().expect("a value per valued line")));
            context.push(Entry {
                name,
                kind: line.kind,
                ty: Some(ty),
                value,
                ty_lines: None,
                value_lines: None,
                value_is_spare: spare[lvl],
                in_scope: reachable,
                note,
            });
            // (the constant of an `unfold … in` that a blank was solved with does not stand in the source)
            if let (Some(lifts), Some(entry), Some((value, _))) =
                (&el.unfolds, context.last_mut(), line.value)
                && lifts.named_in(terms, &[value])
                && a_blank_brings_one(lifts, lvl as u32)
            {
                entry.keep_a_value_with_a_form();
            }
            if let (Some(entry), Some(ty)) = (context.last(), line.ty.and_then(if_closed))
                && matches!(entry.kind, EntryKind::Term | EntryKind::Def)
                && entry.name != "_"
            {
                if crate::report::hypothesis_is_wide(entry) {
                    wide_lines.push((entry.name.clone(), ty));
                } else if lvl as u32 >= of_the_blocks
                    && could_reduce(terms, ty, n, &is_a_let)
                    && !records.iter().any(|it| it.variable == entry.name)
                {
                    other_lines.push((entry.name.clone(), ty));
                }
            }
        }
        // (the wide ones first and the innermost first, since they share their steps)
        let (computed_lines, their_types): (Vec<_>, Vec<_>) = (wide_lines.into_iter().rev())
            .chain(other_lines.into_iter().rev().take(MOST_FIELDS))
            .unzip();
        // (A match can leave a variable behind a line whose type names it. It moves above that line, with what its value names, so that the lines can be copied in order.)
        let order = each_behind_what_it_names(terms, n, |l, moves| {
            let line = &lines[l as usize];
            let ty = line.ty.or(line.begins).map(|ty| (ty, n));
            let value = line.value.filter(|_| moves);
            (line.shown).then(|| ty.into_iter().chain(value).collect())
        });
        let shown = (0..n).filter(|l| lines[*l as usize].shown);
        let mut by_level: Map<u32, Entry> = shown.zip(context).collect();
        let context: Vec<Entry> = (order.iter())
            .map(|l| by_level.remove(l).expect("a line for each shown binder"))
            .collect();
        let mut cofibration = None;
        let mut boundary: Vec<Face> = Vec::new();
        // (the values that the boundary prints as terms)
        let mut values_shown: Vec<FaceTerms> = Vec::new();
        if !assumed.is_empty() {
            let shown: Vec<String> = assumed
                .iter()
                .map(|_| printed.next().expect("one per assumed"))
                .collect();
            // (nested assumptions hold together: a conjunction; equations variable-first, as
            // faces are written)
            let shown: Vec<String> = shown.iter().map(|s| as_written(s)).collect();
            cofibration = Some(shown.join(" ∧ "));
        }
        let goal_shown = goal;
        let goal = goal.map(|_| Shown::text(printed.next().expect("the goal")));
        // (what is printed later by these names is a text of this record too: the normal form, a line that is filled in)
        let mut names = ContextNames::of(scope, n as usize);
        (names.variables, names.unnameable) = (variables, unnameable);
        names.helpers = el.helpers_for(self, &full_terms(&lines));
        names.too_large = (0..n)
            .zip(&lines)
            .filter(|(_, l)| matches!(l.too_large, Some((false, _))))
            .map(|(lvl, _)| lvl)
            .collect();
        for (written, listed) in names.written.iter_mut().zip(&listed) {
            *written |= listed;
        }
        // the partial element the filler must extend, face by face
        for ((_, value), by_its_call) in faces.iter().zip(&by_its_call) {
            let c = printed.next().expect("a face's cofibration");
            let g = printed.next().expect("a face's value");
            let f = Face {
                face: as_written(&c),
                term: Some(Shown::text(g)),
                lines: None,
                is_the_call: *by_its_call,
            };
            // (the same requirement reached twice — a type's face repeated by an enclosing
            // system's — is listed once)
            if !boundary.contains(&f) {
                if f.term.is_some() {
                    values_shown.push(FaceTerms {
                        at: boundary.len(),
                        value: *value,
                    });
                }
                boundary.push(f);
            }
        }
        let opened: Vec<Entry> = (opened.iter())
            .map(|((name, labels, implicit), of, _)| {
                let head = printed.next().expect("an opened name's head");
                let ty = printed.next().expect("an opened name's type");
                // (The projection is put together here: printed, it would be the name itself.)
                let mut root = *of;
                while let Tm::Proj(of, _) = terms.get(root) {
                    root = of;
                }
                let variable = matches!(terms.get(root), Tm::Var(_));
                let first = antt_text::show::first_name(&head);
                let lent = |label: &String| {
                    antt_text::show::is_lent_behind(el.lent_behind(&head), &head, label)
                };
                let bare = (variable || (root == *of && first == head))
                    && !head.contains(['@', '‹', '(', ' '])
                    && !head.starts_with('?')
                    && (variable || !el.seen.is_no_value_before_a_dot(&here, first))
                    && !labels.first().is_some_and(lent);
                let value = crate::names::chain(&head, bare, labels);
                Entry {
                    name: name.clone(),
                    kind: EntryKind::Def,
                    ty: Some(Shown::text(ty)),
                    value: Some(Shown::text(value)),
                    ty_lines: None,
                    value_lines: None,
                    value_is_spare: false,
                    in_scope: true,
                    note: crate::report::implicit_arguments(implicit),
                }
            })
            .collect();
        let (mut to_compute, mut types) = (Vec::new(), Vec::new());
        for (k, (at, labels, implicit, ty)) in fields.iter().enumerate() {
            // (a field whose own fields follow is shown as stated)
            let its_fields_follow = parents.contains(&k)
                || (fields.get(k + 1)).is_some_and(|next| next.1.len() > labels.len());
            if !its_fields_follow && let Some(ty) = if_closed(*ty) {
                to_compute.push((*at, records[*at].fields.len()));
                types.push(ty);
            }
            records[*at].fields.push(crate::report::FieldLine {
                labels: (labels.iter().map(|l| terms.name_str(*l).to_string())).collect(),
                ty: Shown::text(printed.next().expect("a field's type")),
                implicit: implicit.clone(),
            });
        }
        assert!(
            printed.next().is_none(),
            "a text printed for a goal's record was given no place in it"
        );
        let open = (goal_shown.into_iter())
            .chain(lines.iter().filter(|l| l.shown).flat_map(|l| {
                let value = l.value.map(|(t, _)| t);
                l.ty.into_iter().chain(value)
            }))
            .chain(values_shown.iter().map(|face| face.value))
            .any(|t| el.metas.holds_any_metavariable(terms, t));
        let record = Some(RecordTerms {
            open,
            assumed: self.assumed.clone(),
            ambient: el.ambient_at(self),
            lines: (order.iter())
                .map(|&level| (level, &lines[level as usize]))
                .map(|(level, l)| LineTerms {
                    level,
                    ty: l.ty,
                    value: l.value,
                    defined: l.value.is_some() || self.definition_at(st, level).is_some(),
                    if_mentioned: l.if_mentioned,
                    anonymous: l.named_if_mentioned,
                })
                .collect(),
            goal: goal_shown,
            faces: values_shown,
            beside: (extra.iter().copied())
                .chain(faces.iter().map(|(c, _)| (*c, n)))
                .collect(),
            names: names.clone(),
            place: self.place(el),
        });
        let held = |types: Vec<TmId>| {
            let numbered = |(k, ty): (usize, TmId)| (terms.name(&k.to_string()), ty);
            let types: Vec<_> = types.into_iter().enumerate().map(numbered).collect();
            terms.add(Tm::Rec(terms.fields(&types)))
        };
        Rendered {
            context,
            opened: (opened, opened_left_out),
            records,
            record_variables: (!of_records.is_empty())
                .then(|| terms.add(Tm::Rec(terms.fields(&of_records)))),
            field_types: (!types.is_empty()).then(|| (to_compute, held(types))),
            line_types: (!their_types.is_empty()).then(|| (computed_lines, held(their_types))),
            unfolding,
            cofibration,
            boundary,
            goal,
            names,
            // (what is computed of it later is shown beside it: so it too has what the text writes put for what it cannot write)
            goal_tm: goal_tm.map(|t| {
                let t = el.with_patterns_folded(&self.k, st, t);
                self.put(el, st, &of_a_goal(), false, (n, t))
            }),
            terms: record,
            lets: lets_read,
        }
    }

    /// Whether the text of `t`, a type over this context, is whole in a goal's record. It is copied and laid out to see, under the record's cap, by names that are made for
    /// this and dropped: the record's own may differ by a prime. That counts no step, and stops at the cap.
    fn is_written_whole(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId) -> bool {
        // (the answer goes by how the term prints, whether or not it is then shown)
        el.seen.printed(t);
        // (with whole paths and no `where` function's name, so that what the elaborator goes on to do hangs on no word of the file)
        let place = Place {
            supposes: false,
            ..el.place()
        };
        let seen = el.seen.by_the_header_alone();
        let (pens, mut names) = self.settle_for(st, (el, seen), &place);
        // (as [`Self::render`]'s own printer is made)
        let copier = (pens.copier.with_output_cap(crate::report::GOAL_PRINT_CAP))
            .naming_local_functions(None)
            .typing_a_lambda_by_its_place()
            .writing_a_blank_for_a_level_that_is_read_blank_by_blank();
        let asked = [(self.k.lvl().0 as usize, t)];
        (names.scope()).show_prefixes(&copier, &asked, &[], |names, floor, beside, t| {
            let (hidden, written) = beside;
            let term = copier.term_under(names, floor, hidden, written, t);
            !Shown::text(crate::message::antt_syntax::term(&term)).cut
        })[0]
    }

    /// The written `let`s that a type or a value shown here may name: those that the text here can write (`writable`: [`Self::writable`]), so that
    /// what is shown can be written here too.
    fn lets_to_show(
        &self,
        st: &mut Reader<'_, '_>,
        writable: &[Option<Name>],
        in_a_goal: bool,
    ) -> Option<meta::NamedLets> {
        // (a case of an `elim` cannot name what the `elim` matches)
        let fit = |l| writable[l as usize].is_some() && !self.display.matched.has(Lvl(l));
        meta::NamedLets::of_here(self, st, &fit, in_a_goal)
    }

    /// [`read_back_to_show`] of a value of this context for a message; one that is too large to write out is read again with the `let`s named, as
    /// a goal's type is ([`Self::render`]). `ty`: the type of `v`, if it is a term and the caller has it ([`read_back_to_show_at`]); the
    /// second reading goes without it. `Err`: what the first reading had when its steps were spent ([`read_back_as_far_as_it_goes`]).
    fn written_out_or_naming_lets(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        ty: Option<Val>,
        v: Val,
    ) -> Result<TmId, TmId> {
        read_back_as_far_as_it_goes(&self.k, st, ty, v, &[], SHOWN_STEPS).or_else(|so_far| {
            let lets = self
                .lets_to_show(st, &self.writable(el), false)
                .ok_or(so_far)?;
            let lets = (Some(&lets), self.k.lvl().0);
            read_back_to_show_naming(&self.k, st, (None, v), &[], lets, SHOWN_STEPS)
                .map_err(|_| so_far)
        })
    }

    /// What a later task needs to show this context's goal `goal` (read back at this depth) in
    /// normal form: what each level binds and the faces assumed, for the rebuild — or why it
    /// cannot be shown ([`NfJob`]). An empty reason means the
    /// type is plainly its own normal form: nothing to show or say. `wide`: its text is too wide for a line, so it is to be laid out over lines, which the later task
    /// does: then such a type has its job too.
    /// Metavariables are judged when the task ends ([`Elab::finish_nf_jobs`], whose zonk is the
    /// one COUNTED cost beside [`types_named_by`]'s: a step per node of the type when any metavariable was solved). This walks
    /// the type once and looks at each binder's environment slot.
    pub fn normal_form_job(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        goal: TmId,
        names: ContextNames,
        wide: bool,
        lets: &[(TmId, u32)],
    ) -> Result<NfSpec, String> {
        let mut spec = self.job_with_no_types(st, el, goal, names, wide, lets)?;
        let lets = self.lets_among_the_opened(&spec);
        spec.types = types_named_by((&self.k, &lets), st, el.terms(), &spec);
        Ok(spec)
    }

    /// [`Self::normal_form_job`] for the next of [`Elab::nf_jobs`], whose types are read when the task ends ([`Postponed::of_jobs`]).
    pub(crate) fn job_of_a_goal(
        &self,
        st: &Reader<'_, '_>,
        el: &Elab<'_>,
        goal: TmId,
        names: ContextNames,
        wide: bool,
        lets: &[(TmId, u32)],
    ) -> Result<NfSpec, String> {
        let spec = self.job_with_no_types(st, el, goal, names, wide, lets)?;
        let kept = (self.k.clone(), self.lets_among_the_opened(&spec));
        (self.postponed.of_jobs.borrow_mut()).insert(el.nf_jobs.len(), kept);
        Ok(spec)
    }

    fn lets_among_the_opened(&self, spec: &NfSpec) -> Vec<u32> {
        let entries = std::cell::LazyCell::new(|| self.as_elaborated());
        (spec.opened.iter().map(|it| it.1))
            .filter(|l| entries[*l as usize].definition.is_some())
            .collect()
    }

    /// [`Self::normal_form_job`] without [`NfSpec::types`], so with no step counted. `names` may also list binders beneath this context, under which `goal` stands; the job counts them as writable.
    fn job_with_no_types(
        &self,
        st: &Reader<'_, '_>,
        el: &Elab<'_>,
        goal: TmId,
        mut names: ContextNames,
        wide: bool,
        lets: &[(TmId, u32)],
    ) -> Result<NfSpec, String> {
        let n = self.k.lvl().0;
        // per level, from its ENVIRONMENT slot (nothing forced): what the rebuild must bind there;
        // a dimension is also a variable an assumed face may have decided, so a type naming one
        // is not plainly normal even when structural
        let mut kinds = Vec::from_iter((0..n).rev().map(|i| kind_of(st, self.k.value(st, i))));
        kinds.extend(names.kinds.iter().skip(n as usize));
        (names.unwritable.iter_mut().skip(n as usize)).for_each(|it| *it = false);
        derived::free_levels(el.terms(), goal, kinds.len() as u32, &mut |l| {
            if let Some(told) = names.records.get_mut(l as usize)
                && !matches!(told, Some(antt_text::copy::TypeHead::Whole(..)))
            {
                *told = type_at_sight_of(&self.k, st, l).or(*told);
            }
        });
        self.job_over(el, kinds, goal, names, wide, lets)
    }

    /// [`Self::normal_form_job`] for a `goal` over a context that binds `kinds`, level by level: this one, or one that extends it by binders
    /// alone, with no face assumed since.
    fn job_over(
        &self,
        el: &Elab<'_>,
        kinds: Vec<LevelKind>,
        goal: TmId,
        names: ContextNames,
        wide: bool,
        read: &[(TmId, u32)],
    ) -> Result<NfSpec, String> {
        let (n, ts) = (kinds.len() as u32, el.terms());
        let is_dim: Vec<bool> = kinds.iter().map(|k| *k == LevelKind::Dim).collect();
        let mut lets = self.written_lets_named_by(ts, goal, n, read);
        let (mut opened, wholes) = self.written.opened_in(ts, &lets, (goal, n));
        if !lets.is_empty() {
            let stuck = unfold::HeldByLets::at(self, el).that_are_stuck();
            opened.extend(stuck.take_from(el, &mut lets, n));
        }
        let named = (lets.iter().map(|it| it.1))
            .filter(|l| names.unwritable.get(*l as usize) == Some(&false))
            .filter(|l| !self.display.matched.has(Lvl(*l)))
            .collect();
        // a type with nothing in it that could unfold or reduce (no definition, metavariable,
        // eliminator: only type formers, constructors and term variables) is its own normal
        // form: nothing to compute and nothing to say (an empty reason), unless it is to be laid out
        if !wide && lets.is_empty() && opened.is_empty() && !could_reduce(ts, goal, n, &is_dim) {
            return Err(String::new());
        }
        Ok(NfSpec {
            depth: n,
            kinds,
            assumed: self.assumed.clone(),
            goal,
            lets,
            named,
            opened,
            wholes,
            types: Vec::new(),
            names,
            level_names: el.metas.level_names(&el.level_names),
            place: self.place(el),
        })
    }

    /// [`NfSpec::lets`] for `goal`, a term over `n` entries of which the first are this context's. `read`: [`Rendered::lets`].
    fn written_lets_named_by(
        &self,
        ts: &Terms,
        goal: TmId,
        n: u32,
        read: &[(TmId, u32)],
    ) -> Vec<(TmId, u32)> {
        let mut definitions: Option<Vec<AsElaborated>> = None;
        let (mut found, mut todo) = (std::collections::BTreeMap::new(), vec![(goal, n)]);
        while let Some((t, over)) = todo.pop() {
            derived::free_levels(ts, t, over, &mut |l| {
                // (made at the first variable that is met: it goes over the whole context)
                let definitions = definitions.get_or_insert_with(|| self.as_elaborated());
                let read = (read.binary_search_by_key(&l, |it| it.1).ok()).map(|at| read[at].0);
                if let Some(definition) =
                    read.or_else(|| definitions.get(l as usize).and_then(|e| e.definition))
                    && found.insert(l, definition).is_none()
                {
                    todo.push((definition, l));
                }
            });
        }
        found.into_iter().map(|(l, t)| (t, l)).collect()
    }

    /// A term kept at `depth` ≤ this context's, printed by the names a goal here would use (the
    /// WHOLE context's assignment, [`LiveNames`]): the binders a goal would leave nameless —
    /// hidden ones, anonymous ones, definitions the body cannot name — take no name unless `t`
    /// mentions them or one inside them, and then after everything else, so a message and the lines beside it agree.
    fn show_term_at(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId, depth: u32) -> Part {
        self.show_term_within(st, el, t, depth, None)
    }

    /// [`Self::show_term_at`]; with `cap`, the printer stops once its output holds that many bytes
    /// and marks the cut (`Printer::with_output_cap`), so a huge term is never printed whole.
    fn show_term_within(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        t: TmId,
        depth: u32,
        cap: Option<usize>,
    ) -> Part {
        self.show_term_placed(st, el, t, depth, cap, &el.place())
    }

    /// `t`, which stands in this context, as a hover shows it ([`Elab::hover_place`]) within `cap` bytes, by names settled afresh: what a build with debug assertions
    /// holds the live names' print to. (The cap is the hover's own. `t` is a graph, and what a short text leaves out of it can be a tree of any size:
    /// [`Elab::read_back_for_a_hover`].)
    fn show_term_as_a_hover(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        t: TmId,
        cap: usize,
    ) -> String {
        let (pens, mut names) = self.settle_at(st, el, &el.hover_place());
        let (depth, at_sight) = (
            self.lvl().0,
            types_at_sight(&self.k, st, &[t], self.lvl().0),
        );
        let pens = pens.with_output_cap(cap);
        (pens.hover_text(names.scope(), el.terms(), (depth, t), &at_sight)).0
    }

    /// [`Self::show_term_within`], with the copier set up for `place`.
    fn show_term_placed(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        t: TmId,
        depth: u32,
        cap: Option<usize>,
        place: &Place,
    ) -> Part {
        // the text may land in the declaration's report (a note), hence in its record: how each
        // constructor in it prints is a recorded read (crate::incr, `ReadKind::ConShared`)
        el.seen.printed(t);
        let pens = self.pens_for(st, (el, el.seen), place);
        let pens = match cap {
            Some(bytes) => pens.with_output_cap(bytes),
            None => pens,
        };
        let term = self.by_live_names(st, el, &[t], depth, |scope, mentioned| {
            scope.show_at(
                &pens.copier,
                depth as usize,
                t,
                &mentioned,
                |names, floor, beside| pens.copy(names, floor, beside, t),
            )
        });
        term.into()
    }

    /// [`Self::show_term`], with each node of `t` that `texts` lists shown as the text beside it. (The plain printer knows no such text, so the copy is
    /// not held to it here: [`Pens::copy`].) `of`: the type that `t` is to be checked against, if it is. `cap`: as [`Self::show_term_placed`]'s.
    fn show_term_with_texts(
        &self,
        st: &mut Reader<'_, '_>,
        el: &Elab<'_>,
        (t, of): (TmId, Option<&Val>),
        texts: antt_text::copy::Texts,
        cap: Option<usize>,
    ) -> antt_text::show::Term {
        el.seen.printed(t);
        let depth = self.k.lvl().0;
        let pens = self.pens_for(st, (el, el.seen), &el.place());
        let pens = match cap {
            Some(bytes) => pens.with_output_cap(bytes),
            None => pens,
        };
        let held = (of.and_then(|ty| type_at_sight(st, *ty))).map(|against| {
            let over = antt_text::copy::NOTHING_KNOWN;
            antt_text::copy::Held {
                term: t,
                against,
                over,
            }
        });
        let copier = (pens.copier.showing_as_written(texts)).holding(held.into_iter().collect());
        self.by_live_names(st, el, &[t], depth, |scope, mentioned| {
            scope.show_at(
                &copier,
                depth as usize,
                t,
                &mentioned,
                |names, floor, (hidden, written)| {
                    copier.term_under(names, floor, hidden, written, t)
                },
            )
        })
    }

    /// `t : ty`, the value of a goal's face that this context assumes, made legible: tidied ([`tidy::tidy`]), and with what the text writes put for what it cannot write.
    pub(crate) fn legible_at_a_face(
        &self,
        el: &Elab<'_>,
        st: &mut Reader<'_, '_>,
        t: TmId,
        ty: Val,
    ) -> TmId {
        let t = (self.lvl().0, tidy::tidy(el, &self.k, st, t));
        let asked = WrittenHere::of_a_goal(self.k.env());
        self.put_in_a_record(el, st, &asked, true, t, InARecord::Face(Some(ty)))
    }

    /// This context, as the context of a leaf of a match: what the text is found to write for a value, while the leaf's body is read, is told to the contexts that are made from this one,
    /// and to no other leaf's. (What an enclosing leaf has found so far holds here too.)
    pub(crate) fn at_a_leaf(&self) -> Cx {
        // (A leaf in which nothing is noted yet is left out of the chain: so the chain is as long as the leaves that hold something, and not as the nest. What such a leaf notes LATER is not seen
        // from the leaves that began inside it before.)
        let outer = match self.written.noted.borrow().is_empty() {
            true => self.written.outer.clone(),
            false => Some(self.written.clone()),
        };
        Cx {
            written: Rc::new(WrittenAtALeaf {
                noted: Default::default(),
                calls: self.written.calls.clone(),
                names: Default::default(),
                parts: Default::default(),
                opened: Default::default(),
                wholes: Default::default(),
                defined: self.written.defined.clone(),
                in_private: Default::default(),
                outer,
                hypotheses: self.written.hypotheses.clone(),
                is_a_leafs: true,
            }),
            ..self.clone()
        }
    }

    /// Notes that the text writes `written` for `value` ([`Cx`]'s `written`). It costs the same whatever the two hold: it is done at every recursive call, and in a nest of calls each holds all
    /// that stand inside it.
    /// `as_built`: [`WrittenFor`]'s, two terms of this context.
    pub(crate) fn the_text_writes(
        &self,
        value: Val,
        written: WrittenAs,
        as_built: Option<[TmId; 2]>,
    ) {
        if let WrittenAs::Name(l) = written {
            self.written.names.borrow_mut().push(l);
        }
        let noted = WrittenFor {
            value,
            written,
            as_built,
            noted_in: self.k.clone(),
        };
        (self.written.calls.borrow_mut()).extend(as_built.map(|_| noted.clone()));
        self.written.noted.borrow_mut().push(noted);
    }

    /// Notes that the text writes `written`, a projection of a name of this context, for the variable `value` at `level`, which it cannot name. A goal then lists that variable only if
    /// something shown still mentions it.
    pub(crate) fn is_written_as_a_part(&self, (level, value): (Lvl, Val), written: TmId) {
        (self.written.parts.borrow_mut()).push((level, written, self.lvl().0));
        self.the_text_writes(value, WrittenAs::Term(written, self.lvl()), None);
    }

    /// [`Self::is_written_as_a_part`], where what the text writes is the name at the level `name`, which is defined as that variable.
    pub(crate) fn is_written_by_the_name(&self, ts: &Terms, (level, value): (Lvl, Val), name: Lvl) {
        let index = antt_terms::syntax::Ix(self.lvl().0 - 1 - name.0);
        let written = ts.add(Tm::Var(index));
        (self.written.parts.borrow_mut()).push((level, written, self.lvl().0));
        self.the_text_writes(value, WrittenAs::Name(name), None);
    }

    /// Whether the variable at `level` is shown as a projection of a name, or by a name that is defined as it.
    pub(crate) fn is_shown_as_a_part(&self, level: Lvl) -> bool {
        self.written.part(level).is_some()
    }

    /// Notes that the text writes `written`, the name at `level` or a projection of it, for `value` ([`WrittenAs::Whole`]).
    pub(crate) fn is_written_for_its_value(
        &self,
        (level, written): (Lvl, TmId),
        value: Val,
        told: TypeTold,
    ) {
        (self.written.wholes.borrow_mut()).push((level, written, self.lvl().0));
        self.the_text_writes(value, WrittenAs::Whole(written, self.lvl(), told), None);
    }

    /// [`Self::is_written_for_its_value`], where `value` is a record with a private field. A goal lists the name without its value. `private`: the variables at those fields, each with its
    /// value and the projection that is shown for it.
    pub(crate) fn holds_in_private(
        &self,
        (level, written): (Lvl, TmId),
        value: Val,
        private: impl Iterator<Item = (Lvl, Val, TmId)>,
    ) {
        let here = self.lvl();
        self.written.names.borrow_mut().push(level);
        for (l, variable, part) in private {
            (self.written.in_private.borrow_mut()).push((l, part, here.0));
            self.the_text_writes(variable, WrittenAs::InAMark(part, here), None);
        }
        // (not among `wholes`: a computed form asks no place, and a record of another type can be the same value)
        let written = WrittenAs::Whole(written, here, TypeTold::ByThePlace);
        self.the_text_writes(value, written, None);
    }

    /// Notes for a later task that computes a print how the match has defined the name at `level` ([`NfSpec::opened`]). `definition`: its value, as a term over the levels below.
    pub(crate) fn defines(&self, ts: &Terms, level: Lvl, definition: TmId) {
        let depth = self.lvl().0;
        let shown = ts.rebuild_free_vars::<()>(definition, &mut |ts, _, i, bound| {
            let of = Lvl(level.0 - 1 - i);
            let part = (self.written.part(of)).or_else(|| self.written.private_part(of));
            Ok(match part {
                Some((_, written, over)) => {
                    crate::elab::termmap::shifted(ts, written, 0, depth - over + bound)
                }
                None => ts.add(Tm::Var(antt_terms::syntax::Ix(i + depth - level.0 + bound))),
            })
        });
        (self.written.opened.borrow_mut()).extend(shown.map(|shown| (level, shown, depth)));
    }

    /// Adds `names` to [`WrittenAtALeaf`]'s `defined`. `covered_by`: the clause, if this leaf is one of the cases that it covers.
    pub(crate) fn the_match_defines(
        &self,
        covered_by: Option<Span>,
        names: impl Iterator<Item = (Lvl, [TmId; 2])>,
    ) {
        let (clause, defined) = &mut *self.written.defined.borrow_mut();
        *clause = covered_by.or(*clause);
        defined.extend(names);
        defined.drain(..defined.len().saturating_sub(8));
    }

    /// Notes the hypotheses that stand at this leaf, each of which is shown as the call whose value it is.
    pub(crate) fn has_the_hypotheses(
        &self,
        these: crate::elab::shows::matches_sem::given::Hypotheses,
    ) {
        let outer = self.written.hypotheses.take();
        *self.written.hypotheses.borrow_mut() = Some(Rc::new(HypothesesAbove {
            these,
            noted_in: self.k.clone(),
            outer,
        }));
    }

    /// This place, for a print that is made later. `None` outside the leaves of a match, where nothing is noted.
    pub(crate) fn place_in_a_leaf(&self) -> Option<WrittenAt> {
        self.written.is_a_leafs.then(|| WrittenAt {
            written: self.written.clone(),
            context: self.k.clone(),
            env: Some(self.k.env()),
        })
    }

    /// [`Cx`]'s `written`, for a comparison that waits.
    pub(crate) fn written_list(&self) -> WrittenList {
        self.written.clone()
    }

    /// `t`, a term of this context that is to be SHOWN, not tidied, with what the text writes put for each value that is noted here (matches §20.7a): `Q (g n (suc m))` for `Q (hn (suc m))`. A
    /// print that names an induction hypothesis, or the recursion's memo, cannot be read back. Both the value and what is written for it are read back NOW, by the read-back that `t` came
    /// from, so that a metavariable that has been solved since the call was read stands solved in `t`, in the value and in what is written for it. That read-back counts steps. A value that is too large to write out is left as it is.
    fn as_the_text_writes(&self, el: &Elab<'_>, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        self.put(el, st, &WrittenHere::default(), false, (self.k.lvl().0, t))
    }

    /// [`WrittenHere::put`] in this context, of a term over `over` variables. It may read values back, which counts steps, so a caller that shows many terms of one context hands in one `asked`.
    fn put(
        &self,
        el: &Elab<'_>,
        st: &mut Reader<'_, '_>,
        asked: &WrittenHere,
        is_tidied: bool,
        term: (u32, TmId),
    ) -> TmId {
        self.put_in_a_record(el, st, asked, is_tidied, term, InARecord::Type)
    }

    /// [`Self::put`], told which part of a goal's record the term is.
    fn put_in_a_record(
        &self,
        el: &Elab<'_>,
        st: &mut Reader<'_, '_>,
        asked: &WrittenHere,
        is_tidied: bool,
        term: (u32, TmId),
        is: InARecord,
    ) -> TmId {
        self.putting(el, asked, is_tidied, (term.0, is), |at| {
            asked.put_in_a_record(at, st, term, is)
        })
    }

    /// [`Self::put`] of a term of this context, at no step: by the calls as the elaborator built them, and by the values if `asked` has read them.
    fn put_as_far_as_read(
        &self,
        el: &Elab<'_>,
        st: &Reader<'_, '_>,
        asked: &WrittenHere,
        t: TmId,
    ) -> TmId {
        let over = self.k.lvl().0;
        self.putting(el, asked, false, (over, InARecord::Type), |at| {
            match (asked.put_as_built(at, st, (over, t)), asked.read.get()) {
                ((_, false), Some(read)) => read.put((at.ts, at.stack), over, t),
                ((as_built, _), _) => as_built,
            }
        })
    }

    /// What `put` gives at this place, a term over `over` variables, with the constants of `unfold … in` as the text writes them.
    fn putting(
        &self,
        el: &Elab<'_>,
        asked: &WrittenHere,
        is_tidied: bool,
        (over, is): (u32, InARecord),
        put: impl FnOnce(&Asking<'_>) -> TmId,
    ) -> TmId {
        let put = self.asking(el, is_tidied, put);
        // (a goal's blanks can bring the constant of an `unfold … in` later, so a goal always asks the `let`s)
        let lifted = |lifts: &unfold::Lifts| lifts.named_in(el.terms(), &[put]);
        let (put, cap) = ((over, put), crate::report::PRINT_CAP);
        if asked.of_a_goal {
            (asked.forms(self, el)).put(el, put, is, crate::report::GOAL_PRINT_CAP)
        } else if el.unfolds.as_ref().is_some_and(lifted) {
            asked.forms(self, el).put(el, put, is, cap)
        } else {
            unfold::HeldByLets::none(self.k.theory()).put(el, put, is, cap)
        }
    }

    /// `ask`, handed this place as an [`Asking`].
    fn asking<R>(&self, el: &Elab<'_>, is_tidied: bool, ask: impl FnOnce(&Asking<'_>) -> R) -> R {
        let tidied = |st: &mut Reader<'_, '_>, t: TmId| tidy::tidy(el, &self.k, st, t);
        ask(&Asking {
            seen: el.seen,
            ts: el.terms(),
            metas: &el.metas,
            stack: el.seen.stack(),
            cx: &self.k,
            env: Some(self.k.env()),
            tidied: is_tidied.then_some(&tidied),
            // (Also where a nearer binder of its spelling hides the function: it is then shown under another name, and the goal or the refusal says which function that is.)
            is_a_function: &|level| (el.amb.opaque_fns.iter()).any(|f| f.1 == level),
            written: &self.written,
        })
    }

    /// What the entry at `lvl` is defined as, if it is a definition.
    pub fn definition_at(&self, st: &Reader<'_, '_>, lvl: u32) -> Option<Val> {
        definition_in(st, self.k.env(), self.k.lvl().0, lvl)
    }

    /// Is the binder at `lvl` a definition — an entry whose environment slot holds something
    /// other than its own variable (dimension, cofibration and proof binders never are)?
    fn is_definition(&self, st: &Reader<'_, '_>, lvl: u32) -> bool {
        self.definition_at(st, lvl).is_some()
    }

    /// A term of this context printed by the names a goal here would use ([`Self::render`]):
    /// the binders a goal would leave nameless — hidden ones, anonymous ones, definitions the
    /// body cannot name — take no name here either unless `t` mentions them or one inside them, so a message and
    /// the lines beside it agree.
    pub fn show_term(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId) -> Part {
        self.show_term_at(st, el, t, self.k.lvl().0)
    }
}

/// [`Cx::definition_at`], in a context of `depth` variables with the environment `env`.
fn definition_in(st: &Reader<'_, '_>, env: Env, depth: u32, lvl: u32) -> Option<Val> {
    let e = (lvl < depth).then(|| st.m.at_level(env, lvl))?;
    (kind_of(st, e) == LevelKind::Term && st.var_lvl(e) != Some(Lvl(lvl))).then_some(e)
}

/// [`NfSpec::types`] for `spec`, whose context is `k`; `lets`: those of its opened names that are `let`s. Each type is read back, which counts steps.
fn types_named_by(
    (k, lets): (&KCxt, &[u32]),
    st: &mut Reader<'_, '_>,
    ts: &Terms,
    spec: &NfSpec,
) -> Vec<(TmId, u32)> {
    let n = k.lvl().0;
    let mut found = std::collections::BTreeMap::new();
    let mut todo = vec![(spec.goal, spec.depth)];
    todo.extend(spec.lets.iter().copied());
    todo.extend(spec.opened.iter().map(|&(value, _)| (value, spec.depth)));
    while let Some((t, over)) = todo.pop() {
        let mut named = Vec::new();
        derived::free_levels(ts, t, over, &mut |l| named.push(l));
        for l in named {
            if spec.kinds[l as usize] != LevelKind::Term || found.contains_key(&l) {
                continue;
            }
            // (the goal's own lines have found it too large: not paid for again)
            if spec.names.too_large.contains(&l) {
                continue;
            }
            let e = k.value(st, n - 1 - l);
            // (A `let`'s slot holds its value, and the rebuild defines it. One that holds the constant of an `unfold … in` is a variable there.)
            let its_own = || st.var_lvl(e).and_then(|_| st.m.part(st.peek(e), 0).some());
            let ty = match lets.contains(&l) || spec.opened.iter().any(|it| it.1 == l) {
                true => k.lookup(st, n - 1 - l).map(|it| it.ty),
                false => its_own(),
            };
            let Some(ty) = ty else { continue };
            // Read in this context, then moved down to the variable's own. Under the faces assumed since, a dimension may read
            // as a later one that it has been equated with: such a type is left out.
            // One that is too large to show is left out too: a type here only lets a face fire.
            let Some(here) = read_back_to_show(k, st, ty, &[]) else {
                continue;
            };
            let Some(ty) = moved_down(ts, here, n - l) else {
                continue;
            };
            found.insert(l, ty);
            todo.push((ty, l));
        }
    }
    found.into_iter().map(|(l, ty)| (ty, l)).collect()
}

/// The display names of ONE context's binders ([`crate::live_scope::LiveScope`]) and what it
/// takes to move them to the next context cheaply: the steps of the context's lineage replayed
/// so far ([`Cx`]'s `lin`), so that a context descending from the same steps costs only the
/// steps it adds (and the ones it lacks, undone). Hover information is one print per syntax
/// node, each under the context at that node — consecutive nodes share almost all of it. Goal
/// records and messages replay a context's whole lineage into a fresh one ([`Self::of`]): the
/// same procedure, so a binder reads the same in a hover, a goal and a message.
///
/// The naming rule is [`crate::live_scope::LiveScope`]'s (a function of the binders' facts, not
/// of the order the steps came in), fed these facts per binder: a binder with a surface name
/// other than `_` is WRITABLE by it until an inner binder takes the name (then it keeps
/// displaying, primed); a binder without one is shown by its declared name unless that is `_`
/// (then only when something printed mentions it or an unnamed binder inside it); hidden binders (those that a match has
/// superseded) likewise; a binder named like a global or a module is told apart from it.
pub(crate) struct LiveNames<'g> {
    scope: crate::live_scope::LiveScope<'g>,
    /// the steps that `scope` and those before it have taken, if they are kept (for the hover's live names)
    steps: Option<Vec<LiveStep>>,
    /// how many checkpoints `scope` has been asked for
    checkpoints: usize,
    origin: Checkpoint,
    /// the lineage replayed so far, root first, each step with the checkpoint before it
    applied: Vec<(Rc<Lin>, Checkpoint)>,
    /// where each replayed step sits in `applied`, by node address (`applied` holds the nodes,
    /// so an address is one node for as long as it is in the map)
    at: Map<*const Lin, usize>,
    /// the binders with no entry whose names `scope` holds ([`Display`]'s `no_entry`), oldest first: each with `applied.len()` when it was held, and the checkpoint before it
    held: Vec<(BinderId, usize, Checkpoint)>,
    /// binders pushed past the last step to reach the context's depth (a context begun over a
    /// non-empty kernel context has binders no step accounts for); taken back before new steps
    filled: usize,
    /// the level-parameter names it was made for (a context under other names starts over)
    level_names: Vec<std::sync::Arc<str>>,
    /// a step met a context shape no builder produces (see `apply`): name from the facts alone
    restart: bool,
    /// the levels at which a binder was pushed whose type was a metavariable ([`crate::live_scope::LiveBinder::waits`]): few, and not kept in step with what has left
    /// the scope since
    waiting: Vec<usize>,
    /// the level and the definition of each `let` that `applied` binds, lowest first
    lets: Vec<(u32, TmId)>,
    /// how many of the first `lets` have kept their entries since [`Elab::note_the_arrows`] last set this
    same_lets: usize,
}

/// The scope on which [`LiveStep`]s are taken again.
#[derive(Default)]
struct Again<'g> {
    scope: Option<crate::live_scope::LiveScope<'g>>,
    checkpoints: Vec<crate::live_scope::LiveMark>,
}

impl<'g> Again<'g> {
    /// Take `step`; for a printing, say which. `seen` and `here` are those of [`LiveNames::new`].
    fn take(&mut self, step: LiveStep, seen: seen::Seen<'g>, here: &BroughtHere) -> Option<usize> {
        if let LiveStep::Begin(levels) = &step {
            self.scope = Some(LiveNames::scope_under(levels, seen, here.clone()));
            self.checkpoints.clear();
            return None;
        }
        let scope = self.scope.as_mut().expect("the first step begins a scope");
        match step {
            LiveStep::Begin(_) => {}
            LiveStep::Checkpoint => self.checkpoints.push(scope.checkpoint()),
            LiveStep::Restore(n) => scope.restore(self.checkpoints[n]),
            LiveStep::Truncate(depth) => scope.truncate(depth),
            LiveStep::Push(b) => scope.push(&b),
            LiveStep::Assign(lvl, b) => scope.assign(lvl, &b),
            LiveStep::Hold(name) => scope.hold(name),
            LiveStep::FoundAgain(found, faces_bear) => {
                (scope.found_again, scope.faces_bear) = (found, faces_bear);
            }
            LiveStep::Printed(n) => return Some(n),
        }
        None
    }

    fn scope(&mut self) -> &mut crate::live_scope::LiveScope<'g> {
        self.scope.as_mut().expect("the first step begins a scope")
    }
}

impl<'g> LiveNames<'g> {
    /// The scope asks `seen` whether a binder's name is taken for display (a global's exact name), and each such question goes
    /// into the group's reads with its answer (crate::incr, `ReadKind::NameTaken`). So does the question whether the file's header brings the spelling
    /// (`ReadKind::HeaderBrings`). `here` ([`Elab::brought_here`]): the names that `open` lines brought, and the declaration's `where`-bound
    /// functions. Only a binder that can be written at the place by a name of the module's own, of the header's, of the prelude's or of `here` shows it; one that
    /// got it as a hint, like a `_` under a Π, is primed, and so is one that the signature names and the clause does not write. So is one whose hint is a
    /// name part of an operator that an `open` line brought, `*` under `◌*◌`, which would be read as the part, or of an operator that the file declares
    /// above or that a `use` line brings ([`seen::Seen::names_a_part_of_an_operator`]), and one whose hint would be read as a section of an operator that is an item. (`here` is in
    /// the group's key.)
    fn scope_under(
        level_names: &[std::sync::Arc<str>],
        seen: seen::Seen<'g>,
        here: BroughtHere,
    ) -> crate::live_scope::LiveScope<'g> {
        crate::live_scope::LiveScope::new(
            level_names,
            remembered(move |n: &str| display_name_taken(seen, n)),
            remembered(move |n: &str| kept_from_an_unwritable_binder(seen, &here, n)),
        )
        .in_a_text_that_binds(Box::new(move |n| seen.the_group_binds_or_labels(n)))
    }

    /// Names over an empty context ([`Self::scope_under`]). With `steps`, the steps that the scope takes are
    /// appended to them.
    fn new(
        level_names: Vec<std::sync::Arc<str>>,
        seen: seen::Seen<'g>,
        here: BroughtHere,
        mut steps: Option<Vec<LiveStep>>,
    ) -> LiveNames<'g> {
        let scope = Self::scope_under(&level_names, seen, here);
        let origin = (scope.checkpoint(), 0);
        if let Some(steps) = &mut steps {
            steps.extend([LiveStep::Begin(level_names.clone()), LiveStep::Checkpoint]);
        }
        LiveNames {
            scope,
            steps,
            checkpoints: 1,
            origin,
            applied: Vec::new(),
            at: Map::default(),
            held: Vec::new(),
            filled: 0,
            level_names,
            restart: false,
            waiting: Vec::new(),
            lets: Vec::new(),
            same_lets: 0,
        }
    }

    /// The names of `cx`'s binders, replayed from nothing.
    pub(crate) fn of(cx: &Cx, st: &mut Reader<'_, '_>, el: &Elab<'g>) -> LiveNames<'g> {
        let mut names = LiveNames::new(
            el.metas.level_names(&el.level_names),
            el.seen,
            el.brought_here(),
            None,
        );
        names.scope.begin_batch();
        names.sync(cx, st, el);
        names.scope.end_batch();
        names
    }

    pub(crate) fn scope(&mut self) -> &mut crate::live_scope::LiveScope<'g> {
        &mut self.scope
    }

    fn step(&mut self, step: impl FnOnce() -> LiveStep) {
        if let Some(steps) = &mut self.steps {
            steps.push(step());
        }
    }

    /// The `n`-th of [`Elab::printed_early`] has just been printed by these names.
    fn printed(&mut self, n: usize) {
        self.step(|| LiveStep::Printed(n));
    }

    fn checkpoint(&mut self) -> Checkpoint {
        let made = (self.scope.checkpoint(), self.checkpoints);
        self.checkpoints += 1;
        self.step(|| LiveStep::Checkpoint);
        made
    }

    fn restore(&mut self, (mark, n): Checkpoint) {
        self.scope.restore(mark);
        self.step(|| LiveStep::Restore(n));
    }

    fn assign(&mut self, lvl: usize, b: crate::live_scope::LiveBinder) {
        self.scope.assign(lvl, &b);
        self.step(|| LiveStep::Assign(lvl, b));
    }

    /// Bring the names to context `cx`: undo the steps `cx` does not descend from, replay the
    /// ones it adds, oldest first.
    pub(crate) fn sync(&mut self, cx: &Cx, st: &mut Reader<'_, '_>, el: &Elab<'g>) {
        let levels = el.metas.level_names(&el.level_names);
        if levels != self.level_names {
            let steps = self.steps.take();
            *self = LiveNames::new(levels, el.seen, el.brought_here(), steps);
        }
        if self.filled > 0 {
            let depth = self.scope.depth() - self.filled;
            self.scope.truncate(depth);
            self.step(|| LiveStep::Truncate(depth));
            self.filled = 0;
        }
        // the steps cx adds, newest first, down to one already replayed (or the root)
        let mut path: Vec<Rc<Lin>> = Vec::new();
        let mut base: Option<usize> = None;
        let mut cur = cx.lin.clone();
        while let Some(node) = cur {
            if let Some(&i) = self.at.get(&Rc::as_ptr(&node)) {
                base = Some(i);
                break;
            }
            cur = node.parent.clone();
            path.push(node);
        }
        let mut keep = base.map_or(0, |i| i + 1);
        // (Held names go from the first that `cx` lacks, or that was held after a step that `cx` lacks. If that one was held before a shared step, go back to it and replay
        // the shared steps after it.)
        let stays = (self.held.iter().zip(cx.display.no_entry.iter()))
            .take_while(|(held, its)| held.0 == its.0 && held.1 <= keep)
            .count();
        let goes = self.held.drain(stays..).next().filter(|it| it.1 <= keep);
        if let Some((_, at, _)) = goes {
            path.extend(self.applied[at..keep].iter().rev().map(|it| it.0.clone()));
            keep = at;
        }
        if keep < self.applied.len() || goes.is_some() {
            let m = match goes {
                Some((.., before)) => before,
                None => self.applied[keep].1,
            };
            for (node, _) in self.applied.drain(keep..) {
                self.at.remove(&Rc::as_ptr(&node));
                match node.ev {
                    LinEv::Bind { .. } if node.elaborated.definition.is_some() => {
                        self.lets.pop();
                        self.same_lets = self.same_lets.min(self.lets.len());
                    }
                    LinEv::Kernel { .. } => self.same_lets = 0,
                    _ => {}
                }
            }
            self.restore(m);
        }
        for node in path.into_iter().rev() {
            self.hold(cx, el);
            let m = self.checkpoint();
            self.apply(cx, st, el, (&node.ev, node.elaborated.definition));
            match (&node.ev, node.elaborated.definition) {
                (LinEv::Bind { lvl, .. }, Some(definition)) => self.lets.push((lvl.0, definition)),
                // (it may have replaced any entry)
                (LinEv::Kernel { .. }, _) => self.same_lets = 0,
                _ => {}
            }
            self.at.insert(Rc::as_ptr(&node), self.applied.len());
            self.applied.push((node, m));
        }
        self.hold(cx, el);
        // binders no step accounts for
        let n = cx.k.lvl().0 as usize;
        if self.restart || self.scope.depth() > n {
            debug_assert!(
                !self.restart && self.applied.is_empty(),
                "a lineage deeper than its context"
            );
            self.restart = false;
            // (a kernel context shallower than its lineage says: nothing builds one; start over
            // from the facts alone rather than guess)
            self.restore(self.origin);
            self.applied.clear();
            self.at.clear();
            self.held.clear();
            self.lets.clear();
            self.same_lets = 0;
        }
        let before = self.scope.depth();
        self.fill_to(cx, st, el, n, true);
        self.filled = self.scope.depth() - before;
        // A binder whose type was an open metavariable when its facts were taken is asked again for its record: a fresh replay would have it by now, and names that are
        // kept live tell what names replayed afresh do.
        let depth = self.scope.depth();
        self.waiting.retain(|lvl| *lvl < depth);
        self.waiting.sort_unstable();
        self.waiting.dedup();
        for k in 0..self.waiting.len() {
            let lvl = self.waiting[k];
            let b = self.scope.facts(lvl);
            if b.waits
                && b.record.is_none()
                && let Some(record) = cx.record_of_the_variable(st, el, lvl as u32)
            {
                let record = Some(record);
                self.assign(lvl, crate::live_scope::LiveBinder { record, ..b });
            }
        }
        if el.has_met_an_instance() {
            let (instances, found) = el.left_out_of_prints(cx, st);
            let faces_bear = el.faces_bear_on_instances(cx, &instances);
            if *found != *self.scope.found_again || faces_bear != self.scope.faces_bear {
                (self.scope.found_again, self.scope.faces_bear) = (found.into(), faces_bear);
                let found = self.scope.found_again.clone();
                self.step(|| LiveStep::FoundAgain(found, faces_bear));
            }
            for lvl in 0..depth {
                let instance = (instances.iter().find(|it| it.0.0 as usize == lvl)).map(|it| it.1);
                if instance != self.scope.instance(lvl) {
                    let b = self.scope.facts(lvl);
                    self.assign(lvl, crate::live_scope::LiveBinder { instance, ..b });
                }
            }
        }
    }

    /// Hold the names with no entry that `cx` binds at or below the depth reached so far. None comes late: every binder of a data declaration has a step, and a
    /// context that has a step beneath such a name has the name too.
    fn hold(&mut self, cx: &Cx, el: &Elab<'g>) {
        while let Some(&(id, name, depth)) = cx.display.no_entry.get(self.held.len())
            && depth as usize <= self.scope.depth()
        {
            let before = self.checkpoint();
            self.held.push((id, self.applied.len(), before));
            self.scope.hold(el.terms().name_str(name));
            self.step(|| LiveStep::Hold(el.terms().name_str(name)));
        }
    }

    /// Name the binders up to level `depth` that no lineage step accounts for, from the
    /// context's facts alone: `scan` their surface names (a context begun over binders that have
    /// them) or not (a kernel swap's proof binders never do).
    fn fill_to(&mut self, cx: &Cx, st: &Reader<'_, '_>, el: &Elab<'g>, depth: usize, scan: bool) {
        // (the binders that text can name, once, innermost first, for every level filled: the order
        // is sorted)
        let written = if scan && self.scope.depth() < depth {
            (cx.surface.innermost_first_by_id().into_iter())
                .map(|(id, slot)| {
                    let (l, name, value) = slot?;
                    Some((l, cx.display.written_by(id, name)?, value))
                })
                .collect()
        } else {
            Vec::new()
        };
        while self.scope.depth() < depth {
            let lvl = self.scope.depth() as u32;
            let surface = if scan {
                Self::surface_name_of(&written, el, Lvl(lvl))
            } else {
                None
            };
            let b = Self::facts(cx, st, el, lvl, surface, None);
            self.push(b);
        }
    }

    /// The innermost surface name (other than `_`) written for level `lvl`, by a scan — for
    /// binders the lineage does not cover only.
    fn surface_name_of(
        written: &[Option<(Lvl, Name, Option<TmId>)>],
        el: &Elab<'g>,
        lvl: Lvl,
    ) -> Option<Name> {
        let terms = el.terms();
        (written.iter().copied())
            .flatten()
            .find(|(l, n, _)| *l == lvl && &*terms.name_str(*n) != "_")
            .map(|(_, n, _)| n)
    }

    /// What the rule needs to know of the binder at `lvl` whose surface slot (if any) is
    /// written `surface`.
    fn facts(
        cx: &Cx,
        st: &Reader<'_, '_>,
        el: &Elab<'g>,
        lvl: u32,
        surface: Option<Name>,
        kname: Option<Name>,
    ) -> crate::live_scope::LiveBinder {
        let terms = el.terms();
        let n = cx.k.lvl().0;
        debug_assert!(lvl < n, "facts of a binder not in the context");
        // (whether the level is HIDDEN is not read off `cx.display`: that holds what later steps of
        // the lineage hid too, and a context descending from an earlier step must replay this
        // step the same — hiding is the `Hide` step's to apply)
        let kname = kname.unwrap_or_else(|| cx.k.lookup(st, n - 1 - lvl).expect("in range").name);
        let written = surface.filter(|w| &*terms.name_str(*w) != "_");
        let hint = terms.name_str(written.unwrap_or(kname));
        // what a goal lists on its own account besides the writable binders: named
        // non-definitions (a definition the body cannot name — the compiler's own — takes a name
        // only when a printed term mentions it, like an anonymous binder)
        let blank = &*terms.name_str(kname) == "_";
        let proper = !blank && !cx.is_definition(st, lvl);
        let plain = if blank { terms.name("x") } else { kname };
        crate::live_scope::LiveBinder {
            hint,
            written: written.is_some(),
            proper,
            hidden: false,
            // (by what was told before the binder was made; what is told later is a later step's to apply)
            gives_way: written.is_none() && cx.display.gives_way(Lvl(lvl), plain, Lvl(lvl)),
            applied_only: false,
            telescope: None,
            age: 0,
            shadows: Vec::new(),
            record: cx.record_of_the_variable(st, el, lvl),
            waits: (cx.k.lookup(st, n - 1 - lvl))
                .is_some_and(|b| the_metavariable_that_is_a_type(st, b.ty).is_some()),
            kind: match cx.k.lookup(st, n - 1 - lvl).map(|b| st.m.view(b.ty)) {
                None | Some(Form::ProofSort(_)) => LevelKind::Prf,
                Some(Form::Interval) => LevelKind::Dim,
                Some(Form::CofSort) => LevelKind::Cof,
                Some(_) => LevelKind::Term,
            },
            instance: None,
            part_of: None,
        }
    }

    fn push(&mut self, b: crate::live_scope::LiveBinder) {
        if b.waits {
            self.waiting.push(self.scope.depth());
        }
        self.scope.push(&b);
        self.step(|| LiveStep::Push(b));
    }

    fn apply(
        &mut self,
        cx: &Cx,
        st: &Reader<'_, '_>,
        el: &Elab<'g>,
        (ev, definition): (&LinEv, Option<TmId>),
    ) {
        let terms = el.terms();
        match ev {
            LinEv::Bind { lvl, name, surface } => {
                if lvl.0 >= cx.k.lvl().0 {
                    debug_assert!(false, "a lineage longer than its context");
                    return;
                }
                // binders below it that no step accounts for (a context begun over a module's
                // parameters): named first, from the facts alone
                self.fill_to(cx, st, el, lvl.0 as usize, true);
                if self.scope.depth() > lvl.0 as usize {
                    // (a binder below the scope's depth: no context is built that way; were it,
                    // start over from the facts rather than leave stale checkpoints behind)
                    debug_assert!(false, "a Bind step below the live scope's depth");
                    self.restart = true;
                    return;
                }
                let mut b = Self::facts(cx, st, el, lvl.0, *surface, Some(*name));
                let part = |t| antt_text::copy::as_a_part(terms, (t, lvl.0 as usize), |_| true);
                b.part_of = definition.and_then(part).map(Into::into);
                self.push(b);
                let argument = cx.display.argument_bound_at(*lvl);
                let outer = argument.map(|name| self.scope.would_take(&terms.name_str(name)));
                for l in outer.into_iter().flatten().filter(|l| *l < lvl.0 as usize) {
                    let mut b = self.scope.facts(l);
                    b.gives_way = true;
                    self.assign(l, b);
                }
            }
            LinEv::AppliedOnly(lvl, telescope) | LinEv::ReadBy(lvl, telescope) => {
                let l = lvl.0 as usize;
                if l < self.scope.depth() {
                    let mut b = self.scope.facts(l);
                    b.applied_only = matches!(ev, LinEv::AppliedOnly(..));
                    b.telescope = telescope.clone();
                    self.assign(l, b);
                }
            }
            LinEv::Alias { lvl, name } => {
                let l = lvl.0 as usize;
                if l >= self.scope.depth() || &*terms.name_str(*name) == "_" {
                    return;
                }
                let mut b = Self::facts(cx, st, el, lvl.0, Some(*name), None);
                let old = self.scope.facts(l);
                (b.hidden, b.gives_way) = (old.hidden, old.gives_way);
                // (the name an earlier surface slot wrote the level by still shadows the binders
                // outside it, as every surface slot does: keep it as a claim)
                b.shadows = old.shadows;
                if old.written && old.hint != b.hint {
                    // (the newest slot of a spelling is the one that counts)
                    b.shadows.retain(|(s, _)| *s != old.hint);
                    b.shadows.push((old.hint, old.age));
                }
                let newest = b.hint.clone();
                b.shadows.retain(|(s, _)| *s != newest);
                self.assign(l, b);
            }
            LinEv::Kernel { depth } => {
                let d = (*depth as usize).min(cx.k.lvl().0 as usize);
                if self.scope.depth() > d {
                    // (a kernel context shallower than the lineage before it: none is built)
                    debug_assert!(false, "a Kernel step shallower than the live scope");
                    self.restart = true;
                    return;
                }
                self.fill_to(cx, st, el, d, false);
            }
            LinEv::Guest(reach, depth) => {
                self.fill_to(cx, st, el, *depth as usize, false);
                for (l, written) in reach.writable_in(terms, *depth).into_iter().enumerate() {
                    let old = self.scope.facts(l);
                    let same = match written {
                        Some((name, _)) => old.written && old.hint == terms.name_str(name),
                        None => !old.written,
                    };
                    if !old.applied_only && !same {
                        let mut b = Self::facts(cx, st, el, l as u32, written.map(|w| w.0), None);
                        b.hidden = old.hidden;
                        b.gives_way |= old.gives_way;
                        self.assign(l, b);
                    }
                }
            }
            LinEv::Hide(levels) => {
                let mut all = Vec::new();
                for &(lvl, gives_way) in levels {
                    let l = lvl.0 as usize;
                    if l < self.scope.depth() {
                        let mut b = self.scope.facts(l);
                        match gives_way {
                            None => b.hidden = true,
                            Some(it) if b.written || it == b.gives_way => continue,
                            Some(it) => b.gives_way = it,
                        }
                        all.push((l, b));
                    }
                }
                self.scope.assign_all(all.iter().map(|(l, b)| (*l, b)));
                (all.into_iter()).for_each(|(l, b)| self.step(|| LiveStep::Assign(l, b)));
            }
        }
    }
}

pub(crate) fn at_sight(st: &Reader<'_, '_>, v: Val) -> AtSight {
    let mut v = st.peek(v);
    if let Form::Data(d, sort, ..) = st.m.view(v) {
        let data = DataId(st.m.outer_id(d.0).1);
        return AtSight::Data(SortRef { data, sort });
    }
    while matches!(
        st.m.view(v),
        Form::App(..) | Form::Proj(..) | Form::ExtApp(..) | Form::Elim(..)
    ) {
        v = st.peek(st.m.part(v, 0));
    }
    st.reference(v)
        .map_or(AtSight::Other, |it| AtSight::Folded(it.0))
}

impl Cx {
    /// This context, where a print writes calls of the variable at `lvl`, a field of the record that is being declared, with the braces of `skeleton`.
    pub(crate) fn read_by(self, lvl: Lvl, skeleton: &[Option<ImplicitBinder>]) -> Cx {
        Cx {
            lin: self.step(LinEv::ReadBy(lvl, telescope_in_hand(skeleton, &[]))),
            ..self
        }
    }
}

impl Cx {
    /// The levels of what the `elim`s around match on.
    fn matched_levels(&self) -> Vec<u32> {
        Vec::from_iter((0..self.lvl().0).filter(|l| self.display.matched.has(Lvl(*l))))
    }
}

impl Cx {
    /// This context, come into `guest`, a term of the arena `tree`.
    fn in_the_guest(&self, terms: &Terms, tree: u32, guest: &crate::ast::Guest) -> Cx {
        let mut d = Display::clone(&self.display);
        let names = guest.names.iter();
        d.guest = Some(Rc::new(AGuest {
            is: (tree, guest.from),
            at: guest.at,
            instances_aside: guest.instances_aside,
            names: names.map(|(id, name)| (*id, terms.name(name))).collect(),
            around: self.surface.clone(),
        }));
        let cx = Cx {
            display: Rc::new(d),
            ..self.clone()
        };
        Cx {
            lin: cx.step(LinEv::Guest(cx.reach(), cx.lvl().0)),
            ..cx
        }
    }
}

impl<'a> Elab<'a> {
    /// Keeps `e ⇐ expected` for a refusal within `e`, if `e` stands in a text and the host wants a part of `expected`. No step and no byte is counted.
    #[cold]
    #[inline(never)]
    pub(super) fn note_the_goal(
        &self,
        cx: &Cx,
        st: &Reader<'_, '_>,
        e: crate::ast::TmRef,
        expected: &Val,
    ) {
        let at = self.span(e);
        let text = self.src.get(at.start as usize..at.end as usize);
        if text.is_none_or(str::is_empty) || self.parts_wanted(st, *expected).is_none() {
            return;
        }
        // (a fresh `postponed`)
        let apart = Cx {
            postponed: Rc::default(),
            ..cx.clone()
        };
        (cx.postponed.goals.borrow_mut()).insert((at.start, at.end), (apart, *expected));
    }
}

/// `v`, with each part that stands at several places bound once, if that can be read.
fn with_its_sharing(k: &KCxt, st: &mut Reader<'_, '_>, v: Val) -> Option<TmId> {
    let v = k.here(st, v);
    st.within(16 * SHOWN_STEPS, |st| {
        st.quote_sharing(k.q(), (None, v), Some(&[]))
    })
}

impl Cx {
    /// The step that bound each entry, if the context was built one binder at a time.
    pub(crate) fn binder_steps(&self) -> Option<Vec<&Lin>> {
        Lin::binder_steps(self.lin.as_deref(), self.k.lvl().0)
    }
}

/// How many solutions have been told.
pub(crate) fn solutions(el: &Elab<'_>) -> u64 {
    el.metas.solved_so_far() as u64
}
