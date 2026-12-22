// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The net under the print of a built module. The printer spells names by a model of the scope checker ([`super`]), and a model can fall short. So
//! when a module's print is written, antt's own scope checker reads it, elaborating nothing, and each group that it reads is held against the
//! group that was built: the same tree, up to what hangs on who made its names and to the order of the constructors that share a name ([`crate::incr::key::GroupKey::likeness`]), and to a tactic's own set that only the reading has. What the model
//! misses is then seen, whatever it is: a name that a reader finds something else for, an application that is grouped otherwise, a line
//! that layout takes for something else.
//!
//! The module's table is held too: what the reading exports against what was built ([`tables_differ`]). docs/printing-what-was-built.md, section 3, says what the net does not see.

use crate::ast::{Arg, Ast, Binder, BinderKind, Dim, GlobalId, Head, Passes, Tm, TmRef};
use crate::hash::Map;
use crate::names::Origin;
use crate::scope::{
    Admit, FieldsOpened, FileId, GlobalKind, GlobalTable, ModuleExports, ModuleId, NamesOnly,
    ScopeError, ScopeErrorKind, Scoped, ScopedKind, Toks,
};
use crate::span::Span;
use crate::token::TokIx;

/// `g` as two readings are compared ([`even_out`]).
pub(crate) fn comparable(g: &Scoped) -> Scoped {
    let mut g = g.clone();
    even_out(&mut g);
    g
}

/// Takes out of `g` what two readings of one text, or a built tree and its print's reading, may differ in and mean the same by. The list of what `open` lines
/// above the group bring goes: it only decides how the group is displayed. So do the `open` lines of `where` blocks, which the print leaves out, and the record that a host names for an opened value, which no text names. Each application of an operator becomes the application of its
/// name, which the print writes where the operator's form is not in force. One Π over several binders is split at each
/// unnamed domain, and a product's last component loses its name and, unless the type that it shares calls a tactic, gets a type of its own, as a text has them. The numerals `0` and `1` become the ends of a dimension, which
/// is how a text's are read; the elaborator makes the numeral of them again where a number is wanted. What a host says of a whole `mutual` block, that it is
/// private, is said of each member.
fn even_out(g: &mut Scoped) {
    // (a loop: groups nest as deep as a text likes)
    let mut todo = vec![g];
    while let Some(g) = todo.pop() {
        even_out_the_terms(g);
        match &mut g.kind {
            ScopedKind::Function { clauses, .. } => {
                for c in clauses.iter_mut() {
                    (c.where_).retain(|w| !matches!(w.kind, ScopedKind::Open { .. }));
                }
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_));
            }
            ScopedKind::Mutual(members) => {
                // (in a text each member says for itself whether it is private, and the block says nothing)
                let private = std::mem::take(&mut g.private);
                members.iter_mut().for_each(|m| m.private |= private);
                todo.extend(members);
            }
            ScopedKind::Open { record, .. } => *record = None,
            ScopedKind::Data(_) | ScopedKind::Record(_) | ScopedKind::Ruleset { .. } => {}
        }
    }
}

/// Takes the tactics' own sets off the calls in `g`, and gives each tactic with the set that it had.
fn without_own_sets(g: &mut Scoped) -> Vec<(GlobalId, Tm)> {
    let (mut todo, mut all) = (vec![g], Vec::new());
    while let Some(g) = todo.pop() {
        for t in (0..g.ast.len() as u32).map(TmRef) {
            if let call @ Tm::Tactic { own: Some(_), .. } = g.ast.get(t)
                && let mut call = call.clone()
                && let Tm::Tactic { tactic, own, .. } = &mut call
            {
                all.extend(own.take().map(|set| (*tactic, g.ast.get(set).clone())));
                g.ast.replace(t, call);
            }
        }
        match &mut g.kind {
            ScopedKind::Function { clauses, .. } => {
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_))
            }
            ScopedKind::Mutual(members) => todo.extend(members),
            _ => {}
        }
    }
    all
}

/// [`even_out`], of `g`'s own arena.
fn even_out_the_terms(g: &mut Scoped) {
    g.opened.clear();
    // (`Passes::by_way_of` is a shortcut to the same arguments, which a host may leave out)
    for t in g.ast.terms_mut() {
        if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
            match head {
                Head::Global(_, it) => *it = Passes::by(it.steps().to_vec()),
                Head::Derived(it) => it.passes = Passes::by(it.passes.steps().to_vec()),
                _ => {}
            }
        }
    }
    for k in 0..g.ast.len() as u32 {
        let t = TmRef(k);
        let (op, args) = match g.ast.get(t).clone() {
            Tm::OpApp { op, args, .. } => (op, args),
            Tm::Numeral(digits) if matches!(&*digits, "0" | "1") => {
                let end = if &*digits == "0" { Dim::Zero } else { Dim::One };
                g.ast.replace(t, Tm::Dim(end));
                continue;
            }
            Tm::Pi(binders, cod) => {
                split_at_the_unnamed(&mut g.ast, t, binders, cod);
                continue;
            }
            Tm::Times(mut components) => {
                if let Some(last) = components.last_mut() {
                    // (written again, the type stands under the names before it, which a tactic in it would reach)
                    let (mut todo, mut a_tactic) = (vec![last.ty], false);
                    while let Some(part) = todo.pop().filter(|_| last.repeats) {
                        a_tactic |= matches!(g.ast.get(part), Tm::Tactic { .. });
                        g.ast.children(part, &mut todo);
                    }
                    (last.name, last.repeats) = (None, a_tactic);
                }
                g.ast.replace(t, Tm::Times(components));
                continue;
            }
            _ => continue,
        };
        let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let named = match op {
            Head::ProjOf { of, field } => Tm::Proj(of, field),
            head => Tm::Head(head),
        };
        // (a host may build an operator's application with no place at all: that is its name)
        let Some((last, before)) = args.split_last() else {
            g.ast.replace(t, named);
            continue;
        };
        let at = g.ast.span(t);
        let mut f = g.ast.push(at, named);
        for a in before {
            f = g.ast.push(at, Tm::App(f, Arg::Explicit(*a)));
        }
        g.ast.replace(t, Tm::App(f, Arg::Explicit(*last)));
    }
}

/// In a text an unnamed domain is a Π of its own, `(x : A) → B → C`. A host can build one Π over several binders with such a domain among them: it becomes the Πs
/// that the text gives.
fn split_at_the_unnamed(ast: &mut Ast, t: TmRef, binders: Vec<Binder>, cod: TmRef) {
    let unnamed = |b: &Binder| b.name.is_none() && b.kind != BinderKind::Cof;
    if binders.len() < 2 || !binders.iter().any(unnamed) {
        return;
    }
    // the runs, each an unnamed domain or what stands between two of them
    let mut runs: Vec<Vec<Binder>> = Vec::new();
    for b in binders {
        match runs.last_mut() {
            Some(run) if !unnamed(&b) && !run.iter().any(unnamed) => run.push(b),
            _ => runs.push(vec![b]),
        }
    }
    let at = ast.span(t);
    let mut cod = cod;
    while runs.len() > 1 {
        let run = runs.pop().expect("more than one");
        cod = ast.push(at, Tm::Pi(run, cod));
    }
    ast.replace(t, Tm::Pi(runs.pop().expect("one is left"), cod));
}

/// A group that the print holds, as it was built.
#[derive(Clone, Copy)]
pub(crate) struct AsBuilt<'k> {
    pub group: &'k Scoped,
    /// the ids that the session gave its names
    pub minted: &'k [(TokIx, GlobalId)],
    /// of an `open` line, the fields that the session found for its names
    pub fields: Option<&'k FieldsOpened>,
    /// what the session calls it
    pub name: &'k str,
    /// its number among the groups that were kept of the module
    pub nth: usize,
}

/// A group that is read otherwise than it was built.
pub(crate) struct Listed {
    /// its number among the groups that were kept of the module, if it is one of them
    pub nth: Option<usize>,
    /// what the session calls it, or what the reading does, or [`THE_MODULE`]
    pub name: String,
    pub how: String,
    pub kind: Kind,
}

/// In what way a group is read otherwise than it was built.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// as something else, in silence
    SomethingElse,
    /// the reader refuses it: so whoever reads the print back hears of it
    Refused,
    /// The reader has nothing in its place: it went past it, for what it made of another group, or ended before it. Whoever reads the print back misses it
    Lost,
    /// this run's stack ran out in the reading, or a check of antt's own failed in it: nothing is known of the group
    NotRead,
}

/// What stands before the scope checker's own words, where it refuses something.
pub(crate) const REFUSES_IT: &str = "the scope checker refuses it: ";

/// What stands in [`super::Printed::read_otherwise`] for the name of a group where the whole text is meant.
pub(crate) const THE_MODULE: &str = "(module)";

/// The session's side of the scope check of a print ([`Admit`]). It elaborates nothing. Each group that the scope checker reads gets the ids of the group that
/// was built in its place, so that the module's own items are the same items in both readings, and is held against that group.
pub(crate) struct Net<'k> {
    /// the groups that the print holds, in its order
    built: Vec<AsBuilt<'k>>,
    /// for each of them, the name by which it is found again in the reading ([`found_by`])
    found_by: Vec<Option<&'k str>>,
    /// which of them is found by each such name
    by_name: Map<&'k str, usize>,
    /// the table that their names are in
    tk: Toks<'k>,
    /// how many of them the scope checker has come to or passed
    read: usize,
    /// which `module _` block of the reading each built one is, and the other way round
    blocks: (Map<ModuleId, ModuleId>, Map<ModuleId, ModuleId>),
    file: FileId,
    stack: antt_terms::StackBudget,
    /// the groups that are read otherwise than they were built
    otherwise: Vec<Listed>,
    /// [`AsBuilt::fields`] of the group read last, if it was read as it was built
    fields: Option<&'k FieldsOpened>,
}

impl<'k> Net<'k> {
    pub(crate) fn new(
        built: Vec<AsBuilt<'k>>,
        tk: Toks<'k>,
        file: FileId,
        stack: antt_terms::StackBudget,
    ) -> Net<'k> {
        let found_by: Vec<_> = built.iter().map(|built| found_by(tk, built)).collect();
        // (Of two that are found by one name, the first. A `mutual` block is found by each member's first name too: if it is refused, the member at fault
        // is told first.)
        let given = |tok: &TokIx| !matches!(tk.origin(*tok), Origin::Generated { .. });
        let members = |k: usize| match &built[k].group.kind {
            ScopedKind::Mutual(members) => members.iter().filter_map(first_declared).collect(),
            _ => Vec::new(),
        };
        let mut by_name = Map::default();
        for k in (0..built.len()).rev() {
            by_name.extend(
                members(k)
                    .iter()
                    .filter(|tok| given(tok))
                    .map(|tok| (tk.text(*tok), k)),
            );
            by_name.extend(found_by[k].map(|by| (by, k)));
        }
        Net {
            by_name,
            found_by,
            built,
            tk,
            read: 0,
            fields: None,
            blocks: Default::default(),
            file,
            stack,
            otherwise: Vec::new(),
        }
    }

    /// The scope check is over: the groups that it never came to are read otherwise too. Not so if it `stopped` before the text's end: then nothing is known of what
    /// comes after, and what stopped it is said of the whole.
    pub(crate) fn done(mut self, stopped: bool) -> Vec<Listed> {
        if !stopped {
            self.passes(self.built.len());
        }
        self.otherwise
    }

    /// The built group `of` is read otherwise.
    fn says(&mut self, of: AsBuilt<'k>, how: impl Into<String>, kind: Kind) {
        self.otherwise.push(Listed {
            nth: Some(of.nth),
            name: of.name.to_string(),
            how: how.into(),
            kind,
        });
    }

    /// The reading has something under the name `of` that stands in no built group's place.
    fn says_of_none(&mut self, of: Option<&str>, how: impl Into<String>, kind: Kind) {
        self.otherwise.push(Listed {
            nth: None,
            name: of.unwrap_or(THE_MODULE).to_string(),
            how: how.into(),
            kind,
        });
    }

    /// The reading has gone past the built groups before number `upto` without coming to them.
    fn passes(&mut self, upto: usize) {
        for k in self.read..upto {
            let lost = self.built[k];
            let how = "the scope checker does not come to it";
            self.says(lost, how, Kind::Lost);
        }
        self.read = self.read.max(upto);
    }

    /// The built group in whose place the scope checker has read a group that declares `first` first, or nothing. `an_open`: whether that is an `open` line, if
    /// that is known. It is the one that is found by that name, if it is still to come: the reading has then lost the ones before it. Else
    /// the next one, if that is found by no name and may be it. `None`: the print holds a group that was not built.
    fn in_whose_place(
        &mut self,
        first: Option<&str>,
        an_open: Option<bool>,
    ) -> Option<AsBuilt<'k>> {
        let named = first.and_then(|first| self.by_name.get(first).copied());
        let next = |net: &Self| {
            let built = net.built.get(net.read)?;
            let open = matches!(built.group.kind, ScopedKind::Open { .. });
            let may_be = net.found_by[net.read].is_none() && an_open.is_none_or(|it| it == open);
            may_be.then_some(net.read)
        };
        let at = named.filter(|at| *at >= self.read).or_else(|| next(self))?;
        self.passes(at);
        self.read = at + 1;
        Some(self.built[at])
    }

    /// How the group `read` differs from `built`, in whose place it stands and whose ids its names have, if it does.
    fn differs(
        &mut self,
        built: AsBuilt<'k>,
        toks: Toks<'_>,
        read: &Scoped,
    ) -> Option<(String, Kind)> {
        let else_than = |how: &str| Some((how.to_string(), Kind::SomethingElse));
        let (tk, stack) = (self.tk, self.stack);
        let generated = |tok: TokIx| matches!(tk.origin(tok), Origin::Generated { .. });
        // (A name that the group declares is found by its number in the tree; by its text from outside. The value that an `open` line defines has a name
        // of the scope checker's making.)
        let (was, is) = (built.group.members(), read.members());
        let named_alike = |(a, b): (&TokIx, &TokIx)| generated(*a) || tk.text(*a) == toks.text(*b);
        let an_open = matches!(built.group.kind, ScopedKind::Open { .. });
        if was.len() != is.len() || !(an_open || was.iter().zip(&is).all(named_alike)) {
            return else_than("it declares other names than were built");
        }
        // (a block's number is the builder's or the reader's own; which groups share a block is not)
        let blocks_of = |g: &Scoped| -> Vec<ModuleId> {
            let under = match &g.kind {
                ScopedKind::Mutual(members) => members.first().unwrap_or(g),
                _ => g,
            };
            under.modules.iter().map(|(id, ..)| *id).collect()
        };
        let (was, is) = (blocks_of(built.group), blocks_of(read));
        let (there, back) = (&mut self.blocks.0, &mut self.blocks.1);
        let same_block = |(a, b): (&ModuleId, &ModuleId)| {
            *there.entry(*a).or_insert(*b) == *b && *back.entry(*b).or_insert(*a) == *a
        };
        if was.len() != is.len() || !was.iter().zip(&is).all(same_block) {
            return else_than("it stands in other `mod _` blocks than it was built in");
        }
        let (mut was, mut read) = (comparable(built.group), comparable(read));
        // (a text's call has its tactic's own set, whether or not the host gave it one)
        let (mut given, mut found) = (without_own_sets(&mut was), without_own_sets(&mut read));
        given.dedup();
        found.dedup();
        if !given.iter().all(|it| found.contains(it)) {
            return else_than("a call of a tactic is read without the set that it was built with");
        }
        mark_alike(&was, &mut read, &generated);
        // (any names will do by which the same item has the same name in both)
        let name_of = |g: GlobalId| -> std::sync::Arc<str> { g.0.to_string().into() };
        let likeness =
            |tk: Toks<'_>, g: &Scoped| crate::incr::key::GroupKey::likeness(tk, &name_of, g, stack);
        match (likeness(tk, &was), likeness(toks, &read)) {
            (Some(was), Some(is)) if was == is => None,
            (Some((was, _)), Some((is, _))) => {
                // (for whoever looks into it, by [`crate::incr::key::GroupKey`]'s encoding)
                let same = was.iter().zip(&is).take_while(|(a, b)| a == b).count();
                else_than(&format!(
                    "it is read as another tree than was built (written out as bytes, the two differ from byte {same} on, of {} and {})",
                    was.len(),
                    is.len()
                ))
            }
            _ => Some((
                "the tree that was built and the one that is read could not be compared: the stack ran out, or a variable has no binder"
                    .to_string(),
                Kind::NotRead,
            )),
        }
    }
}

/// How the table of a module as its print is read, `read`, differs from the table of the module as it was built: each difference with the item whose row it is, if it is an item's. Both are
/// whole tables ([`ModuleExports::whole`]), and the module's own items have the same ids in both ([`Net`]). Every row that was built is read, with its marks: its spelling, its fixity,
/// whether it is `pub`, whether it gives the right to unfold; and an item of the module's own is sealed in both or in neither. The reading has rows more: for the `use` lines that the
/// print chose for itself, and for a declaration under a generated name, which the print has to spell. Those are private, so only the module itself and the modules below it
/// see them; a row more that is `pub` is a difference. `counts`: whether an item's rows are held at all. `modules`: whether the rows that denote modules are.
#[expect(
    clippy::disallowed_fields,
    reason = "for a display: both are tables of the module in hand, and nothing that is built or checked hangs on what a line of its print says"
)]
pub(crate) fn tables_differ(
    built: &ModuleExports,
    read: &ModuleExports,
    counts: &dyn Fn(GlobalId) -> bool,
    modules: bool,
) -> Vec<(Option<GlobalId>, String)> {
    let mut differ = Vec::new();
    let shown = crate::names::shown;
    for row in built.names.iter().filter(|row| counts(row.global)) {
        if !read.names.named(&row.spelling).contains(row) {
            let how = format!(
                "as it is printed the module does not export `{}` as it was built: under that name it has another item, another fixity, another `pub` or `unfoldable` mark, or nothing",
                shown(&row.spelling)
            );
            differ.push((Some(row.global), how));
        } else if built.sealed.contains(&row.global) != read.sealed.contains(&row.global) {
            let how = format!(
                "other modules may unfold `{}` as it was built and not as it is printed, or the other way round",
                shown(&row.spelling)
            );
            differ.push((Some(row.global), how));
        }
    }
    for row in read.names.iter().filter(|row| counts(row.global)) {
        if row.public && !built.names.named(&row.spelling).contains(row) {
            let how = format!(
                "as it is printed the module exports `{}`, which it did not as it was built",
                shown(&row.spelling)
            );
            if !differ.iter().any(|(of, _)| *of == Some(row.global)) {
                differ.push((Some(row.global), how));
            }
        }
    }
    if modules {
        let rows = |table: &ModuleExports| -> Vec<(String, String, bool, crate::ast::Passes)> {
            (&table.modules)
                .into_iter()
                .map(|row| {
                    (
                        row.spelling.to_string(),
                        row.table.module.clone(),
                        row.public,
                        row.table.taken_at.clone(),
                    )
                })
                .collect()
        };
        let (was, is) = (rows(built), rows(read));
        let lost = was.iter().filter(|row| !is.contains(row));
        let new = is.iter().filter(|row| row.2 && !was.contains(row));
        for (spelling, ..) in lost.chain(new) {
            let how = format!(
                "as it is printed the module does not pass the module `{}` on as it was built",
                shown(spelling)
            );
            if !differ.iter().any(|(_, said)| *said == how) {
                differ.push((None, how));
            }
        }
    }
    differ
}

/// The name by which a built group is found again in the reading: the first that it declares, in the order in which a group's names get their ids, unless the
/// print may have respelled it (a generated name), or the scope checker makes it up (the value that an `open` line defines).
fn found_by<'k>(tk: Toks<'k>, built: &AsBuilt<'k>) -> Option<&'k str> {
    let first = first_declared(built.group)?;
    let made_up = matches!(built.group.kind, ScopedKind::Open { .. });
    let respelled = made_up || matches!(tk.origin(first), Origin::Generated { .. });
    (!respelled).then(|| tk.text(first))
}

/// The first name that `group` declares, in the order in which a group's names get their ids.
fn first_declared(group: &Scoped) -> Option<TokIx> {
    let mut first = None;
    group.declares(&mut |tok, _| {
        first.get_or_insert(tok);
        GlobalId(u32::MAX)
    });
    first
}

/// The print marks no function under a generated name `pub`, since no module's table has it: so where every name that a group of `built` declares is
/// generated, the group of `read` in its place gets its mark.
fn mark_alike(built: &Scoped, read: &mut Scoped, generated: &dyn Fn(TokIx) -> bool) {
    // (a loop, as wherever groups are gone through)
    let mut todo = vec![(built, read)];
    while let Some((built, read)) = todo.pop() {
        if built.declared_names().into_iter().all(generated) {
            read.private = built.private;
        }
        if let (ScopedKind::Mutual(was), ScopedKind::Mutual(is)) = (&built.kind, &mut read.kind) {
            todo.extend(was.iter().zip(is));
        }
    }
}

impl Admit for Net<'_> {
    fn admit(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let an_open = matches!(group.kind, ScopedKind::Open { .. });
        let first = first_declared(group).map(|tok| toks.text(tok));
        let first = first.filter(|_| !an_open);
        let Some(built) = self.in_whose_place(first, Some(an_open)) else {
            let how = "the print has a group that was not built";
            self.says_of_none(first, how, Kind::SomethingElse);
            return NamesOnly::new(self.file).admit(toks, globals, group);
        };
        // the ids of what was built, in the order in which a group's names get theirs
        let mut ids = Vec::new();
        built.group.declares(&mut |tok, _| {
            let id = built
                .minted
                .iter()
                .find(|(t, _)| *t == tok)
                .map(|(_, g)| *g);
            ids.push(id);
            id.unwrap_or(GlobalId(u32::MAX))
        });
        let mut names = Vec::new();
        group.declares(&mut |tok, _| {
            names.push(tok);
            let id = ids.get(names.len() - 1).copied().flatten();
            id.unwrap_or(GlobalId(u32::MAX))
        });
        if names.len() != ids.len() || ids.iter().any(Option::is_none) {
            let how = "it declares more or fewer names than were built";
            self.says(built, how, Kind::SomethingElse);
            return NamesOnly::new(self.file).admit(toks, globals, group);
        }
        // (what a host builds has not been held to it, so the refusal may stand)
        let for_a_form = |g: &'_ Scoped| {
            let first = g
                .below()
                .next()
                .filter(|_| matches!(g.kind, ScopedKind::Mutual(_)));
            let why = first.unwrap_or(g).ast.refused_for_a_form();
            why.map(|it| format!("{REFUSES_IT}{}", it.0.message.finding()))
        };
        let refused = for_a_form(group).filter(|_| for_a_form(built.group).is_none());
        let refused = refused.map(|how| (how, Kind::Refused));
        match self.differs(built, toks, group).or(refused) {
            Some((how, kind)) => self.says(built, how, kind),
            None => self.fields = built.fields,
        }
        Ok(names.into_iter().zip(ids.into_iter().flatten()).collect())
    }

    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        self.fields.take().cloned()
    }

    /// A print writes the projections. So the net takes the `*` of a record's `open` line to bring nothing, and refuses a name below it that is not in scope. Of a list it knows no fields.
    fn fields_ahead(
        &mut self,
        _toks: Toks<'_>,
        _globals: &mut GlobalTable,
        so_far: &Scoped,
    ) -> Option<FieldsOpened> {
        let ScopedKind::Record(r) = &so_far.kind else {
            return None;
        };
        let line = r.field_opened.iter().flatten().next_back()?;
        line.names.is_empty().then(Vec::new)
    }

    fn unscoped(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        file: FileId,
        group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        let first = group.map(|tok| toks.text(tok));
        let how = format!("{REFUSES_IT}{}", err.message.finding());
        let kind = match err.kind {
            ScopeErrorKind::ResourceLimit => Kind::NotRead,
            _ => Kind::Refused,
        };
        // (a refused `mutual` block is told member by member: the later ones belong to the built group that the one told first has found)
        let declares = |built: &AsBuilt<'_>| {
            matches!(built.group.kind, ScopedKind::Mutual(_))
                && (built.minted.iter()).any(|(tok, _)| Some(self.tk.text(*tok)) == first)
        };
        let last = self
            .read
            .checked_sub(1)
            .and_then(|k| self.built.get(k).copied());
        let built = match last.filter(declares) {
            Some(same) => Some(same),
            None => self.in_whose_place(first, None),
        };
        let Some(built) = built else {
            self.says_of_none(first, how, kind);
            return NamesOnly::new(self.file).unscoped(toks, globals, file, group, names, err);
        };
        self.says(built, how, kind);
        // (its names get the built ids where they are spelled alike, so that the groups that cite them are not read otherwise for its sake)
        let id_of = |text: &str| {
            let spelled = |(tok, _): &&(TokIx, GlobalId)| self.tk.text(*tok) == text;
            built.minted.iter().find(spelled).map(|(_, id)| *id)
        };
        let ids: Option<Vec<_>> = (names.iter())
            .map(|(tok, ..)| id_of(toks.text(*tok)).map(|id| (*tok, id)))
            .collect();
        ids.unwrap_or_else(|| {
            NamesOnly::new(self.file).unscoped(toks, globals, file, group, names, err)
        })
    }
}
