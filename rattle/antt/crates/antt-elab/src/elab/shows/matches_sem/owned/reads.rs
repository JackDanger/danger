// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What reads the crate's data back: values into shown terms, declared things and binders into names, spans into places.

use super::*;

/// A comparison of the text's, read back ([`Reads::compared_of_the_text`]): the data; the two sides as parts of a message, the text's first; and what `Elab::noting_what_has_holes` wants.
pub(super) struct OfTheText {
    pub(super) compared: m::ComparedAt,
    pub(super) first: Part,
    pub(super) second: Part,
    pub(super) shown: ShownMetas,
    pub(super) ty: Option<Val>,
    pub(super) values: [Val; 2],
}

/// A variable, the names under which the text writes its components (none at a blank), and their labels in a record's pattern.
pub(super) type WrittenApart = (MVar, Vec<Option<crate::token::TokIx>>, Option<Vec<Name>>);

/// [`WrittenApart`] as a refusal shows it, in the order of the type's fields ([`Reads::with_the_texts_tuples`]).
pub(super) type AsATuple = (NamedItem, Vec<Option<NamedItem>>, Option<Vec<NamedItem>>);

/// What reads the crate's data back: the judge, and the context in which the refusal was made, which is the one to print in.
pub(super) struct Reads<'j, 'e, 'a, 'g, 'v> {
    pub(super) judge: &'j mut Judge<'e, 'a, 'g, 'v>,
    pub(super) here: Cx,
    /// where each live variable stands in the text's patterns ([`names`])
    pub(super) stands: Vec<(MVar, m::Stands)>,
    /// an entry's old binder, with the one by which it was bound again: the old one is shown as the new ([`names::Named::bound_again`])
    pub(super) bound_again: Vec<(MVar, MVar)>,
    /// the variables that the clause in hand writes as a tuple of names ([`names::Named::tuples`])
    pub(super) tuples: Vec<WrittenApart>,
    /// the arguments, still variables here, that the function's clauses match ([`names::Named::matched`])
    pub(super) matched: Vec<(MVar, u32)>,
    /// the function in whose clauses the refusal lies, among those that are compiled together
    pub(super) member: Option<usize>,
    /// of 4.5's refusal: the place at which a tuple stands beside a constructor
    pub(super) not_exact_at: Option<PatPlace<K>>,
    /// the whole arguments that the match has opened, each with its number, from 1, its name, and whether a clause binds it ([`names::Named::opened`]); once for each of its components
    pub(super) opened_arguments: Vec<(u32, NamedItem, bool)>,
    /// The live binders that are hypotheses of the recursion. `Some` marks one field's hypothesis and holds what stands at the field's place now, where that is known; `None` marks the record of them all.
    pub(super) hypotheses: Vec<(MVar, Option<Option<Val>>)>,
    /// the live binders that are the proof of an index equation, each with its type
    pub(super) equations: Vec<(MVar, Val)>,
    /// the variables that [`Reads::term`] has shown and the text cannot name, as the match knows them
    pub(super) unnamed: std::rc::Rc<std::cell::RefCell<Vec<crate::elab::shows::NotInScope>>>,
}

impl<'g, 'v> Reads<'_, '_, '_, 'g, 'v> {
    /// From here on the reader's context assumes `face`; what comes back is the context as it was, for whoever calls to put back. The two sides of a face check were compared under the face (14.5), and the
    /// crate makes its refusal once that scope has ended: read back outside it, `loop j` is not `base` on `j = 0`, and the two are told to differ where they are one. Nothing is done where
    /// the face holds already, cannot hold, or is a disjunction.
    pub(super) fn assumes(&mut self, face: Val) -> Cx {
        let outside = self.here.clone();
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let written = self.here.k.quote(st, face);
        if let crate::elab::shows::cubical::Branches::Split(mut branches) =
            el.branches(&self.here, st, face)
            && branches.len() == 1
            && let Some((_, k)) = branches.pop()
        {
            self.here = self.here.assuming(k, written);
        }
        outside
    }

    pub(super) fn term(&mut self, v: Val) -> ShownTerm {
        let (part, shows) = (self.judge.el).shown(&self.here, self.judge.st, &v, false);
        let listed = ShownMetas {
            not_in_scope: shows.not_in_scope,
            ..ShownMetas::default()
        };
        let known = self.as_the_match_knows_them(&listed);
        (self.unnamed.borrow_mut()).extend(known.not_in_scope.iter().cloned());
        ShownTerm::of(&part)
    }

    pub(super) fn valued(&mut self, t: Typed<Val>) -> m::Valued {
        m::Valued {
            value: self.term(t.value),
            ty: self.term(t.ty),
        }
    }

    /// Where a refusal found the type `ty` with no head form: the definition that it is stuck on, if that is one that does not unfold here, with what to do about it, and the same as data for the
    /// report's `related`, by which the session tries the `unfolding` line. Nothing at any other head.
    pub(super) fn stuck_on(&mut self, head: HeadKind, ty: Val) -> (Reason, Vec<Related>) {
        match head {
            HeadKind::Stuck => (self.judge.el)
                .waits_on(&self.here, self.judge.st, ty)
                .into_reason(),
            _ => (Reason(Vec::new()), Vec::new()),
        }
    }

    /// [`Reads::stuck_on`] of two values, each definition once.
    pub(super) fn values_stuck_on(&mut self, values: [Val; 2]) -> (Reason, Vec<Related>) {
        let (mut said, mut asked) = (Vec::new(), Vec::new());
        for v in values {
            let (more, named) = (self.judge.el)
                .waits_on_as(&self.here, self.judge.st, v, reason::Waits::AValue)
                .into_reason();
            if more.0 != said {
                said.extend(more.0);
                asked.extend(named);
            }
        }
        (Reason(said), asked)
    }

    /// The first thing that is open in `v`: a term's metavariable, or a level's. No hole.
    pub(super) fn first_open_in(
        &mut self,
        v: Val,
    ) -> Option<crate::elab::shows::meta::Undetermined> {
        let written = self.here.k.quote(self.judge.st, v);
        let el = &*self.judge.el;
        (el.metas).first_undetermined_in_what_is_not_zonked(el.terms(), written, false)
    }

    /// Of an `elim` expression that waits for `open`: what of the TEXT the match has to look into. `whole` is the first value that antt-matches asked about, by the question `by`. If `whole` is stuck
    /// on `open`, `by` says which text it is. Else it may be the form's own function type, which nobody wrote: of that, the type of the first argument that names `open`, shown under the
    /// arguments before it. None where no argument's type names it.
    pub(super) fn looked_into_in_an_elim(
        &mut self,
        open: crate::elab::shows::meta::Undetermined,
        whole: Val,
        by: Asked,
    ) -> Option<ci::LooksInto> {
        use crate::elab::shows::meta::Undetermined;
        let forced = self.judge.st.head_in_a_share(whole);
        if let Undetermined::Meta(meta) = open
            && self.judge.st.meta_at_the_head(forced) == Some(meta)
        {
            use Rule::{AbsurdSplit, Column, IndirectSlot, LocalElim, Opening, Split};
            return Some(match (by.rule, by.premise) {
                (_, Premise::GoalHead) => ci::LooksInto::TheExpectedType,
                (
                    LocalElim | Column | IndirectSlot | Split | AbsurdSplit | Opening,
                    Premise::TypeHead,
                ) => ci::LooksInto::TheTypeOfWhatIsMatched,
                _ => ci::LooksInto::WhatIsOpen,
            });
        }
        let (mut under, mut rest) = (self.here.clone(), whole);
        while let crate::elab::shows::View::Pi { name, dom, cod } =
            crate::elab::shows::view(self.judge.st, rest)
            // (what stands past a face's proof is a type under that face alone)
            && !matches!(view(self.judge.st, dom), View::PrfType(_))
        {
            let written = under.k.quote(self.judge.st, dom);
            let el = &*self.judge.el;
            let names_it = match open {
                Undetermined::Meta(meta) => {
                    crate::elab::shows::unify::occurs_in(el.terms(), &el.metas, meta, written)
                }
                // (of a level: that it is the first thing open there)
                Undetermined::Level(_) => {
                    (el.metas).first_undetermined_in_what_is_not_zonked(el.terms(), written, false)
                        == Some(open)
                }
            };
            if names_it {
                let outer = std::mem::replace(&mut self.here, under);
                let ty = self.term(dom);
                self.here = outer;
                return Some(ci::LooksInto::TheTypeOfAnArgument { ty });
            }
            under = under.bind_hidden(self.judge.st, name, dom);
            let value = under.k.value(self.judge.st, 0);
            rest = self.judge.st.inst(cod, value);
        }
        None
    }

    /// Why the stuck value `part` may compute further, as far as its head says (2.3b): with it, where the head is a definition that does not
    /// unfold here, which that is and what to do about it, in words and for the report's `related`.
    pub(super) fn may_compute_by(
        &mut self,
        part: Val,
    ) -> (m::MayComputeBy, (Reason, Vec<Related>)) {
        let nothing = || (Reason(Vec::new()), Vec::new());
        let forced = self.judge.st.head_in_a_share(part);
        if !forced.stuck() || self.judge.st.meta_at_the_head(forced).is_some() {
            return (m::MayComputeBy::SomethingElse, nothing());
        }
        let head = self.judge.st.spine(forced).head;
        let assumed = (self.judge.st.reference(head).map(|it| it.0)).filter(|d| {
            (self.judge.el.seen.def_body_alone_read(*d)).is_some_and(|it| it.is_assumed())
        });
        match (self.judge.st.var_lvl(head), assumed) {
            (Some(level), _) => {
                // (a binder of the match is no reason why anything should compute)
                let outer = level < self.judge.of.gamma;
                match self.variable(MVar(level)).filter(|_| outer) {
                    Some(variable) => (m::MayComputeBy::AnOuterVariable { variable }, nothing()),
                    None => (m::MayComputeBy::SomethingElse, nothing()),
                }
            }
            (_, Some(def)) => {
                let name = (self.judge.el.def_read(def)).map(|d| d.name.to_string());
                match name.filter(|_| !self.judge.el.seen.is_an_axiom(def)) {
                    Some(whole) => {
                        let definition = self.judge.el.named_in(&self.here, &whole);
                        (
                            m::MayComputeBy::ADefinitionWithHoles { definition },
                            nothing(),
                        )
                    }
                    None => (m::MayComputeBy::SomethingElse, nothing()),
                }
            }
            // (a sealed constant stands under its `out_s`; so do a `coe`, an `hcom`, a `cap` or a `vproj` on a neutral: which it is, `waits_on` looks)
            _ => {
                let found = (self.judge.el)
                    .waits_on_as(&self.here, self.judge.st, part, reason::Waits::AValue)
                    .into_reason();
                match found.0.0.first() {
                    Some(
                        reason::Clause::WaitsOn { definition, .. }
                        | reason::Clause::AbbreviationWithALine {
                            named: definition, ..
                        },
                    ) => {
                        let definition = definition.clone();
                        (m::MayComputeBy::ASealedDefinition { definition }, found)
                    }
                    _ => (m::MayComputeBy::SomethingElse, nothing()),
                }
            }
        }
    }

    /// [`Reads::stuck_on`] of what is left of the function's declared type after all the arguments that it has. Nothing where a proof `[φ]` stands among them: what stands under a face may not be
    /// evaluated without it.
    pub(super) fn what_is_left_of_the_type_is_stuck_on(&mut self) -> (Reason, Vec<Related>) {
        let nothing = (Reason(Vec::new()), Vec::new());
        let Some(gamma) = self.judge.gamma.clone() else {
            return nothing;
        };
        let (mut under, mut rest) = (gamma, self.function().ty);
        while let crate::elab::shows::View::Pi { name, dom, cod } =
            crate::elab::shows::view(self.judge.st, rest)
        {
            if let View::PrfType(_) = view(self.judge.st, dom) {
                return nothing;
            }
            under = under.bind_hidden(self.judge.st, name, dom);
            let value = under.k.value(self.judge.st, 0);
            rest = self.judge.st.inst(cod, value);
        }
        (self.judge.el)
            .waits_on(&under, self.judge.st, rest)
            .into_reason()
    }

    pub(super) fn quoted(&self, at: Span) -> Quoted {
        self.judge.el.quoted_span(at)
    }

    pub(super) fn spelled(&self, name: Name) -> String {
        self.judge.el.terms().name_str(name).to_string()
    }

    pub(super) fn sort(&self, s: SortRef) -> NamedItem {
        let whole =
            (self.judge.el.data_read(s.data)).map(|d| d.sorts[s.sort as usize].name.to_string());
        debug_assert!(
            whole.is_some(),
            "a data type of which a match's refusal speaks has been read"
        );
        self.judge
            .el
            .named_in(&self.here, whole.as_deref().unwrap_or("…"))
    }

    /// The data type to which a constructor belongs; none if its declaration cannot be read.
    pub(super) fn sort_of_the_constructor(&self, c: ConRef) -> Option<SortRef> {
        let declared = self.judge.el.data_read(c.data)?;
        Some(SortRef {
            data: c.data,
            sort: declared.con(c).sort,
        })
    }

    /// A constructor as a PATTERN of the declaration's text writes it, so that what a message proposes can be pasted: by the rules of `crate::elab::shows::matches_sem::forms::constructor_to_write`, which every proposal
    /// goes by. Where nothing can write it: as a term shows it, in a mark.
    pub(super) fn con_in_a_pattern(&self, c: ConRef) -> NamedItem {
        let el = &*self.judge.el;
        let written = (el.seen.directory().global_of_conref(c)).and_then(|g| {
            crate::elab::shows::matches_sem::forms::constructor_to_write(el.seen, &el.place(), g)
        });
        let whole = el.data_read(c.data).map(|d| d.con(c).name.to_string());
        match written {
            Some(written) => el.named_so(&written, whole.as_deref()),
            None => self.con(c),
        }
    }

    /// Whether `name`, written bare in a pattern of the declaration at `place`, would not bind a variable: it means an item there (of the module, of what the header brings, of the prelude, of a
    /// `where` block), and so is read as a constructor or refused; or it is a part of the name of an operator in scope; or it is an operator's name itself,
    /// beside which what is proposed might not be read.
    pub(super) fn is_read_as_something_else_in_a_pattern(
        &self,
        place: &crate::elab::shows::Place,
        name: &str,
    ) -> bool {
        let seen = self.judge.el.seen;
        crate::fixity::is_operator_name(name)
            || seen.header_says(crate::elab::shows::OfTheHeader::InAPattern, name)
                | crate::elab::shows::own_item_named(seen, name)
            || seen.the_prelude_has(name)
            || place.where_names.iter().any(|w| **w == *name)
            || seen.names_a_part_at(place, name)
    }

    /// The case of the constructor `c` as an `elim` expression writes it before its `↦`, to be pasted. A field goes by its declared name only if a pattern binds that name, and binds it once: one that is
    /// spelled as a constructor would be read as that constructor, and a second field of one name would bind the name twice. A field with no name, and a path constructor's dimension, are blanks; an
    /// implicit field is left out.
    pub(super) fn case_to_write(&self, c: ConRef) -> m::Missing {
        let el = &*self.judge.el;
        let (data, place) = (el.seen.directory(), el.place());
        let declared = (data.global_of_conref(c)).and_then(|g| data.constructors_of_any(g));
        let (mut fields, mut taken) = (Vec::new(), Vec::new());
        for field in declared.iter().flat_map(|declared| &declared.fields) {
            let name = (field.name.as_deref())
                .filter(|name| field.implicit.is_none() && !taken.contains(name))
                .filter(|name| !self.is_read_as_something_else_in_a_pattern(&place, name));
            taken.extend(name);
            fields.push(m::SkeletonPlace {
                implicit: (field.implicit.as_ref()).map(|binder| el.named_implicit(binder)),
                holds: m::SkeletonHolds::Variable {
                    name: name.map(|name| el.named_as_shown(&crate::names::shown(name))),
                },
            });
        }
        for _ in 0..declared.map_or(0, |declared| declared.dims) {
            fields.push(m::SkeletonPlace {
                implicit: None,
                holds: m::SkeletonHolds::Dimension { name: None },
            });
        }
        let mut places = vec![m::SkeletonPlace {
            implicit: None,
            holds: m::SkeletonHolds::Con {
                constructor: self.con_in_a_pattern(c),
                parts: fields.len() as u32,
                operator: self.con_in_operator_form(c),
            },
        }];
        places.append(&mut fields);
        m::Missing {
            case: m::Skeleton {
                head: None,
                operator: false,
                arguments: 1,
                places,
            },
            empty: None,
            split: None,
        }
    }

    /// Whether a constructor whose name is an operator's is sure to be read in operator form in the declaration's text.
    pub(super) fn con_in_operator_form(&self, c: ConRef) -> bool {
        let el = &*self.judge.el;
        let Some(data) = el.data_read(c.data) else {
            return false;
        };
        let whole = &data.con(c).name;
        let bare = whole.rsplit('.').next().unwrap_or(whole);
        !el.toks.minted
            && crate::fixity::is_operator_name(bare)
            && el.seen.in_operator_form_at(&el.place(), whole, bare)
    }

    pub(super) fn con(&self, c: ConRef) -> NamedItem {
        let whole = self
            .judge
            .el
            .data_read(c.data)
            .map(|d| d.con(c).name.to_string());
        debug_assert!(
            whole.is_some(),
            "a constructor of which a match's refusal speaks has been read"
        );
        let named = (c, whole.as_deref().unwrap_or("…"));
        self.judge.el.constructor_named(Some(&self.here), named)
    }

    /// A field's label is no item: it has no whole name.
    pub(super) fn field(&self, f: Name) -> NamedItem {
        self.judge.el.named_bare(&self.spelled(f), None)
    }

    /// A binder of the crate's, by the name by which the message's terms show it; none if its scope has ended.
    pub(super) fn variable(&mut self, x: MVar) -> Option<NamedItem> {
        // (its scope has ended in the judge by now; the refusal's own context still has it)
        let index = self.here.lvl().0.checked_sub(x.0.0 + 1)?;
        let value = self.here.k.value(self.judge.st, index);
        self.named_by_its_print(value)
    }

    /// What a value that is a variable is shown as.
    pub(super) fn named_by_its_print(&mut self, value: Val) -> Option<NamedItem> {
        match self.term(value) {
            ShownTerm::Term(term) | ShownTerm::Clipped(term, _) => Some(
                self.judge
                    .el
                    .named_as_shown(&crate::message::antt_syntax::term(&term)),
            ),
            _ => None,
        }
    }

    /// A name that a left-hand side binds, as its author wrote it: `near` is a place in its clause.
    pub(super) fn pat_var(&self, x: PatVar, near: Span) -> NamedItem {
        // (Each clause, or case, numbers its own names: the one meant is the one that stands nearest. `Judge::names` are a local form's, or those of the function whose body was
        // read last: a refusal that is made before any body is read goes by the functions' own lists.)
        match self.token_of(x, near) {
            Some(token) => self.judge.el.named_at(token),
            None => self.judge.el.named_as_shown("_"),
        }
    }

    /// The constructor of `ty` that the name `x` of the clause at `clause` is spelled like, or if `or_near` nearly ([`crate::elab::shows::Elab::constructor_spelled_like`]), if the file can write it in the name's place.
    pub(super) fn constructor_meant(
        &mut self,
        x: PatVar,
        clause: Span,
        ty: Val,
        or_near: bool,
    ) -> Option<crate::matter::overlapping_clauses::Meant> {
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let of_the_functions = self.judge.members.iter().flat_map(|m| m.names.iter());
        let token = (self.judge.names.iter().chain(of_the_functions))
            .filter_map(|names| names.get(x.0 as usize).copied())
            .find(|t| (clause.start..clause.end).contains(&el.toks.span(*t).start))?;
        // (An inferred type, as under `t ← o`, shows its data type only once computed.)
        let like = el.constructor_spelled_like(st, token, ty, or_near);
        let (_, _, c) = like.or_else(|| {
            let ty = st.within(2_048, |st| st.head_in_a_share(ty));
            el.constructor_spelled_like(st, token, ty?, or_near)
        })?;
        let is_bare = el.seen.directory().constructors_of_any(c)?.is_bare();
        let written = super::super::forms::constructor_to_write(el.seen, &el.place(), c)?;
        is_bare.then(|| crate::matter::overlapping_clauses::Meant {
            variable: el.named_at(token),
            constructor: el.named_so(&written, None),
        })
    }

    /// [`Reads::pat_var`]: the token at which the name is bound.
    fn token_of(&self, x: PatVar, near: Span) -> Option<crate::token::TokIx> {
        let of_the_functions = self.judge.members.iter().flat_map(|m| m.names.iter());
        (self.judge.names.iter().chain(of_the_functions))
            .filter_map(|names| names.get(x.0 as usize))
            .min_by_key(|&&token| self.judge.el.toks.span(token).start.abs_diff(near.start))
            .copied()
    }

    /// The field `r` of a case's `(r → h)`, under the name that the text gives it there. (Such a refusal is made before the case has a state: its label has no place to read the name off.)
    pub(super) fn field_beside(&mut self, field: WhyEntry<K>, h: PatVar, near: Span) -> m::Entry {
        let written = (self.token_of(h, near))
            .and_then(|h| self.judge.field_written_with(h))
            .filter(|r| self.judge.el.binder_id(*r).nameable());
        let mut entry = self.entry(field);
        if let Some(r) = written {
            entry.name = Some(self.judge.el.named_at(r));
        }
        entry
    }

    pub(super) fn entry(&mut self, e: WhyEntry<K>) -> m::Entry {
        m::Entry {
            name: self.variable(e.var),
            ty: e.ty.map(|ty| self.term(ty)),
            kind: match e.kind {
                EntryKind::Variable => m::EntryKind::Variable,
                EntryKind::Hypothesis => m::EntryKind::Hypothesis,
                EntryKind::Equation => m::EntryKind::Equation,
                EntryKind::Cube => m::EntryKind::Cube,
            },
            stands: self.stands_at(e.var),
        }
    }

    /// Where `v` is a variable at a cubical subtype, taken out of it (`out_s s`, which a text writes `s`): that subtype.
    pub(super) fn subtype_of_the_variable(&mut self, v: Val) -> Option<ShownTerm> {
        let forced = self.judge.st.head_in_a_share(v);
        let st = &mut *self.judge.st;
        let antt_values::View::OutS(x) = st.m.view(forced) else {
            return None;
        };
        let x = st.m.open(x);
        let ty = st.var_lvl(x).and_then(|_| st.m.type_of(x).some())?;
        Some(self.term(ty))
    }

    /// The implicit arguments that the match has opened and no clause binds, each once.
    pub(super) fn opened_and_passed_over(&self) -> Vec<NamedItem> {
        let mut unbound: Vec<_> = (self.opened_arguments.iter())
            .filter(|(.., bound)| !bound)
            .collect();
        unbound.dedup_by_key(|(argument, ..)| *argument);
        unbound.into_iter().map(|(_, x, _)| x.clone()).collect()
    }

    /// The head form of the type `ty`; stuck, where the judge does not answer.
    pub(super) fn head_kind_of(&mut self, ty: Val) -> m::HeadKind {
        head_kind(match view(self.judge.st, ty) {
            View::Type => HeadKind::Universe,
            View::Pi { .. } => HeadKind::Pi,
            View::Ext(_) => HeadKind::Ext,
            View::RecTy(_) | View::Labeled(_) => HeadKind::Record,
            View::Record { .. } => HeadKind::DeclaredRecord,
            View::Data { .. } => HeadKind::Data,
            View::SubTy(_) => HeadKind::Subtype,
            View::IType | View::CofType | View::PrfType(_) => HeadKind::Former,
            View::Flex(..) | View::Other(_) => HeadKind::Stuck,
        })
    }

    /// Where a binder stands in the text's patterns, if at a place.
    fn stands_at(&self, x: MVar) -> Option<m::Stands> {
        (self.stands.iter())
            .find(|(y, _)| *y == x)
            .map(|(_, stands)| stands.clone())
    }

    /// The function of which the refusal is told: the one in whose clauses it lies; otherwise the one that the judge has in hand.
    pub(super) fn function(&self) -> Rc<super::super::Match> {
        let member = self.member.and_then(|i| self.judge.members.get(i));
        member.map_or_else(|| self.judge.of.clone(), |member| member.of.clone())
    }

    /// A function that is being compiled, as a clause that stands where its clauses stand writes it before its arguments: a bare word that is a part of the name of an operator in scope stands in
    /// parentheses, `(x)`.
    pub(super) fn function_named(&self, name: crate::token::TokIx) -> NamedItem {
        let name = self.spelled(self.judge.el.name(name));
        let written = crate::names::written(&name);
        let a_part = !name.contains(['.', antt_text::atoms::HOLE])
            && (self.judge.el.seen).names_a_part_at(&self.judge.el.place(), &name);
        self.judge.el.named_as_shown(&match a_part {
            true => format!("({written})"),
            false => written.into_owned(),
        })
    }

    /// A binder of which the crate told no more than that: a variable, as far as is known.
    pub(super) fn entry_of(&mut self, x: MVar) -> m::Entry {
        m::Entry {
            name: self.variable(x),
            ty: None,
            kind: m::EntryKind::Variable,
            stands: self.stands_at(x),
        }
    }

    pub(super) fn entries(&mut self, es: Vec<WhyEntry<K>>) -> Vec<m::Entry> {
        es.into_iter().map(|e| self.entry(e)).collect()
    }

    pub(super) fn clause(&self, c: ClauseAt<K>) -> m::Clause {
        // (the clauses of a `mutual` block are numbered through, and a reader counts within one function)
        let mut firsts = self.judge.members.iter().rev().map(|m| m.first_clause);
        let first = firsts.find(|first| *first <= c.id.0).unwrap_or(0);
        m::Clause {
            at: c.at,
            number: c.id.0 - first + 1,
        }
    }

    pub(super) fn clauses(&self, cs: Vec<ClauseAt<K>>) -> Vec<m::Clause> {
        cs.into_iter().map(|c| self.clause(c)).collect()
    }

    pub(super) fn call(&self, c: CallAt<K>) -> Box<m::Call> {
        let callee = self.judge.local.is_none().then(|| {
            let member = self.judge.members.get(c.of.0 as usize);
            let name = member.map(|member| member.of.name).or(self.judge.callee);
            self.function_named(name.unwrap_or(self.judge.of.name))
        });
        let whole = self.judge.el.ast.with_the_blocks_begun_at(c.at);
        Box::new(m::Call {
            callee,
            at: c.at,
            written: self.quoted(self.with_its_brackets_closed(whole)),
        })
    }

    /// The span of an application whose last argument stands in brackets ends inside the bracket, so that a quotation of it would be cut: `g (h t`. This is the span
    /// with as many closing brackets taken in as it lacks, if they follow at once.
    fn with_its_brackets_closed(&self, at: Span) -> Span {
        let src = self.judge.el.src;
        if !at.holds_in(src) {
            return at;
        }
        let text = at.text(src);
        let open = text
            .matches('(')
            .count()
            .saturating_sub(text.matches(')').count());
        let after = &src[at.end as usize..];
        let closing = after.chars().take(open).take_while(|c| *c == ')').count();
        Span {
            start: at.start,
            end: at.end + closing as u32,
        }
    }

    /// The constructors of a data type, in the declaration's order; none if the declaration cannot be asked for any more.
    pub(super) fn constructors_of(&mut self, sort: SortRef) -> Vec<NamedItem> {
        let (data, declared) = (sort.data, self.judge.el.data_read(sort.data));
        (declared
            .iter()
            .flat_map(|d| &d.sorts[sort.sort as usize].cons))
        .map(|&con| self.con(ConRef { data, con }))
        .collect()
    }

    /// The implicit fields of a constructor, in order.
    pub(super) fn implicit_fields_of(&self, c: ConRef) -> Vec<NamedItem> {
        (self.implicit_binders(c).iter().flatten())
            .map(|binder| self.judge.el.named_implicit(binder))
            .collect()
    }

    /// `demanded`: the first of the two is what the text gives, and the second what is demanded of it (19.3; 18.2's table).
    pub(super) fn compared(&mut self, differs: Differs<K>, demanded: bool) -> Box<m::ComparedAt> {
        let (a, b, at) = differs.into_parts();
        let (a, b) = (self.term(a), self.term(b));
        let sides = match demanded {
            true => m::Sides::Demanded {
                expected: b,
                actual: a,
            },
            false => m::Sides::EitherWay { one: a, other: b },
        };
        Box::new(m::ComparedAt {
            sides,
            ty: at.map(|at| self.term(at)),
            reason: Reason(Vec::new()),
        })
    }

    /// A comparison OF THE TEXT's (18.2's second table): the two are printed together, so that they are told apart where they would print alike, and jobs are recorded by which the session,
    /// after the task, says what the two compute to and looks for the abstract definitions that they are stuck on. With the data come the two parts, for the error's own `sides` where the
    /// comparison has an expected side. `are`: what the first and the second are, as data: the session's clause takes its words from them.
    pub(super) fn compared_of_the_text(
        &mut self,
        differs: Differs<K>,
        demanded: bool,
        at: Span,
        are: [SideIs; 2],
    ) -> OfTheText {
        self.compared_as_the_text_has_them(differs.into_parts(), demanded, at, are)
    }

    /// Whether the call writes nothing at this column.
    pub(super) fn leaves_out(&self, c: &CallAt<K>, column: u32) -> bool {
        let of = &self.judge.of;
        let nth = of.calls.iter().position(|it| it.0.at == c.at);
        (nth.and_then(|nth| of.written.get(nth)?.get(column as usize))).is_some_and(Option::is_none)
    }

    pub(super) fn is_a_pretype(&mut self, ty: Val) -> bool {
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let ty = self.here.k.quote(st, ty);
        (!el.holds_something_open(ty))
            .then(|| self.here.k.check_sort(st, ty).ok())
            .flatten()
            .is_some_and(|sort| !matches!(sort, Sort::Kan))
    }

    /// [`Reads::compared_of_the_text`], of two values and their type that come with no token: the crate has not compared them (13.7: the kernel does, later).
    pub(super) fn compared_as_the_text_has_them(
        &mut self,
        (a, b, ty): (Val, Val, Option<Val>),
        demanded: bool,
        at: Span,
        are: [SideIs; 2],
    ) -> OfTheText {
        let [(first, mut shown), (second, more)] =
            self.judge
                .el
                .show_two_vals_metas_capped(&self.here, self.judge.st, ty, &a, &b);
        shown.extend(more);
        let texts = (first.print(), second.print());
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let what = match ty {
            Some(_) => crate::matter::Compared::Values,
            None => crate::matter::Compared::Types,
        };
        self.judge.el.compute_sides_later(
            &self.here,
            self.judge.st,
            at,
            what.words(),
            sides,
            &shown.printed,
            [a, b],
        );
        self.judge.el.the_sides_are(what, are);
        let term = |part: &Part| ShownTerm::of(part);
        let sides = match demanded {
            true => m::Sides::Demanded {
                expected: term(&second),
                actual: term(&first),
            },
            false => m::Sides::EitherWay {
                one: term(&first),
                other: term(&second),
            },
        };
        let compared = m::ComparedAt {
            sides,
            ty: ty.map(|ty| self.term(ty)),
            reason: Reason(Vec::new()),
        };
        OfTheText {
            compared,
            first,
            second,
            shown,
            ty,
            values: [a, b],
        }
    }

    /// What a print lists, with what the match knows of its variables. One that the print shows and that the clauses go on to MATCH has no name in the text, and no place for one: "name it on the left"
    /// cannot be followed of it. It is told as what it is.
    pub(super) fn as_the_match_knows_them(&self, listed: &ShownMetas) -> ShownMetas {
        let mut shown = listed.clone();
        let marked: Vec<crate::elab::shows::NotInScope> = (shown.not_in_scope.iter().cloned())
            .map(|mut one| {
                let argument = (self.matched.iter()).find(|(x, _)| x.0.0 == one.level);
                if let (None, Some((_, argument))) = (&one.made_for, argument) {
                    one.made_for = Some(crate::elab::shows::MadeFor::AMatchedArgument(*argument));
                }
                one
            })
            .collect();
        shown.not_in_scope = marked.into();
        shown
    }

    /// The refusal of a comparison of the text's, closed by its reason: what each `?N` that the two sides show stands for, which variables the text cannot name, and, by
    /// `Elab::noting_what_has_holes`, the definitions that stand by their signatures alone. `refuse` makes the refusal around the comparison.
    pub(super) fn closed_by_its_reason(
        &mut self,
        text: &OfTheText,
        refuse: impl Fn(Box<m::ComparedAt>) -> ElabError,
    ) -> ElabError {
        let shown = self.as_the_match_knows_them(&text.shown);
        let whose = self.judge.el.whose(&shown);
        let compared = (text.ty, text.values);
        (self.judge.el).noting_what_has_holes(
            &self.here,
            self.judge.st,
            &shown,
            compared,
            whose,
            |why| {
                let (reason, places) = why.into_reason();
                refuse(text.compared.because(reason)).with_related(places)
            },
        )
    }

    /// A value beside its copy at fresh variables (6.2). The copies ended with the question, so the refusal's context lacks them: they are bound anew, at the levels at which they stood, for
    /// the length of the reading. Where they would not come to stand there, the copy is not written: a value that names a level beyond its context cannot be read back.
    pub(super) fn compared_with_its_copy(
        &mut self,
        differs: Differs<K>,
        copies: &Segment<K>,
    ) -> m::ComparedAt {
        let (a, b, at) = differs.into_parts();
        let (one, at) = (self.term(a), at.map(|at| self.term(at)));
        let outer = self.here.clone();
        let mut fits = true;
        for entry in &copies.entries {
            let binders: Vec<(MVar, Val, &str)> = match entry {
                SegEntry::Variable(bound) => vec![(bound.var, bound.ty, "x")],
                SegEntry::Cube(dims) => dims.iter().map(|d| (d.0, Val::INTERVAL, "i")).collect(),
            };
            for (var, ty, name) in binders {
                fits &= var.0 == self.here.lvl();
                let name = self.judge.el.terms().name(name);
                self.here = self.here.bind_hidden(self.judge.st, name, ty);
            }
        }
        let other = match fits {
            true => self.term(b),
            false => ShownTerm::NotWritten(NotWritten::ItsVariablesAreGone),
        };
        self.here = outer;
        m::ComparedAt {
            sides: m::Sides::EitherWay { one, other },
            ty: at,
            reason: Reason(Vec::new()),
        }
    }

    pub(super) fn not_before(&mut self, no: NotBefore<K>) -> Box<m::NotBefore> {
        let parts = no.into_parts();
        // (by the read-back: it only adds words)
        let first_is_typed_over_it = match &parts.told {
            Some((w, Some(first))) => first.ty.is_some_and(|ty| {
                let written = self.here.k.quote(self.judge.st, ty);
                let mut seen = crate::hash::Map::default();
                crate::elab::shows::derived::mentions_any_seen(
                    self.judge.el.terms(),
                    &mut seen,
                    written,
                    self.here.lvl().0,
                    &[w.var.0.0],
                )
            }),
            _ => false,
        };
        let (w, first) = match parts.told {
            Some((w, first)) => (self.entry(w), first.map(|e| self.entry(e))),
            None => (self.entry_of(parts.w), parts.last.map(|x| self.entry_of(x))),
        };
        Box::new(m::NotBefore {
            asked_of: match parts.asked_of {
                TypeOrValue::Type => m::TypeOrValue::Type,
                TypeOrValue::Value => m::TypeOrValue::Value,
            },
            compared: self.compared_with_its_copy(parts.differs, &parts.copies),
            before: w,
            asked: asked(parts.by),
            hangs_on: first.map(|entry| m::HangsOn {
                entry,
                typed_over_before: first_is_typed_over_it,
            }),
        })
    }

    pub(super) fn target_place(&self, place: TargetPlace<K>) -> m::TargetPlace {
        let step = |step: TargetStep<K>| match step {
            TargetStep::Con(c, k) => m::TargetStep::Con {
                constructor: self.con(c),
                field: k as u32 + 1,
            },
            TargetStep::Field(f) => m::TargetStep::Field {
                name: self.field(f),
            },
        };
        m::TargetPlace {
            index: place.index as u32 + 1,
            path: place.path.steps().into_iter().map(step).collect(),
        }
    }

    pub(super) fn a_label(&self, label: FieldLabel<K>) -> NamedItem {
        match label {
            FieldLabel::Place(k) => self.judge.el.label_named(&k.to_string()),
            FieldLabel::Word(f) => self.judge.el.label_named(&self.spelled(f)),
        }
    }

    pub(super) fn pat_place(&self, place: PatPlace<K>) -> m::PatPlace {
        let step = |step: PatStep<K>| match step {
            PatStep::Con(c, k) => {
                // (the case to write has a place for each declared field, then one for each dimension, after the constructor's own)
                let whole = self.case_to_write(c).case;
                let fields = whole.places.get(1..).unwrap_or_default();
                let implicit = fields.get(k).and_then(|field| field.implicit.clone());
                let before = fields
                    .iter()
                    .take(k)
                    .filter(|f| f.implicit.is_none())
                    .count();
                m::PatStep::Con {
                    constructor: self.con(c),
                    field: k as u32 + 1,
                    written: match implicit {
                        Some(name) => m::WrittenAs::Named { name },
                        None => m::WrittenAs::Nth {
                            nth: before as u32 + 1,
                        },
                    },
                }
            }
            PatStep::Tuple(at, FieldLabel::Place(k)) if at == k => m::PatStep::Tuple {
                component: k as u32 + 1,
            },
            PatStep::Tuple(_, label) => m::PatStep::Field {
                field: self.a_label(label),
            },
        };
        m::PatPlace {
            argument: place.column as u32 + 1,
            path: place.path.iter().copied().map(step).collect(),
        }
    }

    pub(super) fn equation(&mut self, e: Equation<K>) -> Box<m::Equation> {
        Box::new(m::Equation {
            ty: self.term(e.ty),
            target: self.term(e.target.value),
            scrutinee: self.term(e.scrutinee.value),
            index: e.index as u32 + 1,
            path: e.place.map(|place| {
                debug_assert_eq!(
                    place.index, e.index,
                    "an equation descends from the index at which its place stands"
                );
                self.target_place(place).path
            }),
        })
    }

    /// `a` and `b` with the match's index equations proved by `refl`: each live binder that is an equation's proof is put to `refl`. None where there is no such binder; where the two sides of one
    /// of the equations do not convert, so that `refl` is no proof of it; and where a stop is met on the way. (A case that is matched at a fixed index carries its equations' proofs as variables, and what is compared at its faces is stuck on
    /// them: `Bool.no_confusion ℕ false false q (…)`. Where unification has used every equation up the proofs hold by `refl`.)
    pub(super) fn with_the_equations_proved(&mut self, (a, b): (Val, Val)) -> Option<(Val, Val)> {
        let (judge, k, mut puts) = (&mut *self.judge, &self.here.k, Vec::new());
        let refl = judge.el.seen.prim()?.refl;
        let refl = judge.el.terms().add(antt_terms::syntax::Tm::Con(
            refl,
            judge.el.terms().args(&[]),
        ));
        for &(q, ty) in &self.equations {
            let View::Data { app, .. } = view(judge.st, ty) else {
                return None;
            };
            let [at, one, other] = app.args[..] else {
                return None;
            };
            k.conv_at(judge.st, at, one, other).then_some(())?;
            puts.push((q, k.eval(judge.st, refl)));
        }
        (!puts.is_empty()).then(|| judge.under(&self.here, &puts, [a, b]).into())
    }

    /// In what the value `v`, as a message shows it, is not source text, as far as its forms tell: whether it names an item that nobody declared, which cannot be written at all; and whether it holds a
    /// form that is not known to print as it is written. Vouched for: variables, declared definitions, point constructors and types, and their applications, if the items take no implicit or
    /// level argument beyond the parameters of the `module _` blocks that they are met inside, which are neither written nor printed there. (A projection prints as it is written, but is not
    /// vouched for: its field may be one that cannot be named here. An implicit argument is printed as it is written, or left out: what is left out is determined by what is printed, but
    /// whether antt finds it again also hangs on where the text is pasted.) It goes by the term's structure, and for its variables by what the elaborator finds of the print
    /// (`ShownMetas::not_in_scope`). The print is not scanned for a dot: a whole path is source text, so a dot marks nothing.
    /// `by_clauses`: the match is a function's by clauses, so that the refusal's context has the text's names; of the binders of a case of an `elim` expression the elaborator's finding says nothing.
    /// `printed`: the term that was printed, and what the elaborator found of the print (`Elab::show_two_vals_metas_capped`): a value read back otherwise can hold what the print has computed away.
    pub(super) fn printed_unlike_source(
        &self,
        printed: &ShownMetas,
        by_clauses: bool,
    ) -> (bool, bool) {
        use crate::elab::shows::KernelRef;
        use antt_terms::syntax::Tm;
        let el = &*self.judge.el;
        let ts = el.terms();
        // (a variable that the text cannot name where the refusal stands, one that a nearer binder hides say, is shown by a name that is no source text: the elaborator's own finding)
        let hidden = by_clauses && !printed.not_in_scope.is_empty();
        // (a print whose term is not at hand is not vouched for)
        let (mut undeclared, mut another_form) = (false, hidden || printed.printed.is_empty());
        let mut work: Vec<antt_terms::syntax::TmId> =
            printed.printed.iter().map(|(t, _)| *t).collect();
        let (mut named, mut seen) = (Vec::new(), crate::hash::Set::new());
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            let item = match ts.get(t) {
                Tm::Var(_) | Tm::App(..) => None,
                Tm::Def(d, _) => {
                    // (a twin is shown by the name of the `abbrev` whose body it holds)
                    let d = el.seen.whose_twin(d).unwrap_or(d);
                    Some([KernelRef::Def(d), KernelRef::Field(d), KernelRef::Sealed(d)])
                }
                Tm::DataTy(s, _) => Some([KernelRef::Sort(s); 3]),
                Tm::RecordTy(r, _) => Some([KernelRef::Record(r); 3]),
                Tm::Con(c, _) => Some([KernelRef::Con(c); 3]),
                _ => {
                    another_form = true;
                    None
                }
            };
            named.extend(item.filter(|item| !named.contains(item)));
            ts.each_child(t, &mut |c| work.push(c));
        }
        for item in named {
            let Some(g) = el.seen.row_of_kernel(&item) else {
                undeclared = true;
                continue;
            };
            // (a constructor prints its fields only: the block's parameters are its data type's)
            let (levels, params) = match g.kernel {
                KernelRef::Con(_) => (0, 0),
                _ => el.module_prefix_of(&g).unwrap_or((0, 0)),
            };
            another_form |= g.level_names.len() > levels as usize;
            another_form |= (g.telescope.iter().skip(params as usize)).any(Option::is_some);
        }
        (undeclared, another_form)
    }

    /// `f (dl n i) (a , b) = suc a`: a face is checked above the node that takes the tuple apart, so the two values speak of the argument whole, `suc x.0`, by a name that antt has made up: the
    /// text has none for it. Here each component of such a variable is bound anew, at the end of the refusal's context and under the text's name, and their tuple is put for the variable in
    /// `values`: `suc a`. With the values comes each variable that was so replaced, as it was shown, with its components' names (none at a blank): for the label. A variable whose type is no
    /// record type of as many fields stays as it is.
    pub(super) fn with_the_texts_tuples(&mut self, values: [Val; 2]) -> ([Val; 2], Vec<AsATuple>) {
        let tuples = std::mem::take(&mut self.tuples);
        let (mut puts, mut told, mut cx) = (Vec::new(), Vec::new(), self.here.clone());
        for (x, mut names, labels) in tuples {
            let Some(shown_as) = self.variable(x) else {
                continue;
            };
            let (el, st) = (&*self.judge.el, &mut *self.judge.st);
            let bound =
                (cx.lvl().0.checked_sub(x.0.0 + 1)).and_then(|index| cx.k.lookup(st, index));
            let Some(mut tele) = bound.and_then(|it| st.record_tele(it.ty)) else {
                continue;
            };
            let fields = tele.labels(st);
            if let Some(labels) = &labels {
                let written = |f| names[labels.iter().position(|it| it == f)?];
                names = fields.iter().map(written).collect();
            }
            if fields.len() != names.len() {
                continue;
            }
            for name in &names {
                let (ty, level) = (tele.next_type(st).expect("counted"), cx.lvl());
                let spelled = name.map_or_else(|| el.terms().name("_"), |token| el.name(token));
                cx = cx.bind_hidden(st, spelled, ty);
                if let Some(token) = name {
                    cx = cx.alias(level, spelled, el.binder_id(*token));
                }
                tele = tele.advance(cx.k.value(st, 0));
            }
            puts.push((x, tele.record(st)));
            let named = |token: &Option<crate::token::TokIx>| token.map(|t| el.named_at(t));
            let labels = labels.map(|_| el.fields_as_data(&fields));
            told.push((shown_as, names.iter().map(named).collect(), labels));
        }
        let values = self.judge.under(&cx, &puts, values);
        self.here = cx;
        (values, told)
    }

    /// Those of the equations' proofs that are shown under one of `names`.
    pub(super) fn proofs_shown_as<'n>(
        &mut self,
        names: impl Iterator<Item = &'n String>,
    ) -> Vec<NamedItem> {
        let names: Vec<&String> = names.collect();
        (self.equations.clone().into_iter())
            .filter_map(|(q, _)| self.variable(q))
            .filter(|shown_as| names.iter().any(|name| **name == shown_as.spelled()))
            .collect()
    }

    /// Those of the recursion's hypotheses that are shown under one of `names`, each with what it is one of.
    pub(super) fn hypotheses_shown_as<'n>(
        &mut self,
        names: impl Iterator<Item = &'n String>,
    ) -> Vec<m::Hypothesis> {
        let names: Vec<&String> = names.collect();
        let mut shown = Vec::new();
        for (x, of) in self.hypotheses.clone() {
            let Some(shown_as) = self.variable(x) else {
                continue;
            };
            // (printing counts, so each is printed before the prints choose)
            let had = self.unnamed.borrow().len();
            let of = match of {
                Some(now) => m::HypothesisOf::Field {
                    field: now.map(|now| self.term(now)),
                },
                None => m::HypothesisOf::Record,
            };
            match names.iter().any(|name| **name == shown_as.spelled()) {
                true => shown.push(m::Hypothesis { shown_as, what: of }),
                false => self.unnamed.borrow_mut().truncate(had),
            }
        }
        shown
    }

    /// `label`, made among the cases of one constructor under a written motive, as the case that the text writes ([`Reads::as_the_case_of`]). As it is, anywhere else.
    pub(super) fn with_its_constructor(&self, label: m::Skeleton) -> m::Skeleton {
        match self.judge.cases_of {
            Some(c) => self.as_the_case_of(label, c, true),
            None => label,
        }
    }

    /// Under a written motive each case is a match of its own, whose columns are the constructor's fields and dimensions (12.1): its label holds them and not the constructor. `label`, of an `elim`
    /// expression, as the case of `c` that the text writes: `ibp m true i`. As it is, where it holds a pattern of `c` already, or has other columns than `c` has fields and dimensions.
    /// `its_fields`: the label is known to hold `c`'s fields. Otherwise a label of one column, or of none, may hold the whole pattern, and stays as it is.
    pub(super) fn as_the_case_of(
        &self,
        mut label: m::Skeleton,
        c: ConRef,
        its_fields: bool,
    ) -> m::Skeleton {
        let whole = self.case_to_write(c).case;
        let Some(m::SkeletonPlace {
            holds: m::SkeletonHolds::Con { parts, .. },
            ..
        }) = whole.places.first()
        else {
            return label;
        };
        let may_be_whole = !its_fields && label.arguments <= 1;
        if label.head.is_some() || label.arguments != *parts || may_be_whole {
            return label;
        }
        // each column takes its field's binder, where the field is implicit (the label is flat: a column's places are itself and those of its parts)
        let mut at = 0;
        for field in &whole.places[1..] {
            let Some(column) = label.places.get_mut(at) else {
                return label;
            };
            column.implicit = field.implicit.clone();
            let mut left = 1;
            while left > 0 {
                let Some(place) = label.places.get(at) else {
                    return label;
                };
                left += place.holds.parts();
                left -= 1;
                at += 1;
            }
        }
        label.places.insert(0, whole.places[0].clone());
        label.arguments = 1;
        label
    }

    pub(super) fn cube(&self, origin: CubeOrigin<K>) -> m::CubeOrigin {
        match origin {
            CubeOrigin::Constructor(c) => m::CubeOrigin::Constructor {
                constructor: Box::new(self.con(c)),
            },
            CubeOrigin::Goal => m::CubeOrigin::Goal,
            CubeOrigin::Argument => m::CubeOrigin::Argument,
        }
    }

    pub(super) fn derived(&self, wanted: Derived<K>) -> m::Derived {
        match wanted {
            Derived::NoConfusion | Derived::NoConfusionAt(_) => m::Derived::NoConfusion,
            Derived::Ap(c) => m::Derived::Ap {
                constructor: Box::new(self.con(c)),
            },
            Derived::Below => m::Derived::Below,
            Derived::RecBelow => m::Derived::RecBelow,
        }
    }

    pub(super) fn reach_start(&self, start: ReachStart<K>) -> Box<m::ReachStart> {
        Box::new(match start {
            ReachStart::Call {
                call,
                place,
                one_element,
            } => m::ReachStart::Call {
                call: *self.call(call),
                place: self.pat_place(place),
                one_element,
            },
            ReachStart::Index(path) => m::ReachStart::Index {
                place: self.target_place(path),
            },
            ReachStart::Block => m::ReachStart::Block,
        })
    }
}
