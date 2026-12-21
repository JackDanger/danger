// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `open` lines.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// `open t use {a [as b], f.{…}, …}` (docs/surface-syntax.md §2.2 "record", open). The value is scoped here, once, before the line's own names are bound. Each name is
    /// fresh like a declaration's, and not spelled like a variable in scope, which would hide it. The names leave with the block and are never exported.
    ///
    /// A value that is more than a variable or a definition with projections is admitted as a definition. In a `where` block,
    /// `of_a_clause`, it is made a function of the block.
    pub(super) fn open_line(
        &mut self,
        o: &cst::OpenDecl,
        of_a_clause: bool,
    ) -> SResult<OpenLine<'t>> {
        self.uncover(o.using.items.iter().map(cst::UsingItem::local));
        let recorded = self.written_so_far();
        let at = self.cst.expr_span(self.toks, o.value);
        let g = self.new_group(None, !of_a_clause);
        let (mut g, term) = self.guest_term(o.value, g);
        let mut term = term?;
        let mut value = self.projected_from_a_name(g.raw_ast_ref(), g.raw_ref(&term), of_a_clause);
        self.may_be_opened(&o.using, of_a_clause)?;
        let item = o.using.items[0].local();
        // (as `recovering` does for a group, and before a name is bound)
        if let Some(first) = self.names_one_declared_twice(recorded) {
            return Err(ScopeError {
                span: self.span(item),
                message: self
                    .not_checked_for("its `open`", first, "this block declares twice")
                    .into(),
                kind: ScopeErrorKind::NotChecked,
            });
        }
        let of = crate::names::NameRef::of_name_tok;
        if of_a_clause && value.is_none() {
            let name = self.a_function_of_the_block(g, term, at);
            g = self.new_group(None, false);
            term = g.where_ref(of(name), at);
            g.made_for_no_text(0);
            value = Some((OpenedHead::Where(name), Vec::new()));
        }
        Self::list_for(&mut g, &o.using);
        assert_eq!(
            g.raw_levels(),
            self.levels.as_slice(),
            "a group's level names are not the ones in scope where it closes"
        );
        let built = match value {
            Some(value) if of_a_clause => {
                let line = (g.open_in_a_where_block(term))
                    .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
                return Ok(OpenLine::OfAClause(Box::new(line), value));
            }
            Some(_) => g.open_record(None, term, &[]),
            None => g.open_value(None, term, &[], of(self.name_for_an_opened_value(item, at))),
        };
        let built = built.unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
        Ok(OpenLine::OfABlock(Box::new(built.into_scoped()), value))
    }

    /// Gives `list` to the group `g`.
    pub(super) fn list_for(g: &mut crate::build::Group<'t>, list: &cst::UsingList) {
        let of = crate::names::NameRef::of_name_tok;
        for run in list.items.chunk_by(|a, b| a.under == b.under) {
            let under: Vec<_> = run[0].under.iter().map(|field| of(*field)).collect();
            let name = |it: &cst::UsingItem| b::Opened {
                field: of(it.name),
                name: of(it.local()),
            };
            g.opens_under(&under, &run.iter().map(name).collect::<Vec<_>>());
        }
    }

    /// Whether the names of `list` may be bound here. `in_a_group`: in a `where` block or a record's body.
    pub(super) fn may_be_opened(&mut self, list: &cst::UsingList, in_a_group: bool) -> SResult<()> {
        // every item checked before any is bound: the open takes effect whole or not at all
        let mut listed = crate::hash::TextSet::default();
        for ltok in list.items.iter().map(cst::UsingItem::local) {
            let lname = self.text(ltok);
            if self.lookup_local(lname).is_some() {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedNameIsAVariable {
                        name: s.named_at(ltok),
                    }
                });
            }
            // (the functions that the block hides are back for the clause's right side, where they would be meant)
            if in_a_group && self.hidden.why(lname).is_some() {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedNameIsBeingDeclared {
                        name: s.named_at(ltok),
                    }
                });
            }
            // fresh exactly as a declaration here would be: check_fresh also looks through the
            // enclosing blocks a `module _` body's names join, so an opened name cannot shadow a
            // constructor there and turn patterns below into variables
            // (an opened name is no row of the module's table, so it may hide what a `use` line brought)
            let fresh = match self.frames[self.frames.scope()].blocks.contains_key(lname) {
                true => Err(declared_already(lname, self.span(ltok))),
                false => self.check_fresh_in_its_block(ltok, false, true),
            };
            if let Err(e) = fresh {
                return self.err(
                    e.span,
                    format!("{}; open the field `as` another name", e.message.finding()),
                );
            }
            if !listed.insert(lname) {
                return self.finds_cold(self.span(ltok), |s| {
                    crate::matter::scope::Finding::OpenedTwice {
                        name: s.named_at(ltok),
                    }
                });
            }
        }
        Ok(())
    }

    /// `t` as a variable, a definition or a function of a `where` block, with projections by name, if it is that. A name that an earlier `open` brought
    /// counts as what it stands for in a `where` block, `of_a_clause`, and elsewhere as neither.
    fn projected_from_a_name(
        &self,
        ast: &Ast,
        mut t: TmRef,
        of_a_clause: bool,
    ) -> Option<OpenedValue> {
        let mut projs = Vec::new();
        while let Tm::Proj(of, label) = ast.get(t) {
            projs.push(*label);
            t = *of;
        }
        projs.reverse();
        let head = match ast.get(t) {
            _ if !of_a_clause && ast.stands_in_no_text(t) => return None,
            Tm::Head(Head::Global(g, passes)) if passes.is_empty() => OpenedHead::Global(*g),
            Tm::Head(Head::Where(f)) => OpenedHead::Where(*f),
            Tm::Head(Head::Local(x)) => {
                OpenedHead::Local(self.locals.iter().rposition(|l| l.var.id() == *x)?)
            }
            _ => return None,
        };
        Some((head, projs))
    }

    /// A name generated to declare the value of an `open` by: `hint.@generated`. The hint is
    /// the first opened name, `item`; a file's later `open`s of that name number theirs.
    fn name_for_an_opened_value(&mut self, item: TokIx, at: Span) -> TokIx {
        (self.name_for_a_value(self.text(item), at)).tok()
    }

    pub(super) fn name_for_a_value(&mut self, first: &str, at: Span) -> crate::names::NameRef<'t> {
        let first = first.to_string();
        let numbered = |k: u32| format!("{first}{k}");
        let hint = (std::iter::once(first.clone()).chain((2..).map(numbered)))
            .find(|n| !self.opened_values.contains(n) && n != "module")
            .expect("some number is free");
        self.opened_values.insert(hint.clone());
        crate::names::NameRef::of_name_tok(self.generated_for_an_open(&hint, at))
    }

    /// `term`, which `g` holds, joins the `where` block in hand as a function under a generated name. Its type is the elaborator's to synthesize.
    fn a_function_of_the_block(
        &mut self,
        mut g: crate::build::Group<'t>,
        term: Node,
        at: Span,
    ) -> TokIx {
        let name = self.generated_for_an_open("opened", at);
        let from = g.nodes();
        let ty = g.placeholder(at);
        g.made_for_no_text(from);
        g.clause(b::Lhs::Alias, term, Vec::new(), at);
        let function = (g.where_function(crate::names::NameRef::of_name_tok(name), ty))
            .unwrap_or_else(|m| crate::build::scope_checker_misused_the_builder(&m));
        (self.around.last_mut().expect("its clause").above).push(function);
        name
    }

    /// A token that spells `name` and stands in no text.
    pub(super) fn given_for_an_open(&mut self, name: &str, at: Span) -> TokIx {
        let tok = TokIx(self.toks.end());
        let by = AN_OPEN.into();
        let one = crate::token::one_unwritten(self.src, name, &by, at, true, self.lines());
        self.toks.grow(one);
        tok
    }

    pub(super) fn generated_for_an_open(&mut self, hint: &str, at: Span) -> TokIx {
        let tok = TokIx(self.toks.end());
        let mut one = crate::token::one_unwritten(
            self.src,
            &antt_text::names::Made::Generated.below(hint),
            &AN_OPEN.into(),
            at,
            false,
            self.lines(),
        );
        one.generated[0].hint_len = hint.len() as u32;
        self.toks.grow(one);
        tok
    }

    /// The group `g` of the block's line `o` goes to the session, which checks the value, admits it if there is no `value` to project from, and says which fields the names
    /// are. Then they are bound.
    pub(super) fn admit_an_open(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        g: Scoped,
        value: Option<OpenedValue>,
    ) -> SResult<Option<Scoped>> {
        let (back, value) = match value {
            Some(value) => {
                self.offering_an_open = true;
                let back = self.admit_and_declare(admit, g);
                self.offering_an_open = false;
                (back?, value)
            }
            None => {
                let (tok, names) = (g.declared_names()[0], shown::bodies_of(&g, true));
                let (back, defined) = self.admit_unnamed(admit, g)?;
                self.note_definitions(&[(tok, defined)], &Sealing::default(), false, names);
                (back, (OpenedHead::Global(defined), Vec::new()))
            }
        };
        let first = self.opened.len();
        self.bind_opened(&o.using, &value, admit.fields_of_the_open());
        if admit.refused_the_open() {
            self.opened_came_to_nothing(admit, o, first);
        }
        Ok(back)
    }

    /// The first operator of `list` for which the block in hand declares no fixity.
    pub(super) fn operator_with_no_fixity(&self, list: &cst::UsingList) -> Option<TokIx> {
        (list.items.iter().map(cst::UsingItem::local)).find(|name| self.wants_a_fixity(*name))
    }

    fn wants_a_fixity(&self, name: TokIx) -> bool {
        let name = self.text(name);
        fixity::is_operator_name(name)
            && (atoms::begins_with_a_hole(name) || atoms::ends_with_a_hole(name))
            && self.frames.fixity(self.frames.len() - 1, name).is_none()
    }

    /// [`OpenedName::ahead`] of each name of `list`, which is not bound yet. `fields`: what [`Admit::fields_ahead`] said.
    pub(super) fn told_ahead(
        &self,
        list: &cst::UsingList,
        fields: &Option<FieldsOpened>,
    ) -> Vec<Option<RowOpened>> {
        let told = |(it, f): (&cst::UsingItem, &FieldOpened)| {
            (self.wants_a_fixity(it.local())).then_some((f.row, f.fixity))
        };
        (list.items.iter().zip(fields.iter().flatten()).map(told)).collect()
    }

    /// The fields that `o`, the line `line` of a `where` block, names, if the text below cannot be read without them: the list has an operator for which the block declares no
    /// fixity. The session is given the function with its marks, its left sides and no right side, likewise each function that the line
    /// stands in, the instances above, and the functions above that these or the line name ([`crate::build::Group::cut`]).
    #[inline(never)]
    pub(super) fn fields_in_a_clause(
        &mut self,
        admit: &mut dyn Admit,
        o: &cst::OpenDecl,
        line: &Scoped,
    ) -> SResult<Option<FieldsOpened>> {
        let Some(operator) = self.operator_with_no_fixity(&o.using) else {
            return Ok(Some(vec![Default::default(); o.using.items.len()]));
        };
        let not_told = self.finds_cold::<()>(self.span(operator), |s| {
            crate::matter::scope::Finding::RecordOfAnOpenIsNotTold {
                operator: s.named_at(operator),
            }
        });
        let not_told = not_told.expect_err("a refusal");
        let (mut so_far, mut named) = (line.clone(), Set::new());
        for (k, clause) in self.around.iter().enumerate().rev() {
            named.extend(so_far.where_functions_named());
            let mut block = vec![so_far];
            for above in clause.above.iter().rev().map(b::WhereFunction::scoped) {
                if above.sealing.instance
                    || above.declared_names().iter().any(|n| named.contains(n))
                {
                    named.extend(above.where_functions_named());
                    block.push(above.clone());
                }
            }
            block.reverse();
            let group = self.aside.get(k).unwrap_or(&self.group).as_ref();
            let left = match &self.left_sides[k] {
                Some(all) => all.clone()?,
                None => vec![(clause.lhs.clone(), clause.span)],
            };
            let at = (clause.span, block, &not_told);
            so_far = (group.expect("its function's")).cut(clause.of, left, at);
        }
        (so_far.private, so_far.sealing) = self.in_hand.clone();
        let (toks, globals) = (self.toks_view(), self.globals.for_the_session());
        Ok(admit.fields_ahead(toks, globals, &so_far))
    }

    /// For an editor: the opened name `k` is used at `occurrence`, and leads to its field's declaration. A label of a record type with no name is declared
    /// nowhere, and leads nowhere, as in a written projection.
    pub(super) fn record_opened(&mut self, k: u32, occurrence: Span) {
        if let Some(field) = self.opened[k as usize].field {
            let site = self.globals.for_the_editor(field);
            self.record(occurrence, site, ResKind::Field);
        }
        let listed = self.opened[k as usize].listed_at(self.toks, self.file);
        if let Some(listed) = listed.filter(|listed| listed.site.span != occurrence) {
            self.record(occurrence, listed, ResKind::Field);
        }
    }

    /// Bind the names of `list`, each checked by [`Self::may_be_opened`], to the fields of `value`. `fields`: [`Admit::fields_of_the_open`].
    pub(super) fn bind_opened(
        &mut self,
        list: &cst::UsingList,
        (head, projs): &OpenedValue,
        fields: Option<FieldsOpened>,
    ) {
        for (nth, it) in list.items.iter().enumerate() {
            let found = fields.as_ref().map(|fields| fields[nth].clone());
            let found = found.unwrap_or_default();
            let (fixity, field, labels) = (self.fixity_of(&found), found.row, found.labels);
            let (ltok, k) = (it.local(), self.opened.len() as u32);
            let lname = self.text(ltok).to_string();
            self.opened.push(Opened {
                field,
                name: it.name,
                head: *head,
                projs: [projs, &it.under[..]].concat(),
                labels,
                written: None,
                untyped: fields.is_none(),
                of_a_clause: !self.around.is_empty(),
            });
            self.record_opened(k, self.span(it.name));
            if it.alias.is_some() {
                self.record_opened(k, self.span(ltok));
            }
            self.frames
                .bind_top(lname.clone(), Visible::Opened(k), &mut self.ops)
                .expect("checked fresh above");
            self.bring_fixity(fixity, lname.clone(), ltok);
            let fixity = self.frames.fixity(self.frames.len() - 1, &lname);
            self.opened_names.insert(lname.clone());
            self.opened[k as usize].written = Some((lname, fixity));
        }
        self.in_force = Default::default();
    }

    /// The fixity with which an opened field comes.
    pub(super) fn fixity_of(&self, found: &FieldOpened) -> Option<Fixity> {
        match found.row.map(|field| self.globals.get(field).kind) {
            Some(GlobalKind::Field { fixity, .. }) => found.fixity.or(fixity),
            _ => found.fixity,
        }
    }

    /// The fixity that a record's body declares for a field comes along with the name `lname` that an `open` gives the field
    /// (also under `as`), unless this block declares one for the name itself.
    pub(super) fn bring_fixity(&mut self, fixity: Option<Fixity>, lname: String, ltok: TokIx) {
        let frame = self.frames.len() - 1;
        if let Some(fx) = fixity
            && fixity::is_operator_name(&lname)
            && self.frames.fixity(frame, &lname).is_none()
        {
            self.frames.declare_fixity(lname, fx, ltok, &mut self.ops);
        }
    }

    /// [`Scoped::opened`] for a group that begins here.
    pub(super) fn opened_here(&self) -> Vec<OpenedHere> {
        // (the file's own frame is the first: what has its fixity line there can be used in operator form everywhere)
        let blocks = || {
            self.frames
                .iter()
                .enumerate()
                .filter(|(_, f)| f.module.is_some())
        };
        if self.opened.is_empty() && blocks().next().is_none() {
            return self.used_in_force();
        }
        let closed = |name: &str| {
            !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE)
        };
        let label = |t: &TokIx| self.text(*t).trim_start_matches('.').to_string();
        // (A parameter of an inner block may hide it. And a name that equals a name part of an operator IS the part: spec §2.4, R1.)
        let in_force = |k: usize, name: &str| {
            let bound =
                matches!(self.lookup_blocks(name), Some(Visible::Opened(j)) if j as usize == k);
            bound
                && self.frames.below(name).is_none()
                && self.lookup_local(name).is_none()
                && self
                    .operator_parts
                    .binary_search_by(|p| (**p).cmp(name))
                    .is_err()
        };
        // Which of the blocks' parameters is bound at `site`, counted among the blocks' binders, as the elaborator counts their variables, and
        // not among the locals. Each question walks the parameters, of which a block may have very many: so it is asked last, of what is
        // then listed, and never of every parameter. The list is made at the first question.
        let parameters = std::cell::OnceCell::<Vec<Option<Span>>>::new();
        let parameter_at = |site: Span| {
            let made = || {
                (self.modules.iter())
                    .flat_map(|m| m.parameter_names())
                    .map(|name| name.map(|t| self.span(t)))
                    .collect()
            };
            let parameters = parameters.get_or_init(made);
            parameters.iter().position(|at| {
                #[cfg(test)]
                (self.places_compared).set(self.places_compared.get() + 1);
                *at == Some(site)
            })
        };
        let mut here = self.used_in_force();
        for (k, o) in self.opened.iter().enumerate() {
            let Some((name, fixity)) = o.written.as_ref().filter(|(name, _)| in_force(k, name))
            else {
                continue;
            };
            let head = match o.head {
                OpenedHead::Global(g) => OpenedFrom::Global(g),
                OpenedHead::Where(_) => continue,
                OpenedHead::Local(slot) => {
                    match self.locals.get(slot).and_then(|l| parameter_at(l.site)) {
                        Some(k) => OpenedFrom::Parameter(k as u32),
                        None => continue,
                    }
                }
            };
            here.push(OpenedHere {
                name: name.clone(),
                head,
                labels: match o.labels.is_empty() {
                    true => o.projs.iter().chain([&o.name]).map(label).collect(),
                    false => o.labels.clone(),
                },
                field: o.field,
                operator: fixity::is_operator_name(name)
                    && (fixity.is_some() || closed(name))
                    && self.opened_alone.binary_search(name).is_ok(),
                fixity: *fixity,
                through: None,
                bound_in_the_group: false,
                lent: false,
                under: (self.frames.innermost(name))
                    .map_or(0, |it| self.blocks_around(it.at, true)),
            });
        }
        // The blocks' parameters that are operators. Only one that can be used in operator form here:
        // nothing hides it, its block declares a fixity for it or it needs none, and it shares no name part with another operator.
        for (slot, l) in self.locals.iter().enumerate() {
            if !(l.module_param && l.op_fixity) {
                continue;
            }
            let Some(name) = l.name.as_deref().filter(|n| fixity::is_operator_name(n)) else {
                continue;
            };
            let fixity = self.frames.local_fixity(name, slot);
            // (its block is the last that opened at or below its slot, as for `Frames::local_fixity`)
            let its_block =
                (self.frames.partition_point(|f| f.locals_base <= slot)).saturating_sub(1);
            if (fixity.is_some() || closed(name))
                && self
                    .lookup_local(name)
                    .is_some_and(|(innermost, _)| innermost == slot)
                // (what a block around its own declares under that spelling, the parameter hides)
                && (self.frames.innermost(name)).is_none_or(|it| it.at < its_block)
                && self
                    .opened_alone
                    .binary_search_by(|a| a.as_str().cmp(name))
                    .is_ok()
                && let Some(k) = parameter_at(l.site)
            {
                here.push(OpenedHere {
                    name: name.to_string(),
                    head: OpenedFrom::Parameter(k as u32),
                    labels: Vec::new(),
                    field: None,
                    operator: true,
                    fixity,
                    through: None,
                    bound_in_the_group: false,
                    lent: false,
                    under: 0,
                });
            }
        }
        // And the definitions of the blocks for which their block has a fixity line, on the same terms.
        for (frame, block) in blocks() {
            for (name, (fixity, _)) in block.fixities.sorted() {
                let Some(Visible::Global(g)) = self.lookup_blocks(name) else {
                    continue;
                };
                if (self.frames.innermost(name))
                    .is_some_and(|it| self.frames.holder(it.at, name) == frame)
                    && self.frames.below(name).is_none()
                    && fixity::is_operator_name(name)
                    && self.lookup_local(name).is_none()
                    && self
                        .opened_alone
                        .binary_search_by(|a| a.as_str().cmp(name))
                        .is_ok()
                {
                    here.push(OpenedHere {
                        name: name.to_string(),
                        head: OpenedFrom::Global(g),
                        labels: Vec::new(),
                        field: None,
                        operator: true,
                        fixity: Some(*fixity),
                        through: None,
                        bound_in_the_group: false,
                        lent: false,
                        under: 0,
                    });
                }
            }
        }
        here
    }

    /// Hand the session a group that declares one name which no text can write: the name is bound nowhere, and its id comes
    /// back, with the group unless the session has taken it ([`Self::admit_and_declare`]).
    pub(super) fn admit_unnamed(
        &mut self,
        admit: &mut dyn Admit,
        g: Scoped,
    ) -> SResult<(Option<Scoped>, GlobalId)> {
        self.tell_what_it_rebinds(admit);
        let (admitted, back) =
            match admit.announce(self.toks_view(), self.globals.for_the_session(), g) {
                Announced::Taken(declared) => (declared, None),
                Announced::Now(g) => {
                    admit.admit_kept(self.toks_view(), self.globals.for_the_session())?;
                    let admitted =
                        admit.admit(self.toks_view(), self.globals.for_the_session(), &g)?;
                    (admitted, Some(g))
                }
            };
        let [(_, value)] = admitted[..] else {
            panic!(
                "internal error: the session reported {} names for the value of an `open`, whose group declares one (`Admit::admit` reports every global that it enters); this is a bug in the session that the scope checker was given, not in the file being checked",
                admitted.len()
            );
        };
        self.private_globals.insert(value);
        Ok((back, value))
    }
}
