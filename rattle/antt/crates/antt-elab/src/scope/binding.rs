// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binding a local name, and what is noted of binders and of what they hide.

use super::*;

impl<'a, 't> Scoper<'a, 't> {
    /// The text of the group in hand binds a variable `name`: noted ([`Admit::binds`]), and noted apart if it hides what the header or an `open` line brings
    /// ([`Admit::rebinds`]). Also for a binder that a plug-in names (`crate::plugin::Scope::var`, `given_var`), which is no
    /// local of the scope checker's.
    pub(crate) fn note_binder(&mut self, name: &str) {
        if self.is_brought(name) {
            self.rebound.extend([name.to_string()]);
        }
        self.bound.names.insert(name.to_string());
    }

    /// Whether the header or an `open` line brings the spelling.
    pub(super) fn is_brought(&self, name: &str) -> bool {
        (self.brought)
            .binary_search_by(|s| s.as_str().cmp(name))
            .is_ok()
            || self.opened_names.contains(name)
    }

    /// A pattern binds the variable `name` at `at`: noted if the spelling means an item here, or is `rewrite` or `::` ([`Admit::patterns_read`]), once for each
    /// spelling in a group. (Where it means a variable, that is what is hidden, and nothing is said. Nor of a tactic, on which nobody means to match.)
    pub(super) fn note_what_a_pattern_hides(&mut self, name: &str, at: Span) {
        if self.lookup_local(name).is_some() {
            return;
        }
        let hides = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => (self.globals.looks().get(g).kind == GlobalKind::Def
                && self.globals.file_of(g) != crate::session::PRIM_FILE)
                .then_some(Some(g)),
            None => Some(None),
            _ => None,
        };
        if let Some(hides) = hides {
            (self.if_unused).push((name.to_string(), at, hides, self.resolutions.len()));
        }
        let unmarked = self.globals.looks().for_words_and_the_editor();
        #[expect(
            clippy::disallowed_methods,
            reason = "the sentence is shown only when the declaration is refused"
        )]
        let what = match self.lookup_frames(name) {
            Some(Visible::Global(g)) => match unmarked.get(g).kind {
                GlobalKind::Def | GlobalKind::Lifted => "the definition",
                GlobalKind::Sort => "the data type",
                GlobalKind::Record => "the record type",
                GlobalKind::Set => "the ruleset",
                GlobalKind::Bundle => "the bundle",
                GlobalKind::Tactic(..) | GlobalKind::Con { .. } | GlobalKind::Field { .. } => {
                    return;
                }
            },
            Some(Visible::Where(_)) => "the `where` function",
            Some(Visible::Opened(_)) => "the opened field",
            // (`f n rewrite e = t`, `f (x :: xs) = t`)
            None if matches!(name, "rewrite" | "::") => {
                let way = crate::habits::way(name).expect("the table has it");
                let said = format!("the pattern `{name}` binds a new variable; {way}");
                return self.note(at, said, false);
            }
            Some(Visible::Cons(_) | Visible::Ambiguous(_)) | None => return,
        };
        let name = crate::names::shown(&name);
        let said = format!(
            "the pattern `{name}` binds a new variable, hiding {what} `{name}`: only a constructor can be matched"
        );
        self.note(at, said, false);
    }

    /// Notes `said` at `at`, once. `always`: [`PatternRead::always`].
    #[cold]
    pub(super) fn note(&mut self, at: Span, said: String, always: bool) {
        if !self.patterns_read.iter().any(|p| p.said == said) {
            self.patterns_read.push(PatternRead {
                at,
                said,
                there_only: false,
                always,
                of_a_constant: None,
                constructor: None,
            });
        }
    }

    /// The signatures at the file's top level that are marked `pattern`.
    pub(super) fn marked_here(&self) -> &[TokIx] {
        let marked = |mut d: DeclId| {
            let mut is = false;
            while let cst::Decl::Marked { mark, inner, .. } = self.whole.decl(d) {
                (is, d) = (is || matches!(mark, cst::Mark::Pattern), *inner);
            }
            match self.whole.decl(d) {
                cst::Decl::Sig { name, .. } if is => Some(*name),
                _ => None,
            }
        };
        (self.marked_here)
            .get_or_init(|| self.whole.file.iter().filter_map(|&d| marked(d)).collect())
    }

    /// The definition that an unused pattern variable `name` may have been meant to match, in words, and the definition that is to be a constant for that. It is the one that
    /// it `hides`; or a marked one that the file declares further down, that a module has from which the header takes such names, or that is in scope under a near spelling.
    pub(super) fn may_have_been_meant(
        &self,
        name: &str,
        hides: Option<GlobalId>,
    ) -> Option<(String, Option<GlobalId>)> {
        use crate::names::shown;
        let here = self.marked_here();
        if hides.is_some() {
            // (`n` or `A` beside a constant is an ordinary variable; a lone sign or digit such as `𝟘` more likely means the constant)
            if name.chars().nth(1).is_none() && name.starts_with(char::is_alphabetic) {
                return None;
            }
            let name = shown(&name);
            let why = format!("`{name}` is not a `pattern abbrev`, so it is not matched");
            return Some((why, hides));
        }
        if here.iter().any(|&t| self.text(t) == name) {
            let why = "To match the `pattern abbrev` of that name, declare it above this";
            return Some((why.to_string(), None));
        }
        let has_it = |table: &&Arc<ModuleExports>| self.marked_row(table, name).is_some();
        if let Some(table) = self.marked.iter().find(has_it) {
            let of = self.as_a_warning_says(&table.module);
            let of = crate::names::written(&of);
            let why =
                format!("To match the `pattern abbrev` of `{of}`, bring it in by a `use` line");
            return Some((why, None));
        }
        let own =
            (here.iter().map(|&t| self.text(t))).filter_map(|own| match self.lookup_blocks(own) {
                Some(Visible::Global(g)) => Some((own, g)),
                _ => None,
            });
        let brought = (self.frames.lines().flat_map(|it| &it.marked)).map(|it| (&*it.0, it.1));
        name.chars().nth(3)?;
        let (_, near, g) = crate::nearest::nearest(name, own.chain(brought).take(256))?;
        // (the look makes its row a read of the module's file)
        self.globals.looks().is_a_pattern(g).then_some(())?;
        let near = shown(&near);
        Some((format!("To match `{near}`, write `{near}`"), Some(g)))
    }

    /// The definition marked `pattern` that `table` has under `name`.
    fn marked_row(&self, table: &ModuleExports, name: &str) -> Option<GlobalId> {
        #[expect(
            clippy::disallowed_methods,
            reason = "the ids come from rows that `named_for_a_warning` has just written down"
        )]
        let said = self.globals.looks().as_its_table_says();
        let rows = self.asked.named_for_a_warning(table, name);
        (rows.iter().map(|row| row.global)).find(|g| said.is_a_pattern(*g))
    }

    /// The names that can begin a module's path where the group ends, with their tables: `Prim`, those that `use` lines bring, and the children whose tables are loaded.
    fn modules_by_name(&self) -> Vec<(Unmarked<'_>, &Arc<ModuleExports>)> {
        let own = self.module_name.as_deref().unwrap_or_default();
        let children = (self.declared_children()).chain(self.given_children.iter().cloned());
        let at_hand = move |child: Unmarked<'_>| self.held(&format!("{own}.{child}"))?.ok();
        let children = children.filter_map(move |child| Some((child.clone(), at_hand(child)?)));
        let hidden = |name: &str| {
            self.lookup_local(name).is_some()
                || self.lookup_blocks(name).is_some()
                || self.is_lent_alone(name)
        };
        let brought = self.frames.qualifiers().into_iter();
        (brought.map(|it| (Unmarked::of(it.0), it.1)).chain(children))
            .filter(|it| !hidden(it.0.characters()))
            .collect()
    }

    /// The warnings at the variables of [`Self::if_unused`] join what the group is told. A variable may get several, best first: the session tells the first that [`PatternRead::of_a_constant`] lets through.
    fn note_the_unused(&mut self) {
        let Some(from) = self.if_unused.first().map(|it| it.3) else {
            return;
        };
        // (a tactic, or what fills a hole, may use a variable that was read before it without naming it)
        let may_use = |r: &Resolution| matches!(r.kind, ResKind::Tactic | ResKind::Hole);
        let last = self.resolutions[from..].iter().rposition(may_use);
        let uses = (self.resolutions[from..].iter()).filter(|r| r.occurrence != r.site.span);
        let used: Set<Site> = uses.map(|r| r.site).collect();
        let mut unused = std::mem::take(&mut self.if_unused);
        // (a clause that gives `𝟘` back most likely means the constant)
        let a_sign = |name: &str| !name.contains(|c: char| c.is_alphabetic() || "_◌".contains(c));
        unused.retain(|it| {
            it.2.is_some() && a_sign(&it.0)
                || last.is_none_or(|last| from + last < it.3) && !used.contains(&self.site(it.1))
        });
        if unused.is_empty() {
            return;
        }
        let (modules, mut read) = (self.modules_by_name(), Vec::new());
        for (name, at, hides, _) in unused {
            let behind = |(module, table): &(Unmarked<'_>, &Arc<ModuleExports>)| {
                let g = self.marked_row(table, &name)?;
                // (recorded, so that a cached file is checked again when `g` gains or loses an explicit argument)
                self.globals.looks().get(g);
                let path = format!("{module}.{name}");
                let path = crate::names::shown(&path);
                let why = format!("To match the `pattern abbrev` of that name, write `{path}`");
                Some((why, Some(g)))
            };
            let meant = self.may_have_been_meant(&name, hides);
            let settled = hides.is_some() || matches!(meant, Some((_, None)));
            let modules = if settled { &[] } else { &modules[..] };
            for (why, of_a_constant) in modules.iter().filter_map(behind).chain(meant) {
                read.push(PatternRead {
                    at,
                    said: crate::report::like_a_definition_note(&crate::names::shown(&name), &why),
                    there_only: false,
                    always: true,
                    of_a_constant,
                    constructor: None,
                });
            }
        }
        self.patterns_read.append(&mut read);
    }

    /// Runs `work`, which makes a note that is told only if the group is refused. The group may well be admitted, so nothing that `work` asks, looks at or uses is written down: `x.f` under
    /// a variable `x` depends on nothing else of that spelling.
    pub(super) fn leaving_no_mark<R>(&mut self, work: impl FnOnce(&Self) -> R) -> R {
        let marks = std::mem::take(&mut self.globals.marks);
        let (used, outside) = (self.uses.items.take(), self.asked_outside.take());
        let written = self.uses.spellings.take();
        let made = (self.asked).for_what_only_a_refusal_tells(|| work(self));
        self.globals.marks = marks;
        self.uses.items.replace(used);
        self.uses.spellings.replace(written);
        self.asked_outside.replace(outside);
        made
    }

    /// Hands over what this scope checker has noted and given to no session ([`Admit::patterns_read`]).
    /// [`crate::session::entry::Entry::term`] calls it: a term is no group, so the notes are kept with the group that the term was read into.
    pub(crate) fn take_patterns_read(&mut self) -> Vec<PatternRead> {
        self.note_the_unused();
        std::mem::take(&mut self.patterns_read)
    }

    /// Token `t` is `?` and then digits alone, and was read as a blank: noted ([`Admit::patterns_read`]), once in a group,
    /// whether or not the group is refused. Whoever meant a hole would otherwise not hear of it, and an admitted text would show no
    /// trace of it.
    pub(super) fn a_printed_blank_is_read(&mut self, t: TokIx) {
        if !self
            .patterns_read
            .iter()
            .any(PatternRead::is_of_a_printed_blank)
        {
            self.patterns_read.push(PatternRead {
                at: self.span(t),
                said: format!("`{}` {A_PRINTED_BLANK}", self.text(t)),
                there_only: false,
                always: true,
                of_a_constant: None,
                constructor: None,
            });
        }
    }

    /// `at` is a pattern that is a constructor's name with no arguments, and `cons` are the constructors that the name may mean. It is noted
    /// ([`Admit::patterns_read`]) unless it is written behind a qualifier or its data type's name, where nobody means a variable.
    /// (Not inlined: its one caller recurs once for each level of a nested pattern.)
    #[inline(never)]
    pub(super) fn note_a_constructor_pattern(&mut self, at: Span, cons: &[GlobalId]) {
        // (a name part of an operator that stands alone is written in parentheses, `(then)`, and the node has their place)
        let written = at.text(self.src);
        let bare = (written.strip_prefix('(')).and_then(|w| w.strip_suffix(')'));
        let name = bare.map_or(written, str::trim);
        if name.contains('.') {
            return;
        }
        let unmarked = self.globals.looks().for_words_and_the_editor();
        #[expect(
            clippy::disallowed_methods,
            reason = "the sentence is shown only when the declaration is refused"
        )]
        let mut types: Vec<String> = (cons.iter())
            .filter_map(|c| match unmarked.get(*c).kind {
                GlobalKind::Con { sort } => Some(unmarked.get(sort).name.as_str()),
                _ => None,
            })
            .map(|name| format!("`{}`", crate::names::shown(&name)))
            .collect();
        types.sort_unstable();
        types.dedup();
        if types.is_empty() {
            return;
        }
        self.patterns_read.push(PatternRead {
            at,
            said: format!(
                "`{name}` here is a constructor of {}, so this pattern matches it and binds no variable. To bind a variable, use another name",
                types.join(" and of "),
                name = crate::names::shown(name)
            ),
            there_only: true,
            always: false,
            of_a_constant: None,
            constructor: Some(Self::name_spelling(name)),
        });
    }

    /// A new local: `tok` is the binder's own token (its name, or its written `_`) and `site` its
    /// place, which is its identity. The variable it is to the surface builder is kept with the
    /// local ([`Local::var`]) and returned for the binder's own former; a caller that writes its
    /// binder into the arena directly drops it.
    pub(super) fn push_local(
        &mut self,
        name: Option<&str>,
        tok: TokIx,
        site: Span,
        kind: LocalKind,
        module_param: bool,
    ) -> crate::build::Var<'t> {
        let name = name.filter(|n| *n != "_").map(str::to_string);
        if let Some(n) = &name {
            self.note_binder(n);
        }
        let var = crate::build::Var::of_tok(tok, name.is_none(), site);
        self.locals.push(
            Local {
                name,
                site,
                kind,
                module_param,
                op_fixity: module_param,
                var,
            },
            &mut self.ops,
        );
        var
    }

    /// Bind the name token `tok` (`_` binds anonymously) and record its binding occurrence. Returns
    /// the variable it is to the surface builder, for the binder's own former.
    pub(super) fn bind_tok(&mut self, tok: TokIx, kind: LocalKind) -> SResult<Var<'t>> {
        self.bind(tok, kind, false)
    }

    /// [`Self::bind_tok`] where a pattern may stand, with a warning if the name begins like a list.
    pub(super) fn bind_in_a_pattern(&mut self, tok: TokIx) -> SResult<Var<'t>> {
        let (name, at) = (self.text(tok), self.span(tok));
        if name.starts_with('[') && crate::token::begins_like_a_list(at.text(self.src)) {
            self.note(at, crate::report::a_list_set_tight_note(name), true);
        }
        self.bind_tok(tok, LocalKind::Term)
    }

    /// A name about to be bound or declared must be usable: holes and parts alternating, not a
    /// level parameter here, not a name part of an operator in scope (R1).
    pub(super) fn check_bindable(&mut self, tok: TokIx) -> SResult<()> {
        self.check_usable(tok)?;
        if self.level_index(self.text(tok)).is_some() {
            return self.finds_cold(self.span(tok), |s| {
                crate::matter::scope::Finding::LevelParameterBoundAgain {
                    name: s.named_at(tok),
                }
            });
        }
        self.check_no_name_part(tok)
    }

    /// R1 of [`Self::check_bindable`].
    pub(super) fn check_no_name_part(&mut self, tok: TokIx) -> SResult<()> {
        let name = self.text(tok);
        // (escaped or not: `«then»` and `then` are one atom)
        if self.ops.is_part(name, self.locals.len() as u32) {
            return self.finds_cold(self.span(tok), |s| {
                crate::matter::scope::Finding::NamePartCannotBeBound {
                    name: s.named_at(tok),
                }
            });
        }
        Ok(())
    }

    /// Refuse the binder `tok` if an enclosing `module _` block has a parameter of its name: the
    /// binders this is called on (an inner block's parameter, a data or record parameter, a record
    /// field) join those parameters in one kernel telescope (spec §4.12), whose names this keeps
    /// distinct (the kernel requires it of records).
    pub(super) fn check_not_module_param(
        &self,
        tok: TokIx,
        it_is: &crate::matter::scope::SharesTheTelescope,
    ) -> SResult<()> {
        let name = self.text(tok);
        if (self.locals.iter()).any(|l| l.module_param && l.name.as_deref() == Some(name)) {
            return self.finds_cold(self.span(tok), |s| {
                crate::matter::scope::Finding::NamedLikeAParameterOfAnEnclosingBlock {
                    name: s.named_at(tok),
                    it_is: it_is.clone(),
                }
            });
        }
        Ok(())
    }

    /// [`Self::check_not_module_param`] over a telescope as written.
    pub(super) fn check_params_not_module_params(
        &self,
        binders: &[cst::Binder],
        they_are: &crate::matter::scope::SharesTheTelescope,
    ) -> SResult<()> {
        for b in binders {
            if let cst::Binder::Typed(tb) | cst::Binder::Implicit(tb) = b {
                for &t in &tb.names {
                    self.check_not_module_param(t, they_are)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn bind(
        &mut self,
        tok: TokIx,
        kind: LocalKind,
        module_param: bool,
    ) -> SResult<Var<'t>> {
        if self.is_name_tok(tok) {
            self.check_bindable(tok)?;
        }
        Ok(self.bind_unchecked(tok, kind, module_param))
    }

    /// [`Self::bind_tok`] of a label of a record type. A label is part of the type and cannot be renamed, so it may be spelled like a name part, which a later field's type
    /// writes `(x)`, and like a level parameter, which is read where a level stands and the label nowhere there.
    pub(super) fn bind_label(&mut self, tok: TokIx) -> SResult<Var<'t>> {
        let (label, at) = (self.text(tok), self.span(tok));
        self.check_usable(tok)?;
        let x = self.push_local(Some(label), tok, at, LocalKind::Term, false);
        self.record(at, self.site(at), ResKind::Local(LocalKind::Term));
        Ok(x)
    }

    fn bind_unchecked(&mut self, tok: TokIx, kind: LocalKind, module_param: bool) -> Var<'t> {
        if self.is_name_tok(tok) {
            let name = self.text(tok);
            let x = self.push_local(Some(name), tok, self.span(tok), kind, module_param);
            debug_assert!(x == self.var_of(tok), "var_of remakes what bind makes");
            let s = self.site(self.span(tok));
            self.record(self.span(tok), s, ResKind::Local(kind));
            x
        } else {
            let x = self.push_local(None, tok, self.span(tok), kind, module_param);
            debug_assert!(x == self.var_of(tok), "var_of remakes what bind makes");
            x
        }
    }

    pub(super) fn truncate_locals(&mut self, n: usize) {
        self.locals.truncate(n, &mut self.ops);
    }

    /// Run `f` with the locals it binds popped afterward.
    pub(super) fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> SResult<T>) -> SResult<T> {
        let n = self.locals.len();
        let r = f(self);
        self.truncate_locals(n);
        r
    }

    /// Names bound since `base` must be distinct (one scope: a pattern, a λ's binders, a telescope).
    pub(super) fn check_distinct(
        &self,
        base: usize,
        in_one: &crate::matter::scope::BindsTogether,
    ) -> SResult<()> {
        let mut seen: TextSet<&str> = TextSet::default();
        for l in &self.locals[base..] {
            if let Some(n) = &l.name
                && !seen.insert(n.as_str())
            {
                return (self.finds_cold(l.site, |_| crate::matter::scope::Finding::BoundTwice {
                    name: match in_one {
                        crate::matter::scope::BindsTogether::Record => Self::label_spelling(n),
                        _ => Self::name_spelling(n),
                    },
                    in_one: in_one.clone(),
                }))
                .map_err(|twice| self.unless_a_sign_was_bound(twice, l.site));
            }
        }
        Ok(())
    }

    /// The variable that [`Self::bind_tok`] made of the binder token `tok`, made again.
    pub(super) fn var_of(&self, tok: TokIx) -> Var<'t> {
        let underscore = !self.is_name_tok(tok) || self.text(tok) == "_";
        Var::of_tok(tok, underscore, self.span(tok))
    }
}
