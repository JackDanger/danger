// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file: what can be asked of its session afterward.

use super::*;
use crate::values::proofs::Proofs;

/// A file checked through the kernel. Where its imports were opened by need, `own_from` is past all items, and without `record_info` `headers`, `signatures` and `comments` are empty.
pub struct Checked {
    /// the type at each resolved use of a name, by position (for hover)
    pub info: Vec<Info>,
    /// the written `_` and omitted implicit arguments of the FILE, as each declaration's elaboration
    /// left them (none for one whose elaboration did not end), in source order: what
    /// [`crate::fillings`] prints from; empty except in [`crate::fillings`]'s own sessions
    pub filled: Vec<Filled>,
    /// per declaration group of the FILE that passed scope checking, in order: its key and what
    /// it read of other declarations (crate::incr) — the input of per-declaration reuse; empty
    /// unless a cache directory is in use
    pub group_records: Vec<crate::incr::GroupRecord>,
    /// per declaration group, in file order (a data declaration is one entry under its sort's
    /// name, a record one under its name; a scope error outside any group — a clause with no
    /// signature, a fixity naming nothing — is an entry with an empty name)
    pub decls: Vec<DeclReport>,
    /// [`ModuleReport::rests_on`], of the file
    pub rests_on: Vec<RestedOn>,
    /// [`ModuleReport::not_accepted`], of the file
    pub not_accepted: Vec<RestedOn>,
    /// an error that stopped the file before or between declarations (lexical, layout, parse,
    /// scope)
    pub stopped: Option<ElabError>,
    pub globals: Globals,
    pub table: Table,
    /// the built-in prelude's ids (absent only when the file stopped before elaboration)
    pub prim: Option<Prim>,
    /// the modules its imports (transitively) made the session read, in the order they were
    /// elaborated (dependencies first); the file's own report is the fields above
    pub modules: Vec<ModuleReport>,
    /// As [`LibraryChecked::opened_for_nothing`], of what the file's imports brought in. A path behind a refusal in the file's own text keeps its module in `modules`.
    pub opened_for_nothing: Vec<ModuleReport>,
    /// the texts that were read for their headers alone, to see which modules there are and who may name them
    /// ([`tree`]); some are among `modules` too
    pub headers: Vec<tree::HeaderRead>,
    /// the file's own module name when a project governs it (its kernel names carry it as
    /// prefix: [`Checked::kernel_name`])
    pub module: Option<String>,
    /// the number of the file itself in the places of `table`'s rows; `resolutions` and `signatures` call it file 0
    pub(crate) file: FileId,
    // ---- the syntactic products of the same pass, so that the editor gets tokens, name
    // resolution and written signatures together with the verdicts in ONE analysis; gathered
    // only under `CheckOptions::record_info`, empty / `None` otherwise ----
    /// the laid-out tokens, or the raw tokens when layout failed; `None` on a lexical error or
    /// when not recording
    pub toks: Option<Tokens>,
    pub cst: Option<Cst>,
    /// the file's resolutions, sorted by occurrence (spec §3.3); empty if it stopped before
    /// scoping, or when neither recording nor gathering fillings
    pub resolutions: Vec<Resolution>,
    /// what each glob of the file's header brought, in written order; a glob that was refused, or was never read, has no entry. Empty
    /// whenever `resolutions` is
    pub globs: Vec<crate::scope::GlobRead>,
    /// the names that the file's header and the prelude bring, and its modules' items, as `M.x`; empty when not recording
    pub names_of_the_header: Vec<crate::scope::Brought>,
    /// for each declared name — definition, sort, constructor, record, field, a function of a
    /// `where` block, whether or not its group scoped or checked — by its declaring token's
    /// site, the signature as written on one line without comments (`suc : ℕ → ℕ`,
    /// `List {ℓ} (A : Type ℓ) : Type ℓ`): what hover shows beside the elaborated type; the prelude's (prefixed
    /// `(prelude) `) and the imported modules' (prefixed `(Module) `) included. Of the imported modules that were loaded from the
    /// cache, only those that a name of the file leads into ([`signatures_led_into`])
    pub signatures: Map<Site, String>,
    /// the spans of the file's comments, in source order
    pub comments: Vec<Span>,
    /// why a record pack — the FILE's own, else an imported module's — could not be put in the
    /// cache directory although its check made or dropped records (the directory and the
    /// operating system's error); a module's ARTIFACT failing likewise is its report's
    /// [`ModuleOrigin::SourceUnwritten`]
    pub cache_unwritten: Option<String>,
    /// every panic that was caught while the FILE's declarations were elaborated in this run, and gone on from, in order:
    /// checks of antt's own that failed, whatever became of the declarations. Of what this run elaborated: a group that was
    /// installed from its record has none. And each time that the cache's writer could not read back the record that it had made
    /// of one, or the file of all the FILE's records, under "(module)". An imported module's are in its report ([`ModuleReport::caught`]; [`Checked::all_caught`] has all)
    pub caught: Vec<crate::report::Caught>,
    /// as [`ModuleReport::walked`], of the file itself
    pub walked: Vec<crate::scope::Walked>,
    /// as [`ModuleReport::unused`], of the file itself
    pub unused: Vec<Span>,
    /// as [`ModuleReport::header_warnings`], of the file itself
    pub header_warnings: Vec<crate::scope::HeaderWarning>,
    /// where the FILE's own kernel items begin: the ids of definitions, of data declarations and of records from these up. Below them lies what the
    /// prelude and the modules that its imports reach put into the session ([`Checked::own_items`])
    pub own_from: [u32; 3],
    /// as [`LibraryChecked::cached_with_natives`]
    pub cached_with_natives: Vec<String>,
    /// of the file's last `ruleset` whose list is one name: where the name stands, and what it means
    pub(super) last_listed: LastListed,
    /// the name given to [`check_path_naming`], and the kernel's name for what it means
    pub(super) meant: Option<(String, String)>,
    /// what an `unfolding` line of the file may name
    pub(super) sealed_as: SealedAs,
}

impl Checked {
    /// Every panic that this run caught while it elaborated, and went on from, each with the name of its module: the imported modules'
    /// in the order in which they were elaborated, then the file's own. A test that runs antt over texts can fail on it if it is not
    /// empty. (Here too: a declaration's record, a whole file of records or a module's checked file that the cache's writer could not read
    /// back.)
    pub fn all_caught(&self) -> Vec<(&str, &crate::report::Caught)> {
        // (a file that is no module has elaborated nothing)
        let own = self.module.as_deref().unwrap_or("");
        (self.modules.iter())
            .flat_map(|m| m.caught.iter().map(|c| (m.name.as_str(), c)))
            .chain(self.caught.iter().map(|c| (own, c)))
            .collect()
    }

    /// Why this check could not write everything it made to its cache directory, if so: the first
    /// imported module's artifact that could not be written, else a record pack's. The verdicts do not depend on it.
    pub fn cache_write_failure(&self) -> Option<&str> {
        self.modules
            .iter()
            .find_map(|m| match &m.origin {
                ModuleOrigin::SourceUnwritten(why) => Some(why.as_str()),
                _ => None,
            })
            .or(self.cache_unwritten.as_deref())
    }

    /// The modules whose ELABORATION this run took from the cache directory instead of doing it
    /// itself, by name in the order the session read them, the file's own module last: a built-in
    /// module, one loaded from its checked artifact, or one with a declaration group installed from its
    /// records. That those items are what the module's source elaborates to, and but for a
    /// built-in module's that they are well typed, is the directory's word
    /// (docs/packaging.md §4.3a, "Trust"), and whatever mentions them rests on it too. (Not listed:
    /// a module whose artifact failed to load part-way. It is in error, and nothing can import it.)
    pub fn elaboration_from_cache(&self) -> Vec<&str> {
        modules_from_cache(&self.table.built_in_from_cache, &self.modules)
            // (a file that is no module has no groups: nothing of it was checked)
            .chain(
                any_installed(&self.group_records)
                    .then(|| self.module.as_deref().unwrap_or_default()),
            )
            .collect()
    }

    /// The plug-ins that the run's verdicts rest on ([`crate::plugin::Behind`]): each that supplied a
    /// module that the session read. The list is empty unless a plug-in supplied a module; one that
    /// was asked for a module and refused is not listed.
    pub fn plugins(&self) -> Vec<crate::plugin::Behind> {
        crate::plugin::behind(&self.modules)
    }

    /// The kernel's name for the file's top-level declaration `name`: prefixed by the module name
    /// when the file is a module.
    pub fn kernel_name(&self, name: &str) -> String {
        match &self.module {
            Some(m) => format!("{m}.{name}"),
            None => name.to_string(),
        }
    }

    /// Whether `name` begins with the name of a named block of the file.
    pub fn is_of_a_named_block(&self, name: &str) -> bool {
        let (home, name) = (&self.table.home, crate::names::spelled(name));
        let first = antt_text::show::first_name(home.short(&name));
        home.ways.is_an_outermost_block(first)
    }

    /// A definition by `name` as written in the file (found under its kernel name) or as printed,
    /// escapes and all.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
    )]
    pub(crate) fn lookup_written(&self, name: &str) -> Option<antt_terms::syntax::DefId> {
        use antt_terms::globals::DefBody::Symbol;
        let a_term = |d: &_| !matches!(self.globals.def(*d).map(|it| it.body), Some(Symbol(_)));
        self.found_as_written(name, |whole| self.globals.lookup(whole).filter(a_term))
    }

    /// The kernel's items for the declaration `name`, found as [`Checked::normal_form`] finds a definition ([`antt_text::session::items_named`]).
    /// Empty if the kernel holds nothing under that name.
    pub fn items_written(&self, name: &str) -> Vec<antt_terms::globals::ItemRef> {
        let found = self.found_as_written(name, |whole| {
            Some(antt_text::session::items_named(&self.globals, whole)).filter(|i| !i.is_empty())
        });
        found.unwrap_or_default()
    }

    /// The kernel's items that the FILE's own declarations made, and not those of the prelude or of the modules that its imports reach.
    pub fn own_items(&self) -> Vec<antt_terms::globals::ItemRef> {
        let own = crate::artifact::Own::from_up(&self.globals, self.own_from);
        own.refs(&self.globals).collect()
    }

    /// Whether the item is the file's own, also where the imports were opened by need.
    pub(crate) fn made(&self, item: antt_terms::globals::ItemRef) -> bool {
        use antt_terms::globals::ItemRef::{Data, Def, Record};
        match (self.file.0.checked_sub(1), item) {
            (Some(k), _) => self.table.whose(item) == Some(Some(k as usize)),
            (None, Def(d)) => d.0 >= self.own_from[0],
            (None, Data(d)) => d.0 >= self.own_from[1],
            (None, Record(r)) => r.0 >= self.own_from[2],
        }
    }

    /// For the order of a print: other modules' definitions stand by their numbers, whenever they came into the session.
    pub fn out_of_turn(&self, d: antt_terms::syntax::DefId) -> Option<u32> {
        match self.made(antt_terms::globals::ItemRef::Def(d)) {
            true => self.table.out_of_turn(d),
            false => Some(0),
        }
    }

    /// The whole names of the axioms that the declaration `name` rests on. It is found as by [`Checked::items_written`], so it may be another module's.
    #[expect(
        clippy::disallowed_methods,
        reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
    )]
    pub fn axioms_under(&self, name: &str) -> Vec<std::sync::Arc<str>> {
        let (resting, session) = (RestsOn::default(), (&self.globals, &self.table));
        (self.items_written(name).into_iter())
            .flat_map(|item| resting.axioms_under(session, item))
            .filter_map(|axiom| Some(self.globals.def(axiom)?.name.clone()))
            .collect()
    }

    /// What `find` gives for the first kernel name that `name` can stand for and for which it gives anything. The file's own names come before the mounts.
    pub(super) fn found_as_written<T>(
        &self,
        name: &str,
        find: impl Fn(&str) -> Option<T>,
    ) -> Option<T> {
        if let Some((_, whole)) = self.meant.as_ref().filter(|it| it.0 == name) {
            return find(whole);
        }
        let own = find(&self.kernel_name(&crate::names::spelled(name)));
        let mut readings = self.table.home.mounts.readings(name);
        own.or_else(|| readings.find_map(|name| find(&crate::names::spelled(&name))))
    }

    /// The path of the module read as `file`, if it was read from one (cross-file sites).
    pub fn path_of(&self, file: FileId) -> Option<&std::path::Path> {
        self.modules
            .iter()
            .find(|m| m.file == file)
            .and_then(|m| m.path.as_deref())
    }

    /// Whether [`Checked::verdict`] is [`Verdict::Accepted`]: nothing is refused or has a hole, in the file or in a module that its
    /// imports reach, and the file declares no axiom and rests on none. For "does it build", ask `verdict().builds()`.
    pub fn accepted(&self) -> bool {
        self.verdict() == Verdict::Accepted
    }

    /// §7.1's verdict: the file's own combined with that of every module its imports reach,
    /// directly or through other modules, in its own library or a dependency
    /// ([`ModuleReport::library`]). A declaration rejected in such a module makes the file
    /// rejected, even when nothing in the file uses that declaration. Which rejected class it is
    /// in: [`Verdict::of_file`].
    pub fn verdict(&self) -> Verdict {
        self.verdict_were_its_axioms_accepted()
            .lacking(&self.not_accepted)
    }

    /// [`Checked::verdict`], had the check accepted every axiom.
    pub fn verdict_were_its_axioms_accepted(&self) -> Verdict {
        Verdict::of_file(&self.decls, self.stopped.as_ref(), &self.modules)
            .resting_on(&self.rests_on)
    }

    /// The file's own declarations with holes and their goals (its modules' are on theirs).
    pub fn hole_counts(&self) -> HoleCounts {
        HoleCounts::of(&self.decls)
    }

    /// Every axiom of the modules that the file's imports reach ([`axioms_of`]), then the file's own, whether or not anything rests on it.
    pub fn axioms(&self) -> Vec<ListedAxiom> {
        let own = self.module.as_deref().unwrap_or("");
        let mut all = axioms_of(&self.modules);
        all.extend(ListedAxiom::among(own, &self.decls));
        all
    }

    /// The axioms that the verdict rests on: those that the file declares and those that it rests on, as [`axioms_rested_on`] gives them.
    pub fn axioms_rested_on(&self) -> Vec<RestedOn> {
        let own = self.module.as_deref().unwrap_or("");
        let all: std::collections::BTreeSet<RestedOn> =
            declared_or_rested_on(own, &self.decls, &self.rests_on).collect();
        all.into_iter().collect()
    }

    /// The β-normal form of an admitted definition's body, everything unfolded, printed by the
    /// plain printer with names as the surface writes them ([`crate::names::written`]), and with a λ at an implicit position of the definition's
    /// telescope in braces, so that the text reads back at what [`Checked::type_of`] prints. `Err` with `UnknownDefinition` if no definition of that name was
    /// admitted, with `ResourceLimit` if normalizing it outgrows the task's memory, the step limit or the thread's
    /// stack. The kernel has confirmed it, or it is an `Err` ([`confirmed`]). Runs the evaluator: call on the kernel's large stack. `name` as written in the file
    /// (its own declaration, found under its kernel name — module prefix included when the file is
    /// a module) or a kernel name as printed (`Data.Nat.two`).
    pub fn normal_form(&self, name: &str) -> Result<String, Refusal> {
        self.normal_form_up_to(name, usize::MAX)
    }

    /// [`Checked::normal_form`], or, if that is longer than `most` bytes, counting what a print leaves out, a text of over `most` bytes. Only its beginning tells of the normal
    /// form, and may be spelled otherwise.
    pub fn normal_form_up_to(&self, name: &str, most: usize) -> Result<String, Refusal> {
        let unknown = || unknown_definition(name);
        let d = self.lookup_written(name).ok_or_else(unknown)?;
        let reader = Reader::Of(&self.table, None);
        let within = |room| (room, u64::MAX, Cut::Measured);
        let read = |room| normal_form_of(&self.globals, reader, d, within(room), None);
        up_to(most, |room| read(room).ok_or_else(unknown)?)?.confirmed(&self.globals, d, most)
    }

    /// [`Checked::normal_form_up_to`], or with `whole` [`Checked::normal_form`], but proofs are not computed ([`Proofs`]). The text is to read back under an
    /// `unfolding` line, so it is checked, on values, under all that such a line can open. If it does not check, calls that lead to what was unfolded and no line can name are
    /// opened too. The proofs are computed after all where that gives a shorter text or one that checks, and no text with calls serves: it meets a limit, is over `most`
    /// bytes, names what the file cannot write or does not check; beside a whole text within `most` bytes, only on a share of the steps, as are the opened calls. They are also
    /// computed where a long text checks, and computing on that share gives a shorter one. If no reading comes to its end, the text may be a beginning of the first; not with `whole`.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
    )]
    pub fn normal_form_keeping_proofs(
        &self,
        name: &str,
        (most, whole): (usize, bool),
    ) -> Result<(String, Left), Refusal> {
        use crate::hash::{Map, Set};
        use antt_terms::globals::DefBody;
        use antt_terms::syntax::{DefId, Tm};
        let unknown = || unknown_definition(name);
        let (globals, table, ts) = (&self.globals, &self.table, self.globals.terms());
        let asked = self.lookup_written(name).ok_or_else(unknown)?;
        let unrecorded = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(table, globals, &unrecorded);
        let named = |d| seen.is_a_written_definition(d) && seen.can_be_written_here(d);
        let opens = |it: &crate::scope::OnALine| match it {
            Ok(g) => table.filled(*g)?.opens_by(),
            Err(whole) => globals.lookup(whole),
        };
        let brought = self.sealed_as.iter().flat_map(|it| it.iter());
        let brought: Set<DefId> = brought.filter_map(|it| opens(&it.1)).collect();
        let may_be_on_a_line = |d| {
            let row = table.row_of_definition(d).and_then(|g| table.filled(g));
            (row.zip(globals.def(d))).is_some_and(|(row, def)| {
                let at_home = crate::elab::at_home(&def.name, &row.name, &table.home.prefix);
                let from_afar = || row.unfoldable && seen.passed_on_by(&def.name).is_none();
                named(d) && (at_home || brought.contains(&d) || from_afar())
            })
        };
        // whether `d` leads, by types and by bodies that unfold, to a definition that unfolds under the symbols `on` and that no line can name
        let leads = |on: &Set<DefId>, known: &mut Map<DefId, bool>, d| {
            let mut todo = vec![d];
            while let Some(&it) = todo.last().filter(|_| !known.contains_key(&d)) {
                let (before, face, mut next) = (todo.len(), face_of(globals, it), Vec::new());
                let unfolds = face.iter().all(|p| on.contains(p));
                let barred = unfolds && !face.is_empty() && !may_be_on_a_line(it);
                if let Some(def) = globals.def(it).filter(|_| !barred) {
                    let ty = if unfolds {
                        def.ty
                    } else {
                        declared_type(globals, def)
                    };
                    let from = Vec::from_iter([ty].into_iter().chain(def.body.held()));
                    ts.for_each_reachable(&from, |_, node| {
                        if let Tm::Def(it, _) = node {
                            next.push(it);
                        }
                    });
                }
                todo.extend(next.iter().filter(|it| !known.contains_key(*it)));
                if todo.len() == before {
                    known.insert(it, barred || next.iter().any(|it| known[it]));
                    todo.pop();
                }
            }
            known[&d]
        };
        let reader = Reader::Of(table, None);
        // whether the last reading was cut and made again with all the room
        let again = std::cell::Cell::new(false);
        // a reading, and whether leaving proofs had a part in it
        let read = |on: Option<&Set<DefId>>, (most, steps)| {
            let (known, mattered) = (std::cell::RefCell::default(), std::cell::Cell::new(false));
            let opens =
                |d| on.is_some_and(|on| !on.is_empty() && leads(on, &mut known.borrow_mut(), d));
            let may_stay = |d| d != asked && named(d) && !opens(d);
            let it = up_to(most, |room| {
                let mut proofs = Proofs::new(&may_stay);
                proofs.all_of_data = whole;
                let how = on.map(|_| &proofs);
                again.set(room > most);
                let it = normal_form_of(globals, reader, asked, (room, steps, Cut::Measured), how);
                let most = globals.limits().max_steps;
                let broke_off = matches!(it, Some(Err(_))) && proofs.broke_off_at_a_proof(most);
                mattered.set(broke_off || proofs.a_call_has_stayed());
                it.ok_or_else(unknown)?
            });
            (it, mattered.get())
        };
        let mut on = Set::new();
        let room = if whole { usize::MAX } else { most };
        let in_part =
            |it: &Result<Normal, _>| whole && it.as_ref().is_ok_and(|it| it.whole.is_none());
        let (mut first, mattered) = read(Some(&on), (most, u64::MAX));
        let was_cut = again.get() && !whole;
        let begun = |met: Refusal| {
            use antt_terms::store::Resource::{Body, Stack};
            let spent = (met.limit).is_some_and(|it| !matches!(it, Body | Stack));
            let (may_stay, within) = (|d| d != asked && named(d), (most, u64::MAX, Cut::Begun));
            let proofs = Proofs::new(&may_stay);
            let read = || normal_form_of(globals, reader, asked, within, Some(&proofs))?.ok();
            let it = (was_cut && spent).then(read).flatten();
            let it = it.filter(|it| it.text.len() > most);
            let proofs = proofs.a_call_has_stayed();
            it.map(|it| (it, Left::AtALimit { proofs })).ok_or(met)
        };
        let of = || looked_at(globals, asked);
        let Some((t, ty, all)) = (mattered || in_part(&first)).then(of).flatten() else {
            let (it, left) = first.map(|it| (it, Left::Nothing)).or_else(begun)?;
            return Ok((it.confirmed(globals, asked, room)?, left));
        };
        let fits = |it: &&Normal| it.text.len() <= most && !it.text.contains('‹');
        let by_a_line = symbols_reached(globals, vec![t], Some(&may_be_on_a_line));
        let checks = |it: &Normal| {
            let yes = |nf| {
                crate::values::over_the_items(globals, globals.limits(), |r| {
                    let at = r.holding(&by_a_line);
                    let ty = r.eval(at, ty);
                    r.checks(at, nf, Some(ty))
                })
            };
            it.whole.map(yes).is_some_and(|it| it.unwrap_or(false))
        };
        // (beside a text with calls that is whole and within `most`, what is read for a better one has a share of the steps)
        let serves = |it: &&Normal| it.whole.is_some() && it.text.len() <= most;
        let share = |it: &Normal| (2 * it.steps).max(globals.limits().max_steps / 64);
        let steps = first.as_ref().ok().filter(serves).map(share);
        let mut last = None;
        for round in 1.. {
            let (it, stayed) = last
                .as_ref()
                .map_or((&first, true), |(it, stayed)| (it, *stayed));
            let Some(it) = it.as_ref().ok().filter(fits) else {
                break;
            };
            if checks(it) {
                // (calls of calls can be far longer than the proof that they give)
                let soon = (it.text.len(), share(it), Cut::Unused);
                let long = stayed && soon.0 > crate::report::WHOLE_IN_TEXT;
                let computed = long.then(|| normal_form_of(globals, reader, asked, soon, None));
                let shorter = |it: &Normal| it.text.len() < soon.0 && fits(&it) && checks(it);
                let (it, left) = match computed.flatten() {
                    Some(Ok(it)) if shorter(&it) => (it, Left::Nothing),
                    _ if stayed => (it.clone(), Left::Proofs),
                    _ => (it.clone(), Left::Nothing),
                };
                return Ok((it.confirmed(globals, asked, room)?, left));
            }
            let before = on.len();
            let mut todo = Vec::from_iter(it.opened.iter().flat_map(|d| face_of(globals, *d)));
            todo.retain(|p| all.contains(p));
            while let Some(p) = todo.pop() {
                if let (true, Some(DefBody::Symbol(bound))) =
                    (on.insert(p), globals.def(p).map(|x| x.body))
                {
                    todo.extend(ts.symbols_alone(bound).into_iter().flatten());
                }
            }
            if on.len() == before || round == 8 {
                break;
            }
            last = Some(read(Some(&on), (most, steps.unwrap_or(u64::MAX))));
        }
        // (there is a text with calls, so the computed form is read to the room alone; if it is cut, the text with calls is printed)
        let computed = match first.is_ok() && !whole || steps.is_some() {
            true => {
                let within = (room, steps.unwrap_or(u64::MAX), Cut::Unused);
                normal_form_of(globals, reader, asked, within, None).ok_or_else(unknown)?
            }
            false => read(None, (room, u64::MAX)).0,
        };
        let bytes = computed.as_ref().map_or(room, |it| it.text.len());
        if in_part(&first) && bytes > most && (mattered || computed.is_err()) {
            first = read(Some(&Set::new()), (bytes, u64::MAX)).0;
        }
        let better = match (&first, &computed) {
            (_, Ok(_)) if in_part(&first) => true,
            (Ok(first), Ok(it)) => {
                let reads_back = || fits(&it) && (!fits(&first) || checks(it));
                let within = it.whole.is_some() && it.text.len() <= room;
                within && (it.text.len() < first.text.len() || reads_back())
            }
            _ => first.is_err(),
        };
        let (it, left) = match better {
            true => computed.map(|it| (it, Left::Nothing)).or_else(begun)?,
            false => (first?, Left::ProofsInATextNotChecked),
        };
        Ok((it.confirmed(globals, asked, room)?, left))
    }

    /// An admitted definition's elaborated type, printed like [`Checked::normal_form`], but with the signature's braces: a binder at an implicit
    /// position of the definition's telescope is written `{x : A} →`, so that the reader sees how the definition is called, and the text can
    /// be written as a signature again. A name that no binder can have at the end of the file is primed, and then the print no longer
    /// shows how the definition is called ([`as_a_signature_can_bind_them`]). For the rest it is the term as
    /// handed to the kernel, so an extension type's endpoints show as the β-redexes
    /// `(the … (λi. λ*. u)) ε *` they are elaborated to (reading it back normalized instead would
    /// show the kernel's case splits under every disjunctive hypothesis, which reads worse).
    /// What no text of the file can name is shown unfolded, as in a goal. Any thread may call it: `stack` is the calling thread's budget. `Err` with
    /// `UnknownDefinition` as for [`Checked::normal_form`], with `ResourceLimit` if the type nests
    /// deeper than `stack` can follow (before the error is returned, the refusal passes through the
    /// process's panic hook: see [`antt_text::session::print_def_term`]).
    #[expect(
        clippy::disallowed_methods,
        reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
    )]
    pub fn type_of(&self, name: &str, stack: antt_terms::StackBudget) -> Result<String, Refusal> {
        let (d, def) = (self.lookup_written(name))
            .and_then(|d| Some((d, self.globals.def(d)?)))
            .ok_or_else(|| unknown_definition(name))?;
        let layout = crate::message::antt_syntax::term_in_constructors;
        let reader = (&self.table, &self.table.home);
        // (a type is a graph: one that is too long as a tree is printed if its size lies in what the print leaves out)
        let long = antt_text::session::too_long_as_a_tree(self.globals.terms(), def.ty, "its type");
        let cap = long.as_ref().map(|_| crate::report::SHOWN_CAP);
        let text = signature_printed(&self.globals, stack, reader, (d, def), (cap, layout))
            .map_err(|limit| antt_text::session::not_printed("its type", limit))?;
        match long.filter(|_| text.ends_with(antt_text::print::CUT_MARKER)) {
            Some(refusal) => Err(refusal),
            None => Ok(text),
        }
    }

    /// Whether the definition `name` (found as [`Checked::normal_form`] finds it) was declared under `module _` blocks that have a parameter or a level parameter
    /// between them. [`Checked::type_of`] and [`Checked::normal_form`] print such a definition for the file's top level, where it takes the blocks' parameters;
    /// inside the blocks its bare name already stands at them. A definition that has no row goes by the declaration behind whose name its own stands: one
    /// that antt derived from a data type of the blocks, `T.below`, or a `where` function, `f.@where.w`.
    #[expect(
        clippy::disallowed_methods,
        reason = "read when the check is over, for a note that is shown: nothing that is saved goes by it"
    )]
    pub fn takes_the_parameters_of_blocks(&self, name: &str) -> bool {
        use antt_terms::globals::DataName;
        use antt_text::copy::Referent;
        let Some(d) = self.lookup_written(name) else {
            return false;
        };
        let declared = |whole: &str| {
            let item = match (self.globals.lookup(whole), self.globals.lookup_data(whole)) {
                (Some(d), _) => Referent::Def(d),
                (None, Some(DataName::Sort(sort))) => Referent::Sort(sort),
                (None, Some(DataName::Record(record))) => Referent::Record(record),
                (None, None) => return None,
            };
            self.table.row_of_item(item)
        };
        let whole = self.globals.def(d).map_or("", |def| &*def.name);
        (std::iter::once(whole.len()).chain(whole.rmatch_indices('.').map(|(dot, _)| dot)))
            .find_map(|end| declared(&whole[..end]))
            .and_then(|g| self.table.filled(g))
            .is_some_and(|row| (row.module.blocks.iter()).any(|b| b.1 > 0 || b.2 > 0))
    }
}

/// The declared type of the definition `d`, printed as its signature has it: a binder at an implicit position of its telescope, by its row in
/// `table`, is written `{x : A} →` (`antt_text::copy::Copier::term_of_a_signature`). For a reader of the module `home`, laid out by `layout`. A definition
/// with no row, or none with an implicit position, is printed like any closed term. `Err`: as [`printed_by`]'s.
#[expect(
    clippy::disallowed_methods,
    reason = "the blocks that the definition stands in, read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
fn signature_printed(
    globals: &Globals,
    stack: antt_terms::StackBudget,
    (table, home): (&Table, &Home),
    (d, def): (antt_terms::syntax::DefId, &antt_terms::globals::Def),
    (cap, layout): (Option<usize>, fn(&antt_text::show::Term) -> String),
) -> Result<String, antt_terms::store::ResourceLimitExceeded> {
    let positions = (table.telescopes(globals, |_| ()))(antt_text::copy::Referent::Def(d));
    let of = (declared_type(globals, def), &*def.level_names, positions);
    let blocks = (table.row_of_definition(d).and_then(|g| table.filled(g)))
        .map_or_else(Default::default, |row| row.module.clone());
    type_printed_as_a_signature(globals, stack, (table, home), of, blocks, cap, layout)
}

/// The type of the definition `def` as it was declared: of a sealed constant `c : A [ψ ↦ u]` (spec §4.14) that is `A`.
#[expect(
    clippy::disallowed_fields,
    reason = "whether the constant is sealed, for a text that is shown, by `antt type` or in a hover: nothing that is saved goes by it"
)]
fn declared_type(globals: &Globals, def: &antt_terms::globals::Def) -> antt_terms::syntax::TmId {
    match (&def.body, globals.terms().get(def.ty)) {
        (antt_terms::globals::DefBody::Sealed, antt_terms::syntax::Tm::SubTy(a, _, _)) => a,
        _ => def.ty,
    }
}

/// Which of a declared type's leading binders are implicit positions, if any is (`antt_text::copy::Telescopes`' answer).
type Positions = Option<std::sync::Arc<[antt_text::copy::Position]>>;

/// The telescope `positions` of an item, with the names under which a signature for it can be written where the session prints a text once the check has ended. An
/// implicit position has its declared name, by which a call gives its argument, `f {x = a}`. A signature has one word for that name and for the variable, and no binder
/// can be spelled like a part of the name of an operator in scope ([`names_a_part`]): `{x : A} →` is refused below a later `◌x◌`. Such a name is primed, as a
/// binder's is whose name antt picks, until it is no such part, no other position's name, none of `level_names`, and no label of a record type with no
/// name in `declared`, the item's type: a label cannot give way, and would hide the variable in the fields after it. The type then reads back, and converts with the item's. A call of the item itself still gives the argument by the declared name, which the print then does not show.
/// A name is also primed if it would hide an earlier implicit position's variable that the rest of the type mentions: `{n : ℕ} → (m : P n) → {n' : ℕ} → Q n m n'`.
///
/// What is printed to be read at that signature goes by the same names: `antt nf` writes `λ {x'}. …` for the `{x' : A} → …` of `antt type`.
fn as_a_signature_can_bind_them(
    (table, ts): (&Table, &antt_terms::syntax::Terms),
    copier: &antt_text::copy::Copier<'_>,
    (declared, level_names): (antt_terms::syntax::TmId, &[std::sync::Arc<str>]),
    positions: Positions,
) -> Positions {
    use antt_text::copy::Position::{Explicit, Implicit};
    let (positions, a_part) = (positions?, names_a_part(table));
    let (mut items, mut labels) = <(antt_text::print::Names, antt_text::print::Names)>::default();
    copier.collect_fixed_names_and_labels(declared, &mut items, &mut labels);
    let mut taken: Vec<std::sync::Arc<str>> = (positions.iter())
        .filter_map(|position| match position {
            Implicit { name, .. } => Some(name.name.clone()),
            Explicit => None,
        })
        .chain(level_names.iter().cloned())
        .chain((0..labels.len()).map(|i| labels[i].clone()))
        .collect();
    let (mut bound, mut rest) = (Vec::with_capacity(positions.len()), Some(declared));
    for position in positions.iter() {
        rest = rest.and_then(|t| match ts.get(t) {
            antt_terms::syntax::Tm::Pi(_, _, codomain) => Some(codomain),
            _ => None,
        });
        let hides = |x: &str| {
            (bound.iter().rev().zip(1..)).any(|(earlier, index)| {
                matches!(earlier, Implicit { name, .. } if *name.name == *x)
                    && rest.is_some_and(|rest| antt_text::print::occurs(ts, rest, index))
            })
        };
        bound.push(match position {
            Implicit { name, told_by } if a_part(&name.name) || hides(&name.name) => {
                let mut primed = format!("{}'", name.name);
                while a_part(&primed) || taken.iter().any(|other| **other == *primed) {
                    primed.push('\'');
                }
                taken.push(primed.as_str().into());
                Implicit {
                    name: antt_text::show::ImplicitName {
                        name: primed.into(),
                        instance: name.instance,
                    },
                    told_by: *told_by,
                }
            }
            kept => kept.clone(),
        });
    }
    Some(bound.into())
}

/// [`signature_printed`] for any item: the closed type that the kernel holds for it, its level parameters' names, and its implicit
/// positions. `blocks`: the `module _` blocks that it stands in. `cap`: the bytes at which the text stops, if it is bounded
/// (`antt_text::copy::Copier::with_output_cap`).
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
fn type_printed_as_a_signature(
    globals: &Globals,
    stack: antt_terms::StackBudget,
    (table, home): (&Table, &Home),
    (declared, level_names, positions): (
        antt_terms::syntax::TmId,
        &[std::sync::Arc<str>],
        Positions,
    ),
    blocks: crate::elab::ModulePrefix,
    cap: Option<usize>,
    layout: fn(&antt_text::show::Term) -> String,
) -> Result<String, antt_terms::store::ResourceLimitExceeded> {
    let home = &Home {
        ways: home.ways.clone().at_other_parameters(),
        ..home.clone()
    };
    // (nothing that is saved goes by such a text, so no read is listed)
    let unrecorded = crate::incr::Recorder::default();
    let seen = crate::elab::seen::Seen::new(table, globals, &unrecorded).on_the_stack_of(stack);
    #[expect(
        clippy::disallowed_methods,
        reason = "as above: nothing that is saved goes by such a text"
    )]
    let copier = seen.for_a_declared_type(antt_text::copy::Copier::of(globals, stack), blocks);
    let copier = match cap {
        Some(bytes) => copier.with_output_cap(bytes),
        None => copier,
    };
    let copier = copier
        .writing_names(crate::names::written)
        .at_home(home.clone())
        .showing_implicits(table.implicits_shown)
        .knowing_implicits(table.telescopes(globals, |_| ()))
        .knowing_the_parents(seen.parents_read())
        // (without this an eliminator is written in the kernel's form, `elim W {0} P m w`, which the surface language does not read)
        .knowing_what_a_pattern_reads_as_an_item(means_an_item(globals, table, false))
        .knowing_what_hides_a_library(means_an_item(globals, table, true))
        .knowing_what_hides_the_prelude(another_is_meant(globals, table))
        .knowing_where_own_names_begin(own_names_begin(globals, table))
        .knowing_what_gave_way(Box::new(|d| table.gave_way(globals, d, |_| ())))
        .knowing_the_parts_of_operators(names_a_part(table))
        .knowing_what_is_no_value_before_a_dot(names_a_module(table))
        .marking_what_cannot_be_written(private_elsewhere(globals, table))
        .knowing_what_lies_out_of_reach(out_of_reach(globals, table))
        // (Which record a value is of may be told by a definition's declared type, or through a shorthand: by that a field's implicit arguments
        // are written in braces, `(idF 𝒞).map {X = X} f`. As [`normal_form_of`] does.)
        .reading_definitions(Box::new(|d, part| match part {
            antt_text::copy::Part::DeclaredType => Some(globals.def(d)?.ty),
            antt_text::copy::Part::Body => globals.def(d)?.body.term(),
        }))
        .with_level_names(level_names.to_vec());
    let positions = as_a_signature_can_bind_them(
        (table, globals.terms()),
        &copier,
        (declared, level_names),
        positions,
    );
    antt_terms::store::catch_resource_limit(move || {
        layout(&match positions {
            Some(positions) => copier.term_of_a_signature(positions, declared),
            None => copier.term(&[], declared),
        })
    })
}

/// What hover shows as declared of the item `g` where no text writes its declaration, as in a module that a host built: `name : T`, with
/// the type that the kernel holds for it, printed as a signature has it ([`signature_printed`]). That is a definition's or a field's
/// declared type, a data type's or a record's formation type, a constructor's function type, which begins with its data type's
/// parameters: those stand in braces, since no text writes them after the constructor. For an item declared under `module _`
/// blocks it begins with their parameters. `None` for a row that stands for nothing in the kernel.
///
/// The type is printed within a bound: the display's cap, or under `whole` the lesser of [`crate::report::DATA_CAP`] and the caller's own
/// limit, and no less than the display's cap. (Those are a hover's type's bounds, but for the room
/// that all the types of a file share, of which this spends nothing.) With the text comes the bound that stopped it, if one did. A type that is too deep to print on `stack` reads [`antt_text::session::TOO_DEEP`].
#[expect(
    clippy::disallowed_methods,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub(crate) fn declared_as_admitted(
    globals: &Globals,
    table: &Table,
    g: GlobalId,
    stack: antt_terms::StackBudget,
    whole: Option<crate::report::WholeTypes>,
) -> Option<(String, Option<crate::report::CutBy>)> {
    use crate::report::{CutBy, DATA_CAP, PRINT_CAP};
    use antt_text::copy::{Position, Referent};
    let (cap, by) = match whole {
        None => (PRINT_CAP, CutBy::Display),
        // (Keep this arm as it is written.)
        Some(whole) => {
            let cap = (whole.limit.unwrap_or(DATA_CAP)).clamp(PRINT_CAP, DATA_CAP);
            let by = match whole.limit {
                Some(limit) if limit < DATA_CAP => CutBy::Caller,
                _ => CutBy::Type,
            };
            (cap, by)
        }
    };
    let (row, reader) = (table.whether_it_waits_or_not(g), (table, &table.home));
    let positions = |item| (table.telescopes(globals, |_| ()))(item);
    let (ty, level_names, positions) = match row.kernel {
        _ if row.kind == crate::scope::GlobalKind::Bundle => return None,
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
            let def = globals.def(d)?;
            (
                declared_type(globals, def),
                &def.level_names,
                positions(Referent::Def(d)),
            )
        }
        KernelRef::Sort(s) => {
            let d = globals.data(s.data)?;
            let ty = d.sorts.get(s.sort as usize)?.formation_ty;
            (ty, &d.level_names, positions(Referent::Sort(s)))
        }
        KernelRef::Record(r) => {
            let d = globals.record(r)?;
            (
                d.formation_ty,
                &d.level_names,
                positions(Referent::Record(r)),
            )
        }
        KernelRef::Con(c) => {
            let d = globals.data(c.data)?;
            let con = d.cons.get(c.con as usize)?;
            let ty = con.path.as_ref().map_or(con.ctor_ty, |path| path.fn_ty);
            let parameters = (0..d.params.len()).map(|k| Position::Implicit {
                name: (*(globals.terms()).name_str(globals.terms().field(d.params, k).0)).into(),
                told_by: Default::default(),
            });
            let fields = positions(Referent::Con(c));
            let all = parameters.chain(fields.iter().flat_map(|own| own.iter().cloned()));
            (ty, &d.level_names, Some(all.collect()))
        }
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted | KernelRef::Waiting(_) => {
            return None;
        }
    };
    let layout = crate::message::antt_syntax::term;
    let of = (ty, &**level_names, positions);
    let blocks = row.module.clone();
    let ty = type_printed_as_a_signature(globals, stack, reader, of, blocks, Some(cap), layout)
        .unwrap_or_else(|_| antt_text::session::TOO_DEEP.into());
    let (ty, cut) = match ty.strip_suffix(antt_text::print::CUT_MARKER) {
        // (a space stands before the marker)
        Some(beginning) => (beginning.trim_end(), Some(by)),
        None => (&*ty, None),
    };
    Some((format!("{} : {ty}", crate::names::written(&row.name)), cut))
}

/// The whole name of the item `g`, as a place of a print names it ([`crate::print::name_in_a_place`]).
#[expect(
    clippy::disallowed_methods,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub(crate) fn whole_name_of(globals: &Globals, table: &Table, g: GlobalId) -> std::sync::Arc<str> {
    let row = |g: GlobalId| {
        // (a name and a kind: a row that waits for its kernel item has both)
        let row = table.whether_it_waits_or_not(g);
        let whole = match row.kernel {
            KernelRef::Con(c) => {
                (globals.data(c.data)).map(|d| d.cons[c.con as usize].name.to_string())
            }
            KernelRef::Def(_)
            | KernelRef::Sealed(_)
            | KernelRef::Sort(_)
            | KernelRef::Record(_)
            | KernelRef::Field(_)
            | KernelRef::Waiting(_) => Some(crate::incr::stable_name(table, globals, g)),
            KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
        };
        // (what the kernel holds no name for: as it would have named it)
        let whole =
            whole.unwrap_or_else(|| format!("{}{}", row.home.as_deref().unwrap_or(""), row.name));
        use crate::elab::in_its_block;
        crate::print::Row {
            own: (whole.ends_with(&row.name))
                .then(|| (whole.len() - in_its_block(&row.name, row.kind).len()) as u32),
            whole: whole.into(),
            kind: row.kind,
            pattern: row.pattern,
        }
    };
    crate::print::name_in_a_place(&row, g)
}

/// What [`Checked::normal_form`] and [`Checked::type_of`] answer for a name that nothing admitted bears.
fn unknown_definition(name: &str) -> Refusal {
    Refusal::new(
        antt_terms::ErrorKind::UnknownDefinition,
        format!("no admitted definition named `{name}`"),
    )
}

/// `t`, a closed term of `globals`, for a reader of the module `home`, with `levels` for the names of its
/// level parameters, laid out by `layout`. For a caller outside any task: printing recurses as deep as the term and probes
/// `stack`, the calling thread's budget, and its unwind is caught here, as the front doors catch a
/// task's. `Err`: the term nests deeper than `stack` can follow. `longest`: [`antt_text::copy::Copier::for_texts_of_at_most`], if the text is for a display.
fn printed_by(
    globals: &Globals,
    stack: antt_terms::StackBudget,
    reader: Reader<'_>,
    levels: Vec<std::sync::Arc<str>>,
    t: antt_terms::syntax::TmId,
    layout: fn(&antt_text::show::Term) -> String,
    longest: Option<usize>,
) -> Result<String, antt_terms::store::ResourceLimitExceeded> {
    let copier = copier_at(globals, stack, reader).with_level_names(levels);
    let copier = match longest {
        Some(bytes) => copier.for_texts_of_at_most(bytes),
        None => copier,
    };
    antt_terms::store::catch_resource_limit(|| layout(&copier.term(&[], t)))
}

/// [`printed_by`] with each number written out in its constructors, as `antt nf` writes one.
pub(crate) fn printed(
    globals: &Globals,
    stack: antt_terms::StackBudget,
    reader: Reader<'_>,
    levels: Vec<std::sync::Arc<str>>,
    t: antt_terms::syntax::TmId,
) -> Result<String, antt_terms::store::ResourceLimitExceeded> {
    let layout = crate::message::antt_syntax::term_in_constructors;
    printed_by(globals, stack, reader, levels, t, layout, None)
}

/// For whom the session itself prints a term, outside any elaboration.
#[derive(Clone, Copy)]
pub(crate) enum Reader<'a> {
    /// A reader of the module that the table is set for ([`Table::home`]). Which positions of an item are implicit is read off
    /// its row. A line of a check's report is printed while its group is in hand, for the place where the group stands ([`place_of`]), with a recorder that is off.
    Of(
        &'a Table,
        Option<(&'a crate::incr::Recorder, &'a crate::elab::Place)>,
    ),
    /// a reader of this module, where no table is at hand: an implicit argument is printed like any other
    At(&'a Home),
}

impl<'a> Reader<'a> {
    fn home(self) -> &'a Home {
        match self {
            Reader::Of(table, _) => &table.home,
            Reader::At(home) => home,
        }
    }
}

/// A copier for a text that the session itself prints, outside any elaboration.
pub(super) fn copier_at<'g>(
    globals: &'g Globals,
    stack: antt_terms::StackBudget,
    reader: Reader<'g>,
) -> antt_text::copy::Copier<'g> {
    #[expect(
        clippy::disallowed_methods,
        reason = "the session's own maker of copiers, which lists nothing itself. A text that can reach a record is made with Reader::At and Seen::at_place over the group's recorder (normal_forms), and its caller puts each term through Recorder::printed. Every other caller prints a text that reaches no record"
    )]
    let copier = antt_text::copy::Copier::of(globals, stack)
        .writing_names(crate::names::written)
        .at_home(reader.home().clone());
    match reader {
        // (The questions that hold for any text at the group's place: what `open` lines and `module _` blocks around it make of a name. No item is marked as
        // unwritable: these lines exist to show the constants that antt made by their whole names, `where`-bound ones among them.)
        Reader::Of(table, Some((recorder, place))) => {
            let seen = crate::elab::seen::Seen::new(table, globals, recorder);
            let copier =
                seen.inside_the_blocks_at(seen.knowing_the_names_at(copier, place), place, None);
            // (a sibling that a type cites by its twin is written by its name, where the type has all the blocks' parameters)
            seen.folding_twins(copier, place)
        }
        Reader::Of(table, None) => copier
            .at_home(Home {
                ways: table.home.ways.clone().at_other_parameters(),
                ..table.home.clone()
            })
            .knowing_implicits(table.telescopes(globals, |_| ()))
            .knowing_what_a_pattern_reads_as_an_item(means_an_item(globals, table, false))
            .knowing_what_hides_a_library(means_an_item(globals, table, true))
            .knowing_what_hides_the_prelude(another_is_meant(globals, table))
            .knowing_where_own_names_begin(own_names_begin(globals, table))
            .knowing_what_gave_way(Box::new(|d| table.gave_way(globals, d, |_| ())))
            .knowing_the_parts_of_operators(names_a_part(table))
            .knowing_what_is_no_value_before_a_dot(names_a_module(table))
            .marking_what_cannot_be_written(private_elsewhere(globals, table))
            .knowing_what_lies_out_of_reach(out_of_reach(globals, table)),
        Reader::At(_) => copier,
    }
}

/// How an item is written to whose module no path leads from the file, for a text that the session itself prints once the check has ended
/// (`antt_text::copy::Copier::knowing_what_lies_out_of_reach`). It answers as [`crate::elab::seen::Seen::out_of_reach`] does.
#[expect(
    clippy::disallowed_methods,
    reason = "it asks only for a text that reaches no record"
)]
fn out_of_reach<'a>(globals: &'a Globals, table: &'a Table) -> antt_text::copy::OutOfReach<'a> {
    Box::new(|whole| table.out_of_reach(&table.as_asked(globals, whole)))
}

/// [`Table::own_name_begins`], for a text that the session itself prints once the check has ended
/// (`antt_text::copy::Copier::knowing_where_own_names_begin`). Such a text reaches no record, so no look is noted, here and in the four functions below.
fn own_names_begin<'g>(globals: &'g Globals, table: &'g Table) -> antt_text::copy::OwnNames<'g> {
    Box::new(move |item, whole| table.own_name_begins(globals, item, whole, |_| ()))
}

/// [`crate::elab::seen::Seen::private_elsewhere`], for a text that the session itself prints once the check has ended: `antt nf`, `antt type`, a hover.
fn private_elsewhere<'a>(
    globals: &'a Globals,
    table: &'a Table,
) -> antt_text::copy::Unwritable<'a> {
    Box::new(move |item, whole| {
        let own_prefix = &table.home.prefix;
        !own_prefix.is_empty()
            && match item {
                antt_text::copy::Referent::Field(record, k) => {
                    let unrecorded = crate::incr::Recorder::default();
                    let seen = crate::elab::seen::Seen::new(table, globals, &unrecorded);
                    seen.field_is_hidden(record, k as usize)
                }
                _ => {
                    antt_text::names::lifted_out(whole)
                        || table.named_by_a_row_that_is_private_elsewhere(
                            globals,
                            item,
                            whole,
                            |_| (),
                        )
                }
            }
    })
}

/// [`crate::elab::seen::Seen::names_a_part_of_an_operator`], for a text that the session itself prints once the check has ended.
/// It also knows what the module's `open` lines brought, in whatever block
/// ([`Table::an_open_line_brought_the_part`]). It looks at no `where` function: once the check has ended, the table holds none.
#[expect(clippy::disallowed_methods, reason = "the text reaches no record")]
fn names_a_part(table: &Table) -> antt_text::copy::ItemsNamed<'_> {
    Box::new(move |name| {
        crate::elab::PARTS_OF_THE_PRELUDES_OPERATORS.contains(&name)
            || table.header_says(OfTheHeader::APart, name)
            || table.an_open_line_brought_the_part(name)
    })
}

/// [`crate::elab::seen::Seen::is_no_value_before_a_dot`], for a text that the session itself prints once the check has ended.
#[expect(clippy::disallowed_methods, reason = "the text reaches no record")]
pub(crate) fn names_a_module(table: &Table) -> antt_text::copy::ItemsNamed<'_> {
    Box::new(move |name| table.header_says(OfTheHeader::AModule, name))
}

/// Whether a bare name means an item where the session itself prints a text once the check has ended: one of the module's own, one that the header
/// brings, or one of the prelude's. It asks as [`crate::elab::own_item_named`] and [`crate::elab::seen::Seen::header_brings`] do.
///
/// It serves two questions. `hides_a_library` is false: what does a pattern read as an item? The header is then asked as a pattern reads
/// ([`OfTheHeader::InAPattern`]). It is true: what hides a library of that spelling
/// ([`crate::elab::seen::Seen::hides_a_library`])? For the second the header is not asked about the word `Prim`: its list always has that, the
/// prelude's own qualifier, which hides nothing. It is asked whether a line brings an item under that word ([`OfTheHeader::AsAName`]), or a child is so named. And
/// a name that an `open` line brought counts too, and a tactic or a cubical former of the prelude's, as they do in a goal.
#[expect(clippy::disallowed_methods, reason = "the text reaches no record")]
fn means_an_item<'g>(
    globals: &'g Globals,
    table: &'g Table,
    hides_a_library: bool,
) -> antt_text::copy::ItemsNamed<'g> {
    let means = move |name: &str| {
        let own = format!("{}{name}", table.home.prefix);
        let at_home = !table.home.prefix.is_empty();
        let asked = match hides_a_library {
            true if name == PRIM_MODULE_NAME => OfTheHeader::AsAName,
            true => OfTheHeader::Brings,
            false => OfTheHeader::InAPattern,
        };
        (at_home && globals.name_taken(&own))
            || table.header_says(asked, name)
            || (hides_a_library
                && name == PRIM_MODULE_NAME
                && table.header_says(OfTheHeader::AChild, name))
            // (so does what an `open` line brought)
            || (hides_a_library && table.an_open_line_brought(name))
            || (table.home.ways.has_blocks() && table.header_says(OfTheHeader::Declared, name))
            // (the prelude is open everywhere)
            || globals.name_taken(&format!("Prim.{name}"))
            || (hides_a_library && crate::tactic::is_the_preludes(name))
    };
    Box::new(means)
}

/// [`crate::elab::seen::Seen::another_is_meant`], for a text that the session itself prints once the check has ended, for the file's top level. A name that an
/// `open` line brought counts too, as it does in a goal.
#[expect(clippy::disallowed_methods, reason = "the text reaches no record")]
fn another_is_meant<'g>(globals: &'g Globals, table: &'g Table) -> antt_text::copy::ItemsNamed<'g> {
    let (unrecorded, no_blocks) = (crate::incr::Recorder::default(), Default::default());
    Box::new(move |name| {
        table.an_open_line_brought(name)
            || crate::elab::seen::Seen::new(table, globals, &unrecorded)
                .another_is_meant(&no_blocks, name)
    })
}

/// [`printed_by`] for a line of a check's report, with a number in digits as a message shows it. A term too deep for `stack` costs that line alone,
/// which reads [`antt_text::session::TOO_DEEP`].
pub(super) fn printed_line(
    globals: &Globals,
    stack: antt_terms::StackBudget,
    reader: Reader<'_>,
    levels: Vec<std::sync::Arc<str>>,
    t: antt_terms::syntax::TmId,
) -> String {
    let layout = crate::message::antt_syntax::term;
    let longest = Some(crate::report::GOAL_CAP);
    printed_by(globals, stack, reader, levels, t, layout, longest)
        .unwrap_or_else(|_| antt_text::session::TOO_DEEP.into())
}

/// The symbols under which `d` unfolds; none if it is no sealed constant.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
fn face_of(globals: &Globals, d: antt_terms::syntax::DefId) -> Vec<antt_terms::syntax::DefId> {
    let sealed = (globals.def(d)).filter(|x| x.body == antt_terms::globals::DefBody::Sealed);
    match sealed.map(|x| globals.terms().get(x.ty)) {
        Some(antt_terms::syntax::Tm::SubTy(_, psi, _)) => {
            globals.terms().symbols_alone(psi).unwrap_or_default()
        }
        _ => Vec::new(),
    }
}

/// The proposition symbols under which everything that the terms `todo` can come to unfolds: those in the face of each sealed constant
/// that they mention, or that is mentioned by the body of a definition, or by the term of a sealed constant, that is reached so.
/// But an enabled native extension's operations are not opened, nor is a definition whose `unfolding` line reaches one: the
/// extension computes them, and their clauses, which would take one step for each unit of a number, are never run.
/// So a symbol in the face of such an operation is left out, and so is every symbol that entails one.
/// With `only`, just the symbols in the faces of the sealed constants that it allows.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub(super) fn symbols_reached(
    globals: &Globals,
    mut todo: Vec<antt_terms::syntax::TmId>,
    only: Option<&dyn Fn(antt_terms::syntax::DefId) -> bool>,
) -> Vec<antt_terms::syntax::DefId> {
    use antt_terms::globals::DefBody;
    use antt_terms::syntax::{DefId, Tm};
    let ts = globals.terms();
    let natives = globals.natives();
    let native: Vec<DefId> = (natives.iter().filter_map(|(_, ext)| ext.scalar()))
        .flat_map(|scalar| scalar.ops().iter().filter_map(|op| globals.lookup(op)))
        .collect();
    let of_an_operation = Vec::from_iter(native.iter().flat_map(|d| face_of(globals, *d)));
    // whether `p` is one of those, or entails one. (By a work list: bounds lead to bounds as far as definitions unfold one
    // another)
    let opens = |p: DefId| -> bool {
        let (mut met, mut todo) = (crate::hash::Set::new(), vec![p]);
        while let Some(q) = todo.pop() {
            if of_an_operation.contains(&q) {
                return true;
            }
            if let (true, Some(DefBody::Symbol(bound))) =
                (met.insert(q), globals.def(q).map(|x| x.body))
            {
                todo.extend(ts.symbols_alone(bound).into_iter().flatten());
            }
        }
        false
    };
    let (mut seen, mut defs) = (crate::hash::Set::new(), crate::hash::Set::new());
    let mut all = Vec::new();
    while let Some(t) = todo.pop() {
        match ts.get(t) {
            Tm::CofSym(p) if only.is_some() || opens(p) => {}
            Tm::CofSym(p) => all.push(p),
            Tm::Def(d, _) if native.contains(&d) => {}
            Tm::Def(d, _) if defs.insert(d) => match globals.def(d).map(|x| (x.body, x.ty)) {
                Some((DefBody::Sealed, ty)) => {
                    if only.is_some_and(|allows| allows(d)) {
                        all.extend(face_of(globals, d).into_iter().filter(|p| !opens(*p)));
                    }
                    todo.push(ty);
                }
                Some((body, _)) => todo.extend(body.term()),
                None => {}
            },
            _ => {}
        }
        todo.extend(ts.children(t).into_iter().filter(|&k| seen.insert(k)));
    }
    let mut once = crate::hash::Set::new();
    all.retain(|p| once.insert(*p));
    all
}

/// What `antt nf` evaluates for the definition `d`: a term, its type, and the symbols to evaluate it under
/// ([`symbols_reached`]). For a sealed constant the term is a reference to it at its own level parameters, and
/// the type is the base of its subtype. `None`: `d` is no definition, or was admitted without a body.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub(crate) fn looked_at(
    globals: &Globals,
    d: antt_terms::syntax::DefId,
) -> Option<(
    antt_terms::syntax::TmId,
    antt_terms::syntax::TmId,
    Vec<antt_terms::syntax::DefId>,
)> {
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::syntax::Tm;
    let (def, ts) = (globals.def(d)?, globals.terms());
    let (t, ty) = match (def.body, ts.get(def.ty)) {
        (antt_terms::globals::DefBody::Sealed, Tm::SubTy(base, ..)) => {
            let ls: Vec<_> = (0..def.level_names.len() as u32)
                .map(|a| ts.level(Level::param(LevelParam(a), 0)))
                .collect();
            (ts.add(Tm::Def(d, ts.level_args(&ls))), base)
        }
        (body, _) => (body.term()?, def.ty),
    };
    Some((t, ty, symbols_reached(globals, vec![t], None)))
}

/// The β-normal form of the admitted definition `d`, EVERYTHING unfolded, printed by the plain printer with names as the
/// session writes them. It is read under every proposition symbol that it can reach ([`symbols_reached`]): an abstract
/// definition computes here, whoever may unfold it in a proof. This answers what a definition computes to, and judges nothing.
/// It is printed to be read as a body at the definition's own signature, as `antt type` prints that: with [`Reader::Of`], a λ at an
/// implicit position of the definition's telescope is written `{x}` (`antt_text::copy::Copier::term_read_by_a_signature`).
/// `most`: how many values are read. If that was not all, `cut` says what is printed. `steps`: a step limit below the session's.
/// With `proofs`, the calls that it lets stay are left folded.
/// `None` if `d` is no definition of `globals`, `Err(ResourceLimit)` when normalizing
/// or printing it outgrows the task. Runs the evaluator: call on the kernel's large stack.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub(crate) fn normal_form_of(
    globals: &Globals,
    reader: Reader<'_>,
    d: antt_terms::syntax::DefId,
    (most, steps, cut): (usize, u64, Cut),
    proofs: Option<&Proofs<'_>>,
) -> Option<Result<Normal, Refusal>> {
    let def = globals.def(d)?;
    let names = def.level_names.to_vec();
    let failed = |e| {
        let (stack, why) = (globals.limits().stack, Refusal::of_words(e));
        antt_text::session::not_computed("its normal form", stack, why)
    };
    // (a body that it reaches may have been left out)
    let looked = match antt_terms::store::catch_resource_limit(|| looked_at(globals, d)) {
        Ok(looked) => looked,
        Err(met) => return Some(Err(failed(antt_terms::globals::limit_error(met)))),
    };
    // a definition admitted without a body (it had holes: `--allow-holes`) is its own normal form
    let Some((body, ty, symbols)) = looked else {
        let written = reader.home().written(&def.name);
        let text = crate::names::shown(written).into_owned();
        return Some(Ok(Normal {
            text,
            ..Default::default()
        }));
    };
    let limits = globals.limits();
    let limits = limits.with_max_steps(limits.max_steps.min(steps));
    let body_of = |read: &antt_terms::trace::Read| match (read.kind, read.item()) {
        (antt_terms::trace::ReadKind::Body, antt_terms::globals::ItemRef::Def(d)) => Some(d),
        _ => None,
    };
    let compute = || {
        let read = |as_data| {
            crate::values::over_the_items(globals, limits, |r| {
                let read = r.normal_form(&symbols, (body, ty), most as u64, (proofs, as_data))?;
                let opened = r.reads().reads.iter().filter_map(body_of).collect();
                Some((read, opened, r.m.cost().0))
            })
        };
        // (what met a limit as data may have been a proof that an argument holds)
        let read = match read(true) {
            Ok(None) => read(false),
            Err(met) if proofs.is_some() => read(false).map_err(|next| match next.resource {
                antt_terms::store::Resource::Body => next,
                _ => met,
            }),
            it => it,
        };
        (read.map(|it| it.expect("an answer"))).map_err(antt_terms::globals::limit_error)
    };
    let ((nf, all), opened, steps) = match compute() {
        Ok(nf) => nf,
        Err(e) => return Some(Err(failed(e))),
    };
    // (the task above opened with the session's budget, which the store checks is this thread's:
    // `StackBudget::check_thread`)
    let copier = copier_at(globals, globals.limits().stack, reader)
        .with_level_names(names)
        // (a record may be told by a definition's declared type, or through a shorthand, `LargeCategory C = Category C`)
        .reading_definitions(Box::new(|d, part| match part {
            antt_text::copy::Part::DeclaredType => Some(globals.def(d)?.ty),
            antt_text::copy::Part::Body => globals.def(d)?.body.term(),
        }))
        .seeing_through_seals(behind_seals(globals));
    let copier = match (all, cut) {
        (true, _) => copier,
        (_, Cut::Measured) => copier.with_output_cap(most),
        (_, Cut::Begun) => copier.with_output_cap(most.saturating_mul(64)),
        (_, Cut::Unused) => {
            let under = Some((ty, symbols));
            return Some(Ok(Normal {
                under,
                ..Normal::default()
            }));
        }
    };
    let copied = move || match reader {
        Reader::Of(table, _) => {
            let positions = (table.telescopes(globals, |_| ()))(antt_text::copy::Referent::Def(d));
            let of = (ty, &*def.level_names);
            let positions =
                as_a_signature_can_bind_them((table, globals.terms()), &copier, of, positions);
            // (with no implicit position of its own it may still hold a record literal whose fields have some)
            copier.term_read_by_a_signature(positions.unwrap_or_else(|| [].into()), ty, nf)
        }
        Reader::At(_) => copier.term(&[], nf),
    };
    Some(
        antt_terms::store::catch_resource_limit(|| {
            let it = match cut {
                Cut::Begun => copied().as_a_beginning(),
                _ => copied(),
            };
            crate::message::antt_syntax::term_in_constructors(&it)
        })
        .map(|text| Normal {
            text,
            whole: all.then_some(nf),
            under: Some((ty, symbols)),
            opened,
            steps,
        })
        .map_err(|limit| antt_text::session::not_printed("its normal form", limit)),
    )
}

/// For `antt_text::Session::normal_form`: the β-normal form of a core text's definition that has a body, with the kernel's yes. No symbol is assumed.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub fn normal_form_of_a_core_definition(
    globals: &Globals,
    d: antt_terms::syntax::DefId,
) -> Result<antt_terms::syntax::TmId, Refusal> {
    crate::values::has_a_kernel(globals)?;
    let (def, limits) = (globals.def(d).expect("it is held"), globals.limits());
    let of = (def.body.term().expect("it has a body"), def.ty);
    let read = crate::values::over_the_items(globals, limits, |r| {
        r.normal_form(&[], of, u64::MAX, (None, false))
    });
    let read = read.map_err(|met| {
        let why = Refusal::of_words(antt_terms::globals::limit_error(met));
        antt_text::session::not_computed("its normal form", limits.stack, why)
    });
    let nf = read?.expect("an answer").0;
    confirmed_under(globals, d, (def.ty, &[]), nf, "its normal form").map(|()| nf)
}

/// For a print in which everything is unfolded: an abstract definition equals the `u` of its `A [ψ ↦ u]`.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "for an answer that is shown: nothing that is saved goes by it"
)]
pub(super) fn behind_seals(globals: &Globals) -> antt_text::copy::BehindSeals<'_> {
    use antt_terms::{globals::DefBody::Sealed, syntax::Tm::SubTy};
    Box::new(|d| {
        let def = globals.def(d)?;
        match (def.body, globals.terms().get(def.ty)) {
            (Sealed, SubTy(_, _, u)) => Some(u),
            _ => None,
        }
    })
}

/// What [`Checked::normal_form_keeping_proofs`] has not computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Left {
    Nothing,
    Proofs,
    /// proofs, in a text that the kernel has not accepted under what the file can unfold
    ProofsInATextNotChecked,
    /// everything after a beginning, since reading all has met a limit
    AtALimit {
        proofs: bool,
    },
}

/// What is printed of a reading that was cut.
#[derive(Clone, Copy)]
pub(crate) enum Cut {
    /// a text that is cut after as many bytes as values were read. It ends at the first part that was not copied, so it can be short though what was read is long
    Measured,
    /// all that was read, within a bound on what long literals can take
    Begun,
    /// nothing: the caller takes a whole reading alone
    Unused,
}

/// A normal form's text and, if it was read to its end, its term.
#[derive(Default, Clone)]
pub(crate) struct Normal {
    pub text: String,
    whole: Option<antt_terms::syntax::TmId>,
    /// the type and the symbols under which it was computed; none of a definition with no body
    under: Option<(antt_terms::syntax::TmId, Vec<antt_terms::syntax::DefId>)>,
    /// the definitions that were unfolded for it, and the steps that it took
    opened: Vec<antt_terms::syntax::DefId>,
    steps: u64,
}

impl Normal {
    /// The text. If it is within `most` bytes, only with the kernel's yes.
    fn confirmed(
        self,
        globals: &Globals,
        d: antt_terms::syntax::DefId,
        most: usize,
    ) -> Result<String, Refusal> {
        match (self.whole, &self.under) {
            (_, None) => Ok(self.text),
            _ if self.text.len() > most => Ok(self.text),
            (Some(nf), Some((ty, symbols))) => {
                confirmed_under(globals, d, (*ty, symbols), nf, "its normal form")?;
                Ok(self.text)
            }
            (None, _) => {
                let why = "the kernel has not judged its normal form, of which a part was left out: please report this with the file";
                let kind = antt_terms::ErrorKind::NotYetSupported;
                Err(Refusal::new(kind, why.to_string()))
            }
        }
    }
}

/// The kernel's yes to `d ≡ it`, at the type and under the symbols of [`looked_at`]. `what`: "its value". `Err` with `Internal` if the two differ,
/// with `ResourceLimit`, or with the kind of the kernel's refusal if `it` does not have the type.
pub(crate) fn confirmed(
    globals: &Globals,
    d: antt_terms::syntax::DefId,
    it: antt_terms::syntax::TmId,
    what: &str,
) -> Result<(), Refusal> {
    let under = looked_at(globals, d).expect("it has a body");
    confirmed_under(globals, d, (under.1, &under.2), it, what)
}

/// The kernel's yes to `d ≡ it : ty` under the symbols φ, as `λ [φ]. d ≡ λ [φ]. it : [φ] → ty`.
#[expect(
    clippy::disallowed_methods,
    reason = "asked when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
fn confirmed_under(
    globals: &Globals,
    d: antt_terms::syntax::DefId,
    (ty, symbols): (antt_terms::syntax::TmId, &[antt_terms::syntax::DefId]),
    it: antt_terms::syntax::TmId,
    what: &str,
) -> Result<(), Refusal> {
    use antt_terms::level::{Level, LevelParam};
    use antt_terms::{ErrorKind, globals::Statement::Equal, syntax::Tm};
    let (def, ts) = (globals.def(d).expect("it is held"), globals.terms());
    let levels = Vec::from_iter(def.level_names.iter().map(|it| &**it));
    let said = antt_terms::store::catch_resource_limit(|| {
        let own = (0..levels.len() as u32).map(|k| ts.level(Level::param(LevelParam(k), 0)));
        let itself = ts.add(Tm::Def(d, ts.level_args(&Vec::from_iter(own))));
        // (by halves, since they can be many)
        let mut all = Vec::from_iter(symbols.iter().map(|&p| ts.add(Tm::CofSym(p))));
        while all.len() > 1 {
            let both = |it: &[_]| it[1..].iter().fold(it[0], |a, &b| ts.add(Tm::CofAnd(a, b)));
            all = all.chunks(2).map(both).collect();
        }
        let [ty, a, b] = match all[..] {
            [phi] => [
                Tm::Pi(ts.name("_"), ts.add(Tm::PrfType(phi)), ty),
                Tm::LamP(phi, itself),
                Tm::LamP(phi, it),
            ]
            .map(|it| ts.add(it)),
            _ => [ty, itself, it],
        };
        globals.holds(&[d], &levels, Equal { ty, a, b })
    });
    let bug = || {
        let message = format!(
            "the kernel does not confirm {what}. That is a bug in antt: please report it with the file"
        );
        Err(Refusal::new(ErrorKind::Internal, message))
    };
    match said.map_err(antt_terms::globals::limit_error).flatten() {
        Ok(true) => Ok(()),
        Ok(false) => bug(),
        Err(e) if e.kind == ErrorKind::Internal => bug(),
        Err(e) if e.kind == ErrorKind::ResourceLimit => {
            let mut met = Refusal::of_words(e);
            let why = met.message.replace("checking this", "checking it");
            met.message = format!("the kernel could not confirm {what}: {why}");
            Err(met)
        }
        Err(e) => {
            let message = format!(
                "the kernel has not judged {what}, which it cannot type as it is written ({:?}): please report this with the file",
                e.kind
            );
            Err(Refusal::new(e.kind, message))
        }
    }
}

/// What `read` gives with room for `most` values, if that is all or its text is over `most` bytes; else what it gives with room for all.
fn up_to(most: usize, read: impl Fn(usize) -> Result<Normal, Refusal>) -> Result<Normal, Refusal> {
    let it = read(most)?;
    match it.whole.is_some() || it.text.len() > most {
        true => Ok(it),
        false => read(usize::MAX),
    }
}

#[cfg(test)]
mod all_caught_tests {
    use super::*;
    use crate::report::{Caught, CaughtDuring};

    /// Where a check started over, the first attempt's lists count, and come first.
    #[test]
    fn the_first_attempts_lists_count_where_a_check_started_over() {
        let caught = |declaration: &str| Caught {
            declaration: declaration.to_string(),
            during: CaughtDuring::ItsOwnRun,
            what: "kernel invariant violated".to_string(),
        };
        let module = |name: &str, caught: Vec<Caught>| ModuleReport {
            caught,
            ..ModuleReport::new(name.to_string())
        };
        let mut checked = LibraryChecked::of_nothing(antt_terms::StackBudget::UNLIMITED)
            .unwrap_or_else(|_| panic!("a session for nothing"));
        checked.modules = vec![module("L.A", Vec::new()), module("L.B", vec![caught("g")])];
        let all = |c: &LibraryChecked| -> Vec<(String, String)> {
            (c.all_caught().into_iter())
                .map(|(module, x)| (module.to_string(), x.declaration.clone()))
                .collect()
        };
        let of = |m: &str, d: &str| (m.to_string(), d.to_string());
        assert_eq!(all(&checked), [of("L.B", "g")]);
        checked.first_attempt = Some(Box::new(FirstAttempt {
            modules: vec![module("L.A", vec![caught("f")])],
            trust: Default::default(),
            module: "L.C".to_string(),
            why: crate::artifact::Refused::NothingAdmitted(String::new()),
            came_upon: None,
        }));
        assert_eq!(all(&checked), [of("L.A", "f"), of("L.B", "g")]);
    }
}
