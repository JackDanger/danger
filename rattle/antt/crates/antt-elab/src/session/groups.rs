// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group's admission, its units, and probes.

use super::*;

impl Elaborating {
    /// A line on stderr under `ANTT_CACHE_DEBUG` about the record cache (why a group was not
    /// reused, why no record was made); nothing otherwise.
    pub(super) fn cache_note(&self, args: std::fmt::Arguments<'_>) {
        if std::env::var_os("ANTT_CACHE_DEBUG").is_some() {
            crate::report::say(format_args!(
                "antt: cache: {}: {}",
                self.kernel_prefix.trim_end_matches('.'),
                args
            ));
        }
    }

    /// INSTALL a group's record in place of elaborating it (crate::incr::reuse; the caller has
    /// found the record under the group's key and checked that every read holds): its kernel
    /// items through the kernel's front door, its table rows, its reports at the group's new place.
    /// The items are admitted on
    /// trust exactly as an imported module's are, the pack's digest and the record's every read
    /// having held. Its first rows fill `declared`, the cells of the names the group declared as its
    /// admission began. Returns what [`Admit::admit`] returns: the (token, global) pairs the scope
    /// checker binds. On `Err` the tables hold of the group what they held before, its declared
    /// names with their cells empty, all of them in `declared` again, except that the kernel may hold
    /// the record's items after a later step failed: the caller has it withdraw them, and
    /// elaborates the group instead.
    pub(super) fn install(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        record: &crate::records::Record,
        extent: &crate::incr::key::Extent,
        declared: &Declared,
    ) -> Result<Vec<(TokIx, GlobalId)>, crate::incr::reuse::Declined> {
        use crate::incr::reuse::Declined;
        // (the record of a function that is cut off holds, in place of a report, the fields that were found, each row by its name, or `null`)
        if declared.ahead {
            type Field = (Option<String>, Vec<String>, serde_json::Value);
            let names: Option<Vec<Field>> = (serde_json::from_value(record.report.0.clone()))
                .map_err(|why| Declined(format!("its fields: {why}")))?;
            let row = |(name, labels, fixity): (Option<String>, _, _)| {
                let row = match name.map(|name| self.row_index.get(&name)) {
                    Some(None) => return Err(Declined("one of its fields has no row".into())),
                    row => row.flatten(),
                };
                let fixity = crate::artifact::fixity_of_json(&fixity).map_err(Declined)?;
                Ok(crate::scope::FieldOpened {
                    row,
                    labels,
                    fixity,
                })
            };
            let rows = names.map(|names| names.into_iter().map(row).collect());
            self.fields_opened = rows.transpose()?;
            self.was_installed(record);
            return Ok(Vec::new());
        }
        let started = std::time::Instant::now();
        let (module, origin) = (self.kernel_prefix.clone(), extent.origin());
        // 0. the reports (decoded before anything enters a table: a record this build cannot
        //    read is refused whole)
        let refused = (record.report.0.is_object())
            .then(|| begins_at(tk, extent))
            .and_then(|at| crate::incr::reuse::decode_refused(&record.report, origin, at));
        let mut reports = (refused)
            .unwrap_or_else(|| crate::incr::reuse::decode_reports(&record.report, origin, tk))
            .map_err(Declined)?;
        // (a refusal that a run without `--allow-holes` kept, of a definition that stands by its signature here)
        let unadmitted = (reports.iter()).any(|r| r.status == Status::Rejected && !r.assumed);
        if unadmitted && self.refused_bodies_stand() {
            let why = "it keeps a refusal, and this check takes the definition by its signature";
            return Err(Declined(why.into()));
        }
        // (and the declaration sites its rows carry, which step 3 enters into the tables)
        (record.rows.sites_fit(origin, &|at| tk.is_a_place(at)))
            .map_err(|why| Declined(format!("its rows: {why}")))?;
        // (each position and site also lies in the group's own text, as the writer's do: code that
        // finds a declaration by position would take one in another group's text for that group's)
        let own = |at: Span| extent.holds(at);
        if !(reports.iter().flat_map(crate::incr::reuse::positions)).all(own)
            || record.rows.sites_fit(origin, &own).is_err()
        {
            return Err(Declined(format!(
                "a position in the record's report, or a declaration site in its rows, lies outside the group's own text (bytes {} to {}) and tickets: antt writes no such record",
                extent.bytes.0, extent.bytes.1
            )));
        }
        // (and that its first rows are those of the names declared ahead, in that order)
        let ahead: Vec<GlobalId> = declared.names().into_iter().map(|(_, g)| g).collect();
        (record.rows)
            .fit_declared(scope, self.file, origin, &ahead, self.table.len())
            .map_err(|why| Declined(format!("its rows: {why}")))?;
        // (and that each stands for an item that the record brings)
        if let Some(held) = record.rows.of_a_held_item(&self.globals) {
            return Err(Declined(format!(
                "its rows: one describes `{}`, which is already admitted and so is not this group's: antt did not write this record for this group, or the group was submitted twice",
                crate::names::shown(&held)
            )));
        }
        // (and a report, if the group declares anything: `antt check DIR`'s text says what was
        // installed by counting these)
        let declares = crate::incr::key::declared_tokens(tk, group);
        if let (true, Some((name, _))) = (reports.is_empty(), declares.first()) {
            return Err(Declined(format!(
                "it has no report, though the group declares `{name}`",
                name = crate::names::shown(&name)
            )));
        }
        // (and a row for every name the group declares, so that no declaration is reported
        // admitted with nothing behind its name)
        let mut rows = record.rows.names();
        for (name, _) in declares {
            match rows.iter().position(|r| *r == name) {
                Some(i) => {
                    rows.swap_remove(i);
                }
                None => {
                    return Err(Declined(format!(
                        "it has no row for `{name}`, which the group declares",
                        name = crate::names::shown(&name)
                    )));
                }
            }
        }
        let module = module.trim_end_matches('.').to_string();
        #[cfg(test)]
        let faulted = self.cx().faulted(FaultAt::Install, &group_name(tk, group));
        // 1. the kernel items: admitted as recorded, on trust (antt-text's loader, lent the
        //    session's own Globals), as a loaded module's are
        // (a record's items are this module's own)
        let prefix = format!("{module}.");
        // (no assumption comes in unreported; and without `--allow-holes` none but an axiom)
        if !self.allow_holes
            && let Some(r) = (reports.iter()).find(|r| r.assumed && r.status != Status::Axiom)
        {
            return Err(Declined(format!(
                "it reports `{}` as standing in by its signature, which only a check that allows holes takes",
                crate::names::shown(&r.name)
            )));
        }
        // (its axioms, and under the flag what stands in with holes)
        let holed: Option<Vec<String>> = (self.allow_holes || reports.iter().any(|r| r.assumed))
            .then(|| {
                (reports.iter().filter(|r| r.assumed))
                    .map(|r| r.name.clone())
                    .collect()
            });
        // (its definitions are numbered on from those that the module has so far, as where the group is elaborated)
        let numbering = self.table.number_the_next(&mut self.globals);
        let mut session = antt_text::Session::on_globals(&mut self.globals)
            .taking_bodyless(crate::artifact::bodyless(&prefix, holed.as_deref()));
        if let Some(numbering) = numbering {
            session = session.numbering(numbering);
        }
        let kernel_started = std::time::Instant::now();
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            #[cfg(test)]
            assert!(!faulted, "kernel invariant violated: (a test's fault)");
            crate::artifact::take_on_trust(&mut session, &record.items.0, &module, &mut self.table)
        }));
        let kernel_micros = kernel_started.elapsed().as_micros() as u64;
        // the signatures of the data declarations just prepared (ids are dense from the count
        // before; the session answers None past the last)
        let data_sigs: Vec<_> = (session.items().iter())
            .filter_map(|it| match it {
                antt_text::Item::Data(d) => Some((*d, session.data_sig(*d)?.clone())),
                _ => None,
            })
            .collect();
        match outcome {
            Ok(Ok(_)) => {}
            // (nothing of it went in, unless another hand took one of its names: `Session::load_items`. A refusal at a limit can honestly happen to a
            // valid record that a session of another shape takes in: docs/tooling.md, admission order)
            Ok(Err(e)) => {
                return Err(Declined(format!(
                    "its items did not load: {}: {}",
                    e.definition.as_deref().unwrap_or("?"),
                    e.message
                )));
            }
            // what unwinds ends the run. A kernel assertion on a recorded item: the cache directory's
            // pack is deleted first, so that the next check elaborates the module's groups (the
            // whole file, since deleting asks nothing of its contents, where dropping one record
            // means saving the rest). A limit no task can be refused for (a full term arena) says
            // nothing against the record that was being installed when it was reached, so the
            // pack stays.
            Err(unwinding) => {
                if let Some(path) = self.pack.as_ref().map(|pf| pf.path.clone()) {
                    // (the pack in a directory below the cache that lent the record, if one did)
                    let lent_by = (self.pack.as_ref())
                        .filter(|pf| pf.pack.is_lent(&record.key))
                        .and_then(|pf| pf.lent_by.clone());
                    let next = if unwinding.is::<antt_terms::store::ResourceLimitExceeded>() {
                        // (the folder that holds `records`: `Cache::records_path_of`)
                        let root = (path.ancestors())
                            .find(|a| a.file_name().is_some_and(|n| n == "records"))
                            .and_then(std::path::Path::parent)
                            .unwrap_or(&path);
                        let and_below = (lent_by.as_ref())
                            .map_or(String::new(), |lent| format!(", and remove {lent}"));
                        format!(
                            "met a limit of this run, which ends it. The file is left as it is. If a check without the cache passes under the same limits, something in the cache directory is at fault, not necessarily this file: empty {}{and_below}",
                            root.display()
                        )
                    } else if let Some(lent) = &lent_by
                        && let Some(pf) = self.pack.take()
                    {
                        // (A pack below is never written. An empty pack at the module's own place keeps the next check from reading that one.)
                        let here = path.display();
                        match pf.pack.emptied().save(&path) {
                            Ok(_) => format!(
                                "panicked. This check only reads that file, and has left it as it is. An empty record file now stands at {here}, so the next check with this cache directory elaborates the module's declarations. Other checks that read {lent} will meet the same record: remove that file"
                            ),
                            Err(e) => format!(
                                "panicked. This check only reads that file, and has left it as it is. No empty record file could be put at {here} to hide it ({e}), so the next check will meet the same record: remove {lent}, or check without the cache"
                            ),
                        }
                    } else {
                        self.pack = None;
                        let removed = std::fs::remove_file(&path);
                        format!("panicked; {}", removal_words(&path, &removed))
                    };
                    let place = lent_by.unwrap_or_else(|| path.display().to_string());
                    crate::report::say(format_args!(
                        "antt: installing `{}` of module {module} from its record in {place} {next}",
                        crate::names::shown(&group_name(tk, group)),
                    ));
                }
                std::panic::resume_unwind(unwinding)
            }
        }
        #[cfg(test)]
        if self
            .cx()
            .faulted(FaultAt::InstallLimit, &group_name(tk, group))
        {
            return Err(Declined("a test's limit".into()));
        }
        // 2. the rows
        // (`first`: where the index of rows is cut back to when a refused enter has taken its rows out)
        let first = self.table.mark().rows();
        // (the names declared ahead are the record's first rows, in that order: `enter` fills their
        // cells and appends the rest; refused, it hands the cells back empty)
        let (toks, cells): (Vec<TokIx>, Vec<crate::elab::Unfilled>) =
            declared.take_all().into_iter().unzip();
        let entered = match record.rows.enter(
            &self.globals,
            &mut self.table,
            scope,
            self.file,
            &module,
            origin,
            cells,
            &mut self.row_index,
            unadmitted,
        ) {
            Ok(e) => e,
            Err((why, cells)) => {
                assert_eq!(toks.len(), cells.len(), "every cell comes back");
                for (tok, cell) in toks.into_iter().zip(cells) {
                    declared.push(tok, cell);
                }
                self.row_index.truncate(first);
                return Err(Declined(format!(
                    "its items were admitted but its rows did not enter: {why}"
                )));
            }
        };
        // 3. the data declarations' signatures, for this module's own artifact
        #[expect(
            clippy::disallowed_fields,
            reason = "the cache's own code: a write, of the signatures that a record brings"
        )]
        for (d, sig) in data_sigs {
            self.table.data_sigs.insert(d, sig);
        }
        // 4. names ↔ tokens: each entered global that the group DECLARES is bound in the scope
        //    checker at its token; the generated ones need no binding. (Sites need no repair:
        //    the rows carry them relative to the group's first byte and `enter` re-based them,
        //    and the group's text is part of its key, so they are exact.)
        let declared = crate::incr::key::declared_tokens(tk, group);
        let mut used = vec![false; declared.len()];
        let mut pairs: Vec<(TokIx, GlobalId)> = Vec::new();
        let names: Vec<(String, GlobalId)> = entered
            .names(scope)
            .into_iter()
            .map(|(n, g)| (n.to_string(), g))
            .collect();
        for (name, gid) in names {
            if let Some((i, (_, t))) = declared
                .iter()
                .enumerate()
                .find(|(i, (n, _))| !used[*i] && *n == name)
            {
                used[i] = true;
                pairs.push((*t, gid));
            }
        }
        // (names are distinct within a group — the scope checker refuses a repeat — so matching
        // by text is exact; every declared name has its row)
        assert!(
            used.iter().all(|u| *u),
            "an installed group's declared names without rows: {:?}",
            declared
                .iter()
                .zip(&used)
                .filter(|(_, u)| !**u)
                .map(|((n, _), _)| n)
                .collect::<Vec<_>>()
        );
        // 5. the reports, at the group's place now; the install's wall time is charged to the
        //    group's first declaration: loading the items as kernel time, the rest (report decode,
        //    rows, binding) as elaboration time
        if let Some(d) = reports.first_mut() {
            d.counters.kernel_micros = kernel_micros;
            d.counters.elab_micros =
                (started.elapsed().as_micros() as u64).saturating_sub(kernel_micros);
        }
        for r in reports.iter().filter(|r| r.stands_in_refused()) {
            (self.table.refused_bodies_mut()).insert(format!("{prefix}{}", r.name));
        }
        self.decls.extend(reports);
        self.was_installed(record);
        Ok(pairs)
    }

    fn was_installed(&mut self, record: &crate::records::Record) {
        if let Some(pf) = self.pack.as_mut() {
            // (a reuse makes the pack dirty only when a mark was old; `PackFile::to_be_written` has
            // the other reason to write a pack that was only reused)
            pf.dirty |= pf.pack.marks_due();
            pf.stats.installed += 1;
            pf.pack.installed(&record.key);
        }
    }

    /// A UNIT goes into the kernel whole or not at all: what is admitted between this
    /// and [`Self::end_unit`]. A function with its helpers is one, and so is a `mutual` block of
    /// functions. A data or record declaration is several, one after the other
    /// ([`Self::next_unit`]), and its report's errors and `kernel` field say which of them are in: a
    /// data type; the definitions generated from it, all or none; a record with the projection
    /// functions that the kernel took.
    pub(super) fn begin_unit(&mut self) {
        if self.units.is_empty() {
            self.table.what_came_stays(&self.globals);
        }
        // (for what the unit's tasks put into their layers)
        self.table.number_the_next(&mut self.globals);
        self.globals.begin_group();
        let items = self.table.items_so_far(&self.globals);
        let at = (self.table.mark(), self.decls.len(), items);
        self.units.push(at);
    }

    /// The unit stays if `ok` and if each of its reports says that its declaration was admitted, or
    /// stands in by its signature. Otherwise the kernel withdraws what it took of it.
    /// Whether it stayed.
    pub(super) fn end_unit(&mut self, ok: bool) -> bool {
        let &(_, reports, _) = self.units.last().expect("a unit is open");
        let stays = |d: &DeclReport| d.status == Status::Admitted || d.assumed;
        let keep = ok && self.decls[reports..].iter().all(stays);
        self.close_unit(keep);
        keep
    }

    /// [`Self::end_unit`] for a unit of which the caller knows whether it stays.
    pub(super) fn close_unit(&mut self, keep: bool) {
        let (rows, reports, items) = self.units.pop().expect("a unit is open");
        let took = self.table.anything_came_since(&self.globals, items);
        (self.table).end_group(&mut self.globals, keep, self.units.is_empty());
        if !keep && took {
            self.take_back(rows, reports);
        }
    }

    /// Whether each probe `{! e !}` of a declaration fits (spec §4.7). The declaration has been elaborated with its `probes` taken for
    /// holes, but for those that stand where a type is synthesized; `goals` and `unsolved` are that run's. For each probe that left a goal,
    /// `check` runs the declaration once more, with the contents in the place of the probe whose place it is given, and hands back
    /// that run's report: a function or a `mutual` block goes through elaboration, the kernel's door and the kernel's word on what was
    /// stated of it. The probe FITS if and only if that report is no rejection. Where a limit stopped that run, or it rests on what was not admitted, antt could
    /// not tell: the probe gets no record, and a note that says so.
    /// Whatever the kernel took in that run is withdrawn: the run is a unit that does not stay. The goals of holes inside the
    /// contents join `goals`, and the editor's types of what stands inside them join `info`, unless the first run read them; a probe inside those contents
    /// is such a hole, and is not judged. If the contents fit and a tactic in them has left a note, one more run is made for such notes. A probe that ends without a record gets one of `notes` ([`Probes::note_the_unjudged`]). What each run
    /// took is added to `figs`: what a declaration cost is all its runs. `Err`: an internal error of antt's that such a run met. That is
    /// no "does not fit": it is the declaration's, as anywhere else. `refused`: as for [`Probes::note_the_unjudged`]. Then only the probes are judged whose contents gave the type, since
    /// the refusal may be for their holes.
    pub(super) fn judge_the_probes(
        &mut self,
        (probes, refused): (&mut Probes, Option<&str>),
        goals: &mut Vec<Goal>,
        unsolved: &[crate::report::Obligation],
        notes: &mut Vec<Note>,
        info: &mut Vec<Info>,
        figs: &mut Figures,
        mut check: impl FnMut(&mut Self, &mut Probes, Span) -> (DeclReport, Vec<Info>),
    ) -> Result<(), ElabError> {
        // (those of the declaration's own run: a goal that a probe's run brings, below, is of a probe inside that one's contents)
        let left_a_goal = |at: &&Span| goals.iter().any(|g| g.span == **at);
        // (of one whose contents gave the type, that run has reported the goals, types and notes inside them)
        let was_read = |at: &Span| (*at, probes.synthesized.contains(at));
        let asked = probes.at.iter().filter(left_a_goal).map(was_read);
        let asked = Vec::from_iter(asked.filter(|it| it.1 || refused.is_none()));
        let mut run = |this: &mut Self, probes: &mut Probes, at: Span, for_notes: bool| {
            // (the room for types printed whole is the kept run's alone)
            let room = this.cx().whole_types.as_ref().map(|room| room.left());
            this.begin_unit();
            this.judging_a_probe = Some((at, for_notes));
            let (report, types) = check(this, probes, at);
            this.judging_a_probe = None;
            figs.steps.and_those_of(report.steps);
            figs.memory.and_that_of(report.memory);
            figs.pending.counters.and_the_time_of(report.counters);
            this.close_unit(false);
            if let (Some(whole), Some(room)) = (this.cx().whole_types, room) {
                whole.set_left(room);
            }
            let own = |e: &&ElabError| {
                matches!(
                    e.kind,
                    ElabErrorKind::Internal
                        | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::Internal)
                )
            };
            match report.errors.iter().find(own) {
                Some(bug) => Err(bug.clone()),
                None => Ok((report, types)),
            }
        };
        for (at, was_read) in asked {
            let (report, types) = run(self, probes, at, false)?;
            let open_anyway = |o: &crate::report::Obligation| {
                (unsolved.iter()).any(|u| u.span == o.span && u.origin == o.origin)
            };
            let was_refused = refused.is_some();
            let refused = match report.status {
                Status::Rejected | Status::Skipped => report.errors.first(),
                Status::Admitted | Status::Axiom | Status::HasHoles | Status::Unsolved => None,
            };
            let inside =
                |g: &Goal| at.start <= g.span.start && g.span.end <= at.end && g.span != at;
            // (a blank of the contents that goes with a hole outside them: of this run's goals only those inside are kept)
            let waits_outside = (report.goals.iter().filter(|g| !inside(g)))
                .flat_map(|g| &g.decides)
                .find(|o| at.start <= o.span.start && o.span.end <= at.end)
                .filter(|_| refused.is_none());
            // What of this run's text still waits for a hole outside the contents. That the text is not rejected says nothing of it: a face of a path constructor's case is ONE comparison
            // for all the clauses beneath its node (matches §14.4, §16.6 (b)), so a clash of the contents with a neighbor's case can lie behind another clause's hole.
            let mut owed: Vec<crate::report::Waiting> = match refused {
                Some(_) => Vec::new(),
                None => (report.goals.iter().filter(|g| !inside(g)))
                    .flat_map(|g| g.waiting.iter().cloned())
                    .collect(),
            };
            owed.sort_by_key(|w| (w.site.start, w.site.end));
            owed.dedup_by_key(|w| w.site);
            let mut record = crate::report::Probe {
                fits: !report.status.is_rejected(),
                error: refused.map(|e| e.words().into_owned()),
                refusal: refused.map(|e| crate::report::Refusal {
                    kind: e.kind.clone(),
                    span: e.span,
                    related: (e.related.iter())
                        .filter(|it| !matches!(it, crate::elab::error::Related::Guessed { .. }))
                        .cloned()
                        .collect(),
                    expected: e.expected(),
                    actual: e.actual(),
                }),
                // (withheld, not rejected: spec §5.7. What the declaration's own run leaves open too is not the contents' doing)
                unchecked: (report.obligations.iter())
                    .find(|o| !open_anyway(o))
                    .map(|o| {
                        format!(
                            "with the contents in place {}\n{}",
                            crate::report::not_determined_text(o),
                            crate::report::obligation_text(o).trim_end()
                        )
                    })
                    .or_else(|| {
                        waits_outside.map(|o| {
                            // (without its number, which is this run's: the report's other lines go by the declaration's own run)
                            format!(
                                "with the contents in place something waits for a hole outside them: {}",
                                o.origin.describe
                            )
                        })
                    })
                    .or_else(|| {
                        let shown: Vec<String> = (owed.iter().take(crate::report::WAITING_SHOWN))
                            .map(|w| format!("`{}`", w.text))
                            .collect();
                        let more = match owed.len().saturating_sub(shown.len()) {
                            0 => String::new(),
                            n => format!(", and {n} more (antt's JSON report has them all, under `owed`)"),
                        };
                        (!owed.is_empty()).then(|| {
                            format!(
                                "with the contents in place not everything is checked yet: these wait for a hole outside them: {}{more}",
                                shown.join(", ")
                            )
                        })
                    }),
                owed,
            };
            match (report.blame(), refused) {
                // (A run that a limit stopped, or that rests on what was not admitted, finds no fault with the contents. Nor need one that was refused without them too.)
                (blame, Some(e)) if was_refused || matches!(blame, Blame::Run | Blame::Others) => {
                    let head = crate::report::PROBE_NOT_JUDGED_NOTE;
                    // (the plain reading: the note may stay with a declaration that is saved)
                    let said = format!(
                        "{head} antt could not tell whether the term in the hole fits. With it in place: {}",
                        e.plain_words()
                    );
                    notes.push(Note::new(at, NoteKind::ProbeNotJudged, said));
                    // (Under a larger limit the probe may be judged, so the note holds for this limit alone.)
                    if let Some(limit) = e.limit {
                        self.recorder.limit_felt(limit);
                    }
                }
                _ => {
                    // (the refusal speaks of one of the hole's goals, and may be untrue of the others: it is told once)
                    const TOLD: &str =
                        "the term is refused at one of this hole's goals, as told under the first";
                    for g in goals.iter_mut().filter(|g| g.span == at) {
                        g.probe = Some(record.clone());
                        record.error = record.error.map(|_| TOLD.into());
                    }
                    let of_a_call = |n: &&Note| {
                        matches!(n.kind, NoteKind::Tactic | NoteKind::TacticIdleEntry)
                            && at.start <= n.at.start
                            && n.at.end <= at.end
                    };
                    if record.fits && report.noted.iter().any(|n| of_a_call(&n)) {
                        let again = run(self, probes, at, true);
                        if let Err(bug) = &again {
                            let said = format!(
                                "{} the run that looks for more to say of this probe stopped on a fault of antt's own; please report this with the file: {}",
                                crate::report::INTERNAL_NOTE,
                                bug.plain_words()
                            );
                            notes.push(Note::new(at, NoteKind::Internal, said));
                        }
                        let told = match &again {
                            Ok((again, _)) if !again.status.is_rejected() => again,
                            _ => &report,
                        };
                        let told: Vec<&Note> = told.noted.iter().filter(of_a_call).collect();
                        let new = told.iter().filter(|n| !(was_read && notes.contains(n)));
                        notes.append(&mut new.copied().cloned().collect());
                        let mut met = crate::hash::Set::new();
                        for n in told.iter().filter(|n| !report.noted.contains(n)) {
                            if !met.insert((n.at.start, n.at.end)) {
                                let said = "this call is checked once for each case that its clause covers, and each note on it holds for one case: a call here must list what each case needs";
                                notes.push(Note::new(n.at, NoteKind::Tactic, said.to_string()));
                                break;
                            }
                        }
                    }
                }
            }
            if was_read {
                continue;
            }
            // (that run may have stopped at a limit. The declaration's own check has ended, so the goal's sentence speaks of the probe)
            goals.extend(report.goals.into_iter().filter(inside).map(|mut g| {
                if g.met_before_a_stop && g.goal.is_some() {
                    g.normal_note = Some(MET_BEFORE_A_PROBES_STOP.into());
                }
                g
            }));
            let within = |i: &Info| at.start < i.span.start && i.span.end < at.end;
            info.extend(types.into_iter().filter(within));
        }
        probes.note_the_unjudged(refused, goals, notes);
        Ok(())
    }

    /// Inside a group: the innermost unit ends here ([`Self::end_unit`]), and the next begins.
    pub(super) fn next_unit(&mut self, ok: bool) {
        self.end_unit(ok);
        self.begin_unit();
    }

    /// The kernel has withdrawn what it had taken of a unit: a row filled since `rows` whose item went
    /// is unadmitted, and a report since `reports` that says "admitted" is a rejection that points at
    /// the declaration at fault.
    fn take_back(&mut self, rows: crate::elab::RowMark, reports: usize) {
        let home: Option<std::sync::Arc<str>> = Some((&*self.kernel_prefix).into());
        self.table.unadmit_since(rows, &home, &self.globals);
        let stays = |d: &DeclReport| d.status == Status::Admitted || d.assumed;
        let see = match (self.decls[reports..].iter()).find(|d| !stays(d)) {
            Some(fault) => format!(
                "refused with its `mutual` block: see `{}`",
                crate::names::shown(&fault.name)
            ),
            None => "not admitted: the check of the file stopped at its declaration".to_string(),
        };
        for d in self.decls[reports..].iter_mut().filter(|d| stays(d)) {
            (d.status, d.assumed) = (Status::Rejected, false);
            d.note(Note::new(d.span, NoteKind::WithItsBlock, &see));
        }
    }

    /// What outside a group decides its elaboration, serialized for its key: the kernel build,
    /// this session's options that change elaboration or the report, and the module. Not its imports,
    /// but whether its header names a module, since a display looks at more rows then, and the openers of the syntax that it brings, since a display escapes by them, and the names of its outermost named blocks. `prefix`: [`key_prefix`].
    pub(super) fn key_context(&self, prefix: &[u8]) -> Vec<u8> {
        let mut v = prefix.to_vec();
        v.extend_from_slice(
            format!(
                " types={} module={} down={} openers={:?}",
                self.note_types,
                self.kernel_prefix,
                self.table.home.ways.leads_down(),
                self.table.home.openers
            )
            .as_bytes(),
        );
        if self.table.implicits_shown {
            v.extend_from_slice(b" implicits");
        }
        for block in self.table.home.ways.outermost_blocks() {
            v.extend([b" mod ", block.as_bytes()].concat());
        }
        v
    }

    /// [`Self::admit_group_here`], with [`Self::opened_here`] and [`Self::stands_here`] set while it runs, and put back after it.
    pub(super) fn admit_group(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let place = place_of(tk, self.file, group, declared);
        let around = std::mem::replace(&mut self.opened_here, place.opened.clone());
        let stood = std::mem::replace(&mut self.stands_here, place);
        let result = self.admit_group_here(tk, scope, group, declared);
        (self.opened_here, self.stands_here) = (around, stood);
        result
    }

    /// A body that did not scope, under a signature that cannot stand in: the refusal is told as without the flag.
    pub(super) fn tell_a_body_that_did_not_scope(&mut self, tk: Toks<'_>, group: &Scoped) {
        if let ScopedKind::Function { name, clauses, .. } = &group.kind
            && let [only] = &clauses[..]
            && only.where_.is_empty()
            && let crate::ast::Tm::Refused(refusal) = group.ast.get(only.body)
            && self.decls.pop_if(|d| !d.assumed).is_some()
        {
            let refusal = ElabError::from((**refusal).clone());
            let mut figs = Figures::default();
            figs.pending.kind = crate::report::DeclKind::Definition;
            self.reject(&figs, tk, *name, refusal, Vec::new(), Vec::new());
        }
    }

    /// [`Admit::admit`]'s work: elaborate the scoped group, hand it to the kernel, enter its
    /// names, report it.
    fn admit_group_here(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // (a `mutual` block's members declare their own level parameters — one list for the
        // block's one signature, checked below; the wrapper carries only the ambient ones)
        let level_source: &[TokIx] = match &group.kind {
            ScopedKind::Mutual(members) if !members.is_empty() => &members[0].levels,
            _ => &group.levels,
        };
        let level_names: Vec<String> = level_source
            .iter()
            .map(|t| tk.text(*t).to_string())
            .collect();
        let mut entered: Vec<(TokIx, GlobalId)> = Vec::new();
        let file = self.file;
        if let ScopedKind::Mutual(members) = &group.kind {
            debug_assert!(
                members.iter().all(
                    |m| m
                        .modules
                        .iter()
                        .map(|(id, bs, l)| (*id, bs.len(), *l))
                        .eq(members[0]
                            .modules
                            .iter()
                            .map(|(id, bs, l)| (*id, bs.len(), *l)))
                ),
                "the members of a mutual block stand in the same module blocks"
            );
        }
        let module_prefix = self.stands_here.blocks.clone();
        let level_bounds = self.stands_here.level_bounds.clone();
        let entry_of = |tok, kind| entry_of(tk, file, tok, kind);
        // the group's names were DECLARED before this (`declared`: [`Elaborating::begin`],
        // [`declares_ahead`]), and `enter` fills their rows. An unwinding that passes this function
        // leaves the cells empty: as everywhere in the session, the tables' state after one is
        // not vouched for, and every catcher above ends the run or drops the session.
        let home: Option<std::sync::Arc<str>> = Some((&*self.kernel_prefix).into());
        // give a name its row in the elaborator's table. Of a group whose names were declared ahead
        // the rows come in the order of the declarations, which is what gave the ids, and each
        // fills its cell; of the others a name is entered in both tables at once (they stay
        // index-aligned: one push each)
        // (a `ruleset`'s members, put here just before its row is entered)
        let pending_set: std::cell::RefCell<Vec<crate::elab::SetEntry>> = Default::default();
        // (a `mutual` block is one group, and `pub` goes on its members one by one, as in `Scoper::admit_and_declare`)
        let private_members: crate::hash::Set<TokIx> = match &group.kind {
            ScopedKind::Mutual(members) => (members.iter().filter(|m| m.private))
                .flat_map(Scoped::declared_names)
                .collect(),
            _ => Default::default(),
        };
        let promised_row = self.ahead.resumed.as_ref().map(|it| it.row);
        let instances: crate::hash::Set<TokIx> = match &group.kind {
            ScopedKind::Mutual(members) => &members[..],
            _ => std::slice::from_ref(group),
        }
        .iter()
        .filter(|m| m.sealing.instance)
        .flat_map(Scoped::declared_names)
        .collect();
        let mut enter =
            |scope: &mut GlobalTable,
             table: &mut Table,
             tok: TokIx,
             kind: GlobalKind,
             kernel: KernelRef,
             telescope: Vec<Option<ImplicitBinder>>,
             determined: Vec<Option<crate::elab::determined::How>>| {
                let kind = match group.sealing.bundle {
                    true => GlobalKind::Bundle,
                    false => kind,
                };
                let crate::scope::GlobalEntry { name, kind, site } = entry_of(tok, kind);
                let row = Global {
                    name,
                    kind,
                    site,
                    kernel,
                    level_names: level_names.clone(),
                    level_bounds: level_bounds.clone(),
                    telescope: telescope.into(),
                    determined,
                    module: module_prefix.clone(),
                    home: match kernel {
                        KernelRef::Unadmitted | KernelRef::Set => home.clone(),
                        _ => None,
                    },
                    set: pending_set.take().into(),
                    unfoldable: group.sealing.unfoldable,
                    private: group.private || private_members.contains(&tok),
                    axiom: group.sealing.axiom && matches!(kernel, KernelRef::Def(_)),
                    pattern: group.sealing.pattern && kind == GlobalKind::Def,
                    instance: instances.contains(&tok),
                    lends: lent_through(tk, group, tok),
                };
                #[expect(
                    clippy::disallowed_methods,
                    reason = "an assertion over the row that the group itself declared"
                )]
                let g = match declared.next() {
                    None if let Some(g) = promised_row => {
                        #[expect(clippy::disallowed_methods, reason = "the group's own row")]
                        let promised = table.whatever_the_stand(g).kernel;
                        match promised == row.kernel {
                            true => table.keep(g),
                            false => table.break_promise(g, row),
                        }
                        g
                    }
                    Some((declared_tok, unfilled)) => {
                        assert!(
                            declared_tok == tok && scope.get(unfilled.id()).kind == kind,
                            "internal error: the next name its group declared is `{}`, {:?}, and the next row entered is that of `{}`, {:?}; this is a bug in antt, not in the file being checked: please report this",
                            tk.text(declared_tok),
                            scope.get(unfilled.id()).kind,
                            row.name,
                            kind
                        );
                        table.fill(unfilled, row)
                    }
                    None => {
                        assert!(
                            !declared.any(),
                            "internal error: the row of `{}` was entered after every name its group had declared was filled: the group's declaration left it out; this is a bug in antt, not in the file being checked: please report this",
                            row.name
                        );
                        table.enter_row(scope, row)
                    }
                };
                if group.sealing.pattern && kind == GlobalKind::Def {
                    scope.mark_pattern(g);
                }
                if instances.contains(&tok) {
                    scope.mark_instance(g);
                }
                entered.push((tok, g));
                g
            };
        match &group.kind {
            ScopedKind::Function { .. }
                if let ahead::Turn::TakingIn(outcome) = &mut self.ahead.turn =>
            {
                let (outcome, caught) = outcome.take().expect("taken once");
                self.caught.borrow_mut().extend(caught);
                self.help_and_commit(tk, scope, outcome, Some(group), &mut enter);
            }
            // a `ruleset`: nothing for the kernel, and nothing is elaborated; the members are read off the list and kept in the row
            ScopedKind::Ruleset { name, list } => {
                let takes = (group.modules.iter()).any(|it| !it.1.is_empty() || it.2 > 0);
                let blocks = super::admit::blocks_of(self.file, group);
                let marks = [group.sealing.instance, !group.private];
                let list = (*list, marks, takes.then_some(&blocks));
                let members = ruleset_members(&group.ast, &self.table, list);
                let mut figs = Figures::default();
                figs.pending.kind = crate::report::DeclKind::Set;
                let kernel = match &members {
                    Ok(_) => KernelRef::Set,
                    Err(_) => KernelRef::Unadmitted,
                };
                let refused = members.map(|members| pending_set.replace(members)).err();
                enter(
                    scope,
                    &mut self.table,
                    *name,
                    GlobalKind::Set,
                    kernel,
                    Vec::new(),
                    Vec::new(),
                );
                match refused {
                    Some(e) => self.reject(&figs, tk, *name, e, Vec::new(), Vec::new()),
                    None => {
                        let rep = figs.report(
                            tk.text(*name).to_string(),
                            tk.span(*name),
                            Status::Admitted,
                        );
                        self.decls.push(rep.settled());
                    }
                }
            }
            // (a block of fixity lines alone scopes to no member: nothing to admit)
            ScopedKind::Mutual(members) if members.is_empty() => {}
            ScopedKind::Mutual(members) => {
                // the block's data declarations form ONE kernel signature (spec §4.12), a block
                // of definitions one eliminator family (matches §11.9)
                // (each member's module parameters in its own arena)
                let members_params: Vec<Vec<crate::ast::Binder>> = members
                    .iter()
                    .map(|m| flat_module_params(&m.modules))
                    .collect();
                let datas: Vec<(
                    &crate::ast::Ast,
                    &crate::scope::DataDecl,
                    &[crate::ast::Binder],
                )> = members
                    .iter()
                    .zip(members_params.iter())
                    .filter_map(|(m, ps)| match &m.kind {
                        ScopedKind::Data(d) => Some((&m.ast, d, ps.as_slice())),
                        _ => None,
                    })
                    .collect();
                if datas.len() == members.len() {
                    // one level-parameter list for the one signature
                    let first: Vec<String> = members[0]
                        .levels
                        .iter()
                        .map(|t| tk.text(*t).to_string())
                        .collect();
                    if let Some(m) = members.iter().find(|m| {
                        m.levels
                            .iter()
                            .map(|t| tk.text(*t))
                            .ne(first.iter().map(String::as_str))
                            || m.ast.levels_at_least(m.levels.len()) != Ok(level_bounds.clone())
                    }) {
                        let tok = m.declared_names()[0];
                        // (refused before any task: nothing but its kind to report)
                        let mut figs = Figures::default();
                        figs.pending.kind = crate::report::DeclKind::Data;
                        let finding = crate::matter::type_mismatch::Finding::MutualDataDifferInLevelParameters {
                            declared: self.declared_as(tk.text(tok)),
                            levels: m.levels.iter().map(|t| found::level(tk.text(*t))).collect(),
                            first: Box::new(self.declared_as(tk.text(members[0].declared_names()[0]))),
                            first_levels: first.iter().map(|level| found::level(level)).collect(),
                        };
                        self.reject(
                            &figs,
                            tk,
                            tok,
                            ElabError::of(tk.span(tok), finding),
                            Vec::new(),
                            Vec::new(),
                        );
                        // (the block is refused whole: every other declaration of it says so)
                        for (_, d, _) in &datas {
                            if d.name != tok {
                                let mut rep = figs.sibling_report(
                                    tk.text(d.name).to_string(),
                                    tk.span(d.name),
                                    Status::Rejected,
                                );
                                rep.note(Note::new(
                                    tk.span(d.name),
                                    NoteKind::WithItsBlock,
                                    format!(
                                        "refused with its `mutual` block: see `{}`",
                                        crate::names::shown(&tk.text(tok))
                                    ),
                                ));
                                self.decls.push(rep);
                            }
                        }
                        enter_unadmitted(group, scope, &mut self.table, &mut enter);
                    } else {
                        self.elaborate(tk, scope, (group, declared), &mut enter);
                    }
                } else if members
                    .iter()
                    .all(|m| matches!(m.kind, ScopedKind::Function { .. }))
                {
                    // one level-parameter list for the block: its hypotheses are not
                    // level-polymorphic, and one eliminator serves every member
                    let first: Vec<String> = members[0]
                        .levels
                        .iter()
                        .map(|t| tk.text(*t).to_string())
                        .collect();
                    if let Some(m) = members.iter().find(|m| {
                        m.levels
                            .iter()
                            .map(|t| tk.text(*t))
                            .ne(first.iter().map(String::as_str))
                            || m.ast.levels_at_least(m.levels.len()) != Ok(level_bounds.clone())
                    }) {
                        let tok = m.declared_names()[0];
                        let figs = Figures::default();
                        let finding = crate::matter::type_mismatch::Finding::MutualFunctionsDifferInLevelParameters {
                            declared: self.declared_as(tk.text(tok)),
                            levels: m.levels.iter().map(|t| found::level(tk.text(*t))).collect(),
                            first: Box::new(self.declared_as(tk.text(members[0].declared_names()[0]))),
                            first_levels: first.iter().map(|level| found::level(level)).collect(),
                        };
                        self.reject(
                            &figs,
                            tk,
                            tok,
                            ElabError::of(tk.span(tok), finding),
                            Vec::new(),
                            Vec::new(),
                        );
                        // (the block is refused whole: every other declaration of it says so)
                        for other in members.iter() {
                            let name = other.declared_names()[0];
                            if name != tok {
                                let mut rep = figs.sibling_report(
                                    tk.text(name).to_string(),
                                    tk.span(name),
                                    Status::Rejected,
                                );
                                rep.note(Note::new(
                                    tk.span(name),
                                    NoteKind::WithItsBlock,
                                    format!(
                                        "refused with its `mutual` block: see `{}`",
                                        crate::names::shown(&tk.text(tok))
                                    ),
                                ));
                                self.decls.push(rep);
                            }
                        }
                        enter_unadmitted(group, scope, &mut self.table, &mut enter);
                    } else {
                        self.elaborate(tk, scope, (group, declared), &mut enter);
                    }
                } else {
                    // data declarations and definitions in one block: refused whole — at the first
                    // mention by a data declaration of a block function that leads back to it
                    // (induction-recursion); else at the first such mention; else at the first function
                    let name_of = |m: &Scoped| m.declared_names()[0];
                    let is_data = |m: &Scoped| matches!(m.kind, ScopedKind::Data(_));
                    // every name a member declares (a data declaration's constructors too), with its
                    // member's index
                    let owner: Vec<(TokIx, usize)> = members
                        .iter()
                        .enumerate()
                        .flat_map(|(i, m)| m.declared_names().into_iter().map(move |t| (t, i)))
                        .collect();
                    let all_names: Vec<TokIx> = owner.iter().map(|&(t, _)| t).collect();
                    let member_of = |t: TokIx| {
                        owner
                            .iter()
                            .find(|&&(n, _)| n == t)
                            .expect("a block name")
                            .1
                    };
                    // the mention graph: per member, the members it mentions, each with the first
                    // such mention's span, in source order
                    let edges: Vec<Vec<(usize, Span, TokIx)>> = members
                        .iter()
                        .enumerate()
                        .map(|(i, m)| {
                            let mut raw = Vec::new();
                            group_mentions(m, &all_names, &mut raw);
                            raw.sort_by_key(|(span, _)| span.start);
                            let mut out: Vec<(usize, Span, TokIx)> = Vec::new();
                            for (span, t) in raw {
                                let j = member_of(t);
                                if j != i && !out.iter().any(|&(k, ..)| k == j) {
                                    out.push((j, span, t));
                                }
                            }
                            out
                        })
                        .collect();
                    // the members reachable from `from`, breadth first, each with the member it was
                    // reached from and the name by which that member mentions it
                    let reach = |from: usize| -> Vec<(usize, usize, TokIx)> {
                        let mut seen: Vec<(usize, usize, TokIx)> =
                            vec![(from, from, name_of(&members[from]))];
                        let mut next = 0;
                        while next < seen.len() {
                            let i = seen[next].0;
                            next += 1;
                            for &(j, _, t) in &edges[i] {
                                if !seen.iter().any(|&(k, ..)| k == j) {
                                    seen.push((j, i, t));
                                }
                            }
                        }
                        seen
                    };
                    // data → function mentions in source order
                    let mut from_data: Vec<(usize, Span, usize)> = Vec::new();
                    for (i, m) in members.iter().enumerate() {
                        if is_data(m) {
                            for &(j, span, _) in &edges[i] {
                                if !is_data(&members[j]) {
                                    from_data.push((i, span, j));
                                }
                            }
                        }
                    }
                    from_data.sort_by_key(|(_, span, _)| span.start);
                    // induction-recursion: a function a data declaration mentions that leads, through
                    // the members it mentions, back to that declaration — the first such mention, the
                    // shortest way back, and the name by which its last member mentions the declaration
                    let circle = from_data.iter().find_map(|&(d, span, f)| {
                        let seen = reach(f);
                        let &(_, mut at, closing) = seen.iter().find(|&&(k, ..)| k == d)?;
                        let mut way = Vec::new();
                        while at != f {
                            way.push(at);
                            at = seen.iter().find(|&&(k, ..)| k == at).expect("reached").1;
                        }
                        way.reverse();
                        Some((d, span, f, way, closing))
                    });
                    // (a member of the block as a datum of a message)
                    let member = |i: usize| self.declared_as(tk.text(name_of(&members[i])));
                    let mut figs_data = Figures::default();
                    figs_data.pending.kind = crate::report::DeclKind::Data;
                    let figs_def = Figures::default();
                    let (carrier, error) = match (circle, from_data.first()) {
                        (Some((d, span, f, way, closing)), _) => {
                            let last = way.last().copied().unwrap_or(f);
                            // (the name that closes the circle, when it is not the data type's own:
                            // a constructor of it — which inside the block shadows any other so named)
                            use crate::matter::not_a_signature as nas;
                            let closed_by = (closing != name_of(&members[d])).then(|| {
                                Box::new(nas::ClosedByAConstructor {
                                    named_by: member(last),
                                    constructor: found::constructor(tk.text(closing)),
                                })
                            });
                            let finding = nas::Finding::InductionRecursion {
                                data: Box::new(member(d)),
                                function: Box::new(member(f)),
                                through: way.iter().map(|&i| member(i)).collect(),
                                closed_by,
                            };
                            (d, ElabError::of(span, finding))
                        }
                        (None, Some(&(d, span, _))) => {
                            // no circle through a data declaration: the functions `d` mentions, and
                            // what they use, all go before it
                            let mut fs: Vec<usize> = Vec::new();
                            let mut before: Vec<usize> = Vec::new();
                            for &(d2, _, f) in &from_data {
                                if d2 == d {
                                    if !fs.contains(&f) {
                                        fs.push(f);
                                    }
                                    for (k, ..) in reach(f) {
                                        if !before.contains(&k) {
                                            before.push(k);
                                        }
                                    }
                                }
                            }
                            let finding =
                                crate::matter::scope::Finding::MutualBlockOnlyNeedsSplitting {
                                    data: member(d),
                                    functions: fs.iter().map(|&i| member(i)).collect(),
                                    before: before.iter().map(|&i| member(i)).collect(),
                                };
                            (d, ElabError::of(span, finding))
                        }
                        (None, None) => {
                            let first = members
                                .iter()
                                .position(|m| !is_data(m))
                                .expect("a function member");
                            (
                                first,
                                ElabError::of(
                                    tk.span(name_of(&members[first])),
                                    crate::matter::scope::Finding::MutualBlockOfDataAndDefinitions {
                                        first_function: member(first),
                                    },
                                ),
                            )
                        }
                    };
                    let figs_of = |m: &Scoped| if is_data(m) { &figs_data } else { &figs_def };
                    let tok = name_of(&members[carrier]);
                    self.reject(
                        figs_of(&members[carrier]),
                        tk,
                        tok,
                        error,
                        Vec::new(),
                        Vec::new(),
                    );
                    // (the block is refused whole: every other declaration of it says so)
                    for (i, m) in members.iter().enumerate() {
                        if i != carrier {
                            let name = name_of(m);
                            let mut rep = figs_of(m).sibling_report(
                                tk.text(name).to_string(),
                                tk.span(name),
                                Status::Rejected,
                            );
                            rep.note(Note::new(
                                tk.span(name),
                                NoteKind::WithItsBlock,
                                format!(
                                    "refused with its `mutual` block: see `{}`",
                                    crate::names::shown(&tk.text(tok))
                                ),
                            ));
                            self.decls.push(rep);
                        }
                    }
                    enter_unadmitted(group, scope, &mut self.table, &mut enter);
                }
            }
            _ => self.elaborate(tk, scope, (group, declared), &mut enter),
        }
        Ok(entered)
    }
}

/// How [`Elaborating::admit`] enters one declared name in both tables: (scope table, elaborator
/// table, declaring token, kind, kernel reference, implicit skeleton, how each implicit is
/// determined).
pub(super) type Enter<'a> = dyn FnMut(
        &mut GlobalTable,
        &mut Table,
        TokIx,
        GlobalKind,
        KernelRef,
        Vec<Option<ImplicitBinder>>,
        Vec<Option<crate::elab::determined::How>>,
    ) -> GlobalId
    + 'a;

/// Every mention of a pending sibling declared by one of `toks` below a group's OWN roots — a
/// function's signature, clause bodies and `where` groups; a data declaration's parameters, type
/// and constructor types — with its span (never the enclosing module telescopes' copies).
fn group_mentions(s: &Scoped, toks: &[TokIx], out: &mut Vec<(Span, TokIx)>) {
    // (a worklist: `where` blocks nest as deep as the text likes)
    let mut work = vec![s];
    while let Some(s) = work.pop() {
        match &s.kind {
            ScopedKind::Function { ty, clauses, .. } => {
                let mut roots = vec![*ty];
                roots.extend(clauses.iter().map(|c| c.body));
                out.extend(s.ast.mentions(&roots, toks));
                work.extend(clauses.iter().flat_map(|c| &c.where_).rev());
            }
            ScopedKind::Data(d) => {
                let mut roots: Vec<crate::ast::TmRef> = d.params.iter().map(|b| b.ty).collect();
                roots.push(d.ty);
                roots.extend(d.cons.iter().map(|c| c.ty));
                out.extend(s.ast.mentions(&roots, toks));
            }
            ScopedKind::Record(_) => {}
            ScopedKind::Mutual(ms) => work.extend(ms.iter().rev()),
            ScopedKind::Open { openee, .. } => out.extend(s.ast.mentions(&[*openee], toks)),
            ScopedKind::Ruleset { list, .. } => out.extend(s.ast.mentions(&[*list], toks)),
        }
    }
}

/// The binders of the `module _` blocks a group stands in, outermost first, flattened: the
/// leading parameters of a data or record declaration of the blocks (spec §4.12), in the arena
/// they were scoped into.
fn flat_module_params(
    modules: &[(crate::scope::ModuleId, Vec<crate::ast::Binder>, u32)],
) -> Vec<crate::ast::Binder> {
    modules
        .iter()
        .flat_map(|(_, bs, _)| bs.iter().cloned())
        .collect()
}

impl Declared {
    pub(super) fn push(&self, tok: TokIx, unfilled: crate::elab::Unfilled) {
        self.any.set(true);
        self.waiting.borrow_mut().push_back((tok, unfilled));
    }

    /// The oldest that is still to be filled, taken out.
    fn next(&self) -> Option<(TokIx, crate::elab::Unfilled)> {
        self.waiting.borrow_mut().pop_front()
    }

    /// The names still to be filled, with their ids, oldest first.
    pub(super) fn names(&self) -> Vec<(TokIx, GlobalId)> {
        (self.waiting.borrow().iter())
            .map(|(tok, cell)| (*tok, cell.id()))
            .collect()
    }

    /// All that are still to be filled, oldest first, taken out.
    fn take_all(&self) -> Vec<(TokIx, crate::elab::Unfilled)> {
        self.waiting.borrow_mut().drain(..).collect()
    }

    /// Whether the group declared any name.
    fn any(&self) -> bool {
        self.any.get()
    }

    /// A `mutual` block that `admit_group` does not refuse on its syntax was declared ahead:
    /// [`declares_ahead`] and the tests there are the same tests, written twice.
    pub(super) fn was_ahead(&self, tk: Toks<'_>, group: &Scoped) {
        assert!(
            self.any(),
            "internal error: the `mutual` block that begins with `{}` is being admitted and its names were not declared beforehand; this is a bug in antt, not in the file being checked: please report this",
            group.declared_names().first().map_or("?", |t| tk.text(*t))
        );
    }

    /// The names still to be filled.
    pub(super) fn left(&self) -> Vec<TokIx> {
        self.waiting.borrow().iter().map(|(tok, _)| *tok).collect()
    }
}

/// The names that `group` binds for the text below it, and for its own: a function's; a data type's and its constructors'; a record's;
/// a ruleset's; a `mutual` block's, member by member. Not a record's fields, which no bare name means, nor what an
/// `open` line defines, which no text can write. All of it is read off the group's syntax ([`Table::group_declares`]).
pub(super) fn bare_names_declared(group: &Scoped, out: &mut Vec<TokIx>) {
    // (a loop: a `mutual` block's members are groups)
    let mut todo = vec![group];
    while let Some(group) = todo.pop() {
        match &group.kind {
            ScopedKind::Function { name, .. } => out.push(*name),
            ScopedKind::Data(d) => {
                out.push(d.name);
                out.extend(d.cons.iter().flat_map(|c| c.names.iter().copied()));
            }
            ScopedKind::Record(r) => out.push(r.name),
            ScopedKind::Ruleset { name, .. } => out.push(*name),
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Open { .. } => {}
        }
    }
}

/// Declare every name `group` declares
/// ([`Table::declare`]): a function's name; a data declaration's sort, then its constructors; a
/// record, then its fields; a mutual block member by member. All of it is read off the group's
/// syntax. This order gives the names their ids, and the group's admission must enter their rows
/// in the same order with the same kinds, admitted or not: `admit_group`'s `enter` holds it to
/// that. The walk is [`Scoped::declares`]; [`enter_unadmitted`] is the same, for a group refused before it is declared.
pub(super) fn declare_rows(
    group: &Scoped,
    scope: &mut GlobalTable,
    table: &mut Table,
    entry_of: &dyn Fn(TokIx, GlobalKind) -> crate::scope::GlobalEntry,
    declared: &Declared,
) {
    group.declares(&mut |tok, kind| {
        let unfilled = table.declare(scope, entry_of(tok, kind));
        let g = unfilled.id();
        declared.push(tok, unfilled);
        g
    });
}

/// Enter every name `group` declares as unadmitted, each with its TRUE syntactic kind — a data
/// declaration's sort then its constructors as constructors of it, a record then its fields, a
/// function as a definition, a mutual block member by member — so that later groups scope
/// against them exactly as they would had the group been admitted: a clause pattern naming such
/// a constructor is a constructor pattern (not a fresh variable), and the editor colors and
/// resolves the names by what they are. For a group refused before anything of it was
/// elaborated (a `mutual` block mixing data declarations and definitions, or disagreeing on its
/// level parameters) and for a `mutual` block refused as a whole. ([`declare_rows`] is the same walk, [`Scoped::declares`].)
pub(super) fn enter_unadmitted(
    group: &Scoped,
    scope: &mut GlobalTable,
    table: &mut Table,
    enter: &mut Enter<'_>,
) {
    group.declares(&mut |tok, kind| {
        let (levels, implicits) = (Vec::new(), Vec::new());
        enter(
            scope,
            table,
            tok,
            kind,
            KernelRef::Unadmitted,
            levels,
            implicits,
        )
    });
}

impl Probes {
    pub(super) fn of(groups: &[&Scoped]) -> Probes {
        // (each place once: every member of a `mutual` block has a copy of its own of the `module _` telescopes that it stands under)
        let mut at: Vec<Span> = groups.iter().flat_map(|g| probes_of(g)).collect();
        at.sort_by_key(|at| (at.start, at.end));
        at.dedup();
        Probes {
            at,
            synthesized: Vec::new(),
        }
    }

    /// `group` with the contents in place of the probe at `filled`, and in the probes that give their types.
    pub(super) fn taken(&self, group: &Scoped, filled: Option<Span>) -> Scoped {
        use crate::ast::Probed::{Bare, Filled, Written};
        taking_probes(group, &|at| match self.synthesized.contains(&at) {
            _ if Some(at) == filled => Filled,
            true => Written,
            false => Bare,
        })
    }

    /// A note at each probe that has no record among `goals`, saying why antt does not say whether it fits (spec §4.7). `refused`: `None` once
    /// the probes have been judged. Otherwise the run with the probes taken for bare holes was refused, so that nothing is asked, and this
    /// is the note's word for what was refused.
    pub(super) fn note_the_unjudged(
        &self,
        refused: Option<&str>,
        goals: &[Goal],
        notes: &mut Vec<Note>,
    ) {
        let head = crate::report::PROBE_NOT_JUDGED_NOTE;
        for at in &self.at {
            // (`Elab::hole` has a note of its own for a probe that it met as it was written)
            if goals.iter().any(|g| g.span == *at && g.probe.is_some())
                || (notes.iter()).any(|n| n.at == *at && n.kind == NoteKind::ProbeNotJudged)
            {
                continue;
            }
            let around = |p: &Span| p != at && p.start <= at.start && at.end <= p.end;
            let why = match refused {
                Some(what) if self.synthesized.contains(at) => {
                    format!(
                        "the {what} is refused with it. To see if the term fits, take the braces off"
                    )
                }
                Some(what) => format!("the {what} has an error even with `?` here; fix that first"),
                None if self.at.iter().any(around) => {
                    "it is inside another probe, and antt judges only the outer one".to_string()
                }
                None => {
                    "antt never checked the text here (a plug-in may have left it out)".to_string()
                }
            };
            let note = format!("{head} {why}");
            notes.push(Note::new(*at, NoteKind::ProbeNotJudged, note));
        }
    }
}

/// Where the probes of `group` stand: those of its own arena and of the arenas of the groups in its clauses' `where` blocks, and in theirs.
fn probes_of(group: &Scoped) -> Vec<Span> {
    let (mut found, mut todo) = (Vec::new(), vec![group]);
    while let Some(g) = todo.pop() {
        found.extend(g.ast.probes());
        match &g.kind {
            ScopedKind::Function { clauses, .. } => {
                (clauses.iter()).for_each(|c| todo.extend(&c.where_));
            }
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Data(_)
            | ScopedKind::Record(_)
            | ScopedKind::Open { .. }
            | ScopedKind::Ruleset { .. } => {}
        }
    }
    found
}

/// A copy of `group` in which each of those probes is what `how` says of its place ([`crate::ast::Ast::take_probes`]). Its nodes are
/// numbered as `group`'s are.
pub(super) fn taking_probes(group: &Scoped, how: &dyn Fn(Span) -> crate::ast::Probed) -> Scoped {
    let mut copy = group.clone();
    let mut todo = vec![&mut copy];
    while let Some(g) = todo.pop() {
        g.ast.take_probes(how);
        match &mut g.kind {
            ScopedKind::Function { clauses, .. } => {
                (clauses.iter_mut()).for_each(|c| todo.extend(&mut c.where_));
            }
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Data(_)
            | ScopedKind::Record(_)
            | ScopedKind::Open { .. }
            | ScopedKind::Ruleset { .. } => {}
        }
    }
    copy
}

/// A hole elaborated in several branches of a cofibration records one goal per branch: those
/// that read the same in every respect but the branch's assumption are ONE goal, assumed under
/// the disjunction of the branches (`i = 0 ∨ i = 1`); goals that differ by branch — the type or
/// a binder's type reads differently once the branch's equation is substituted — stay one per
/// branch, each saying what it assumes. Exact duplicates are reported once. A hole whose text one visit passed over and another
/// elaborated has an ordinary goal, and is not listed as unreachable beside it.
pub(super) fn dedup_goals(goals: Vec<Goal>) -> Vec<Goal> {
    let reached = goals.iter().filter(|g| g.unreachable.is_none());
    let reached: Set<Span> = reached.map(|g| g.span).collect();
    let mut out: Vec<Goal> = Vec::with_capacity(goals.len());
    for g in goals {
        if out.contains(&g) || (g.unreachable.is_some() && reached.contains(&g.span)) {
            continue;
        }
        let same_but_branch = out.iter_mut().find(|o| {
            let branches = o.cofibration.is_some() && g.cofibration.is_some();
            // (the blanks of a hole stand under its first goal alone)
            let but_for_the_branch = || Goal {
                cofibration: o.cofibration.clone(),
                decides: o.decides.clone(),
                ..g.clone()
            };
            branches && o.span == g.span && o.goal == g.goal && **o == but_for_the_branch()
        });
        match same_but_branch {
            Some(o) => {
                let (a, b) = (
                    o.cofibration.take().expect("tested"),
                    g.cofibration.expect("tested"),
                );
                o.cofibration = Some(format!("{} ∨ {}", disjunct(&a), disjunct(&b)));
            }
            None => out.push(g),
        }
    }
    out
}

/// A hole under a catch-all records one goal per case. Those that differ only in what names stand for, and in variables that no text can name, are ONE goal, the first.
/// Each of its definitions that another case does not have says so. A goal whose normal form was not made stays: its type may compute otherwise in each case.
pub(super) fn one_for_the_cases_alike(goals: Vec<Goal>) -> Vec<Goal> {
    const NOTE: &str = "in the first of several cases with this goal";
    if goals.iter().map(|g| g.span).collect::<Set<_>>().len() == goals.len() {
        return goals;
    }
    let (mut out, mut differ) = (Vec::<Goal>::new(), Set::<(usize, usize)>::default());
    let mut firsts: Map<String, usize> = Map::default();
    for mut g in goals {
        let reads_the_same = |why: &str| why.starts_with(crate::report::READS_THE_SAME);
        if g.goal.as_ref().is_none_or(|t| t.normal.is_none())
            && !g.normal_note.as_deref().is_none_or(reads_the_same)
        {
            out.push(g);
            continue;
        }
        let context = std::mem::take(&mut g.context);
        let mut named: Vec<_> = (context.iter().filter(|l| l.in_scope))
            .map(|l| (&l.name, &l.ty))
            .collect();
        named.sort_by_key(|l| l.0);
        let first = *firsts.entry(format!("{g:?}{named:?}")).or_insert(out.len());
        match out.get(first) {
            Some(shown) => differ.extend(
                (shown.context.iter().enumerate())
                    .filter(|(_, l)| l.value.is_some() && !context.contains(l))
                    .map(|(k, _)| (first, k)),
            ),
            None => out.push(Goal { context, ..g }),
        }
    }
    for (first, k) in differ.into_sorted() {
        let note = &mut out[first].context[k].note;
        *note = Some(
            note.take()
                .map_or(NOTE.into(), |said| format!("{said}; {NOTE}")),
        );
    }
    out
}

/// A cofibration as one disjunct of a larger one: parenthesized when it is a bare conjunction
/// (an already-joined disjunction has its conjunctive disjuncts parenthesized and joins flat).
fn disjunct(s: &str) -> String {
    if s.contains("∧ ") && !s.contains("∨ ") {
        format!("({s})")
    } else {
        s.to_string()
    }
}
