// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which `unfolding` line does this declaration need? (spec §4.14, "What a refusal asked for".)
//!
//! A refusal holds, as data, the abstract definitions that it waited on ([`Related::Abstract`]). The session tries them: it
//! runs the declaration again with those names added to its `unfolding` line, through the elaboration and the kernel's check, as
//! a unit that does not stay ([`Elaborating::begin_unit`]), which is how a probe is judged ([`Elaborating::judge_the_probes`]).
//! The verdict is that of the text as written. What the runs find is a report.

use super::{DeclReport, Elaborating, ScopedKind, Status, Toks};
use crate::ast::GlobalId;
use crate::elab::KernelRef;
use crate::elab::error::{ElabError, ElabErrorKind, Related};
use crate::report::{
    Asked, HelpOutcome, LineName, MOST_LED_TO, SHORT_TRIALS, TRIAL_RUNS, TRIAL_SHARE,
    TRIALS_OF_A_TACTIC, UnfoldingHelp, WithUseLines, may_be_a_native_operation,
};
use crate::scope::GlobalTable;
use crate::scope::Scoped;

/// The kernel names of the abstract definitions that `refused`'s first error waited on.
pub(in crate::session) fn asked_by(refused: &DeclReport) -> Vec<String> {
    let Some(first) = refused.errors.first() else {
        return Vec::new();
    };
    (first.related.iter())
        .filter_map(|r| match r {
            Related::Abstract { definition } => Some(definition.clone()),
            _ => None,
        })
        .collect()
}

/// Whether `refused`'s first error names `omega` for a fact about numbers.
fn names_omega(refused: &DeclReport) -> bool {
    use crate::matter::reason::{Clause, Kinds};
    use crate::matter::{Matter, type_mismatch::Finding};
    let found = refused.errors.first().and_then(|e| e.message.matter());
    matches!(found, Some(Matter::TypeMismatch(found))
        if matches!(&**found, Finding::OfATerm { reason, .. }
            if reason.0.iter().any(|said| matches!(said, Clause::OfTheseKinds { kinds: Kinds::AFactAboutNumbers { .. } }))))
}

/// [`UnfoldingHelp::under_what_is_shown`]
fn the_types_show_no_operation(refused: &DeclReport, shut: &[Asked]) -> bool {
    use crate::matter::{Matter, ShownTerm, type_mismatch::Finding};
    let operations = || (shut.iter()).filter(|it| may_be_a_native_operation(&it.definition));
    let shows = |shown: &ShownTerm| match shown {
        ShownTerm::Term(term) | ShownTerm::Clipped(term, _) => operations().any(|it| {
            // (what stands as its author wrote it is text alone)
            let name = it.declared_as.as_deref().unwrap_or_default();
            antt_text::show::items_shown(term).any(|item| item == it.definition)
                || (shown.print()).contains(name.trim_matches(antt_text::atoms::HOLE))
        }),
        ShownTerm::NotWritten(_) => true,
    };
    let found = refused.errors.first().and_then(|e| e.message.matter());
    matches!(found, Some(Matter::TypeMismatch(found))
        if matches!(&**found, Finding::OfATerm { expected, actual, .. } if !shows(expected) && !shows(actual)))
}

/// `words` with each metavariable bare: `?0` for `(?0 * *)`. A metavariable is shown applied to a `*` for each proposition symbol that was
/// assumed where it was made, which is one more for each definition that a trial run adds to the line. So two refusals that differ in
/// that alone say the same.
fn blanks_bare(words: &str) -> String {
    let mut out = String::with_capacity(words.len());
    let mut rest = words;
    while let Some(at) = rest.find('?') {
        let (before, from) = rest.split_at(at);
        out.push_str(before);
        let name = 1 + from[1..].bytes().take_while(u8::is_ascii_digit).count();
        let stars = from[name..].len() - from[name..].trim_start_matches(" *").len();
        // (only what is all stars: `(?0 * x)` stays)
        let closed = out.ends_with('(') && from[name + stars..].starts_with(')');
        match (name > 1 && stars > 0, closed) {
            (true, true) => {
                out.pop();
                out.push_str(&from[..name]);
                rest = &from[name + stars + 1..];
            }
            _ => {
                out.push_str(&from[..name]);
                rest = &from[name..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// [`WithUseLines`] for a line that has `written` already and to which the last run added `added`. `None`: a name of `written` could not be read
/// off the text, something that was added has neither a name here nor a row to tell its module by, its module is one that the header
/// brings in under a name already (which is hidden where the line stands, or antt would have written it), or the names have run
/// out. `free`: the names that the new lines can take ([`crate::scope::Admit::free_for_a_use_line`]), each with the module that has it; a module
/// of the header's stands there with an empty name. A module that has none is given the first that is left, and keeps it.
fn with_use_lines(
    written: &[Option<String>],
    added: &[Asked],
    free: &mut [(String, Option<String>)],
) -> Option<WithUseLines> {
    // the modules of what has no name here, in the order in which they are met
    let mut modules: Vec<&str> = Vec::new();
    for a in added.iter().filter(|a| a.written_as.is_none()) {
        let module = a.module()?;
        if !modules.contains(&module) {
            modules.push(module);
        }
    }
    let of_the_header =
        |m: &&str| (free.iter()).any(|(name, of)| name.is_empty() && of.as_deref() == Some(*m));
    if modules.iter().any(of_the_header) {
        return None;
    }
    let left = free.iter().filter(|(_, of)| of.is_none()).count();
    let has_one = |m: &&str| free.iter().any(|(_, of)| of.as_deref() == Some(*m));
    if left < modules.iter().filter(|m| !has_one(m)).count() {
        return None;
    }
    let under: Vec<String> = (modules.iter())
        .map(|m| {
            let at = (free.iter().position(|(_, of)| of.as_deref() == Some(*m)))
                .or_else(|| free.iter().position(|(_, of)| of.is_none()))
                .expect("counted above");
            free[at].1 = Some(m.to_string());
            free[at].0.clone()
        })
        .collect();
    let written: Vec<String> = written.iter().cloned().collect::<Option<_>>()?;
    let mut names: Vec<LineName> = written.into_iter().map(LineName::Here).collect();
    for a in added {
        names.push(match &a.written_as {
            Some(here) => LineName::Here(here.clone()),
            None => LineName::Behind {
                of: modules.iter().position(|m| Some(*m) == a.module())?,
                declared: a.declared_as.clone()?,
            },
        });
    }
    let of_the_header = (free.iter())
        .filter(|(name, _)| name.is_empty())
        .filter_map(|(_, of)| of.clone())
        .collect();
    Some(WithUseLines::new(
        (modules.iter().zip(under)).map(|(m, under)| (m.to_string(), under)),
        names,
        of_the_header,
    ))
}

impl Elaborating {
    /// The row of the abstract definition whose kernel name is `definition`, if the table has one, and what is said of it to
    /// the user. The body must be here: a lower step may have left it out.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused. If a later run admits the group, the answer is dropped; the answer goes into no record, and a module's kept refusals, which hold it, rest on all that lies below"
    )]
    fn asked(&self, definition: &str) -> (Option<GlobalId>, Asked) {
        // (at the group's place; listed nowhere, for the reason above)
        let unlisted = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        let mounted = seen.whole_by_the_mounts(definition);
        let none = Asked {
            definition: definition.to_string(),
            behind_package: (mounted.split_once('.'))
                .is_some_and(|(first, _)| seen.hides_a_library(&self.place_here(), first)),
            mounted: Some(mounted).filter(|it| it != definition),
            declared_as: None,
            written_as: None,
            may_unfold: false,
            left_out: false,
        };
        let Some(c) = self.globals.lookup(definition) else {
            return (None, none);
        };
        // (such a refusal gets no record, so what is looked at here is no read of anybody's)
        let row = (self.table).row_that_is(&[KernelRef::Sealed(c), KernelRef::Def(c)]);
        let Some((g, row)) = row.filter(|it| it.1.opens_by().is_some()) else {
            return (None, none);
        };
        let at_home = crate::elab::at_home(definition, &row.name, &self.kernel_prefix);
        // (through a row for its module it is named in that module's own table, and unfolds as it was declared to)
        let through_a_row = || match seen.out_of_reach(definition)? {
            antt_text::show::Spelling::Through(path)
                if self.sealed_as.is_some()
                    && row.unfoldable
                    && !row.private
                    && seen.passed_on_by(definition).is_none() =>
            {
                let path = seen.by_the_mounts(&path);
                let first = path.split('.').next()?;
                Some(match seen.hides_a_library(&self.place_here(), first) {
                    true => crate::names::written_behind_package(&path),
                    false => crate::names::shown(&path).into_owned(),
                })
            }
            _ => None,
        };
        // (a lower build step drops a body that no `unfoldable pub use` passes on, so no trial run could open it)
        let left_out =
            (self.table.by_need_if_any()).is_some_and(|it| it.left_out(&self.globals, c));
        let mut written_as = (self.written_here(definition, &row.name, c)).or_else(through_a_row);
        // (of a named block: by the name that a line gives it, or its whole path; no `use` line is made up for it)
        if row.name.contains('.') && written_as.is_none() && (at_home || row.unfoldable) {
            let none_passed = Default::default();
            let place = self.place_here();
            let way = seen.out_of_reach(definition);
            // (a line's name may come by a row that has no right to unfold; the item's own path has it, if that leads there)
            let by_a_line = seen.by_a_line_that_passes(&place, (c, definition), &none_passed);
            let by_a_line = by_a_line.filter(|_| at_home || way.is_some());
            let kept = row.private && self.table.keeps_from_here(definition, &row.name, row.kind);
            let whole = &*seen.by_the_mounts(match &way {
                Some(antt_text::show::Spelling::Through(path)) => path,
                _ => definition,
            });
            written_as = match by_a_line {
                Some(name) => Some(crate::names::shown(&name).into_owned()),
                None if kept || way.as_ref().is_some_and(|it| it.is_out_of_reach()) => {
                    return (Some(g), none);
                }
                None if none.behind_package => Some(crate::names::written_behind_package(whole)),
                None => Some(crate::names::shown(whole).into_owned()),
            };
        }
        let asked = Asked {
            declared_as: Some(row.name.to_string()),
            written_as,
            may_unfold: at_home || row.unfoldable && !left_out,
            left_out: !at_home && row.unfoldable && left_out,
            ..none
        };
        (Some(g), asked)
    }

    /// What a refusal asks for is untouched. Only if it asks for nothing, a line tells what it guesses and the text can name on an `unfolding` line.
    pub(in crate::session) fn tell_the_guess(&self, it: &mut ElabError) {
        let asks = (it.related.iter()).any(|it| matches!(it, Related::Abstract { .. }));
        let named = |whole: &String| {
            let (row, mut asked) = self.asked(whole);
            // (its own path serves with no `use` line)
            if asked.written_as.is_none() && !self.no_path_leads_to(whole) {
                let path = asked.mounted.as_deref().unwrap_or(whole);
                asked.written_as =
                    (!asked.behind_package).then(|| crate::names::shown(path).into());
            }
            let (name, c) = (asked.declared_as.as_ref()?, self.table.get(row?).opens_by());
            // (of what a block keeps out of reach, only a spelling that the scope checker has passed is known to have the right)
            let kept = name.contains('.') && self.no_path_leads_to(whole);
            let sure = !kept || self.written_here(whole, name, c?).is_some();
            let may = sure && asked.may_unfold && asked.written_as.is_some();
            may.then(|| super::found::asked_for(&asked))
        };
        let mut definitions = Vec::new();
        it.related.retain(|it| match it {
            Related::Guessed { definition } => {
                !asks && named(definition).map(|it| definitions.push(it)).is_some()
            }
            _ => true,
        });
        if !definitions.is_empty() {
            let added = crate::matter::Added::SealedHere { definitions };
            (it.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
    }

    /// If `definition` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that the line opens: [`Self::asked`] of those.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn asked_by_its_line(&self, definition: &str) -> Option<Vec<(GlobalId, Asked)>> {
        let ty = self.globals.def(self.globals.lookup(definition)?)?.ty;
        let symbol = |s| Some(self.globals.def(s)?.name.clone());
        let may_be_named = |it: &str| match self.asked(it) {
            (Some(g), asked) if asked.may_unfold => {
                let hidden =
                    self.table.whether_it_waits_or_not(g).private || self.no_path_leads_to(it);
                (!hidden || asked.written_as.is_some()).then_some((g, asked))
            }
            _ => None,
        };
        let (ts, it) = (self.globals.terms(), (definition, ty));
        crate::elab::unfold::unfolds_with_its_line(ts, it, &|_| false, &symbol, &may_be_named)
    }

    /// [`Self::asked`] of the first bundle that the header brings by name and that opens `definition`.
    #[expect(
        clippy::disallowed_methods,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn asked_by_a_bundle(
        &mut self,
        definition: &str,
        scope: &mut GlobalTable,
    ) -> Option<(GlobalId, Asked)> {
        let kind = |g: &GlobalId| self.table.whether_it_waits_or_not(*g).kind;
        let names = self.sealed_as.iter().flat_map(|it| it.iter());
        let rows = (names.filter(|it| !it.0.contains('.'))).filter_map(|it| it.1.clone().ok());
        let lists = Vec::from_iter(rows.filter(|g| kind(g) == crate::scope::GlobalKind::Bundle));
        lists.first()?;
        self.between_units(|it| it.enter_the_rows(&lists, Some(scope)));
        let sealed = self.globals.lookup(definition)?;
        lists.into_iter().find_map(|g| {
            let list = self.table.whether_it_waits_or_not(g).opens_by()?;
            crate::by_need::opens(&self.globals, list, sealed).then_some(())?;
            let (_, asked) = self.asked(&self.globals.def(list)?.name);
            (asked.may_unfold && asked.written_as.is_some()).then_some((g, asked))
        })
    }

    /// Whether the module that declares `definition` is out of the text's reach. (No read is recorded, as in [`Self::asked`].)
    fn no_path_leads_to(&self, definition: &str) -> bool {
        let unlisted = crate::incr::Recorder::default();
        let seen = crate::elab::seen::Seen::new(&self.table, &self.globals, &unlisted);
        seen.out_of_reach(definition).is_some()
    }

    /// Loads the bodies that a run with `rows` on its line can look through. (The kernel holds nothing of the group, so its unit can be closed meanwhile. Within another unit nothing is loaded, and a miss starts the check over.)
    fn open_for_a_line(&mut self, rows: &[GlobalId], scope: &mut GlobalTable) {
        self.between_units(|it| it.open_under((rows, &[]), Some(scope)));
    }

    fn between_units(&mut self, load: impl FnOnce(&mut Self)) {
        if self.loader.is_some() && self.units.len() == 1 {
            let reports = self.units[0].1;
            self.close_unit(true);
            load(self);
            // (the row mark is taken anew: the unit has filled no row yet, and the rows that just came must outlast an undo)
            self.begin_unit();
            self.units[0].1 = reports;
        }
    }

    /// [`UnfoldingHelp::leads_to`] for the refused `group`, from the definitions `named`. It goes by the kernel's lists of mentions, through every body that would
    /// unfold with all of them on the line.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "asked in a run of a group that is refused, as in `asked`: the answer goes into no cache"
    )]
    fn led_to_from(
        &mut self,
        group: &str,
        mut named: Vec<GlobalId>,
        scope: &mut GlobalTable,
    ) -> Vec<Asked> {
        use antt_terms::globals::{DefBody, ItemRef};
        let sealed =
            |table: &crate::elab::Table, g: &GlobalId| table.whether_it_waits_or_not(*g).opens_by();
        let mut met: crate::hash::Set<u32> = (named.iter())
            .filter_map(|g| Some(sealed(&self.table, g)?.0))
            .collect();
        let mut found = Vec::new();
        while !named.is_empty() {
            self.open_for_a_line(&named, scope);
            let mut todo: Vec<_> = (named.drain(..))
                .filter_map(|g| sealed(&self.table, &g))
                .collect();
            while let Some(d) = todo.pop() {
                for item in self.globals.mentions_of(ItemRef::Def(d)) {
                    let &ItemRef::Def(next) = item else { continue };
                    let Some(def) = self.globals.def(next).filter(|_| met.insert(next.0)) else {
                        continue;
                    };
                    match def.body {
                        DefBody::Withheld => {
                            self.a_body_was_missed(group);
                            return Vec::new();
                        }
                        DefBody::Sealed => match self.asked(&def.name) {
                            (Some(_), asked) if asked.may_unfold && found.len() == MOST_LED_TO => {
                                return Vec::new();
                            }
                            (Some(g), asked) if asked.may_unfold => {
                                named.push(g);
                                found.push(asked);
                            }
                            // (another module's private definition stands in a body that this one may see only if that body's own line unfolds it)
                            (Some(g), _) if self.table.whether_it_waits_or_not(g).private => {
                                named.push(g)
                            }
                            _ => {}
                        },
                        _ => todo.push(next),
                    }
                }
            }
        }
        found.sort_by(|a, b| a.definition.cmp(&b.definition));
        found
    }

    /// How the file can write, on an `unfolding` line of the group that is being admitted, the abstract definition `c`, whose whole name is
    /// `definition` and which was declared as `declared_as`. Its own module's definition: by that name, less the named blocks around the group. Another's: by the first of the
    /// spellings that the scope checker has passed for such a line ([`crate::scope::Admit::can_stand_on_a_line`]), except those behind a
    /// qualifier that a parameter of a `module _` block around the group hides (`Elaborating::admit_declared`). The shortest kind comes first:
    /// its own name, `Q.x`, `Q.AA.x` behind a module that was passed on, and last its path, whole or as the file's mounts write it, where a `use` line names its module. A
    /// host's group has no header: there the declared name is all that is known ([`UnfoldingHelp::as_declared`]).
    fn written_here(
        &self,
        definition: &str,
        declared_as: &str,
        c: antt_terms::syntax::DefId,
    ) -> Option<String> {
        let own = definition.strip_suffix(declared_as) == Some(&*self.kernel_prefix);
        let free = |text: &&str| {
            let first = antt_text::show::first_name(text);
            first == *text || !self.table.bound_in_the_group(first)
        };
        let ways = &self.table.home.ways;
        let written = match (own, &self.sealed_as) {
            (true, _) if ways.has_blocks() => {
                let whole = || (!declared_as.contains('.')).then_some(definition);
                self.table.home.texts(definition).find(free).or_else(whole)
            }
            (true, _) | (false, None) => Some(declared_as),
            (false, Some(passed)) => (passed.iter())
                .filter(|(_, row)| match row {
                    Ok(row) => self.table.whether_it_waits_or_not(*row).opens_by() == Some(c),
                    Err(whole) => whole == definition,
                })
                .find(|it| !ways.a_block_takes(antt_text::show::first_name(&it.0)))
                .map(|(spelling, _)| spelling.as_str()),
        };
        written.map(|name| crate::names::shown(name).into_owned())
    }

    /// `copy`, a function's group, run through the elaboration and the kernel's check; what the kernel took is withdrawn, and
    /// nothing else of the run is kept but its report: no read, no hover type, no room for types printed whole, nothing
    /// gathered for another command, and no count of the internal errors that stopped a task. The LIST of those stays
    /// (`Elaborating::caught`): a check of antt's own that fails in a trial run has failed. `most`: how many steps each elaboration task of the run may take.
    fn run_and_withdraw(&mut self, tk: Toks<'_>, copy: &Scoped, most: u64) -> DeclReport {
        let room = self.whole_types.as_ref().map(|room| room.left());
        let recorder = std::mem::take(&mut self.recorder);
        let note_types = std::mem::replace(&mut self.note_types, false);
        let gather = std::mem::take(&mut self.gather);
        let in_a_trial = self.in_a_trial.replace(most);
        let for_prints = self.table.in_a_trial.replace(true);
        // (what the run leaves to the kernel is under its share too)
        let limits = self.globals.limits();
        (self.globals).set_limits(limits.with_max_steps(limits.max_steps.min(most)));
        self.begin_unit();
        let report = self.function_by_the_core(tk, copy).report;
        self.close_unit(false);
        self.globals.set_limits(limits);
        (self.recorder, self.note_types, self.gather) = (recorder, note_types, gather);
        self.in_a_trial = in_a_trial;
        self.table.in_a_trial.set(for_prints);
        if let (Some(whole), Some(room)) = (&self.whole_types, room) {
            whole.set_left(room);
        }
        report
    }

    /// `refused` is what the run of `group`, a function's, came to. If it was refused after its signature stood, and its first
    /// error waited on abstract definitions, the declaration is run again with those that its module may unfold
    /// added to its line; refused again, with what that refusal asks for added too; [`TRIAL_RUNS`] times at most. Together the runs have a share of the steps
    /// that one task may take ([`TRIAL_SHARE`]): no run is begun once it is spent, and no elaboration task of a run may take more than is left of it. `None`: there is nothing to say. That is so where nothing was
    /// asked for that is not on the line already, or, by a refusal that names `omega`, only operations that it reads; for a group whose host wants no such help; and in a run that judges a probe. (Only the elaboration's refusals ask for anything, and of a declaration
    /// that the elaboration refused the kernel has taken nothing. Were that ever otherwise a run would meet its names taken:
    /// so it is asked, and then nothing is run.)
    ///
    /// Kept out of line: `admit_group`'s frame lies under every task.
    #[inline(never)]
    pub(in crate::session) fn try_what_was_asked_for(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
        (refused, scope): (&DeclReport, &mut GlobalTable),
    ) -> Option<Box<UnfoldingHelp>> {
        let ScopedKind::Function { name, .. } = &group.kind else {
            return None;
        };
        let &(_, _, items) = self.units.last().expect("a group's unit is open");
        if refused.status != Status::Rejected
            || refused.signature != crate::report::Signature::Admitted
            || group.sealing.no_help
            || self.no_advice
            || self.judging_a_probe.is_some()
            || self.table.anything_came_since(&self.globals, items)
        {
            return None;
        }
        let mut asks = asked_by(refused);
        if asks.is_empty() {
            return None;
        }
        let (at, share) = (
            tk.span(*name),
            self.globals.limits().max_steps / TRIAL_SHARE,
        );
        let mut line = group.sealing.unfolding.clone();
        // The names on the line as they are written: a text may have a definition under another name (`use M.{f as g}`), so
        // its line is read off the text. A host's group gives each name a place "where an error is reported", which need
        // not hold the name; there, what does not stand on a line that begins `unfolding` is given as it was declared.
        let src = tk.src();
        let a_text = self.sealed_as.is_some();
        let on_a_line = |at: crate::span::Span| {
            let text = src.get(at.start as usize..at.end as usize)?;
            let before = src.get(..at.start as usize)?;
            let line = &before[before.rfind('\n').map_or(0, |nl| nl + 1)..];
            let named = !text.is_empty() && !text.contains(char::is_whitespace);
            // (in a text the place is that of the very token that the scope checker read as the name, on whichever line of the text)
            (named && (a_text || line.trim_start().starts_with("unfolding "))).then_some(text)
        };
        // (`None`: a text's name that could not be read off the text. Then no line is given)
        // (what stands before the definition's name is of a block's line, and stays there)
        let written: Vec<Option<String>> = (line.iter())
            .filter(|(place, _)| !a_text || at.start < place.start)
            .map(|(at, g)| {
                let declared = || crate::names::shown(&self.table.get(*g).name).into_owned();
                let read = on_a_line(*at).map(str::to_string);
                read.or_else(|| (!a_text).then(declared))
            })
            .collect();
        let mut help = UnfoldingHelp {
            outcome: HelpOutcome::MayNot,
            added: Vec::new(),
            shut: Vec::new(),
            asks_still: Vec::new(),
            leads_to: Vec::new(),
            line: None,
            as_declared: self.sealed_as.is_none(),
            of_an_abbreviation: !group.sealing.opaque,
            runs: 0,
            steps: 0,
            with_use_lines: None,
            no_use_line: Vec::new(),
            refusal: None,
            refused_alike: false,
            apart_at: None,
            found_no_proof: false,
            of_a_mismatch: (refused.errors.first())
                .is_some_and(|first| first.kind == ElabErrorKind::TypeMismatch),
            under_what_is_shown: false,
            on_the_line: written.iter().cloned().collect(),
        };
        let (mut by_its_tactic, mut short_runs, mut struck) = (false, 0, None);
        help.outcome = loop {
            // what the last refusal asked for: what can be added, and what cannot
            let mut more = Vec::new();
            help.shut.clear();
            for definition in std::mem::take(&mut asks) {
                match self.asked(&definition) {
                    // (what is on the line already, or was asked for twice, is not added again)
                    (Some(g), _) if line.iter().any(|(_, on_it)| *on_it == g) => {}
                    (Some(g), _) if more.iter().any(|(again, _)| *again == g) => {}
                    (Some(g), asked) if asked.may_unfold => more.push((g, asked)),
                    (Some(_), _) if let Some(its) = self.asked_by_its_line(&definition) => {
                        for (g, asked) in its {
                            let on_the_line = line.iter().map(|(_, on_it)| on_it);
                            let asked_for = more.iter().map(|(again, _)| again);
                            if !on_the_line.chain(asked_for).any(|it| *it == g) {
                                more.push((g, asked));
                            }
                        }
                    }
                    (Some(_), _) if let Some(list) = self.asked_by_a_bundle(&definition, scope) => {
                        let had = (line.iter().map(|it| it.1)).chain(more.iter().map(|it| it.0));
                        if !had.clone().any(|it| it == list.0) {
                            more.push(list);
                        }
                    }
                    (_, asked) if help.shut.contains(&asked) => {}
                    (_, asked) => help.shut.push(asked),
                }
            }
            if more.is_empty() {
                break match (help.runs, help.shut.is_empty()) {
                    (0, true) => return None,
                    (0, false) => HelpOutcome::MayNot,
                    _ => HelpOutcome::StillRefused,
                };
            }
            // (the last line was run, and refused: what is not tried is the next)
            let mut short = by_its_tactic && help.steps >= TRIALS_OF_A_TACTIC;
            let in_vain = short && short_runs == SHORT_TRIALS.0;
            if help.runs == TRIAL_RUNS || help.steps >= share || in_vain {
                let named = (line.iter().map(|(_, g)| *g)).chain(more.iter().map(|(g, _)| *g));
                help.leads_to = self.led_to_from(&refused.name, named.collect(), scope);
                help.asks_still = more.into_iter().map(|(_, asked)| asked).collect();
                break HelpOutcome::StillRefused;
            }
            let had = (help.added.len(), help.shut.clone());
            for (g, asked) in more {
                line.push((at, g));
                help.added.push(asked);
            }
            self.open_for_a_line(&line.iter().map(|(_, g)| *g).collect::<Vec<_>>(), scope);
            let mut copy = group.clone();
            copy.sealing.unfolding.clone_from(&line);
            let most = if short { SHORT_TRIALS.1 } else { u64::MAX };
            let mut report = self.run_and_withdraw(tk, &copy, most.min(share - help.steps));
            // (a short run that comes to the no of another call is made again in full, if the share has room)
            let of_another = |e: &crate::elab::error::ElabError| {
                matches!(
                    e.kind,
                    ElabErrorKind::NoProofFound | ElabErrorKind::TacticRefused
                ) && refused.errors.first().is_some_and(|own| own.span != e.span)
            };
            let spent = help.steps + report.steps.elaboration + report.steps.kernel;
            if short
                && spent + SHORT_TRIALS.1 < share
                && report.errors.first().is_some_and(of_another)
            {
                help.steps = spent;
                report = self.run_and_withdraw(tk, &copy, share - spent);
                short = false;
            }
            if (report.errors.iter()).any(|e| e.limit == Some(crate::elab::error::Limit::Body)) {
                self.a_body_was_missed(&report.name);
            }
            help.steps += report.steps.elaboration + report.steps.kernel;
            let first = report.errors.first();
            short_runs += u32::from(short);
            // (a limit or a tactic's no in a short run says nothing of the line: it is not told, and what it asks for is tried)
            let for_want_of_steps = |e: &crate::elab::error::ElabError| {
                use ElabErrorKind::{NoProofFound, TacticRefused};
                e.limit == Some(crate::elab::error::Limit::Steps)
                    || matches!(e.kind, NoProofFound | TacticRefused)
            };
            if short && report.status == Status::Rejected && first.is_some_and(for_want_of_steps) {
                struck.get_or_insert((had, help.added.len()));
                asks = asked_by(&report);
                continue;
            }
            (help.runs, struck) = (help.runs + 1, None);
            (help.refusal, help.refused_alike, help.apart_at) = (None, false, None);
            match report.status {
                // (an axiom has no body that could wait on a definition, so none is run here)
                Status::Admitted | Status::Axiom => break HelpOutcome::Admitted,
                // (the text has holes, so no line can get it admitted: with this one it is refused no more)
                Status::HasHoles => break HelpOutcome::HolesLeft,
                Status::Rejected => {
                    let own = |k: &ElabErrorKind| {
                        matches!(
                            k,
                            ElabErrorKind::Internal
                                | ElabErrorKind::KernelRejected(antt_terms::ErrorKind::Internal)
                        )
                    };
                    if let Some(bug) = first.filter(|e| own(&e.kind)) {
                        break HelpOutcome::NotKnown(format!(
                            "{}: {}",
                            crate::report::HELP_MET_A_BUG,
                            crate::report::abridged(&bug.words())
                        ));
                    }
                    // (a run has fewer steps than the declaration's own would: its stop there says nothing of the text with the line written)
                    if first.is_some_and(|e| e.limit == Some(crate::elab::error::Limit::Steps)) {
                        let named = line.iter().map(|(_, g)| *g).collect();
                        help.leads_to = self.led_to_from(&refused.name, named, scope);
                        break HelpOutcome::NotKnown(
                            "it stopped at a resource limit: a trial run gets a fifth of the steps that one task may take, or what the runs before it have left of that, so with this line written the declaration may still be admitted"
                                .to_string(),
                        );
                    }
                    if first.is_some_and(|e| e.limit.is_some()) {
                        break HelpOutcome::NotKnown("it stopped at a resource limit".to_string());
                    }
                    // (the text was parsed before this run's unfolding showed the record)
                    if first.is_some_and(|e| crate::scope::left_unparsed(&e.message)) {
                        break HelpOutcome::NotKnown(
                            "it got past the `open` line, but the text that uses the line's operators had not been parsed"
                                .to_string(),
                        );
                    }
                    help.refusal = first.map(|e| e.words().into_owned());
                    by_its_tactic =
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                            use ElabErrorKind::{NoProofFound, TacticRefused};
                            own.span == run.span && matches!(run.kind, NoProofFound | TacticRefused)
                        });
                    help.found_no_proof =
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                            own.span == run.span
                                && [&own.kind, &run.kind] == [&ElabErrorKind::NoProofFound; 2]
                        });
                    // (the declaration's own may go on with a hint on what does not unfold, which this run has unfolded)
                    help.refused_alike =
                        (refused.errors.first().zip(first)).is_some_and(|(own, run)| {
                            // (plain: the two were printed under different symbols)
                            let begins = |own: String, run: String| {
                                blanks_bare(&own).starts_with(&blanks_bare(&run))
                            };
                            // (or the hint stands between what was found and what both advise last)
                            let (own_said, run_said) = (own.message.plain(), run.message.plain());
                            let advice = |said: &crate::message::Message| {
                                said.advice().map(crate::message::antt_syntax::parts)
                            };
                            // (or both go on with such hints, which differ)
                            let bare = |said: &crate::message::Message| {
                                let mut said = said.clone();
                                said.drop_the_hints_on_unfolding();
                                said.to_string()
                            };
                            begins(own.plain_words(), run.plain_words())
                                || begins(own_said.finding(), run_said.finding())
                                    && (advice(&own_said).zip(advice(&run_said)))
                                        .is_some_and(|(own, run)| own.ends_with(&run))
                                || blanks_bare(&bare(&own_said)) == blanks_bare(&bare(&run_said))
                        });
                    help.apart_at = (refused.errors.first().zip(first))
                        .filter(|_| !help.refused_alike)
                        .and_then(|(own, run)| {
                            crate::report::one_place_apart(&own.plain_words(), &run.plain_words())
                        });
                    asks = asked_by(&report);
                }
                Status::Unsolved => {
                    break HelpOutcome::NotKnown(
                        "it was not refused, and something in it stays undetermined".to_string(),
                    );
                }
                Status::Skipped => {
                    break HelpOutcome::NotKnown(
                        "it mentions a declaration that was not admitted".to_string(),
                    );
                }
            }
        };
        if let Some(((added, shut), asked)) = struck {
            line.truncate(group.sealing.unfolding.len() + asked);
            let named = line.iter().map(|(_, g)| *g).collect();
            help.leads_to = self.led_to_from(&refused.name, named, scope);
            help.added.truncate(asked);
            (help.asks_still, help.shut) = (help.added.split_off(added), shut);
        }
        if help.outcome == HelpOutcome::MayNot
            && (help.shut.iter()).all(|it| crate::report::omega_reads(&it.definition))
            && names_omega(refused)
        {
            return None;
        }
        help.under_what_is_shown = the_types_show_no_operation(refused, &help.shut);
        // A definition to whose module no path leads may cost the help its line. One more run says whether the others suffice.
        let nameless = |a: &Asked| a.written_as.is_none() && self.no_path_leads_to(&a.definition);
        let spared: Vec<bool> = help.added.iter().map(nameless).collect();
        if help.outcome == HelpOutcome::Admitted
            && spared.contains(&true)
            && spared.contains(&false)
            && help.steps < share
        {
            let stays = (group.sealing.unfolding.iter())
                .map(|_| true)
                .chain(spared.iter().map(|s| !s));
            let mut copy = group.clone();
            copy.sealing.unfolding = (line.iter().zip(stays))
                .filter_map(|(name, stays)| stays.then_some(*name))
                .collect();
            let left = share - help.steps;
            let report = self.run_and_withdraw(tk, &copy, left);
            help.runs += 1;
            help.steps += report.steps.elaboration + report.steps.kernel;
            if report.status == Status::Admitted {
                let mut spared = spared.into_iter();
                help.added.retain(|_| spared.next() == Some(false));
            }
        }
        // (no line is given that the file cannot write)
        if help.runs > 0 {
            let names: Option<Vec<String>> = (written.iter().cloned())
                .chain(help.added.iter().map(|a| a.written_as.clone()))
                .collect();
            help.line = names.map(|names| format!("unfolding {}", names.join(" ")));
            if help.line.is_none() && !help.as_declared {
                help.with_use_lines = with_use_lines(&written, &help.added, &mut self.free_names);
            }
        }
        Some(Box::new(help))
    }
}
