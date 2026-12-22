// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A group with a record: judging it, installing it, making it, and saving packs.

use super::*;

const KEYED: &str = "a fault in antt, not in your text: please report it. A group of a module that has a record pack has no key";

impl Elaborating {
    /// Under which key the group's record is looked for, and whether it is to be installed. No key where the module has no pack.
    pub(super) fn judge_the_record(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        (group, declared): (&Scoped, &Declared),
        key: Option<antt_text::hash::Digest>,
    ) -> (Option<crate::records::RecordKey>, RecordUse) {
        let Some(key) = key else {
            assert!(self.pack.is_none(), "{KEYED}");
            return (None, RecordUse::NotAsked);
        };
        let name = match declared.ahead {
            true => tk.text(the_line_ahead(group)).to_string(),
            false => group_name(tk, group),
        };
        // THE REUSE RULE (crate::incr::reuse): a record under this key whose every read still
        // holds is installed in place of elaborating the group
        let rkey = (self.pack.as_mut())
            .and_then(|pf| pf.found_without_the_flag.take())
            .unwrap_or(crate::records::RecordKey(key.0));
        // (First the reads that name nothing of this module. No promise moves them, so if one is stale nothing need be settled.)
        let mut stale_elsewhere = self.first_stale_read(&rkey, false);
        if stale_elsewhere.is_none() && self.settle_what_its_record_reads(tk, scope, rkey) {
            // (another record may stand under the key now)
            stale_elsewhere = self.first_stale_read(&rkey, false);
        }
        // what becomes of the record, for the group's reports ([`DeclReport::record`]); where none is
        // used, the cache-debug line says why in the same words
        let not_used = |s: &Self, record: RecordUse| {
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            record
        };
        // the record under the key, if there is one: where it came from
        let from = self.pack.as_ref().and_then(|pf| {
            pf.pack.peek(&rkey)?;
            Some(match pf.pack.made_now(&rkey) {
                true => RecordFrom::ThisRun,
                false => RecordFrom::CacheDirectory,
            })
        });
        let mut record_use = match (&self.pack, from) {
            (None, _) => RecordUse::NotAsked,
            (Some(pf), None) => {
                let given = pf.pack.given();
                not_used(self, RecordUse::NotFound { given })
            }
            // (settled below)
            (Some(_), Some(from)) => RecordUse::Installed { from },
        };
        if let RecordUse::Installed { from } = record_use {
            // validity: every recorded read must read the same in THIS session
            let stale = stale_elsewhere.or_else(|| self.first_stale_read(&rkey, true));
            if let Some(r) = stale {
                // (of a read of an order: the first two that no longer stand so, not the whole list)
                let out = (r.kind == crate::records::ReadKind::Standing)
                    .then(|| crate::incr::standing_in(&self.globals))
                    .and_then(|place| crate::incr::out_of_order(&r.name, place));
                let why = NotUsed::Stale {
                    read: r.kind,
                    name: match out {
                        Some((a, b)) => format!("{a} {b}"),
                        None => r.name.to_string(),
                    },
                };
                record_use = not_used(self, RecordUse::NotInstalled { from, why });
            }
        }
        (Some(rkey), record_use)
    }

    /// The first stale read of the record under `key`: among those that name something under this module's name if `own`, else among the others.
    fn first_stale_read(
        &mut self,
        key: &crate::records::RecordKey,
        own: bool,
    ) -> Option<crate::records::Read> {
        let record = self.pack.as_ref()?.pack.peek(key)?;
        self.row_index.catch_up(&self.table, &self.globals);
        let lookup = |n: &str| self.row_index.get(n);
        let is_own = |name: &str| {
            name.split(' ')
                .any(|it| it.starts_with(&*self.kernel_prefix))
        };
        let stale = |r: &&crate::records::Read| {
            let one = std::slice::from_ref(*r);
            crate::incr::first_stale_read(one, &lookup, &self.table, &self.globals).is_some()
        };
        let mut these = record.reads.iter().filter(|r| is_own(&r.name) == own);
        these.find(stale).cloned()
    }

    /// The key that this run gives `group` ([`Self::key_of`]). Under `--allow-holes`, over a pack of the cache directory, it is made of the key that the group has in a run without the
    /// flag. That one is noted in the pack, with whether the group's record is to be found under it.
    #[inline(never)]
    pub(super) fn key_and_look(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
        walked: Option<crate::incr::key::KeyParts>,
    ) -> Keyed {
        let without = (self.pack.as_ref()).and_then(|pf| pf.prefix_without_the_flag.as_ref());
        let mut keyed = self.key_of(tk, (group, walked), without.unwrap_or(&self.key_prefix));
        if let (Some(pf), Ok((Some(key), ..))) = (self.pack.as_mut(), &mut keyed)
            && pf.prefix_without_the_flag.is_some()
        {
            let plain = crate::records::RecordKey(key.0);
            let mut h = antt_text::hash::Sha256::new();
            h.bytes(b"with holes");
            h.bytes(&key.0);
            *key = h.finish();
            let own = crate::records::RecordKey(key.0);
            pf.key_without_the_flag = Some(plain);
            pf.found_without_the_flag =
                (pf.pack.peek(&own).is_none() && pf.pack.peek(&plain).is_some()).then_some(plain);
        }
        keyed
    }

    /// Whether one of `reads` names a definition that stands by its signature, something that rests on one, or a set with such a member.
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: it says under which key a record is kept"
    )]
    fn has_read_a_hole(&mut self, reads: &[crate::records::Read]) -> bool {
        use antt_terms::globals::ItemRef;
        if matches!(self.table.with_no_body(), [all, axioms] if all == axioms) {
            return false;
        }
        self.row_index.catch_up(&self.table, &self.globals);
        // (a constructor's name, and a read of an order, have several names with blanks between)
        let each = |names: &str| Vec::from_iter(names.split(' ').map(std::sync::Arc::<str>::from));
        // (what another module has made stays as it is while this one is read)
        let ((of, whole), own) = (&mut self.rests_on.whole, &*self.kernel_prefix);
        if of != own {
            (*of, *whole) = (own.to_string(), Default::default());
        }
        let new = reads.iter().filter(|read| !whole.contains(&read.name));
        let mut names = Vec::from_iter(new.flat_map(|read| each(&read.name)));
        let mut seen = Set::new();
        while let Some(name) = names.pop() {
            if whole.contains(&name) || !seen.insert(std::sync::Arc::clone(&name)) {
                continue;
            }
            // (a name that was found free can be that of a declaration further down)
            let item = item_named(&self.globals, &name).filter(|it| self.table.had_come(*it));
            let Some(item) = item else {
                let members = (self
                    .row_index
                    .get(&name)
                    .and_then(|row| self.table.filled(row)))
                .into_iter()
                .flat_map(|row| row.set.iter());
                let had = names.len();
                names.extend(
                    members.flat_map(|it| each(&self.table.stable_name(&self.globals, it.member))),
                );
                let members = &names[had..];
                if !(members.is_empty() || name.starts_with(own))
                    && members.iter().all(|it| whole.contains(it))
                {
                    whole.insert(name);
                }
                continue;
            };
            let is_a_hole =
                |d: &u32| self.table.assumed_as(*d).is_some() && !self.table.is_an_axiom(*d);
            if matches!(item, ItemRef::Def(d) if is_a_hole(&d.0))
                || (rests_on(&self.globals, &self.rests_on.known, item).iter()).any(is_a_hole)
            {
                return true;
            }
            if !name.starts_with(own) {
                whole.insert(name);
            }
        }
        false
    }

    /// The group's KEY over its scoped form, with the rows that it refers to and its extent: taken BEFORE the group is admitted, against the
    /// session exactly as the reuse rule will find it. A group with a scoping fault
    /// (`NoKey::Unbound`, `NoKey::UsesABlank`, `NoKey::BoundUnderItself`) has no key: it is a bug in antt (a checked
    /// file's groups are refused for it before this, `entry::check_group`; a module elaborated as an import is not checked),
    /// and such a group is admitted without a record rather than under a made-up key.
    /// Without a pack nothing is hashed, and `walked`, the entry's walk of this same group, is used if there is one.
    #[inline(never)]
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: the names of what a group refers to go into its key, and each of those rows becomes a read of the group's"
    )]
    pub(super) fn key_of(
        &self,
        tk: Toks<'_>,
        (group, walked): (&Scoped, Option<crate::incr::key::KeyParts>),
        prefix: &[u8],
    ) -> Keyed {
        let name_of = |gid: GlobalId| self.table.stable_name(&self.globals, gid);
        let budget = self.globals.limits().stack;
        // (only a pack is searched or filled by keys)
        let keyed = if self.pack.is_none() {
            let walk = || crate::incr::key::GroupKey::unhashed(tk, &name_of, budget);
            let walked = walked.map_or_else(|| walk().finish_checked(group), Ok);
            #[cfg(test)]
            crate::incr::key::is_as_hashed(&walked, tk, group, budget);
            walked
        } else {
            let mut context = self.key_context(prefix);
            // (its report and its reads differ where goals are only counted)
            if self.counts_goals && !group.holes(tk).is_empty() {
                context.extend_from_slice(b" goals counted");
            }
            crate::incr::key::GroupKey::begin(tk, &name_of, &context, budget).finish_checked(group)
        };
        #[cfg(test)]
        let keyed = match group.declared_names().first() {
            Some(t) if self.cx().faulted(FaultAt::KeyOutOfStack, tk.text(*t)) => {
                Err(crate::incr::key::NoKey::TooDeep(tk.span(*t)))
            }
            _ => keyed,
        };
        keyed
    }

    /// A group whose scoping `fault` leaves it no cache key, which is a bug in antt, is admitted
    /// without a record.
    fn admit_unkeyed(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
        fault: std::fmt::Arguments<'_>,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        debug_assert!(false, "{}: {fault}", group_name(tk, group));
        self.cache_note(format_args!(
            "{}: not cached, because of a bug in antt (please report it): {fault}, so this declaration has no cache key. It was checked as usual. Neither it nor its module's checked form is cached, so the module is elaborated from source on every run until the bug is fixed.",
            group_name(tk, group)
        ));
        // (what it reads goes into no group's record: the module is written no artifact)
        self.reads_missing.get_or_insert_with(|| {
            format!(
                "`{}` has no cache key (a bug in antt, please report it: one of its variables is wrongly scoped)",
                crate::names::shown(&group_name(tk, group))
            )
        });
        self.admit_group(tk, scope, group, declared)
    }

    /// The module gets no file for the limit `which` ([`Self::limit_felt`]). Of several the one is kept that a verdict goes by.
    pub(super) fn feels(&mut self, which: Limit) {
        if (self.limit_felt).is_none_or(|felt| which.rank() < felt.rank()) {
            self.limit_felt = Some(which);
        }
    }

    /// [`Self::admit_recording`] for a session that records.
    #[inline(never)]
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "the cache's own code: the recorder's bracket round a group: it gathers the traces of what the group has just admitted and the hashes of its reads"
    )]
    pub(super) fn admit_recorded(
        &mut self,
        tk: Toks<'_>,
        scope: &mut GlobalTable,
        group: &Scoped,
        declared: &Declared,
        keyed: Keyed,
        judged: Option<(Option<crate::records::RecordKey>, RecordUse)>,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        // timed for the cache-debug line (crate::incr::reuse::PackStats::lookup_micros): from
        // here to the install or the elaboration. (The key's walk came before: [`Self::key_of`].)
        let mut bookkeeping = Some(std::time::Instant::now());
        let (key, referenced, extent) = match keyed {
            Ok(parts) => parts,
            // (it is elaborated all the same, and refused there if it is too deep for that too)
            Err(crate::incr::key::NoKey::TooDeep(_)) => {
                self.cache_note(format_args!(
                    "{}: no record, and no artifact for its module or the modules that import it: it is nested too deep for the stack left where its cache key is taken; it was checked as usual (a run with more stack left records it)",
                    group_name(tk, group)
                ));
                // (its reads are in no record, and a run with more stack would give it a key: so
                // the module gets no artifact, as when the stack was felt)
                self.feels(Limit::Stack);
                return self.admit_group(tk, scope, group, declared);
            }
            Err(crate::incr::key::NoKey::Unbound(id, at)) => {
                let fault = format_args!(
                    "the variable at {} refers to a binder that is not among the binders around it: the binder {}",
                    at.in_words(),
                    tk.described(id)
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
            Err(
                crate::incr::key::NoKey::UsesABlank(at)
                | crate::incr::key::NoKey::NoListOfArguments(at),
            ) => {
                let fault = format_args!(
                    "the variable at {} refers to a binder of another kind",
                    at.in_words()
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
            Err(crate::incr::key::NoKey::BoundUnderItself(name)) => {
                let fault = format_args!(
                    "the name at {} is bound again inside its own binder's scope",
                    name.in_words()
                );
                return self.admit_unkeyed(tk, scope, group, declared, fault);
            }
        };
        // (a function that is cut off at an `open` line goes by the line's name, as a line of a block does)
        let name = match declared.ahead {
            true => tk.text(the_line_ahead(group)).to_string(),
            false => group_name(tk, group),
        };
        // the read recorder brackets the group (crate::incr): everything its elaboration
        // and its items' checks read of OTHER declarations, sealed under the group's name
        let may_keep_a_refusal = self.pack.is_some()
            && matches!(group.kind, ScopedKind::Function { .. })
            && !declared.ahead;
        let limits_alone = self.recorder.keeps_limits_alone();
        self.recorder = crate::incr::Recorder::keeping_a_refusal(may_keep_a_refusal)
            .of_limits_alone(limits_alone);
        let ran = (self.ahead.resumed.as_mut()).and_then(|it| it.recorder.take());
        let referenced = if ran.is_some() || limits_alone {
            Vec::new()
        } else {
            referenced
        };
        if let Some(ran) = ran {
            self.recorder = ran;
        }
        // its scope-level reads: every global it refers to, with that global's interface-record
        // hash; constructor spellings with their candidate sets
        for gid in referenced {
            self.recorder.scope(
                self.table.stable_name(&self.globals, gid),
                self.table.rhash(&self.globals, gid),
            );
        }
        let own_key = key.map(|key| crate::records::RecordKey(key.0));
        let resumed = self.ahead.resumed.as_mut();
        let promised = (resumed.as_ref()).map(|it| (it.row, it.items.clone()));
        let (rkey, mut record_use) =
            judged.unwrap_or_else(|| (own_key, resumed.expect("judged").record_use.clone()));
        let not_used = |s: &Self, record: RecordUse| {
            s.cache_note(format_args!("{}: not reused — {}", name, record.said()));
            record
        };
        if let RecordUse::Installed { from } = record_use {
            // the record is to be used: move its mark and take it out to install from
            let (rkey, own_key) = rkey.zip(own_key).expect(KEYED);
            let record = self
                .pack
                .as_mut()
                .and_then(|pf| pf.pack.lend(&rkey))
                .expect("found above");
            if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
                pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
            }
            let reports = self.decls.len();
            let installed = self.install(tk, scope, group, &record, &extent, declared);
            let reads = record.reads.clone();
            if let Some(pf) = self.pack.as_mut() {
                pf.pack.take_back(record);
            }
            match installed {
                Ok(entered) => {
                    if let Some(pf) = self.pack.as_mut() {
                        pf.dirty |= pf.pack.keep_as(&rkey, own_key);
                    }
                    for d in &mut self.decls[reports..] {
                        d.record = record_use.clone();
                    }
                    let admitted =
                        (self.decls[reports..].iter()).all(|d| d.status != Status::Rejected);
                    self.cache_note(format_args!(
                        "{name}: reused ({})",
                        match admitted {
                            true if declared.ahead => "the fields that it opens",
                            true => "items admitted on trust",
                            false => "its refusal",
                        }
                    ));
                    self.group_reads.push(crate::incr::GroupRecord {
                        name,
                        key,
                        admitted,
                        // (a group that felt the limit gets no record to install)
                        felt_the_limit: false,
                        installed: true,
                        reads,
                    });
                    return Ok(entered);
                }
                Err(crate::incr::reuse::Declined(why)) => {
                    // (whatever of it went into the kernel comes out again, and the group
                    // is elaborated as if it had no record)
                    self.next_unit(false);
                    let why = NotUsed::Declined(why);
                    record_use = not_used(self, RecordUse::NotInstalled { from, why });
                }
            }
        }
        let before = (
            self.table.items_so_far(&self.globals),
            (),
            (),
            self.table.mark(),
            self.decls.len(),
        );
        let caught_before = self.caught.borrow().len();
        if let (Some(pf), Some(t)) = (self.pack.as_mut(), bookkeeping.take()) {
            pf.stats.lookup_micros += t.elapsed().as_micros() as u64;
        }
        if !limits_alone {
            self.table.watch_rows();
        }
        #[cfg(test)]
        let planted = self
            .cx()
            .faulted(FaultAt::UnrecordedRead, &group_name(tk, group));
        #[cfg(test)]
        if planted {
            let _ = self.table.find_row(|row| row.name == "unread");
        }
        let result = self.admit_group(tk, scope, group, declared);
        let broke = self.recorder.take_what_broke();
        (broke.iter()).for_each(|it| self.cx().caught(CaughtDuring::PrintingWhatWasBuilt, it));
        let mut looked_at = self.table.rows_watched();
        let [there, aside_there] = (self.ahead.resumed.as_mut())
            .map_or(Default::default(), |it| std::mem::take(&mut it.watched));
        looked_at.extend(there);
        if self.ran_past_a_promise(before.4) {
            return result;
        }
        for d in &mut self.decls[before.4..] {
            d.record = record_use.clone();
        }
        let bookkeeping = std::time::Instant::now();
        // the items this group admitted (its declarations', and the derived and auxiliary items
        // generated for them): their admission traces are reads; their names are "own",
        // filtered from the reads
        let (g, hashes) = (&self.globals, self.table.hashes(&self.globals));
        let mut own: Vec<std::sync::Arc<str>> = Vec::new();
        let came_with_it = (promised.iter().flat_map(|it| &it.1)).filter_map(|d| g.def(*d));
        let mut came = self.table.came_since(g, before.0);
        came.retain(|it| !self.table.is_anothers(*it));
        let held = crate::artifact::Own::of(came.iter().copied());
        let in_place = crate::elab::parts::definitions(&came).filter_map(|d| g.def(d));
        for d in came_with_it.chain(in_place) {
            _ = self.recorder.kernel(hashes, &d.trace);
            own.push(std::sync::Arc::clone(&d.name));
        }
        for x in held.datas(g) {
            _ = self.recorder.kernel(hashes, &x.trace);
            own.extend(x.sorts.iter().map(|s| std::sync::Arc::clone(&s.name)));
            // its constructors, by the qualified stable name crate::incr gives them
            own.extend(
                x.cons
                    .iter()
                    .map(|c| std::sync::Arc::from(format!("{} {}", x.sorts[0].name, c.name))),
            );
        }
        for r in held.records(g) {
            _ = self.recorder.kernel(hashes, &r.trace);
            own.push(std::sync::Arc::clone(&r.name));
        }
        // whether everything the group declared was ADMITTED by the kernel, is an axiom, or stands in by its
        // signature under `--allow-holes`: only such a group will ever be written as a record (a
        // rejected one is elaborated afresh every run, but for `kept` below); kept here
        // either way, for the equivalence test's coverage checks
        let admitted = result.is_ok()
            && self.decls[before.4..].iter().all(|d| {
                (d.status == Status::Admitted && !d.assumed)
                    || crate::incr::reuse::is_an_axiom(d)
                    || crate::incr::reuse::stands_by_its_signature(d)
            });
        // Or whether what was not admitted of it was plainly skipped. Such a group has no record either, but its module's checked file keeps its report, and is held by its reads:
        // so they are to be whole, as an admitted group's are.
        let skipped = !admitted
            && self.decls[before.4..].iter().all(|d| {
                (d.status == Status::Admitted && !d.assumed)
                    || crate::incr::reuse::is_an_axiom(d)
                    || crate::incr::reuse::is_plainly_skipped(d)
            });
        // (the group's reads are taken out whole; what is read between groups goes into a value
        // that the next group replaces)
        let next = crate::incr::Recorder::enabled().of_limits_alone(limits_alone);
        let mut read = std::mem::replace(&mut self.recorder, next);
        // Or whether it is a refusal that a record keeps. On the way to a refusal not every look at a row is recorded, so each row that was looked at counts as read.
        let for_words = read.take_for_words().filter(|for_words| {
            matches!(&self.decls[before.4..], [d] if crate::incr::reuse::is_refused_by_tactics(d)
                && (group.sealing.no_help || unfolding_help::asked_by(d).is_empty()))
                && (for_words.felt_the_limit()).is_none_or(|limit| limit == Limit::Steps)
                && self.caught.borrow().len() == caught_before
        });
        let mut kept = for_words.is_some();
        // every row that the elaboration looked at is a read, with the exceptions that the watch below
        // names. Hashed now, when every other group's row is whole.
        let own_rows: std::collections::BTreeSet<GlobalId> =
            (self.table.entered_since(before.3).iter().copied())
                .chain(promised.iter().map(|it| it.0))
                .collect();
        if admitted || skipped || kept {
            let mut aside = self.table.rows_watched_aside();
            aside.extend(aside_there);
            let watched = looked_at.iter().chain(&aside).map(|(id, _)| GlobalId(*id));
            let for_words = for_words.iter().flat_map(|it| it.rows_looked_at());
            let of_a_refusal = watched.chain(for_words).filter(|_| kept);
            for id in read.rows_looked_at().into_iter().chain(of_a_refusal) {
                let file = self.table.whether_it_waits_or_not(id).site.file;
                if !own_rows.contains(&id) && file != PRIM_FILE && file != DERIVE_LIB_FILE {
                    read.scope(
                        self.table.stable_name(&self.globals, id),
                        self.table.rhash(&self.globals, id),
                    );
                }
            }
        }
        // a group whose elaboration depended on how much was left before a limit gets no record, so
        // that every run that would write the module's artifact elaborates it and is told again
        if self.decls[before.4..].iter().all(|d| d.errors.is_empty()) {
            read.nothing_is_refused();
        }
        let felt = read.felt_the_limit();
        own.extend(read.take_lifted());
        let mut reads = read.seal_so(&own, (&self.table, &self.globals), key.is_some());
        if let Some(for_words) = for_words {
            use crate::records::{Read, ReadKind};
            let mut all: Vec<Read> = reads.to_vec();
            all.extend(
                for_words
                    .seal(&own, &self.table, &self.globals)
                    .iter()
                    .cloned(),
            );
            // (The words tell a hole, a refused body and an axiom apart, and no read of a body does. An axiom's row says what it is.)
            self.row_index.catch_up(&self.table, &self.globals);
            let bodies = all.iter().filter(|r| r.kind == ReadKind::Body);
            let none = |r: &&Read| {
                (self.globals.lookup(&r.name)).is_some_and(|d| self.table.assumed_as(d.0).is_some())
            };
            let rows: Vec<_> = (bodies.filter(none).map(|r| self.row_index.get(&r.name))).collect();
            kept = (rows.iter()).all(|row| row.is_some_and(|g| self.table.get(g).axiom));
            all.extend(rows.into_iter().flatten().map(|g| Read {
                kind: ReadKind::Scope,
                name: self.table.stable_name(&self.globals, g),
                hash: self.table.rhash(&self.globals, g),
            }));
            let mut listed = Set::new();
            all.retain(|r| listed.insert(r.clone()));
            reads = all.into();
        }
        // each row handed out must be the group's own, the build's (prelude, derivation library) or a
        // recorded read; a refused group is not held to this. Any other row is a read
        // that nobody recorded, a bug in antt: what is saved would not go stale when that row changes.
        let mut unrecorded = None;
        if (admitted || skipped) && !limits_alone {
            let recorded: crate::hash::Set<&str> = (reads.iter())
                .filter(|r| r.kind == crate::incr::ReadKind::Scope)
                .map(|r| &*r.name)
                .collect();
            for (id, place) in looked_at {
                let id = GlobalId(id);
                let file = self.table.whether_it_waits_or_not(id).site.file;
                if own_rows.contains(&id) || file == PRIM_FILE || file == DERIVE_LIB_FILE {
                    continue;
                }
                let row = self.table.stable_name(&self.globals, id);
                if !recorded.contains(&*row) {
                    unrecorded.get_or_insert_with(|| {
                        format!(
                            "antt used `{row}` without recording that `{}{name}` depends on it (at {place} in antt's own source)",
                            self.kernel_prefix
                        )
                    });
                }
            }
        }
        // (On the way to a refusal antt has never been held to this. So it is no fault there: the group's skips count as refusals, which every run makes anew.)
        if skipped && unrecorded.take().is_some() {
            let names = self.decls[before.4..].iter().map(|d| d.name.clone());
            self.skipped_on_reads_unknown.extend(names);
        }
        if let Some(fault) = &unrecorded {
            #[cfg(not(test))]
            let planted = false;
            debug_assert!(
                planted,
                "internal error: {fault}. Read that row through `Seen::row` at that place instead."
            );
            // (said once a module: one place in antt that forgets a read can touch every group)
            if self.reads_missing.is_none() {
                crate::report::say(format_args!(
                    "antt: `{}{name}` was checked and accepted, but it is NOT cached because of a bug in antt: {fault}. Until the bug is fixed, this module and the modules that import it are checked from source on every run. Your files are not at fault. Please report this line to antt's owners. Other declarations in this module with the same fault are not listed.",
                    self.kernel_prefix
                ));
            }
            self.reads_missing
                .get_or_insert_with(|| format!("{fault} (a bug in antt, please report it)"));
        }
        // (a run that stopped on a bug of antt's handed its reads to nobody)
        let a_run_stopped = admitted && self.caught.borrow().len() > caught_before;
        if a_run_stopped {
            self.cache_note(format_args!(
                "{name}: no record, and no artifact for its module: an internal check failed in a run of it, and what that run read is lost"
            ));
            self.reads_missing.get_or_insert_with(|| {
                format!(
                    "an internal check failed while `{}` was elaborated",
                    crate::names::shown(&name)
                )
            });
        }
        if let Some(which) = felt.filter(|it| it.is_stated_in_a_file()) {
            let both = self.felt_as_stated.into_iter().chain([which]);
            self.felt_as_stated = both.min_by_key(|limit| limit.rank());
            self.cache_note(format_args!(
                "{name}: no record: the limit `{}` was met or nearly met in its check, so the result holds for this run's value of that limit alone",
                which.name()
            ));
        } else if let Some(which) = felt {
            self.feels(which);
            self.cache_note(format_args!(
                "{name}: no record, and no artifact for its module or the modules that import it: close to a limit that no file states (the stack that was left, say), part of it or of its report was cut short or left out, so the result holds for this run's limits only (a run with more room makes it whole, and cacheable)"
            ));
        }
        // the group's RECORD, for the runs after this one (crate::incr::reuse)
        if (admitted || kept)
            && felt.is_none()
            && unrecorded.is_none()
            && !a_run_stopped
            && self.pack.is_some()
            && result.is_ok()
        {
            let bf = crate::incr::reuse::Before {
                items: came,
                rows: before.3,
                decls: before.4,
                promised,
            };
            let refused_at = kept.then(|| begins_at(tk, &extent));
            // (what no hole has touched is what a run without `--allow-holes` would record, and goes under its key)
            let plain = (self.pack.as_ref())
                .and_then(|pf| pf.key_without_the_flag)
                .filter(|_| !self.decls[before.4..].iter().any(DeclReport::stands_in))
                .filter(|_| !self.has_read_a_hole(&reads));
            let own_key = own_key.expect(KEYED);
            let made = crate::incr::reuse::make_record(
                antt_text::hash::Digest(plain.unwrap_or(own_key).0),
                reads.clone(),
                &self.globals,
                &self.table,
                scope,
                &bf,
                &self.decls[before.4..],
                self.file,
                extent,
                (self.encode, &self.lists),
                &self.kernel_prefix,
                refused_at,
            );
            #[cfg(test)]
            let made = match self.cx().faulted(FaultAt::RecordNotReadBack, &name) {
                true => Err(crate::incr::reuse::NoRecord::NotReadBack(
                    "a test's fault".into(),
                )),
                false => made,
            };
            match made {
                Ok(mut record) => {
                    if declared.ahead {
                        let named = |g| self.table.stable_name(&self.globals, g).to_string();
                        let names = |fields: &crate::scope::FieldsOpened| -> serde_json::Value {
                            let one = |f: &crate::scope::FieldOpened| {
                                let fixity = f.fixity.as_ref().map(crate::artifact::fixity_json);
                                serde_json::json!([f.row.map(named), f.labels, fixity])
                            };
                            fields.iter().map(one).collect()
                        };
                        record.report.0 = self.fields_opened.as_ref().map(names).into();
                    }
                    if let Some(pf) = self.pack.as_mut() {
                        // (an older one under the run's own key would be found first)
                        if plain.is_some() {
                            pf.pack.remove(&own_key);
                        }
                        pf.pack.put(record);
                        pf.dirty = true;
                        pf.stats.made += 1;
                    }
                }
                Err(crate::incr::reuse::NoRecord::Unrecordable(why)) => {
                    self.cache_note(format_args!("{name}: no record — {why}"))
                }
                Err(crate::incr::reuse::NoRecord::NotReadBack(why)) => {
                    self.caught.borrow_mut().push(crate::report::Caught {
                        declaration: name.clone(),
                        during: CaughtDuring::ReadingBackWhatTheCacheWrote,
                        what: why.to_string(),
                    });
                    self.not_read_back += 1;
                    let prefix = &self.kernel_prefix;
                    match self.not_read_back {
                        1..=3 => crate::report::say(format_args!(
                            "antt: {prefix}{name}: checked as usual, but NOT cached: antt's cache writer and reader disagree about it ({why}). It will be elaborated again next run. This is a bug in antt, not in the file: please report this line."
                        )),
                        4 => crate::report::say(format_args!(
                            "antt: {prefix}{name}: NOT cached for the same kind of reason, and further declarations of this file like it are not listed."
                        )),
                        _ => {}
                    }
                }
            }
        }
        if let Some(pf) = self.pack.as_mut() {
            pf.stats.make_micros += bookkeeping.elapsed().as_micros() as u64;
        }
        self.group_reads.push(crate::incr::GroupRecord {
            name,
            key,
            admitted,
            felt_the_limit: felt.is_some(),
            installed: false,
            reads,
        });
        result
    }
}

/// Where a group begins in its text: the byte, and how many lines and characters of its line stand before it.
pub(super) fn begins_at(tk: Toks<'_>, extent: &crate::incr::key::Extent) -> [usize; 3] {
    let before = tk.src().get(..extent.bytes.0 as usize).unwrap_or_default();
    let column = before
        .rsplit('\n')
        .next()
        .map_or(0, |line| line.chars().count());
    [before.len(), before.matches('\n').count(), column]
}

/// The name a group is reported under in records and cache notes: its declared name, a mutual
/// block as "(mutual)", an `open` by its first opened name.
pub(super) fn group_name(tk: Toks<'_>, group: &Scoped) -> String {
    match &group.kind {
        ScopedKind::Function { name, .. } => tk.text(*name).to_string(),
        ScopedKind::Data(d) => tk.text(d.name).to_string(),
        ScopedKind::Record(r) => tk.text(r.name).to_string(),
        ScopedKind::Mutual(_) => "(mutual)".to_string(),
        ScopedKind::Open { names, defines, .. } => (names.first().map(|first| first.name))
            .or(*defines)
            .map_or(String::new(), |name| tk.text(name).to_string()),
        ScopedKind::Ruleset { name, .. } => tk.text(*name).to_string(),
    }
}

/// Save a record pack (the checked file's or a module's) and report it ([`pack_saved`]).
pub(super) fn save_pack(
    module: &str,
    pf: crate::incr::reuse::PackFile,
    cache: Option<&Cache>,
) -> Option<PackLost> {
    let at_stake = pf.stats.made + pf.stats.dropped;
    pack_saved(module, at_stake, pf.save(), cache)
}

/// Then nothing of the module is cached. (What was not read back is left out already.)
pub(super) fn a_check_failed(caught: &std::cell::RefCell<Vec<crate::report::Caught>>) -> bool {
    (caught.borrow().iter()).any(|it| it.during != CaughtDuring::ReadingBackWhatTheCacheWrote)
}

/// The entry on a report's list of what was caught for [`PackLost::NotReadBack`].
pub(super) fn records_not_read_back(what: String) -> crate::report::Caught {
    crate::report::Caught {
        declaration: "(module)".to_string(),
        during: CaughtDuring::ReadingBackWhatTheCacheWrote,
        what,
    }
}

/// What a record pack's save came to: [`pack_note`] reports it under `ANTT_CACHE_DEBUG`. Returns
/// [`PackLost::Unwritten`] when the save failed and the check had
/// made or dropped records (`at_stake`), and `None` when it had not. A pack that was only to renew marks or
/// to age its dead records loses little: a record whose mark was due may be dropped within ten
/// rewrites of this use (`crate::records::REFRESH_AFTER`), and is then made again. One that its own read-back
/// refused is an antt bug, which `pack_note` says, whatever was at stake: [`PackLost::NotReadBack`].
fn pack_saved(
    module: &str,
    at_stake: usize,
    saved: std::io::Result<crate::incr::reuse::PackStats>,
    cache: Option<&Cache>,
) -> Option<PackLost> {
    pack_note(module, &saved);
    match (&saved, cache) {
        (Err(e), _) if e.kind() == std::io::ErrorKind::InvalidData => {
            Some(PackLost::NotReadBack(e.to_string()))
        }
        (Err(e), Some(cache)) if at_stake > 0 => {
            Some(PackLost::Unwritten(format!("{}: {e}", cache.dir.display())))
        }
        _ => None,
    }
}

impl PackSaver {
    pub(super) fn new() -> PackSaver {
        PackSaver {
            in_flight: None,
            not_read_back: Vec::new(),
        }
    }

    /// Keeps what is to be told of the save of `module`'s pack: the first failure to write in `unwritten`, and every pack that was not read back in
    /// [`PackSaver::not_read_back`].
    pub(super) fn keep(
        &mut self,
        module: &str,
        lost: Option<PackLost>,
        unwritten: &mut Option<String>,
    ) {
        match lost {
            Some(PackLost::Unwritten(why)) => {
                unwritten.get_or_insert(why);
            }
            Some(PackLost::NotReadBack(what)) => {
                self.not_read_back.push((module.to_string(), what))
            }
            None => {}
        }
    }

    /// Save `pf`. What is to be told of a save that failed is kept ([`PackSaver::keep`]).
    pub(super) fn save(
        &mut self,
        module: &str,
        pf: crate::incr::reuse::PackFile,
        cache: Option<&Cache>,
        unwritten: &mut Option<String>,
    ) {
        self.finish(cache, unwritten);
        // (a pack that is not to be written: no thread for it)
        if cache.is_none_or(|c| c.threads == 0) || !pf.to_be_written() {
            self.keep(module, save_pack(module, pf, cache), unwritten);
            return;
        }
        let at_stake = pf.stats.made + pf.stats.dropped;
        // (handed over through a slot, so that a thread the system refuses leaves the pack here:
        // helper threads are speed, not meaning, as for the checking pool)
        let slot = std::sync::Arc::new(std::sync::Mutex::new(Some(pf)));
        let theirs = std::sync::Arc::clone(&slot);
        let spawned = std::thread::Builder::new()
            .name("antt-pack-save".to_string())
            .spawn(move || {
                let pf = theirs
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .take()
                    .expect("the pack is in the slot until this thread takes it");
                pf.save()
            });
        match spawned {
            Ok(saving) => self.in_flight = Some((module.to_string(), at_stake, saving)),
            Err(_) => {
                let pf = slot
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .take()
                    .expect("a thread that never started took nothing");
                self.keep(module, save_pack(module, pf, cache), unwritten);
            }
        }
    }

    /// Wait for the save in flight, if any, and report it.
    pub(super) fn finish(&mut self, cache: Option<&Cache>, unwritten: &mut Option<String>) {
        if let Some((module, at_stake, saving)) = self.in_flight.take() {
            let saved = saving
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            let lost = pack_saved(&module, at_stake, saved, cache);
            self.keep(&module, lost, unwritten);
        }
    }
}

impl Drop for PackSaver {
    fn drop(&mut self) {
        // (an unwind past the module loop: the file is written whole or not at all, unreported)
        if let Some((_, _, saving)) = self.in_flight.take() {
            let _ = saving.join();
        }
    }
}

/// A line on stderr under `ANTT_CACHE_DEBUG`, once per file whose record pack was in use: how
/// many groups were installed from records and how many recorded, the time spent finding,
/// validating and making records, and the pack's write time and size (or why it was not
/// written); crate::incr::reuse::PackStats says exactly what is and is not counted. A pack that
/// its own read-back refused is reported whatever the environment.
fn pack_note(module: &str, saved: &std::io::Result<crate::incr::reuse::PackStats>) {
    if let Err(e) = saved
        && e.kind() == std::io::ErrorKind::InvalidData
    {
        let of = if module.is_empty() {
            "the file".to_string()
        } else {
            module.to_string()
        };
        crate::report::say(format_args!(
            "antt: the verdicts on {of} stand, but its declaration records were NOT cached: antt's cache writer and reader disagree about them ({e}). Its declarations will be elaborated again next run. This is a bug in antt, not in the file: please report this line."
        ));
        return;
    }
    if std::env::var_os("ANTT_CACHE_DEBUG").is_none() {
        return;
    }
    let stats = match saved {
        Ok(stats) => stats,
        Err(e) => {
            crate::report::say(format_args!(
                "antt: cache: {module}: record pack not written: {e}"
            ));
            return;
        }
    };
    let pack = if stats.written {
        format!(
            "pack of {} record(s) encoded and written in {:.1} ms ({} bytes)",
            stats.records,
            stats.save_micros as f64 / 1000.0,
            stats.bytes
        )
    } else {
        "pack unchanged".to_string()
    };
    crate::report::say(format_args!(
        "antt: cache: {module}: {} group(s) reused from records, {} new record(s) made; pack read in {:.1} ms, {:.1} ms finding and validating records, {:.1} ms making them; {pack}",
        stats.installed,
        stats.made,
        stats.open_micros as f64 / 1000.0,
        stats.lookup_micros as f64 / 1000.0,
        stats.make_micros as f64 / 1000.0,
    ));
}
