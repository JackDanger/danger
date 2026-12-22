// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cached files: their keys and markers, what they are judged by, and loading them.

use super::*;

impl Elaborating {
    /// The state an ENTRY's declaration groups are admitted into: the file a check names
    /// ([`check_entry_file`]) or a module another front end submits group by group
    /// (session/entry.rs). `module`: its name, the prefix of its kernel names.
    pub(super) fn for_entry(
        t: EntryTables,
        module: &str,
        fault: TestFault,
        opts: &CheckOptions,
    ) -> Elaborating {
        Elaborating {
            file: FileId(0),
            globals: t.globals,
            table: t.table,
            recorder: recorder_for(opts, Gather::Nothing),
            kept: Default::default(),
            door: Default::default(),
            next_rebinds: Vec::new(),
            next_binds: Default::default(),
            next_walked: None,
            next_patterns_read: Vec::new(),
            next_blocks_bind: Vec::new(),
            sealed_as: None,
            free_names: Vec::new(),
            row_index: crate::incr::NameIndex::default(),
            group_reads: Vec::new(),
            looked_at: Default::default(),
            asked_outside: Default::default(),
            walked: Vec::new(),
            header_warnings: Vec::new(),
            tactic_calls: None,
            covered: Vec::new(),
            brought_as_path: Vec::new(),
            names_pass: Default::default(),
            instances_pass: Vec::new(),
            instances: Vec::new(),
            instances_read: Default::default(),
            instances_brought: 0,
            unscoped_instances: Vec::new(),
            qualifiers_like_modules: Default::default(),
            reads_missing: None,
            skipped_on_reads_unknown: Default::default(),
            key_prefix: key_prefix(opts),
            units: Vec::new(),
            pack: None,
            encode: opts.item_encoder,
            lists: Default::default(),
            groups: Vec::new(),
            loader: None,
            not_entered: None,
            opened_late: Default::default(),
            came_upon: None,
            not_read_back: 0,
            limit_felt: None,
            felt_as_stated: None,
            decls: Vec::new(),
            info: Vec::new(),
            open_refused: false,
            question_met: None,
            fields_opened: None,
            group_is_built: false,
            note_types: opts.record_info,
            counts_goals: false,
            no_advice: false,
            for_a_print: false,
            whole_types: opts.whole_types.map(crate::elab::HoverRoom::new),
            filled: Vec::new(),
            gather: Gather::Nothing,
            reported: Set::default(),
            kernel_prefix: format!("{module}."),
            rests_on: RestsOn::default(),
            prim: Some(t.prim),
            signatures: t.signatures,
            allow_holes: opts.allow_holes,
            fault,
            caught: Default::default(),
            block_uses: opts.for_a_report.then(Default::default),
            in_a_trial: None,
            most_levels: 0,
            opened_here: std::sync::Arc::new([]),
            stands_here: Default::default(),
            judging_a_probe: None,
            shares: Default::default(),
            ahead: Default::default(),
            checks: None,
            may_cite: None,
            privacy: None,
        }
    }
}

/// The read recorder for the file being checked: recording when a cache directory is in use
/// (a file's records are only ever looked up in one; a run without the cache keys and records nothing).
pub(super) fn recorder_for(opts: &CheckOptions, gather: Gather) -> crate::incr::Recorder {
    // (a session that records all hover types — the editor's, `antt info`'s — keeps no records of
    // the file: a record would carry no hover entries to reproduce; nor does one whose
    // [`EntryFile::gather`] is not `Nothing`)
    if opts.cache.is_some() && opts.has_records() && gather == Gather::Nothing {
        crate::incr::Recorder::enabled()
    } else {
        crate::incr::Recorder::default()
    }
}

/// The read recorder for the modules of the import graph: recording whenever a cache directory
/// is in use, an editor's session included. An import is elaborated without hover types in
/// every session, so it reads the same and its artifact lists every read whichever session wrote
/// it; an editor's session that records all types leaves its record pack alone ([`uses_record_packs`]).
pub(super) fn import_recorder_for(opts: &CheckOptions) -> crate::incr::Recorder {
    if opts.cache.is_some() {
        crate::incr::Recorder::enabled()
    } else {
        crate::incr::Recorder::default()
    }
}

/// Whether this session opens an import's record pack, to install groups from it and write it
/// back: not an editor's that records all types, nor one that gathers ([`Road::Gathering`]), nor one whose host wants none.
/// A named text that gathers reads its own, and does not write it.
pub(super) fn uses_record_packs(opts: &CheckOptions, road: Road<'_>, m: &DepModule) -> bool {
    let named = road.named() == Some(&m.text.name);
    (opts.keeps_records)(&m.text.name, named || m.artifact_found())
        && !(named && opts.no_advice)
        && match road {
            Road::Gathering(_) => false,
            Road::Named(_, told) if told.gather.get() != Gather::Nothing => named,
            _ => opts.has_records(),
        }
}

/// What a session's options fix for every group key (crate::incr): the kernel build (`artifact::kernel_id`), the
/// native extensions enabled, `allow_holes`, and the resource limits (budget
/// verdicts are functions of them; a group refused at a limit is never written as a record —
/// its `GroupRecord` says `admitted: false`). And the room of the session's term arena, which is no
/// task's limit: so that a run takes no work from one whose arena had other room.
///
/// The options, the limits and the arena's room are each taken apart with every field named and no `..`: whoever adds a field must say here (and, of an option, in `standing::key`)
/// whether it goes into the key, and ask whether a checked file must state it too (`Header::not_for`, `not_without`, `not_without_holes`: nothing but
/// this sentence ties a field to those), or why neither.
pub(super) fn key_prefix(opts: &CheckOptions) -> Vec<u8> {
    key_prefix_under(opts, opts.allow_holes)
}

/// [`key_prefix`] for a session under `opts` with `--allow-holes` (`allow_holes`) or without it, whatever `opts` says of that.
pub(super) fn key_prefix_under(opts: &CheckOptions, allow_holes: bool) -> Vec<u8> {
    let CheckOptions {
        // (`key_context`'s `types=` holds `note_types`, and a group whose types are recorded saves no record)
        record_info: _,
        // nothing of it goes into the cache
        for_a_report: _,
        // in `key_context`, of the modules in which it acts
        implicits_shown: _,
        // the file in which it acts has no records
        no_advice: _,
        // a record holds goals and notes as they were shown. (A checked file holds notes alone, which are true in either form, and no count goes by it.)
        folds,
        // a refusal that is kept holds what these ask for
        heads,
        parts_of_the_goal,
        // it acts only in such a group
        whole_types: _,
        // a group of which types are recorded has no record
        types_within: _,
        computed_types: _,
        normal_form_of: _,
        limits,
        // the parameter of that name stands for it
        allow_holes: _,
        // it decides what is taken from below, which counts as what lies below does
        interfaces: _,
        natives,
        // These five say where saved results lie and which are read or written. They should change how a result is reached and never the result. Tests hold
        // that; no type does
        cache: _,
        cache_below: _,
        carry: _,
        keeps_records: _,
        keeps_files: _,
        // antt-text's, unless a test puts a wrong one in its place
        item_encoder: _,
        // It says which modules are opened. It should not change what a group elaborates to, though a run that leaves modules unopened gives its items other numbers
        session_wanted: _,
        by_statement: _,
        // in the key of a group with a hole (`Elaborating::key_of`); a file's goals say whether they were only counted
        shows_goals: _,
        // the list is made of the text, and is in no group's record; a file says whether it has one
        lists_tactics: _,
        // What they answer is in the reads
        passes: _,
        // It is told what has happened, between two modules, and gives nothing back
        progress: _,
        // who does the work shows in nothing that is kept
        places: _,
        // (a checked file has it in the hash of its source: `DepGraph::kernel`)
        kernel,
        // It is read only where a module's report is complete ([`ModuleReport::not_accepted`])
        axioms: _,
    } = opts;
    let antt_terms::store::Limits {
        max_bytes,
        // An address of this thread, no plain setting. A run with less stack can take a record that it could not have made: a known fault
        stack: _,
        max_steps,
        arena,
    } = limits;
    let antt_terms::syntax::ArenaCapacity {
        nodes,
        runs,
        interned,
    } = crate::artifact::arena_asked_for(*arena);
    let build = crate::artifact::kernel_id();
    let folds = folds.map_or("", |_| " folds");
    let heads = heads.map_or("", |_| " heads");
    let by = kernel.map_or(String::new(), |it| format!(" by={:?}", it.name));
    let added_natives = added_natives(*natives);
    let parts = match parts_of_the_goal.is_empty() {
        true => String::new(),
        false => format!(" parts={parts_of_the_goal:?}"),
    };
    format!(
        "kernel={build} natives={natives:?} holes={allow_holes} max_bytes={max_bytes} max_steps={max_steps} arena_nodes={nodes} arena_runs={runs} arena_interned={interned}{folds}{heads}{parts}{by}{added_natives}"
    )
    .into_bytes()
}

/// A hash of what the native extensions state that the host has added to antt's own, enabled or not; empty if it added none.
/// A cached file's reads of their modules may not be asked again, so a file must not pass between registries that state different ones.
pub(super) fn added_natives(natives: antt_terms::native::NativeSet) -> String {
    // (in the list's order, by which their modules are checked)
    let (all, names) = (natives.registry(), natives.registry().names());
    let said = |(_, it): (_, antt_terms::native::ExtensionRef)| {
        let computes = it.scalar().map(|it| (it.sort(), it.ops()));
        let ships = (it.module(), it.children());
        format!("{:?}", (it.name(), it.requires(), computes, ships))
    };
    let all = names.iter().filter_map(|name| all.get(name));
    let added = Vec::from_iter(all.filter(|it| !it.1.comes_with_antt()).map(said));
    match added.is_empty() {
        true => String::new(),
        false => crate::artifact::sha256(format!("{names:?} {added:?}").as_bytes()),
    }
}

/// The record pack of the module `name` of `library`, for a check under `opts` over `cache`; and why there is no usable one, if there is none.
///
/// Under `--allow-holes` a record that a run WITHOUT the flag made may be installed too, held to its reads like any other: so the pack is told what such a record's key
/// begins with; and where the cache's own directory has no usable pack of the module, the module's pack in a directory below lends its records. (Where it has one, none below is read: an empty
/// pack hides a bad one below it, as a mark hides a checked file.) A run without the flag looks under its own key alone.
pub(super) fn pack_for(
    opts: &CheckOptions,
    cache: &Cache,
    name: &str,
    library: &str,
) -> (crate::incr::reuse::PackFile, Option<String>) {
    let (mut pf, mut why) =
        crate::incr::reuse::PackFile::open(cache.records_path_of(name), name, library);
    if opts.allow_holes {
        pf.prefix_without_the_flag = Some(key_prefix_under(opts, false));
        if why.is_some()
            && let Some((lent, by)) = below::pack_below(&opts.cache_below, name, library)
        {
            pf.pack.borrow_from(lent);
            pf.lent_by = Some(by);
            why = None;
        }
    }
    (pf, why)
}

/// Adds to `signatures` those of the modules loaded from the cache (`loaded`, by graph index) that a name of the checked file
/// leads into, each marked with its module's name, and those of their plug-ins' tactics: what hover shows of an imported name. A hover looks a signature up by the site of
/// a row of the resolution table and by nothing else. The rows are the scope checker's, and those that an editor makes of the
/// projections and labels that the elaborator recorded. So a module that no such row leads into is not parsed: a file's imports reach
/// many modules, and its names lead into few. A text that this thread's stack cannot parse, though the stack of the check that wrote
/// its cache file could, shows none.
pub(super) fn signatures_led_into(
    (resolutions, info, table): (&[Resolution], &[Info], &Table),
    signatures: &mut Map<Site, String>,
    graph: &DepGraph,
    loaded: &[usize],
    resolve: &mut Resolve<'_>,
    stack: antt_terms::StackBudget,
) {
    if loaded.is_empty() {
        return;
    }
    let mut led_into: crate::hash::Set<FileId> =
        (resolutions.iter().map(|r| r.site.file)).collect();
    let fields: crate::hash::Set<KernelRef> = (info.iter())
        .filter(|i| {
            use crate::elab::InfoKind::{Label, Projection};
            matches!(i.kind, Projection | Label)
        })
        .filter_map(|i| match i.names.first()?.of {
            crate::elab::Named::Item(field) => Some(field),
            crate::elab::Named::Variable(_) => None,
        })
        .collect();
    if !fields.is_empty() {
        #[expect(
            clippy::disallowed_methods,
            reason = "read when the check is over, for the editor's answers, which no cache record keeps"
        )]
        let rows = table.rows();
        led_into.extend(
            rows.filter(|(_, g)| fields.contains(&g.kernel))
                .map(|(_, g)| g.site.file),
        );
    }
    let plugins = resolve.plugins();
    for &k in loaded {
        let (m, file) = (&graph.mods[k], FileId(k as u32 + 1));
        if !led_into.contains(&file) {
            continue;
        }
        for (site, shown) in given_tactics_shown(m, file, &table.home.mounts) {
            signatures.insert(site, shown);
        }
        if m.is_built() {
            continue;
        }
        let Ok((toks, cst)) = parse_module(&m.text.src, token::Guests::new(&plugins, stack)) else {
            continue;
        };
        let mname = table.home.mounts.in_a_mark(&m.text.name);
        let declared = declared_signatures(&m.text.src, &toks, &cst, file, false);
        signatures.absorb(declared.map_values(|_, s| format!("({mname}) {s}")));
    }
}

/// The signatures that the text of `m` writes; none if a plug-in built it or it doesn't parse.
pub(crate) fn signatures_of(m: &ModuleReport, guests: token::Guests<'_>) -> Map<Site, String> {
    let is_a_text = (m.plugin.as_ref()).is_none_or(|it| it.built.is_none());
    let raw = is_a_text
        .then(|| token::lex_with(&m.src, guests).ok())
        .flatten();
    let toks = raw.and_then(|raw| layout::layout(&m.src, raw).ok());
    let parsed =
        toks.and_then(|toks| Some((parse::parse(&m.src, &toks, guests.stack).ok()?, toks)));
    parsed.map_or_else(Map::default, |(cst, toks)| {
        declared_signatures(&m.src, &toks, &cst, m.file, false)
    })
}

/// Put a source-only marker for this source and build at `path`, in place of whatever artifact
/// is there, whole or not at all ([`crate::atomic_write::write_atomic`]): a marker that cannot be
/// written leaves the old file as it was.
pub(crate) fn write_marker(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
) -> std::io::Result<()> {
    crate::atomic_write::write_atomic(path, marker_text(source_hash, why).as_bytes())
}

/// [`write_marker`] for a run that elaborated a module and could write no checked file for it. Such a marker only records that, so it
/// gives way to a whole file. Other processes write into the directory too, and one of them may have put a checked file of this build
/// and this source at `path` since this run read what lay there: for a run under other limits, or over another state of the
/// module's imports, there may be nothing against writing one. So the place is looked at again, right before the write, and such a
/// file is left. Whoever reads it judges it for itself. `judged`: the content hash of the whole file that this run read at the
/// place and found unusable, if there was one: over that file the marker goes.
///
/// It says whether the marker was written.
#[must_use]
pub(super) fn record_source_only(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
    judged: Option<&str>,
) -> bool {
    !a_file_was_written_since(path, source_hash, judged, false)
        && write_marker(path, source_hash, why).is_ok()
}

/// Whether a checked file of this build for this source lies at `path` that is not the one which this run judged there (`judged`: that file's content hash, if there was one): another process
/// has written it since the run read the place. `whole`: only a file of a module that was admitted whole counts.
pub(super) fn a_file_was_written_since(
    path: &std::path::Path,
    source_hash: &str,
    judged: Option<&str>,
    whole: bool,
) -> bool {
    let lies_there = std::fs::read(path)
        .ok()
        .and_then(|bytes| crate::artifact::Header::parse(&bytes).ok());
    lies_there.is_some_and(|header| {
        let now = header.head();
        !now.source_only()
            && (!whole || !now.in_part())
            && now.kernel() == crate::artifact::kernel_id()
            && now.source() == source_hash
            && Some(now.content()) != judged
    })
}

/// A source-only marker's text for this build.
fn marker_text(source_hash: &str, why: &str) -> String {
    format!(
        "{} {}\n--@ kernel {}\n--@ source {}\n--@ why {}\n",
        crate::artifact::SOURCE_ONLY_MARK,
        crate::artifact::FORMAT,
        crate::artifact::kernel_id(),
        source_hash,
        why
    )
}

/// What became of an artifact that failed to load and must not be met again.
#[derive(Debug)]
pub(crate) enum Retired {
    /// a source-only marker stands in its place
    Marked,
    /// no marker could be written, but the file is gone: the next run elaborates from source
    Removed,
    /// neither: the next run will meet the same file (the first error, the marker's)
    Stuck(std::io::Error),
    /// the file lies below the cache, where it stays, and no marker could be written in the cache's own directory to hide
    /// it (the marker's error): the next run will meet the same file
    StaysBelow(std::io::Error),
}

/// Get a known-bad artifact out of the next run's way: a source-only marker in its place, whole
/// ([`write_marker`]); failing that (a full disk, a name too long for a temporary beside it) the file
/// removed.
///
/// `lies_below`: the file that failed was read below the cache's own directory ([`CheckOptions::cache_below`]), where it
/// stays. Then nothing is removed at `path`, its module's place in the cache's own directory, and only a marker
/// there hides the file from the next run. (Where the module reaches a part, not even that: [`DepGraph::take_lower_files_from_below`].)
///
/// Neither opens the file that is there. A rename puts another file under the name, and a removal takes the name away.
/// So where `path` is a symbolic link, the link goes and the file behind it is left as it is.
pub(crate) fn retire_artifact(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
    lies_below: bool,
) -> Retired {
    // (a cache's own directory into which nothing has been saved yet need not be there)
    let folder = path.parent().map_or(Ok(()), std::fs::create_dir_all);
    let Err(first) = folder.and_then(|()| write_marker(path, source_hash, why)) else {
        return Retired::Marked;
    };
    if lies_below {
        return Retired::StaysBelow(first);
    }
    match std::fs::remove_file(path) {
        Ok(()) => Retired::Removed,
        // (a file another process removed meanwhile is as good as removed)
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Retired::Removed,
        Err(_) => Retired::Stuck(first),
    }
}

/// The words that begin a marker's reason, inside its `RoundTrip("…")`, where the file that it replaced failed part-way through loading.
pub(super) const LOAD_REFUSED: &str = "load refused part-way";
/// The same, where that file made the loader panic.
const LOADER_PANICKED: &str = "the loader panicked";

/// The checked file of the module `name`, for the module's visit: [`below::read_first`], with one exception. In a check that could hold a part
/// (`over_parts`) the check's own directory serves no module for which a lower step states a hash: if a directory below has a file, that file is
/// taken, as a check from nothing takes it. So what the graph takes from a module's file at its visit, the text's paths
/// and the `use` lines that nothing uses, is what the file that will be judged states. (The own directory can hold a file or a marker of such a
/// module from an earlier run, in which the file below was stale and the check made the module itself.) One thing of the own directory's
/// stays until the graph is whole: a marker that retires a file which failed to load ([`DepGraph::take_lower_files_from_below`]). For such a
/// marker [`DepGraph::visit_named`] still reads the text's paths and unused leaves from the file below ([`DepGraph::file_that_may_come_late`]).
pub(super) fn read_for_the_visit(
    cache: &Cache,
    below: &Lower,
    name: &str,
    head_alone: bool,
    allow_holes: bool,
    over_parts: bool,
) -> (ReadFrom, Result<CachedFile, Result<String, std::io::Error>>) {
    let (at, read) = below::read_first(cache, below, name, head_alone, allow_holes);
    let retires = matches!(&read, Ok(file) if retires_a_file_that_failed_to_load(file.head()));
    if over_parts
        && !at.lies_below()
        && !retires
        && a_lower_step_answers_for(below, name)
        && let Some(lower) = below::read_below(below, name, head_alone, allow_holes)
    {
        return lower;
    }
    (at, read)
}

/// Whether some directory of `below` may hold the module `name`, and a lower step states a hash for it: in a check that could hold a part, the
/// modules whose files are taken from below. (The check's own modules, which no listed directory may hold, cost no look.)
pub(super) fn a_lower_step_answers_for(below: &Lower, name: &str) -> bool {
    below.holders(name).next().is_some() && below::Stated::of(below, name, "").is_some()
}

/// Whether the file with this head is a marker that took the place of a file which failed part-way through loading, or made the loader panic.
pub(super) fn retires_a_file_that_failed_to_load(h: crate::artifact::Head<'_>) -> bool {
    let why = h.why();
    h.source_only()
        && (why.strip_prefix("RoundTrip(\""))
            .is_some_and(|w| w.starts_with(LOAD_REFUSED) || w.starts_with(LOADER_PANICKED))
}

/// What a message about an artifact that failed to load says next ([`retire_artifact`]).
pub(crate) fn retired_words(retired: &Retired) -> String {
    match retired {
        Retired::Marked => "it is now recorded source-only — re-run".to_string(),
        Retired::Removed => "it has been removed from the cache — re-run".to_string(),
        Retired::Stuck(e) => format!(
            "it could NOT be recorded source-only or removed ({e}), so every run that uses the cache will stop here the same way until the cache directory can be written — run without the cache meanwhile"
        ),
        Retired::StaysBelow(e) => format!(
            "it lies in a directory that this check only reads, and it could NOT be recorded source-only in the cache directory ({e}), so every run over these directories will stop here the same way until the cache directory can be written or that file is made anew — run without the cache meanwhile"
        ),
    }
}

/// What a message about a cache file that had to be deleted says next: that it was, or, when it
/// could not be (`removed`: what `std::fs::remove_file` said; a file already gone is as good),
/// what to do instead.
pub(crate) fn removal_words(path: &std::path::Path, removed: &std::io::Result<()>) -> String {
    match removed {
        Ok(()) => "it has been deleted, re-run".to_string(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            "it has been deleted, re-run".to_string()
        }
        Err(e) => format!(
            "it could NOT be deleted ({e}): delete {} yourself, or run without the cache",
            path.display()
        ),
    }
}

/// Whether the read `r` reads now as it did, by `shows`, which is what its owner's file shows.
pub(super) fn held_by(shows: &crate::artifact::Shown, r: crate::artifact::ReadRef<'_>) -> bool {
    held_under(shows, || shows.under(r.name), r)
}

/// [`held_by`]. `its`: what `shows` has under the read's name.
pub(super) fn held_under<'s>(
    shows: &'s crate::artifact::Shown,
    its: impl FnOnce() -> crate::artifact::ShownUnder<'s>,
    r: crate::artifact::ReadRef<'_>,
) -> bool {
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    match r.kind {
        ReadKind::Standing => shows.stand(r.name),
        // (what was looked for and not found is shown by no entry)
        ReadKind::Named => its().hash(r.kind).unwrap_or(NAME_FREE) == r.hash,
        // (a row or an item of that name in the owner's file means that the name is taken)
        ReadKind::NameTaken => {
            let its = its();
            let taken = (its.hash(ReadKind::Scope)).or(its.hash(ReadKind::Iface));
            taken.is_some() == (r.hash == NAME_TAKEN)
        }
        // (an item that rests on no axiom has no entry of this kind)
        ReadKind::RestsOn => {
            let its = its();
            its.hash(ReadKind::Iface).is_some() && its.hash(r.kind).unwrap_or(NAME_FREE) == r.hash
        }
        kind => its().hash(kind) == Some(r.hash),
    }
}

/// [`held_by`] for the reads of one file, in their order. The reads of one name stand together, so what is shown under it is looked for once.
#[derive(Default)]
pub(super) struct ReadsInTurn<'s>(
    Option<((*const u8, usize, usize), crate::artifact::ShownUnder<'s>)>,
);

impl<'s> ReadsInTurn<'s> {
    /// `shows`: the list of the owner at `place` among the file's names.
    pub(super) fn holds(
        &mut self,
        shows: &'s crate::artifact::Shown,
        r: crate::artifact::ReadRef<'_>,
        place: usize,
    ) -> bool {
        let of = (r.name.as_ptr(), r.name.len(), place);
        self.0 = self.0.filter(|(was, _)| *was == of);
        let its = || self.0.get_or_insert_with(|| (of, shows.under(r.name))).1;
        held_under(shows, its, r)
    }
}

impl SoFar<'_> {
    /// Whether the module named `module` has a file that this run wrote or found valid.
    pub(super) fn has_file(&self, module: &str) -> bool {
        (self.graph.index.get(module)).is_some_and(|&j| self.content[j].is_some())
    }

    /// What module `j` shows its readers ([`crate::artifact::shows`]), if it has a file that this run wrote or found
    /// valid: as the run wrote it, as it was kept when the module was left unopened, or read from the file when
    /// first asked for, of a loaded module or of one whose list was let go.
    fn shows(&self, j: usize) -> Option<std::sync::Arc<crate::artifact::Shown>> {
        let content = self.content[j].as_ref()?;
        if let Some((of, list)) = self.graph.shown.borrow().get(&j)
            && of == content
        {
            return list.clone();
        }
        let list = self.graph.mods[j]
            .shown_by_file(content)
            .map(std::sync::Arc::new);
        self.graph.keeps_the_list(j, content, list.clone());
        list
    }

    /// Whether the read `r`, which a checked file lists, is not asked. There are three cases.
    /// OVER A PART: the file is `hashed` ([`DepGraph::stated`]), and the read is of a module that came as a part. The hash of what
    /// the file's items rest on stands in its place ([`crate::carried`], THE RULE).
    /// WRITTEN OVER A PART: the read is of a module that was a part where the file, a lower step's, was written (`then_a_part`: the file's
    /// line for it says so), whatever it is now, and it is no read of a row, a type, a body, a member, the axioms under an item, or a name that the part showed. No item's typing hangs on
    /// such a read: it goes by the whole of the module (that its table lacks a name, the order of its definitions, who shares a constructor's
    /// name), which a step that saw a part and one that sees the whole answer differently, both honestly.
    /// WHAT COUNTS AS A MODULE'S NAME, which only the display asks, for a lower step's file whose module reached a part where it was written
    /// (`then_a_part("")`: the file's mark, [`crate::artifact::Stated::over_parts`]).
    /// So a read on which an item's typing hangs is skipped only where its owner is a part in this run. Then the check holds a part,
    /// so the hash is made again of all that enters.
    pub(super) fn not_asked(
        &self,
        r: crate::artifact::ReadRef<'_>,
        hashed: Option<&below::Stated>,
        then_a_part: &dyn Fn(&str) -> bool,
    ) -> bool {
        use crate::records::ReadKind::{Body, Iface, NameTaken, Named, RestsOn, Scope};
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        let a_row_was_found = r.kind == Named && ![NAME_FREE, NAME_NOT_CARRIED].contains(&r.hash);
        // (a part leaves them out with the body)
        let of_clauses =
            r.kind == NameTaken && antt_text::names::Made::Clauses.above(r.name).is_some();
        assert!(
            hashed.is_none() || self.graph.over_parts,
            "a file is held to a hash only in a check that holds a part"
        );
        (hashed.is_some() && self.of_a_part(r))
            || ((of_clauses || !matches!(r.kind, Scope | Iface | Body | NameTaken | RestsOn))
                && !a_row_was_found
                && r.owner.is_some_and(then_a_part))
            // (what counts as a module's name has no owner: "" asks whether the file was written over any part)
            || (r.kind == crate::records::ReadKind::ModuleNamed && then_a_part(""))
    }

    /// Whether the read `r` is of a module of which the session has a part alone; or, in a session that holds a part, asks what counts as
    /// a module's name.
    pub(super) fn of_a_part(&self, r: crate::artifact::ReadRef<'_>) -> bool {
        // (What counts as a module's name, which only the display asks, goes by the modules that the session holds and the items that they
        // brought. A session over parts holds fewer than the step that wrote the file: of what that step reached, only what is carried.)
        if r.kind == crate::records::ReadKind::ModuleNamed {
            return self.graph.mods.iter().any(DepModule::is_part);
        }
        (r.owner.and_then(|owner| self.graph.index.get(owner)))
            .is_some_and(|&j| self.graph.mods[j].is_part())
    }

    /// [`SoFar::shows`] of the module named `owner`.
    pub(super) fn shows_of(&self, owner: &str) -> Option<std::sync::Arc<crate::artifact::Shown>> {
        self.shows(*self.graph.index.get(owner)?)
    }

    /// Whether the read `r` reads now as it did, by what its owner's file shows.
    pub(super) fn holds_by_its_owners_file(&self, r: crate::artifact::ReadRef<'_>) -> bool {
        (r.owner.and_then(|owner| self.shows_of(owner))).is_some_and(|shows| held_by(&shows, r))
    }

    /// Whether what `owner` shows cannot be had because another run has written its file anew since this one loaded or wrote it, or since its line was made.
    pub(super) fn lost_the_file_of(&self, owner: &str) -> bool {
        let j = self.graph.index.get(owner);
        let m = j.map(|&j| &self.graph.mods[j]);
        let lost = |m: &DepModule| match m.file().zip(m.cached_at.as_ref()) {
            _ if m.written_at.get().is_some() => true,
            Some((file, at)) => file.whole().is_none() && file.rest_read(at).is_err(),
            None => m.unread.is_some(),
        };
        self.has_file(owner) && self.shows_of(owner).is_none() && m.is_some_and(lost)
    }

    /// Whether the [`crate::records::ReadKind::Named`] read `r` reads now as it did: by its owner's table if the session holds it, else by
    /// what the owner's file shows. `a_steps`: it is of a lower step's file, and that step answers for a name that it did not find where this run has a part that lacks rows.
    pub(super) fn says_as_read(&self, r: &crate::artifact::OwnedRead, a_steps: bool) -> bool {
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        let held = (r.owner.as_deref())
            .and_then(|owner| self.graph.index.get(owner))
            .and_then(|&j| Some((j, self.done.get(j)?.as_ref()?.as_ref().ok()?)));
        match (held, r.read.name.split_once(' ')) {
            (Some((j, exports)), Some((view, spelling)))
                if (exports.whole || view != "all")
                    && !crate::artifact::is_not_looked_up(exports, spelling) =>
            {
                let t = match view {
                    "all" => std::sync::Arc::clone(exports),
                    _ => self.graph.view(j, exports, ""),
                };
                let now = crate::artifact::spelled(self.table, self.globals, &t, spelling).hash();
                now == r.read.hash || a_steps && (r.read.hash, now) == (NAME_FREE, NAME_NOT_CARRIED)
            }
            _ => self.holds_by_its_owners_file(r.by_ref()),
        }
    }

    /// The hash of module `j`'s table ([`crate::artifact::shallow_exports_hash`]), of all its rows (`whole`) or of the
    /// `pub` ones. If the session holds the module: computed on first use from its table in `done`, and remembered in
    /// `cells`. If the loop left it unopened: what the head of its file states. `None` for a module with no table
    /// (the loop has not come to it, or it was stopped).
    fn table_hash(&self, j: usize, whole: bool) -> Option<String> {
        // (a part states no hash of its module's table: a word stands there, which a file of a module above the part states in its turn)
        let unread = self.graph.mods[j].unread.as_deref();
        if let Some(word) = unread.and_then(standing::Unread::table_of_a_part) {
            return Some(word.to_string());
        }
        if let Some(file) =
            (self.graph.mods[j].artifact.as_ref()).filter(|f| f.head().part().is_some())
        {
            return Some(file.head().tables()[usize::from(whole)].clone());
        }
        let at_hand = |held: &&crate::scope::Loaded| {
            (held.as_ref()).is_ok_and(|t| (!whole || t.whole) && t.waits().is_none())
        };
        let Some(held) = (self.done.get(j)?.as_ref()).filter(|held| held.is_err() || at_hand(held))
        else {
            let file = (self.graph.mods[j].file()).filter(|_| self.content[j].is_some())?;
            return Some(file.head().tables()[usize::from(whole)].clone());
        };
        let exports = held.as_ref().ok()?;
        let hash = |t: &crate::scope::ModuleExports| {
            crate::artifact::shallow_exports_hash(self.table, self.globals, t)
        };
        Some(
            self.cells[j][usize::from(whole)]
                .get_or_init(|| match whole {
                    true => hash(exports),
                    false => hash(&self.graph.view(j, exports, "")),
                })
                .clone(),
        )
    }

    /// [`Self::table_hash`] of the module named `module`.
    pub(super) fn table_of(&self, module: &str, whole: bool) -> Option<String> {
        self.table_hash(*self.graph.index.get(module)?, whole)
    }

    /// The line of a cached file for module `j`, whose table the file's module consumed in these `views` (the `pub`
    /// rows, all rows). `None`: the module has no file in this run, or no table. (Of a module that came as a part the line has the
    /// part's word for both views, consumed or not: so whoever judges the file later knows that it was written over a part. For a view that was consumed it is the word on the part's `exports` line.)
    pub(super) fn line(&self, j: usize, views: [bool; 2]) -> Option<crate::artifact::SeenLine> {
        let table = |whole: bool| match views[usize::from(whole)] {
            true => self.table_hash(j, whole).map(Some),
            false => Some((self.graph.mods[j].is_part()).then(|| crate::carried::NOTHING.into())),
        };
        self.content[j].as_ref()?;
        Some(crate::artifact::SeenLine {
            module: self.graph.mods[j].text.name.clone(),
            tables: [table(false)?, table(true)?],
        })
    }
}

/// Writes the cached file `bytes` of a module that holds, and that reaches other libraries than its file says, again at
/// `path` with that line brought up to date ([`crate::artifact::refreshed`]), so that the next run can judge it apart from
/// the session. Returns the bytes if they were written, and how it went, for the cache's debug line.
pub(super) fn refresh_reaches(
    bytes: &[u8],
    path: &std::path::Path,
    reaches: &[String],
) -> (Option<Vec<u8>>, String) {
    let refreshing = std::time::Instant::now();
    let Some(w) = crate::artifact::refreshed(bytes, reaches) else {
        let why = "its `--@ reaches` line NOT rewritten: the header could not be re-parsed";
        return (None, why.to_string());
    };
    // (the file may have been read below a cache's own directory into which nothing has been saved yet)
    match (path.parent().map_or(Ok(()), std::fs::create_dir_all))
        .and_then(|()| crate::atomic_write::write_atomic(path, &w.bytes))
    {
        Ok(()) => {
            let how = format!(
                "its `--@ reaches` line rewritten in {:.1} ms ({} bytes)",
                refreshing.elapsed().as_micros() as f64 / 1000.0,
                w.bytes.len()
            );
            (Some(w.bytes), how)
        }
        Err(e) => (None, format!("its `--@ reaches` line NOT rewritten: {e}")),
    }
}

/// Enters the rows of the tactics that its plug-in gives the module of `text`, in the plug-in's order. Call it before loading the module's
/// file, which holds no tactic's row and names each by its stable name, as it names what a `use` line brought.
pub(crate) fn enter_given_tactics(
    text: &ModuleText,
    file: FileId,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
) {
    let given = (text.plugin.iter()).flat_map(|s| s.tactics.iter().map(move |t| (s, t)));
    for (n, (supplied, t)) in given.enumerate() {
        enter_given_tactic(text, n, supplied, t, file, table, scope_globals);
    }
}

/// The row of `t`, the `n`-th tactic that its plug-in gives the module of `text` ([`enter_given_tactics`]).
pub(super) fn enter_given_tactic(
    text: &ModuleText,
    n: usize,
    supplied: &crate::plugin::Supplied,
    t: &crate::plugin::NamedTactic,
    file: FileId,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
) -> crate::ast::GlobalId {
    let code = std::sync::Arc::clone(&t.code);
    let by = supplied.by.as_deref().unwrap_or_default();
    let identity = format!("{by}\0{}", supplied.identity);
    let (site, home) = (given_tactic_site(text, n, file), format!("{}.", text.name));
    table.enter_tactic(scope_globals, &t.name, code, identity, site, &home)
}

/// The place of the row of the `n`-th tactic that its plug-in gives the module of `text`: past the text's end.
fn given_tactic_site(text: &ModuleText, n: usize, file: FileId) -> Site {
    let at = text.src.len() as u32 + 1 + n as u32;
    let span = Span { start: at, end: at };
    Site { file, span }
}

/// For an editor's session: what hovering the name of each tactic that its plug-in gives the module `m` shows, by the row's place. `mounts`: the reader's.
pub(super) fn given_tactics_shown<'m>(
    m: &'m DepModule,
    file: FileId,
    mounts: &'m antt_text::show::Mounts,
) -> impl Iterator<Item = (Site, String)> + 'm {
    let given = m.text.plugin.iter().flat_map(|s| &s.tactics);
    given.enumerate().map(move |(n, t)| {
        let written = crate::tactic::shapes_shown(t.code.shapes(), &t.name);
        let options = crate::tactic::options_shown(t.code.options());
        let module = mounts.in_a_mark(&m.text.name);
        let shown = format!("({module}) {written}{options}: {}", t.code.summary());
        (given_tactic_site(&m.text, n, file), shown)
    })
}

/// Load module `k` from its cached file, its items admitted on trust ([`crate::artifact::load`]). What unwinds out of
/// the load ends the run: the tables' state after it is not vouched for. It is caught to say which file was loading
/// and, after a panic, to get that file out of the NEXT run's way.
#[allow(clippy::too_many_arguments)]
pub(super) fn load_on_trust(
    graph: &DepGraph,
    k: usize,
    (text, header): (&[u8], &crate::artifact::Header),
    globals: Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    holed_names: Option<&[String]>,
    row_index: &std::cell::RefCell<crate::incr::NameIndex>,
    done: &[Option<crate::scope::Loaded>],
    builtins: &Builtins,
    cache: &Cache,
    stated: Option<&below::Stated>,
) -> (
    Globals,
    Result<crate::artifact::Loaded, crate::artifact::Refused>,
) {
    let m = &graph.mods[k];
    let loading = std::panic::AssertUnwindSafe(|| {
        let before = table.items_so_far(&globals);
        enter_given_tactics(&m.text, FileId(k as u32 + 1), table, scope_globals);
        let rank = graph.ranks.as_ref().expect("the checking loop has begun")[k];
        let (globals, loaded) = crate::artifact::load(
            text,
            header,
            (&m.text.name, rank),
            globals,
            table,
            scope_globals,
            FileId(k as u32 + 1),
            holed_names,
            &mut row_index.borrow_mut(),
            &|of| graph.outside_view(of, done, builtins),
        );
        // THE RULE of [`crate::carried`]: a lower step's file for which its step stated a hash is taken only where all that its items rest
        // on hashes so. (The caller withdraws what a refused load brought.)
        let loaded = loaded.and_then(|l| {
            let Some(stated) = stated else {
                return Ok(l);
            };
            let came = table.came_since(&globals, before).into_iter();
            (stated.holds(&globals, table, came).map(|()| l))
                .map_err(crate::artifact::Refused::PartWay)
        });
        (globals, loaded)
    });
    std::panic::catch_unwind(loading).unwrap_or_else(|unwinding| {
        Loading::of(graph, k, cache).unwound(&*unwinding);
        std::panic::resume_unwind(unwinding)
    })
}

/// A module's checked file that is being loaded, whole ([`load_on_trust`]) or item by item (`crate::by_need::Loader`): what is needed to say which file it was, and to get it
/// out of the next run's way, if something unwinds out of the load ([`Loading::unwound`]).
pub(crate) struct Loading {
    module: String,
    source_hash: String,
    /// where the cache's own directory has the module's file
    path: std::path::PathBuf,
    /// the file that was read, which may lie below the cache's own directory
    read: String,
    lies_below: bool,
    cache_dir: std::path::PathBuf,
    /// whether the check reads directories below the cache's own
    reads_below: bool,
}

impl Loading {
    pub(super) fn of(graph: &DepGraph, k: usize, cache: &Cache) -> Loading {
        let m = &graph.mods[k];
        let path = m.place(cache);
        Loading {
            module: m.text.name.clone(),
            source_hash: m.source_hash.clone(),
            read: (m.cached_at.as_ref())
                .map_or(path.display(), ReadFrom::display)
                .to_string(),
            path,
            lies_below: m.lies_below(),
            cache_dir: cache.dir.clone(),
            reads_below: !graph.below.is_empty(),
        }
    }

    /// Of a module that was not read, the file says which source it is of.
    pub(crate) fn of_the_source(mut self, source: &str) -> Loading {
        if self.source_hash.is_empty() {
            self.source_hash = source.to_string();
        }
        self
    }

    /// `unwinding` has come out of the load. It ends the run: the caller hands it on.
    pub(crate) fn unwound(&self, unwinding: &(dyn std::any::Any + Send)) {
        // A limit of the session's (a full term arena) says nothing against the file
        // that happened to be loading when it was reached: what filled the arena may
        // be any file loaded before it, or the project's own size. So nothing is
        // retired, and the line says how to tell.
        let next = if unwinding.is::<antt_terms::store::ResourceLimitExceeded>() {
            format!(
                "met a limit of this run, which ends it. The file is left as it is. If a check without the cache passes under the same limits, something in the cache directory is at fault, not necessarily this file: empty {}{}",
                self.cache_dir.display(),
                match self.reads_below {
                    false => "",
                    true => "; or something in a directory that this check reads below it",
                }
            )
        } else {
            let why = format!("RoundTrip({LOADER_PANICKED:?})");
            let retired = retire_artifact(&self.path, &self.source_hash, &why, self.lies_below);
            format!("panicked; {}", retired_words(&retired))
        };
        crate::report::say(format_args!(
            "antt: loading {}'s checked artifact {} {next}",
            self.module, self.read
        ));
    }
}

impl UnfoldRanks {
    pub(super) fn new(graph: &DepGraph, resolve: &Resolve<'_>) -> UnfoldRanks {
        let layers: Vec<u64> = resolve.project().map_or_else(Vec::new, |(project, _)| {
            let mut layers = vec![0u64; project.libraries.len()];
            // (dependencies before dependents)
            for lib in project.check_order() {
                let below = project.libraries[lib].deps.iter().map(|&d| layers[d]);
                layers[lib] = (1 + below.max().unwrap_or(0)).min(ABOVE_EVERY_MODULE - 1);
            }
            layers
        });
        let mut library_named: crate::hash::TextMap<String, usize> = Default::default();
        for (lib, library) in
            (resolve.project().into_iter()).flat_map(|(p, _)| p.libraries.iter().enumerate())
        {
            library_named.entry(library.name.clone()).or_insert(lib);
        }
        UnfoldRanks {
            layers,
            library_named,
            root: resolve.project().and_then(|(_, root)| root),
            layer: vec![1; graph.mods.len()],
            height: vec![0; graph.mods.len()],
            rank: vec![0; graph.mods.len()],
        }
    }

    /// The loop has come to the module `k`, after all that it imports, and its edges are settled: its number.
    pub(super) fn come_to(&mut self, graph: &DepGraph, k: usize) -> u64 {
        let m = &graph.mods[k];
        let library = match &m.text.library {
            Some(name) => self.library_named.get(&name[..]).copied(),
            None => self.root,
        };
        // (a `use` line that nothing uses counts for nothing here: to take it off moves no number)
        self.layer[k] = (graph.imports_used(k).map(|i| self.layer[i]))
            .chain(library.map(|lib| self.layers[lib]))
            .max()
            .unwrap_or(1);
        self.height[k] = 1 + (graph.imports_used(k).map(|i| self.height[i]).max()).unwrap_or(0);
        self.rank[k] = Self::number(&m.text.name, Self::stands(self.layer[k], self.height[k]));
        self.rank[k]
    }

    /// The high bits of a number.
    fn stands(layer: u64, height: u64) -> u64 {
        (layer.min(ABOVE_EVERY_MODULE - 1) << (LAYER_AT - HEIGHT_AT)) | height.min(HIGHEST)
    }

    pub(super) fn number(name: &str, stands: u64) -> u64 {
        let name = crate::artifact::sha256(name.as_bytes());
        let hash = u64::from_str_radix(&name["sha256:".len()..][..12], 16).expect("hex");
        (stands << HEIGHT_AT) | (hash & ((1 << HEIGHT_AT) - 1))
    }

    /// [`Self::stands`] of a module of `library`, by that of the imports that count.
    pub(super) fn over(&self, library: Option<&str>, imports: impl Iterator<Item = u64>) -> u64 {
        let library = library.map_or(self.root, |name| self.library_named.get(name).copied());
        let (mut layer, mut height) = (library.map(|lib| self.layers[lib]), 0);
        for stands in imports {
            layer = layer.max(Some(stands >> (LAYER_AT - HEIGHT_AT)));
            height = height.max(stands & HIGHEST);
        }
        Self::stands(layer.unwrap_or(1), height + 1)
    }

    /// The graph has `modules` modules now: some have entered since the loop began.
    pub(super) fn make_room(&mut self, modules: usize) {
        self.layer.resize(modules, 1);
        self.height.resize(modules, 0);
        self.rank.resize(modules, 0);
    }

    /// The number of the module `k`, if the loop has come to it.
    pub(super) fn of(&self, k: usize) -> Option<u64> {
        (self.height[k] > 0).then_some(self.rank[k])
    }
}

/// Where a module's layer and its height begin in its number ([`UnfoldRanks`]), and the greatest height that fits.
pub(super) const LAYER_AT: u32 = 58;
pub(super) const HEIGHT_AT: u32 = 46;
pub(super) const HIGHEST: u64 = (1 << (LAYER_AT - HEIGHT_AT)) - 1;

/// How many bits a definition's place has, behind its module's number ([`numbered`]).
const PLACE_BITS: u32 = 64;

/// The numbers that the kernel is given for the definitions of the module whose number is `rank` ([`UnfoldRanks`]): the module's number, and
/// behind it the definition's PLACE among the module's definitions, in the order in which they were admitted. A definition has
/// the same number where its module is elaborated ([`Table::number_the_next`]) and where the module's checked file is loaded, in which the
/// definitions stand in that order. So of two of them conversion unfolds first the one that was admitted later, in whatever order they
/// enter a kernel; and between two modules' definitions the modules' numbers decide, as ever. `after`: the number with the place 0. A part's
/// definitions go by their places in the part. All those of an entry file have the entry's number with the place 0: among them the id decides.
pub(crate) fn numbered(rank: u64) -> antt_text::binary::Numbering {
    let first = u128::from(rank) << PLACE_BITS;
    antt_text::binary::Numbering {
        first,
        last: first | ((1 << PLACE_BITS) - 1),
        after: first,
    }
}

/// Whether one of these lines of a checked file says that its module was a part where the file was written ([`SoFar::line`]).
pub(super) fn written_over_a_part<'l>(
    lines: impl IntoIterator<Item = &'l crate::artifact::SeenLine>,
) -> bool {
    (lines.into_iter()).any(|line| {
        line.tables
            .iter()
            .flatten()
            .any(|t| t.starts_with(crate::carried::NOTHING))
    })
}

/// The layer for definitions that belong to no module of the import graph: an entry file's, and those that a host
/// builds by its own calls. They stand above all that they import ([`UnfoldRanks`]).
pub(super) const ABOVE_EVERY_MODULE: u64 = 63;

/// Whether the unfolding help of one of `decls` has no line yet ([`DepGraph::hold_the_advised_use_lines`]).
pub(super) fn wants_a_line(decls: &[DeclReport]) -> bool {
    let mut helps = decls.iter().filter_map(|d| d.unfolding_help.as_deref());
    helps.any(|help| help.runs > 0 && help.line.is_none())
}

/// Loads `wanted`, modules that the checking loop has left unopened, in the order in which the loop came to them. It is called before anything is asked of the session for a module,
/// with what that module reaches through its imports, less what is left for late: nothing else can be asked about on its account. So modules do
/// not enter the kernel in the graph's order. Of two definitions of two modules conversion unfolds the one of greater
/// rank ([`UnfoldRanks`]), and a check in which two modules' ranks tie is refused, so that order doesn't count. `Err`: one of them could not be
/// loaded, and the pass ended there; which, and why.
#[allow(clippy::too_many_arguments)]
pub(super) fn open_unopened(
    ranks: &[u64],
    wanted: &[usize],
    graph: &DepGraph,
    mut globals: Globals,
    table: &mut Table,
    scope_globals: &mut GlobalTable,
    done: &mut [Option<crate::scope::Loaded>],
    row_index: &std::cell::RefCell<crate::incr::NameIndex>,
    builtins: &Builtins,
    cache: &Cache,
    cache_debug: bool,
    (mut loader, opened_late, also, opens_late): (
        Option<&mut crate::by_need::Loader>,
        &mut crate::by_need::OpenedLate,
        &mut Vec<usize>,
        bool,
    ),
) -> (Globals, Result<(), (usize, crate::artifact::Refused)>) {
    // (what an opening needed has been opened with it)
    macro_rules! take_what_was_opened {
        () => {
            for (j, exports) in opened_late.tables.drain(..) {
                graph.was_opened(j, exports, done, (table, &globals));
                also.push(j);
            }
        };
    }
    // (the modules to whose tables the rows of a table lead, and what those of a plug-in import, are opened before it)
    macro_rules! open_where_it_leads {
        ($loader:expr, $denoted:expr) => {
            let led_to = graph.led_to($denoted);
            let index = &mut *row_index.borrow_mut();
            let rows = Some((&mut *scope_globals, index, &mut *opened_late));
            let came = $loader.enter_and_open(&mut globals, table, (Vec::new(), led_to), rows);
            if let Err(not_entered) = came {
                return (globals, Err(not_entered));
            }
            take_what_was_opened!();
        };
    }
    let ahead = (graph.for_turns.as_ref().map(|it| &it.openings))
        .filter(|_| loader.is_some() && wanted.len() > 1);
    if let Some(ahead) = ahead {
        ahead.forgets(true);
        let shut = wanted.iter().filter(|k| done[**k].is_none());
        let files = shut.filter_map(|&k| Some((k, graph.file_to_open(k)?)));
        ahead.wanted(files.collect(), true);
    }
    for &k in wanted {
        take_what_was_opened!();
        if done[k].is_some() {
            continue;
        }
        let m = &graph.mods[k];
        if m.is_part() {
            let loader = loader
                .as_deref_mut()
                .expect("a check over parts goes by need");
            {
                let part = m.file().and_then(CachedFile::whole);
                let leads = part.filter(|it| crate::carried::shows_a_module(it.1));
                let interface = leads.and_then(|(_, header)| header.interface_once());
                let seen = crate::artifact::Seen::Whole;
                let denoted = crate::artifact::Header::modules_denoted(interface.as_ref(), seen);
                open_where_it_leads!(loader, denoted);
            }
            loader.open_a_part_late(table, k, graph.part_to_open(k, cache, ranks[k], true));
            loader.in_hand(Some(k), numbered(ranks[k]).after);
            let index = &mut *row_index.borrow_mut();
            let rows = Some((&mut *scope_globals, &mut *index, &mut *opened_late));
            let came = loader.enter_and_open(&mut globals, table, (Vec::new(), vec![k]), rows);
            let came = came.and_then(|()| {
                let table_of = |of: &str| graph.outside_view(of, done, builtins);
                let to = (&mut *table, &mut *scope_globals, index);
                loader.enter_the_rows_left((k, &globals), to, &table_of)
            });
            match came {
                Ok(exports) => graph.was_opened(k, exports, done, (table, &globals)),
                Err(not_entered) => return (globals, Err(not_entered)),
            }
            continue;
        }
        // what the module's own turn left out, since it reads more than the file's head. (The rest of the file is read
        // here or by a job, and let go once the module is loaded.)
        let Some(file) = m.file() else {
            let why = "its checked file is not the one that an earlier run judged".to_string();
            return (
                globals,
                Err((k, crate::artifact::Refused::NothingAdmitted(why))),
            );
        };
        let fetched = ahead.and_then(|it| it.take(&k)?);
        let fetched = fetched.and_then(|it| it.under(&graph.file_to_open(k)?.head));
        let (fetched, rest) = fetched.unzip();
        let kept = graph.kept_whole.borrow_mut().remove(&k);
        let was_kept = kept.is_some();
        let read = match (file.whole(), kept, &m.cached_at) {
            // (a load by need wants no more of the bytes than `rest`)
            _ if let Some(header) = fetched => Ok(Some((Vec::new(), header))),
            (Some(_), ..) => Ok(None),
            (None, Some(bytes), _) => {
                crate::artifact::Header::parse(&bytes).map(|header| Some((bytes, header)))
            }
            (None, None, Some(path)) => file.rest_read(path).map(Some),
            (None, None, None) => Err("it was read from nowhere".to_string()),
        };
        let whole = read.as_ref().map(|read| match read {
            Some((bytes, header)) => (&bytes[..], header),
            None => file.whole().expect("just seen"),
        });
        let held = whole.map_err(String::clone).and_then(|(text, header)| {
            // (the job has held it to its checksum and its text)
            if rest.is_some() {
                return Ok(());
            }
            // (what was kept whole was held to its checksum at the module's turn)
            if !was_kept {
                header.intact(text)?;
            }
            match m.lacks_its_text() {
                true => Ok(()),
                false => header.sites_fit(&m.text.src),
            }
        });
        if let Err(why) = held {
            if cache_debug {
                let name = &m.text.name;
                crate::report::say(format_args!(
                    "antt: cache: {name}: left unopened, and now refused ({why}): the check starts over"
                ));
            }
            // (nothing of it has been decoded)
            return (
                globals,
                Err((k, crate::artifact::Refused::NothingAdmitted(why))),
            );
        }
        let seen = match opens_late {
            true => graph.view_wanted(k),
            false => crate::artifact::Seen::Whole,
        };
        let rest = loader.is_some().then(|| {
            let (text, header) = whole.expect("held just above");
            // (if it is still kept from the module's turn; otherwise it is read from these bytes)
            let shows = (graph.shown.borrow().get(&k))
                .filter(|(content, _)| *content == header.content)
                .and_then(|(_, shows)| shows.clone());
            match rest {
                Some(mut rest) => {
                    rest.shows = shows.or(rest.shows);
                    rest
                }
                None => crate::artifact::TakenApart::of(text, header, shows),
            }
        });
        if let Some((loader, rest)) = loader.as_deref_mut().zip(rest.as_ref()) {
            loader.not_late(table, k);
            open_where_it_leads!(loader, rest.denotes(seen));
        }
        table.items_are(Some(k));
        globals.set_unfold_rank(numbered(ranks[k]).after);
        // (what its head states with no body: its axioms, which its report has had since its own turn. They were read then,
        // from the same bytes; if they cannot be read now, the load refuses whatever has no body)
        let rows = file.head().without_bodies(&m.text.src).unwrap_or_default();
        let bodyless: Vec<String> = rows.iter().map(|d| d.name.clone()).collect();
        // BY NEED: its rows and its data declarations; the rest when it is asked for. No group of the kernel's is
        // opened: what its types need of lower modules enters too, and stays.
        if let Some((loader, rest)) = loader.as_deref_mut().zip(rest) {
            loader.in_hand(Some(k), numbered(ranks[k]).after);
            enter_given_tactics(&m.text, FileId(k as u32 + 1), table, scope_globals);
            let header = whole.expect("held just above").1;
            let opened = crate::artifact::open_by_need(
                (rest, header),
                (k, &m.text.name, ranks[k], seen),
                &mut globals,
                table,
                scope_globals,
                FileId(k as u32 + 1),
                (!bodyless.is_empty()).then_some(&bodyless[..]),
                &mut row_index.borrow_mut(),
                &|of| graph.outside_view(of, done, builtins),
                (
                    loader,
                    Loading::of(graph, k, cache).of_the_source(&header.source),
                ),
                &mut *opened_late,
            );
            if cache_debug {
                let said = match &opened {
                    Ok(l) => format!(
                        "loaded ({} of {} kernel items, admitted on trust; the others when they are asked for)",
                        l.items, header.items
                    ),
                    Err((_, e)) => {
                        format!("left unopened, and now refused ({e:?}): the check starts over")
                    }
                };
                crate::report::say(format_args!("antt: cache: {}: {said}", m.text.name));
            }
            match opened {
                Ok(l) => {
                    graph.was_opened(k, l.exports, done, (table, &globals));
                    continue;
                }
                Err(not_entered) => return (globals, Err(not_entered)),
            }
        }
        let nodes_before = globals.terms().nodes_written();
        globals.begin_group();
        let (back, loaded) = load_on_trust(
            graph,
            k,
            whole.expect("held just above"),
            globals,
            table,
            scope_globals,
            (!bodyless.is_empty()).then_some(&bodyless[..]),
            row_index,
            done,
            builtins,
            cache,
            None,
        );
        globals = back;
        table.end_group(&mut globals, loaded.is_ok(), true);
        if let Ok(l) = &loaded {
            let nodes = globals.terms().nodes_written() - nodes_before;
            graph.told.a_whole_load(l.items, nodes);
        }
        let said = match &loaded {
            Ok(l) => format!("loaded ({} kernel items, admitted on trust)", l.items),
            Err(e) => format!("left unopened, and now refused ({e:?}): the check starts over"),
        };
        if cache_debug {
            crate::report::say(format_args!("antt: cache: {}: {said}", m.text.name));
        }
        let l = match loaded {
            Ok(l) => l,
            Err(why) => return (globals, Err((k, why))),
        };
        let covered = Covered::among(file.head().passes());
        let exports = graph.supplied(k, l.exports, covered, done, (table, &globals));
        done[k] = Some(Ok(std::sync::Arc::new(exports)));
    }
    (globals, Ok(()))
}

/// The origin of a module that was taken from its checked file; `in_part`: the file is of a module that was not admitted whole ([`crate::artifact::Stated::in_part`]).
pub(crate) fn taken_from(
    in_part: bool,
    items: usize,
    declarations: usize,
    notes: Vec<crate::artifact::NotedDecl>,
) -> ModuleOrigin {
    match in_part {
        false => ModuleOrigin::Artifact {
            items,
            declarations,
            notes,
        },
        true => ModuleOrigin::ArtifactInPart {
            items,
            declarations,
            notes,
        },
    }
}

impl InPart {
    /// Of a module whose declarations ended as `decls` say. `None`: all are filed; or the module is to have no such file. That is so where a declaration was not admitted
    /// for something that says nothing lasting of the text: a limit of the run (the ceiling of a tactic's call is none), or a fault of antt's own; and where one stands in by its signature and cannot be filed, as with a probe.
    /// `steps_last`: a refusal at the step limit counts as lasting, since a task's steps go by the texts. `reads_unknown`: [`Elaborating::skipped_on_reads_unknown`].
    pub(super) fn of(
        decls: &[DeclReport],
        (allow_holes, steps_last): (bool, bool),
        reads_unknown: &crate::hash::TextSet<String>,
    ) -> Option<InPart> {
        let lasts = |limit| steps_last && matches!(limit, Some(Limit::Steps | Limit::Toil));
        let mut it = InPart {
            skipped: Vec::new(),
            refused: Vec::new(),
        };
        for d in decls.iter().filter(|d| !is_filed(d, allow_holes)) {
            let by_a_limit = |e: &ElabError| {
                (e.at_a_limit() && !lasts(e.limit)) || e.cut_short == Some(CutShort::ByALimit)
            };
            let of_the_text = matches!(d.blame(), Blame::User | Blame::Others | Blame::Run)
                && !d.errors.iter().any(by_a_limit);
            if !of_the_text {
                return None;
            }
            match crate::incr::reuse::is_plainly_skipped(d) && !reads_unknown.contains(&d.name) {
                true => it.skipped.push(d.clone()),
                false => it.refused.push(d.name.clone()),
            }
        }
        (!it.skipped.is_empty() || !it.refused.is_empty()).then_some(it)
    }

    /// Puts on the list of the refused each of `rows`, the module's own rows, that stands for nothing in the kernel and belongs to no declaration that is listed yet.
    /// So the file states all that its rows lack ([`crate::artifact::Stated::states_what_its_rows_lack`], which has the rule),
    /// and every run makes the module anew.
    pub(super) fn with_the_rows_that_nothing_names(
        mut self,
        table: &Table,
        rows: &[GlobalId],
    ) -> InPart {
        for &row in rows {
            let row = table.get(row);
            if row.kernel != KernelRef::Unadmitted {
                continue;
            }
            let declared = match row.kind {
                GlobalKind::Con { sort } => &table.get(sort).name,
                GlobalKind::Field { record, .. } => &table.get(record).name,
                _ => &row.name,
            };
            let listed = |d: &str| {
                d == declared.as_str()
                    || (matches!(row.kind, GlobalKind::Lifted)
                        && (declared.strip_prefix(d)).is_some_and(|rest| rest.starts_with('.')))
            };
            if !(self.skipped.iter().map(|d| d.name.as_str()))
                .chain(self.refused.iter().map(String::as_str))
                .any(listed)
            {
                self.refused.push(declared.clone());
            }
        }
        self
    }
}

/// Of the module `k`, as far as can be told before its imports are in: whether it is to be elaborated; and whether that is because the cache has no
/// artifact of this build for its source, or one that states other `limits`. `stale`: the first of these for the modules that it imports. `again`: which of those are elaborated only because their files state a
/// refusal; it is set for `k`.
pub(super) fn to_be_elaborated(
    (graph, limits): (&DepGraph, &antt_terms::store::Limits),
    k: usize,
    stale: &[bool],
    again: &mut [bool],
) -> (bool, bool) {
    let m = &graph.mods[k];
    // (a part is of no text)
    let of_this_text = |h: crate::artifact::Head<'_>| {
        h.kernel() == crate::artifact::kernel_id()
            && (h.part().is_some() || h.source() == m.source_hash)
    };
    if m.unread.is_some() {
        return (false, false);
    }
    let above_stale = graph.imports(k).any(|i| stale[i] && !again[i]);
    let head = m.artifact.as_ref().map(CachedFile::head);
    let serves = |h: crate::artifact::Head<'_>| {
        !h.source_only() && of_this_text(h) && (h.part().is_some() || h.not_for(limits).is_none())
    };
    let no_file = !head.is_some_and(serves);
    again[k] = !above_stale && !no_file && m.file_states_a_refusal();
    (above_stale || no_file || again[k], no_file)
}
