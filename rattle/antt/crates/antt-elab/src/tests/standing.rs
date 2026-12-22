// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of what was judged (`crate::judged`, `crate::session::standing`; docs/packaging.md §4.3a): which roots of a check stand as judged, and that a check says the same with
//! the record as without it.
//!
//! A root stands as judged when an earlier run found it good, and left or wrote its checked file, and nothing that bears on its check has changed since. Such a root is not visited:
//! its report is made from the record. A wrong "it stands" is a wrong yes, so most tests here change one thing that bears on a module's check and ask that the module is visited.
//! (A root in which something was plainly skipped stands too, refused as it was judged: the child module [`in_part`].)
//!
//! # How the tests are built
//! A [`World`] holds some modules and three kinds of cache directory. Every [`World::run`] checks the same roots three times and compares the answers:
//! - WITH the record, which is what the test is about;
//! - WITHOUT it: over a second directory that has seen the same runs, and from which the record is deleted before each run. That is the road every check took before there was a record;
//! - FRESH: over an empty directory.
//!
//! The first two must agree in everything that a caller reads, in the same order, and must leave the same files. The only difference allowed is that a root which stands
//! was left unopened or loaded on the other road. Every module that the third reports must have the same verdict in the first, and the same row for each declaration that is not simply
//! admitted, with its words, places and steps. So each test needs to state only which modules stand.
//!
//! # Under `--allow-holes`
//! A run under the flag goes by a record too (the child module [`with_holes`]). It keeps one of its own, beside the other, and it also goes by the lines of the runs
//! without the flag. So "without the record" means without BOTH, wherever the run could read one. Under the flag the three checks are held together in more ([`told_of_holes`],
//! [`told_of_all`]): each row that has a hole or rests on one, goals and all; the counts of holes; what is assumed; and the verdict over all the modules.
//! A [`World`] has one of two layouts for such runs ([`Layout`]): they go over the directory of the runs without the flag, or over one of their own with that one below it.
//!
//! Two things are held less tightly there, each for a reason that is stated where it is done. A module that is visited and kept on both roads may be left unopened with the records and be loaded
//! without them ([`World::run_under`]). And the axioms beneath a row are held only of a module that states a hole or rests on one ([`told_of_rows`]).

use crate::artifact::Validity;
use crate::plugin::{Plugin, Plugins, WithPlugins};
use crate::session::{
    Cache, CheckOptions, CheckedFile, Child, LibraryChecked, MemoryModules, ModuleOrigin,
    ModuleReport, ProjectModules, Status, Verdict, check_modules,
};
use How::{Loaded, LoadedInPart, Made, Refused, Stands, StandsInPart, Unopened, UnopenedInPart};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

mod above;
mod in_part;
mod stopped;
mod with_holes;

// ------------------------------------------------------------------------------------------------ the helpers

/// How a module came into a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    /// it was not visited: its report was made from the record
    Stands,
    /// it was visited, its checked file was found valid, and the file was left unopened
    Unopened,
    /// the same, and the file was loaded, in whole or in part
    Loaded,
    /// it was elaborated from its source, and it builds
    Made,
    /// it does not build, for a reason other than an axiom that is not accepted (these checks accept none), and was not taken from a checked file, or its refusals were kept
    /// ([`refusals_kept`])
    Refused,
    /// It does not build either: something in it was skipped, for resting on what was not admitted. But its checked file, which is in part, keeps the skips, and it came
    /// as [`How::Stands`] says, with a row for each of them.
    StandsInPart,
    /// the same, and it came as [`How::Unopened`] says
    UnopenedInPart,
    /// the same, and it came as [`How::Loaded`] says
    LoadedInPart,
}

fn how(m: &ModuleReport) -> How {
    if refusals_kept(m) {
        return Refused;
    }
    match (&m.origin, &m.checked_file) {
        (ModuleOrigin::ArtifactInPart { .. }, CheckedFile::Held(Validity::StandsAsJudged)) => {
            StandsInPart
        }
        (ModuleOrigin::ArtifactInPart { .. }, CheckedFile::Held(Validity::Unopened { .. })) => {
            UnopenedInPart
        }
        (ModuleOrigin::ArtifactInPart { .. }, _) => LoadedInPart,
        _ if !m.verdict_were_its_axioms_accepted().builds() => Refused,
        (ModuleOrigin::Artifact { .. }, CheckedFile::Held(Validity::StandsAsJudged)) => Stands,
        (ModuleOrigin::Artifact { .. }, CheckedFile::Held(Validity::Unopened { .. })) => Unopened,
        (ModuleOrigin::Artifact { .. }, _) => Loaded,
        _ => Made,
    }
}

/// What a run told: each module that it reports, in the order of the reports, with how it came.
type Told = Vec<(String, How)>;

fn told(c: &LibraryChecked) -> Told {
    c.modules.iter().map(|m| (m.name.clone(), how(m))).collect()
}

/// A [`Told`] written out, to compare a run's with.
fn these(list: &[(&str, How)]) -> Told {
    list.iter()
        .map(|(name, how)| (name.to_string(), *how))
        .collect()
}

/// The modules `names`, in that order, all of which came in the same way.
fn all(names: &[&str], how: How) -> Told {
    names.iter().map(|name| (name.to_string(), how)).collect()
}

/// How the module `name` came, by `told`.
fn of(told: &Told, name: &str) -> How {
    let found = told.iter().find(|(n, _)| n == name);
    found
        .unwrap_or_else(|| panic!("{name} is not reported: {told:?}"))
        .1
}

/// Whether a module was visited and then taken from its checked file.
fn kept(how: How) -> bool {
    matches!(how, Unopened | Loaded | UnopenedInPart | LoadedInPart)
}

/// Whether a module was not visited.
fn stands(how: How) -> bool {
    matches!(how, Stands | StandsInPart)
}

/// Whether a module was taken from a checked file in part.
fn taken_in_part(how: How) -> bool {
    matches!(how, StandsInPart | UnopenedInPart | LoadedInPart)
}

/// Where a check finds its modules.
#[derive(Clone)]
enum Texts {
    /// held in memory, by name
    Memory(BTreeMap<String, String>),
    /// the same, and beside them the module that the plug-in makes
    Plugged(BTreeMap<String, String>, Given),
    /// files on disk: the project file, and the name of the library that is the session's own
    Disk(PathBuf, &'static str),
    /// the same, and the check is asked for the whole library ([`crate::session::check_library`]), whatever roots are named
    Library(PathBuf, &'static str),
    /// files on disk, and the check is asked for every library of the project in one session ([`crate::session::check_project`]), whatever roots are named
    Project(PathBuf),
}

type Under = fn(CheckOptions) -> CheckOptions;

fn plainly(opts: CheckOptions) -> CheckOptions {
    opts
}

/// For a caller that wants the session, as an editor does. Such a check does not go by the record.
fn session_wanted(opts: CheckOptions) -> CheckOptions {
    CheckOptions {
        session_wanted: true,
        ..opts
    }
}

/// For a check that allows holes. It goes by the record of such checks, and by the lines of the others.
fn allow_holes(opts: CheckOptions) -> CheckOptions {
    CheckOptions {
        allow_holes: true,
        ..opts
    }
}

/// Under a step limit that is one step higher.
fn more_steps(opts: CheckOptions) -> CheckOptions {
    let limits = antt_terms::store::Limits {
        max_steps: opts.limits.max_steps + 1,
        ..opts.limits
    };
    CheckOptions { limits, ..opts }
}

/// One check of `roots` over the cache directory `dir`, for a caller that does not want the session. `under` changes the options.
fn check(texts: &Texts, dir: PathBuf, roots: &[&str], under: Under) -> LibraryChecked {
    check_and_hear(texts, dir, roots, under).checked
}

/// The cache directories of one check: its own, and those that it reads below that one ([`CheckOptions::cache_below`]), each of which may hold every module.
#[derive(Clone)]
struct Dirs {
    own: PathBuf,
    below: Vec<PathBuf>,
}

impl Dirs {
    fn all(&self) -> impl Iterator<Item = &PathBuf> {
        std::iter::once(&self.own).chain(&self.below)
    }
}

/// The options of a check over `dirs`, on a thread with the stack `stack`, before anything is said of who listens.
fn options(dirs: &Dirs, stack: antt_terms::StackBudget, under: Under) -> CheckOptions {
    under(CheckOptions {
        cache: Some(Cache {
            dir: dirs.own.clone(),
            threads: 0,
        }),
        cache_below: (dirs.below.iter().cloned().map(super::below::all_of)).collect(),
        session_wanted: false,
        ..CheckOptions::on(stack)
    })
}

/// The records that a check under `opts` could go by, wherever they would lie: both in its own directory; and under `--allow-holes` that of the runs without the flag in each
/// directory below.
fn records_read(opts: &CheckOptions) -> Vec<PathBuf> {
    let own = &opts.cache.as_ref().expect("a cache").dir;
    let [plain, with_holes] = super::records_in(own);
    match opts.allow_holes {
        false => vec![plain, with_holes],
        true => [with_holes, plain]
            .into_iter()
            .chain((opts.cache_below.iter()).map(|b| super::records_in(&b.dir)[0].clone()))
            .collect(),
    }
}

/// What [`check_and_hear`] gives.
struct Answer {
    checked: LibraryChecked,
    /// the modules of which the check told whoever listens ([`crate::session::Event::Done`]), in the order of the telling
    heard: Vec<String>,
    /// of a check of a whole project: for each library, the modules that are listed as its part of the session ([`crate::session::LibraryPart::modules`])
    parts: Vec<Vec<String>>,
}

thread_local! {
    /// For a test of what happens when a file changes under a run. The next check that this thread starts takes it: once that check has told that the turn of this module is over, these
    /// bytes are written to this file.
    static MEDDLE: std::cell::RefCell<Option<(&'static str, PathBuf, Vec<u8>)>> =
        const { std::cell::RefCell::new(None) };
    /// While it is set, every check that this thread starts promises every body that may be promised, with so many helpers ([`crate::session::ahead::HELPERS`]).
    static HELPED: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// For a test of what a run keeps where a check of antt's own fails. While it is set, every check that this thread starts has this fault planted ([`crate::session::with_planted_fault`]).
    static FAULT: std::cell::RefCell<Option<crate::session::Fault>> =
        const { std::cell::RefCell::new(None) };
}

/// [`check`], and what else there is to hear of it. Every check here is held to what [`crate::session::Event::Done`] promises: each module that the check reports is told once, after those
/// that it imports; the roots that stand as judged are told after all that the check visits, in the order of their reports; a check that finds no record tells of all in the
/// order of the reports; and a module that is taken from its file, or stands, has not begun. And to what [`ModuleReport::file_written`] says.
fn check_and_hear(texts: &Texts, dir: PathBuf, roots: &[&str], under: Under) -> Answer {
    let alone = Dirs {
        own: dir,
        below: Vec::new(),
    };
    check_over(texts, alone, roots, under)
}

/// [`check_and_hear`] over `dirs`.
fn check_over(texts: &Texts, dirs: Dirs, roots: &[&str], under: Under) -> Answer {
    let texts = texts.clone();
    let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
    let heard: Arc<Mutex<Vec<String>>> = Default::default();
    let hears = Arc::clone(&heard);
    let asked = options(&dirs, antt_terms::StackBudget::UNLIMITED, under);
    let no_record = !records_read(&asked).iter().any(|record| record.exists());
    let allows_holes = asked.allow_holes;
    let dir = dirs.own.clone();
    let (own, lay_there) = (
        Cache {
            dir: dir.clone(),
            threads: 0,
        },
        files(&dir),
    );
    let meddle = MEDDLE.take();
    let meddled = meddle.is_some();
    let meddle = Mutex::new(meddle);
    let progress = crate::session::Progress::to(move |event| {
        let mut heard = hears.lock().expect("not poisoned");
        match event {
            crate::session::Event::Done { module, .. } => {
                heard.push(module.to_string());
                let mut meddle = meddle.lock().expect("not poisoned");
                if let Some((_, path, bytes)) = meddle.take_if(|(after, ..)| *after == module) {
                    std::fs::write(path, bytes).expect("written");
                }
            }
            crate::session::Event::StartsOver => heard.clear(),
            // (marked, so that it is told apart from a module's `Done`)
            crate::session::Event::Begun { module } => heard.push(format!("begun {module}")),
        }
    });
    let fault = FAULT.with_borrow(Clone::clone);
    let helped = HELPED.get();
    let the_check = move |stack| {
        crate::session::ahead::HELPERS.set(helped);
        let opts = CheckOptions {
            progress: Some(progress),
            ..options(&dirs, stack, under)
        };
        let in_memory =
            |texts: BTreeMap<String, String>| MemoryModules(texts.into_iter().collect());
        let checked = match texts {
            Texts::Memory(texts) => check_modules(&roots, &mut in_memory(texts), opts),
            Texts::Plugged(texts, plugin) => {
                let plugin = std::sync::Arc::new(plugin) as std::sync::Arc<dyn Plugin>;
                let plugins = Plugins::new(vec![plugin]).expect("one plug-in");
                let mut resolve = WithPlugins::new(Box::new(in_memory(texts)), plugins)
                    .expect("its root is a library");
                check_modules(&roots, &mut resolve, opts)
            }
            Texts::Disk(project, library) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let own = project.library(library).expect("the library");
                check_modules(&roots, &mut ProjectModules::new(project, own), opts)
            }
            Texts::Library(project, library) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let own = project.library(library).expect("the library");
                let checked = crate::session::check_library(&project, own, opts);
                let Ok(checked) = checked else {
                    panic!("the library can be listed, and the session opens")
                };
                return (checked, Vec::new());
            }
            Texts::Project(project) => {
                let project = crate::project::Project::read(&project).expect("a project file");
                let order = project.check_order();
                let answer = crate::session::check_project(&project, &order, opts)
                    .expect("the session opens");
                assert!(answer.unlisted.is_none(), "{:?}", answer.unlisted);
                let name = |at: &usize| answer.session.modules[*at].name.clone();
                let parts = (answer.libraries.iter())
                    .map(|part| part.modules.iter().map(name).collect())
                    .collect();
                return (answer.session, parts);
            }
        };
        (checked.expect("the session opens"), Vec::new())
    };
    // (the fault is planted on the thread that checks)
    let (checked, parts) = antt_terms::with_large_stack(move |stack| match fault {
        None => the_check(stack),
        Some(fault) => crate::session::with_planted_fault(fault, || the_check(stack)),
    });
    let (begun, heard): (Vec<String>, Vec<String>) =
        (heard.lock().expect("not poisoned").iter().cloned())
            .partition(|line| line.starts_with("begun "));
    for m in &checked.modules {
        let from_its_file = m.origin.taken_from_its_file().is_some();
        let has_begun = begun.contains(&format!("begun {}", m.name));
        assert!(
            !(from_its_file && has_begun),
            "{} is taken from its file, and has begun",
            m.name
        );
        // A host goes by the rows: a report that has lost them reads as that of an admitted module. So whatever the road, a module whose checked file is in part has a row that is not
        // admitted, and does not build; and one that is taken from such a file has nothing but skips, beside what stands in or rests on a hole under the flag, and only waits, unless the check does not accept its axioms.
        let not_whole = matches!(
            m.origin,
            ModuleOrigin::SourceCachedInPart | ModuleOrigin::ArtifactInPart { .. }
        );
        if not_whole {
            assert!(
                !m.verdict_were_its_axioms_accepted().builds() && !m.accepted(),
                "{} was not admitted whole, and its report reads as if it were",
                m.name
            );
        }
        if let ModuleOrigin::ArtifactInPart { .. } = m.origin {
            let of_a_hole = |d: &crate::session::DeclReport| {
                let rests = d.status == Status::Admitted && !d.depends_on_holes.is_empty();
                allows_holes && (rests || crate::incr::reuse::stands_by_its_signature(d))
            };
            let amiss = || (m.decls.iter()).filter(|d| d.status != Status::Axiom && !of_a_hole(d));
            assert!(
                refusals_kept(m)
                    || (amiss().all(crate::incr::reuse::is_plainly_skipped)
                        && m.only_waiting() == m.not_accepted.is_empty()),
                "{} is taken from a file in part, and has more than skips and kept refusals to tell",
                m.name
            );
        }
    }
    // [`ModuleReport::file_written`]: whatever has come, gone or changed at a module's place, the report says that the call wrote there; and where it says so, a file lies there. (But for
    // a file that failed to load and could only be taken away, for want of room for a mark: no test here comes to that.)
    for m in (checked.modules.iter().chain(&checked.opened_for_nothing)).filter(|_| !meddled) {
        let place = own.path_of(&m.name);
        let name = place.strip_prefix(&own.dir).expect("under it");
        let (before, now) = (
            lay_there.get(&name.display().to_string()),
            std::fs::read(&place).ok(),
        );
        assert!(
            m.file_written || before == now.as_ref(),
            "another file lies at the place of {}, and its report says that none was put there",
            m.name
        );
        assert!(
            !m.file_written || now.is_some(),
            "the report of {} says that a file was put at its place, and none lies there",
            m.name
        );
    }
    // A host gathers the whole files that rest on no file in part, by the modules' names. So none of those lies at a second place.
    for m in (checked.modules.iter()).filter(|m| !m.over_a_file_in_part) {
        let second = Some(own.second_place_of(&m.name));
        let gathered = match m.origin {
            ModuleOrigin::Artifact { .. } => m.checked_file_at != second,
            ModuleOrigin::SourceCached => m.file_written,
            _ => true,
        };
        assert!(gathered, "the file of {} lies at its second place", m.name);
    }
    let sorted = |mut names: Vec<String>| {
        names.sort();
        names
    };
    let reported = checked.modules.iter().chain(&checked.opened_for_nothing);
    let reported: Vec<String> = reported.map(|m| m.name.clone()).collect();
    assert_eq!(
        sorted(heard.clone()),
        sorted(reported.clone()),
        "told, and reported"
    );
    let standing = (checked.modules.iter()).filter(|m| checked.stood.contains(&m.name));
    let standing: Vec<String> = standing.map(|m| m.name.clone()).collect();
    assert_eq!(
        heard[heard.len() - standing.len()..],
        standing,
        "those that stand are told last"
    );
    if no_record
        && checked.opened_for_nothing.is_empty()
        && std::env::var_os("ANTT_TEST_DRAWS").is_none()
    {
        assert_eq!(
            heard, reported,
            "no record: told in the order of the reports"
        );
    }
    for (at, name) in heard.iter().enumerate() {
        for import in checked.imports.get(name).into_iter().flatten() {
            let told_before = heard[..at].contains(import) || !heard.contains(import);
            assert!(
                told_before,
                "{name} is told before {import}, which it imports: {heard:?}"
            );
        }
    }
    Answer {
        checked,
        heard,
        parts,
    }
}

/// What a caller reads of a module's report, but for how its checked file was found valid. Left out: `handles` and `group_records`, which a report that is made from the
/// record need not have; the file's number in the session; and of what a plug-in said all but which plug-in it was.
fn shown(m: &ModuleReport) -> String {
    let words = |e: &crate::elab::error::ElabError| e.words().into_owned();
    let rows: Vec<_> = (m.decls.iter())
        .map(|d| {
            let errors: Vec<String> = d.errors.iter().map(words).collect();
            let rests_on = &d.depends_on_axioms;
            (&d.name, d.status, d.assumed, &d.notes, errors, rests_on)
        })
        .collect();
    format!(
        "{:?}",
        (
            (&m.name, &m.library, m.plugin.as_ref().map(|p| &p.by)),
            (&m.origin, m.verdict(), m.stopped.as_ref().map(words)),
            rows,
            (&m.unused, &m.header_warnings, m.caught.len()),
            &m.walked,
            (&m.rests_on, m.asked_for, &m.not_accepted),
            (amiss(m), m.only_waiting(), m.over_a_file_in_part),
        )
    )
}

/// Whether `m` came with refusals that were kept. Without the record such a module is made from its text.
fn refusals_kept(m: &ModuleReport) -> bool {
    let kept = |d: &crate::session::DeclReport| {
        !matches!(d.status, Status::Admitted | Status::Axiom)
            && !crate::incr::reuse::is_plainly_skipped(d)
    };
    m.origin.taken_from_its_file().is_some()
        && (m.decls.iter()).any(|d| kept(d) && !d.stands_in_with_holes())
}

/// Where refusals were kept in `with`, the road without the record makes their modules, and opens what those need. That road's rows are held to the kept ones here; then its answer
/// is made to say of those modules how they came on the other road, and their record packs are put as they lie there.
fn as_if_kept(
    mut without: LibraryChecked,
    with: &LibraryChecked,
    [from, to]: [Cache; 2],
) -> LibraryChecked {
    let kept_here = |(a, b): (&ModuleReport, &ModuleReport)| {
        // (or with no file at all, where a run of the other kind has taken the place of one beneath)
        let made = match &b.origin {
            ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted(") => refusals_kept(a),
            // (A run under lower limits leaves a file in part that was made with more room, and has no file of that module. What stands above it by the record is made without the record.)
            ModuleOrigin::SourceOnly(why) => {
                let left = |m: &ModuleReport| matches!(&m.origin, ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted("));
                why.starts_with("ImportFromSource(")
                    && with.stood.contains(&a.name)
                    && a.over_a_file_in_part
                    && with.modules.iter().any(left)
            }
            origin => *origin == ModuleOrigin::SourceCachedInPart,
        };
        a.origin.taken_from_its_file().is_some() && made
    };
    let stop_kept = |a: &ModuleReport| a.stopped.is_some() && with.stood.contains(&a.name);
    let mut both = with.modules.iter().zip(&without.modules);
    if !both.any(|(a, b)| kept_here((a, b)) || stop_kept(a)) {
        return without;
    }
    for (a, b) in with.modules.iter().zip(&mut without.modules) {
        if stop_kept(a) {
            let told = |m: &ModuleReport| format!("{:?}", (&m.stopped, &m.handles, &m.src));
            assert_eq!(told(a), told(b), "kept, and made without the record");
            b.checked_file_at = None;
        } else if kept_here((a, b)) {
            assert_eq!(amiss(a), amiss(b), "kept, and made without the record");
            b.checked_file = match stands(how(a)) {
                true => CheckedFile::Held(Validity::Unopened { reads: 0 }),
                false => a.checked_file.clone(),
            };
            let on_this_road = |at: &PathBuf| Some(to.dir.join(at.strip_prefix(&from.dir).ok()?));
            if let Some(at) = a.checked_file_at.as_ref().and_then(on_this_road) {
                b.checked_file_at = Some(at);
            }
            b.group_records.clear();
            let no_file = matches!(b.origin, ModuleOrigin::SourceOnly(_));
            b.over_a_file_in_part |= no_file && a.over_a_file_in_part;
            // (A run of the other kind may have written the checked file, with the same head and other reads. It fails them when it is next judged.)
            let [left, right] =
                [&from, &to].map(|cache| std::fs::read(cache.path_of(&a.name)).ok());
            let [left, right] = [&left, &right].map(|file| file.as_deref().map(head_lines));
            let file_too = no_file || left == right;
            for place in [
                Cache::records_path_of,
                Cache::second_place_of,
                Cache::path_of,
            ]
            .into_iter()
            .take(2 + usize::from(file_too))
            {
                match std::fs::read(place(&from, &a.name)) {
                    Ok(bytes) => std::fs::write(place(&to, &a.name), bytes).expect("written"),
                    Err(_) => drop(std::fs::remove_file(place(&to, &a.name))),
                }
            }
            (b.origin, b.decls) = (a.origin.clone(), a.decls.clone());
        } else if kept(how(a)) && kept(how(b)) {
            b.checked_file = a.checked_file.clone();
        }
    }
    let idle = |name: &str| with.opened_for_nothing.iter().any(|m| m.name == name);
    for m in (without.opened_for_nothing.iter()).filter(|m| !idle(&m.name)) {
        without.imports.remove(&m.name);
        for place in [
            Cache::records_path_of,
            Cache::second_place_of,
            Cache::path_of,
        ] {
            match std::fs::read(place(&from, &m.name)) {
                Ok(bytes) => std::fs::write(place(&to, &m.name), bytes).expect("written"),
                Err(_) => drop(std::fs::remove_file(place(&to, &m.name))),
            }
        }
    }
    without.opened_for_nothing.retain(|m| idle(&m.name));
    without
}

/// What a caller reads of each declaration of a module that is not simply admitted: what it is and where, how far it got, whom that is laid to, what it waits
/// for, what it cost, and each error's place, kind and words; of one that was refused, all but how it came and how long it took. A run has these rows of every module that it reports, however the module came.
fn amiss(m: &ModuleReport) -> Vec<String> {
    (m.decls.iter().filter(|d| d.status != Status::Admitted))
        .map(|d| {
            if d.blame() != crate::session::Blame::Nobody {
                let mut d = d.clone();
                (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
                (d.reused, d.record) = (false, crate::session::RecordUse::NotAsked);
                // (nor the note that says how it came)
                d.notes
                    .retain(|(_, words)| words != crate::session::MET_EARLIER);
                d.noted
                    .retain(|note| note.words() != crate::session::MET_EARLIER);
                return format!("{d:?}");
            }
            let errors: Vec<_> = (d.errors.iter())
                .map(|e| (e.span, &e.kind, e.words().into_owned()))
                .collect();
            format!(
                "{:?}",
                (
                    (&d.name, d.kind, d.span),
                    (d.status, d.signature, d.assumed, d.blame()),
                    &d.depends_on_unadmitted,
                    (d.steps.elaboration, d.steps.kernel),
                    errors,
                )
            )
        })
        .collect()
}

/// Whether a module states a hole or rests on one, by its report: a row of it stands in with holes, or has a hole under it.
fn rests_on_a_hole(m: &ModuleReport) -> bool {
    (m.decls.iter()).any(|d| d.stands_in() || !d.depends_on_holes.is_empty())
}

/// What a run under `--allow-holes` tells of a module's holes: the counts, and of each of `rows` what it is and where, how far it got, its goals whole, what was left undetermined, its
/// notes, and the holes that stand under it. And the axioms that stand under it, if the module states a hole or rests on one. (Of any other module those are settled only by a run that
/// elaborates it or loads it at its turn, [`crate::session::DeclReport::depends_on_axioms`]: a run that leaves it unopened has empty lists, and so has one in which it stands.)
fn told_of_rows<'m>(
    m: &'m ModuleReport,
    rows: impl Iterator<Item = &'m crate::session::DeclReport>,
) -> (crate::session::HoleCounts, Vec<String>) {
    let rests = rests_on_a_hole(m);
    let rows = rows.map(|d| {
        format!(
            "{:?}",
            (
                (&d.name, d.kind, d.span),
                (d.status, d.assumed, d.signature),
                &d.goals,
                &d.obligations,
                &d.notes,
                (&d.depends_on_holes, &d.depends_on_refused),
                rests.then_some(&d.depends_on_axioms),
            )
        )
    });
    (m.hole_counts(), rows.collect())
}

/// [`told_of_rows`] of each row that is not simply admitted, or under which a hole stands. A run under the flag has these rows of every module that it reports, however the module came:
/// no row of a declaration means that it is admitted and that no hole stands under it.
fn told_of_holes(m: &ModuleReport) -> (crate::session::HoleCounts, Vec<String>) {
    let told = |d: &&crate::session::DeclReport| {
        d.status != Status::Admitted || !d.depends_on_holes.is_empty()
    };
    told_of_rows(m, m.decls.iter().filter(told))
}

/// What a run tells over `modules` together: the verdict, what stands with no body ([`crate::session::assumed_of`]), and the axioms ([`crate::session::axioms_of`]), each with its
/// module and its place.
fn told_of_all(modules: &[ModuleReport]) -> (Verdict, Vec<String>, Vec<String>) {
    let listed = |list: Vec<crate::session::ListedAxiom>| -> Vec<String> {
        list.iter().map(|listed| format!("{listed:?}")).collect()
    };
    (
        Verdict::of_file(&[], None, modules),
        listed(crate::session::assumed_of(modules)),
        listed(crate::session::axioms_of(modules)),
    )
}

/// The lines of a checked file between its seal and its `head` line.
fn head_lines(file: &[u8]) -> Vec<&[u8]> {
    let lines = file.split(|byte| *byte == b'\n').skip(2);
    Vec::from_iter(lines.take_while(|line| !line.starts_with(b"--@ head ")))
}

fn imports(c: &LibraryChecked) -> BTreeMap<String, Vec<String>> {
    (c.imports.sorted_where(|_| true))
        .map(|(name, imports)| (name.clone(), imports.cloned().collect()))
        .collect()
}

fn axioms(c: &LibraryChecked) -> Vec<String> {
    c.axioms().iter().map(|a| a.whole_name()).collect()
}

/// Every file under `dir` but the two records ([`super::records_in`]), by its path from there.
fn files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let (mut found, mut folders) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                folders.push(path);
            } else if !super::records_in(dir).contains(&path) {
                let name = path
                    .strip_prefix(dir)
                    .expect("under it")
                    .display()
                    .to_string();
                found.insert(name, std::fs::read(&path).expect("a file"));
            }
        }
    }
    found
}

/// The cache directory that keeps its records.
const WITH: &str = "with";
/// The cache directory whose records are deleted before each run.
const WITHOUT: &str = "without";

/// Where the runs under `--allow-holes` keep what they check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Layout {
    /// In the directory of the runs without the flag, as antt's own command does.
    OneDirectory,
    /// In a directory of their own, of the same name with `-holes` after it. That of the runs without the flag is a directory below it, which they read and never write. A run without
    /// the flag never looks into theirs. (A host's layout: Rattle's.)
    TwoFolders,
}

/// Some modules, and a folder of its own for cache directories and files, which is removed at the end.
struct World {
    room: PathBuf,
    texts: Texts,
    layout: Layout,
    /// whether names may come to cover paths anywhere: then the order of the reports, and which kept modules were opened, are not compared
    covers_paths: bool,
    /// how many empty cache directories have been used
    fresh: std::cell::Cell<usize>,
}

impl Drop for World {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.room);
    }
}

impl World {
    fn new(test: &str, texts: impl FnOnce(&Path) -> Texts) -> World {
        let room =
            std::env::temp_dir().join(format!("antt-standing-{test}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&room);
        World {
            texts: texts(&room),
            room,
            layout: Layout::OneDirectory,
            covers_paths: false,
            fresh: Default::default(),
        }
    }

    /// The same, laid out so.
    fn laid_out(mut self, layout: Layout) -> World {
        self.layout = layout;
        self
    }

    fn by_name(texts: &[(&str, &str)]) -> BTreeMap<String, String> {
        (texts
            .iter()
            .map(|(name, text)| (name.to_string(), text.to_string())))
        .collect()
    }

    /// Modules held in memory.
    fn memory(test: &str, texts: &[(&str, &str)]) -> World {
        World::new(test, |_| Texts::Memory(World::by_name(texts)))
    }

    /// Modules held in memory, and the plug-in's beside them.
    fn plugged(test: &str, texts: &[(&str, &str)], plugin: Given) -> World {
        World::new(test, |_| Texts::Plugged(World::by_name(texts), plugin))
    }

    /// Files on disk, each given by its path from the folder `tree` of the room. The session is for the library `library` of the project file `project`.
    fn disk(test: &str, project: &str, library: &'static str, laid: &[(&str, &str)]) -> World {
        let mut w = World::new(test, |room| {
            Texts::Disk(room.join("tree").join(project), library)
        });
        for (path, text) in laid {
            w.set(path, text);
        }
        w
    }

    /// From here on the session is for the same library of the project file `project`.
    fn go_by(&mut self, project: &str) {
        let Texts::Disk(file, _) = &mut self.texts else {
            panic!("there is no project file")
        };
        *file = self.room.join("tree").join(project);
    }

    /// Where the file `path` of the tree lies.
    fn at(&self, path: &str) -> PathBuf {
        self.room.join("tree").join(path)
    }

    /// The module `name` has the text `text` from here on. For files on disk `name` is the file's path in the tree.
    fn set(&mut self, name: &str, text: &str) {
        let path = self.at(name);
        match &mut self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => {
                texts.insert(name.to_string(), text.to_string());
            }
            Texts::Disk(..) | Texts::Library(..) | Texts::Project(..) => {
                std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
                std::fs::write(path, text).expect("written");
            }
        }
    }

    /// Whether the module `name`, of those held in memory, has a text.
    fn has(&self, name: &str) -> bool {
        match &self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => texts.contains_key(name),
            _ => panic!("the modules are files"),
        }
    }

    /// The text of the module `name` goes.
    fn remove(&mut self, name: &str) {
        let path = self.at(name);
        match &mut self.texts {
            Texts::Memory(texts) | Texts::Plugged(texts, _) => {
                texts.remove(name).expect("it was there");
            }
            Texts::Disk(..) | Texts::Library(..) | Texts::Project(..) => {
                std::fs::remove_file(path).expect("it was there")
            }
        }
    }

    fn cache(&self, which: &str) -> Cache {
        Cache {
            dir: self.room.join(which),
            threads: 0,
        }
    }

    /// The cache directory of the runs under `--allow-holes` that goes with `which` ([`Layout`]).
    fn cache_of_the_flag(&self, which: &str) -> Cache {
        match self.layout {
            Layout::OneDirectory => self.cache(which),
            Layout::TwoFolders => self.cache(&format!("{which}-holes")),
        }
    }

    /// Where the record of the runs without `--allow-holes` lies.
    fn record(&self) -> PathBuf {
        self.cache(WITH).judged_path()
    }

    /// Where the record of the runs under `--allow-holes` lies.
    fn record_of_the_flag(&self) -> PathBuf {
        self.cache_of_the_flag(WITH).judged_with_holes_path()
    }

    /// Whether a check under `under` allows holes.
    fn allows_holes(&self, under: Under) -> bool {
        let anywhere = Dirs {
            own: self.cache(WITH).dir,
            below: Vec::new(),
        };
        options(&anywhere, antt_terms::StackBudget::UNLIMITED, under).allow_holes
    }

    /// The directories of a check under `under` on the road `which`.
    fn dirs(&self, which: &str, under: Under) -> Dirs {
        match (self.layout, self.allows_holes(under)) {
            (Layout::TwoFolders, true) => {
                let below = self.cache(which).dir;
                std::fs::create_dir_all(&below).expect("made");
                Dirs {
                    own: self.cache_of_the_flag(which).dir,
                    below: vec![below],
                }
            }
            _ => Dirs {
                own: self.cache(which).dir,
                below: Vec::new(),
            },
        }
    }

    /// One check with the record, and nothing compared.
    fn with_the_record(&self, roots: &[&str], under: Under) -> Answer {
        check_over(&self.texts, self.dirs(WITH, under), roots, under)
    }

    /// One check on the road that every check took before there was a record, and nothing compared. No record is left that the check could go by: neither of the two, in no directory that
    /// it reads.
    fn without_the_record(&self, roots: &[&str], under: Under) -> Answer {
        let dirs = self.dirs(WITHOUT, under);
        for dir in dirs.all() {
            super::without_the_record(dir);
        }
        check_over(&self.texts, dirs, roots, under)
    }

    /// One check over an empty cache directory.
    fn fresh(&self, roots: &[&str], under: Under) -> LibraryChecked {
        let dir = self
            .cache(&format!(
                "fresh-{}",
                self.fresh.replace(self.fresh.get() + 1)
            ))
            .dir;
        // (on one thread: a promise is held to what is said with none)
        let helped = HELPED.take();
        let checked = check(&self.texts, dir.clone(), roots, under);
        HELPED.set(helped);
        let _ = std::fs::remove_dir_all(dir);
        checked
    }

    /// The three checks of `roots`, compared as the head of this file says. It gives the answer of the check with the record.
    fn run_under(&self, roots: &[&str], under: Under) -> LibraryChecked {
        // (a directory below is read and never written: not a byte, a name or a date of it moves, its record's neither)
        let lower = self.dirs(WITH, under).below;
        let lay_below: Vec<_> = lower.iter().map(|dir| super::below::holds(dir)).collect();
        let (with, without) = (
            self.with_the_record(roots, under),
            self.without_the_record(roots, under),
        );
        for (dir, lay_there) in lower.iter().zip(lay_below) {
            assert!(
                super::below::holds(dir) == lay_there,
                "the run has changed something in {}, a directory below",
                dir.display()
            );
        }
        assert_eq!(
            with.parts, without.parts,
            "each library's part of the session"
        );
        let (with, mut without) = (with.checked, without.checked);
        // (A known fault. In the walk, a file's path from `l.Covers` to `l.Base` is dropped once a name covers it. Without the record the reports come as they were told, with `l.Base`
        // where that path put it; with the record they come by the edges that are left.)
        let place = |c: &LibraryChecked, of: &str| c.modules.iter().position(|m| m.name == of);
        if let (Some(to), Some(from)) = (place(&with, "l.Base"), place(&without, "l.Base"))
            && place(&with, "l.Covers").is_some_and(|covers| covers < to)
            && place(&without, "l.Covers") == Some(from + 1)
            && to < without.modules.len()
        {
            let base = without.modules.remove(from);
            without.modules.insert(to, base);
        }
        if self.covers_paths {
            without.modules.sort_by_key(|m| place(&with, &m.name));
            let idle = |of: &str| with.opened_for_nothing.iter().position(|m| m.name == of);
            without.opened_for_nothing.sort_by_key(|m| idle(&m.name));
        }
        let own = [WITH, WITHOUT].map(|road| Cache {
            dir: self.dirs(road, under).own,
            threads: 0,
        });
        // (A known fault. A module can have a file of one text and content at both places. The record may go by the second, where a visit takes the first.)
        let at_both_places = |m: &ModuleReport| {
            let places = [own[0].path_of(&m.name), own[0].second_place_of(&m.name)];
            let said = |at| {
                let header = crate::artifact::Header::parse(&std::fs::read(at).ok()?).ok()?;
                Some([header.head().source(), header.head().content()].map(str::to_string))
            };
            let [first, second] = places.each_ref().map(said);
            m.checked_file_at.as_ref() == Some(&places[1]) && first.is_some() && first == second
        };
        let without = as_if_kept(without, &with, own.clone());
        let names = |c: &LibraryChecked| -> Vec<String> {
            c.modules.iter().map(|m| m.name.clone()).collect()
        };
        assert_eq!(
            names(&with),
            names(&without),
            "the modules reported, in order"
        );
        for (a, b) in with.modules.iter().zip(&without.modules) {
            assert_eq!(
                shown(a),
                shown(b),
                "with the record ({:?}), and without it ({:?})",
                how(a),
                how(b)
            );
            assert_eq!(
                told_of_rows(a, a.decls.iter()),
                told_of_rows(b, b.decls.iter()),
                "{}: every row, with the record, and without it",
                a.name
            );
            match how(a) {
                standing if stands(standing) => assert!(
                    kept(how(b)) && taken_in_part(how(b)) == taken_in_part(standing),
                    "{} stands, and without the record: {b:?}",
                    a.name
                ),
                // (Under the flag a module that is loaded for its holes opens what its items need. Where such a module stands, nothing asks for that. So a module beneath it that is visited on
                // both roads, and kept, may be left unopened with the records and be loaded without them.)
                visited if kept(visited) && (self.allows_holes(under) || self.covers_paths) => {
                    assert!(
                        kept(how(b)) && taken_in_part(how(b)) == taken_in_part(visited),
                        "{} is kept, and without the records: {b:?}",
                        a.name
                    )
                }
                visited => assert_eq!(visited, how(b), "{}", a.name),
            }
            // (where its checked file lies: at the same place on either road, in the cache's own directory or below)
            let place = |m: &ModuleReport, road: &str| {
                m.checked_file_at.as_ref().map(|at| {
                    let at = at
                        .strip_prefix(&self.room)
                        .unwrap_or(at)
                        .display()
                        .to_string();
                    at.strip_prefix(road).unwrap_or(&at).to_string()
                })
            };
            assert!(
                place(a, WITH) == place(b, WITHOUT) || at_both_places(a),
                "{}: where its checked file lies: {:?}, and without the record {:?}",
                a.name,
                a.checked_file_at,
                b.checked_file_at
            );
            // (of a module that a plug-in makes and that stands, the text is not asked for)
            if a.plugin.is_none() {
                assert_eq!((&a.src, &a.path), (&b.src, &b.path), "{}", a.name);
            }
        }
        assert_eq!(imports(&with), imports(&without), "the imports");
        assert_eq!(axioms(&with), axioms(&without), "the axioms");
        assert_eq!(
            told_of_all(&with.modules),
            told_of_all(&without.modules),
            "the verdict, what is assumed and the axioms, with the record, and without it"
        );
        assert_eq!(
            told_of_all(&with.opened_for_nothing),
            told_of_all(&without.opened_for_nothing),
            "the same of what was opened for nothing"
        );
        assert_eq!(with.cached_with_natives, without.cached_with_natives);
        assert_eq!(
            with.plugins(),
            without.plugins(),
            "the plug-ins behind the run"
        );
        let from_the_cache = |c: &LibraryChecked| -> Vec<String> {
            (c.elaboration_from_cache().into_iter())
                .map(str::to_string)
                .collect()
        };
        assert_eq!(
            from_the_cache(&with),
            from_the_cache(&without),
            "taken from the cache"
        );
        let idle = |c: &LibraryChecked| -> Vec<String> {
            c.opened_for_nothing
                .iter()
                .map(|m| m.name.clone())
                .collect()
        };
        assert_eq!(idle(&with), idle(&without), "opened for nothing");
        let (kept, cleared) = (self.dirs(WITH, under), self.dirs(WITHOUT, under));
        for (kept, cleared) in kept.all().zip(cleared.all()) {
            // (a check that started over has written its packs in both attempts)
            for (name, bytes) in files(kept).iter().filter(|_| with.first_attempt.is_some()) {
                if name.starts_with("records/") {
                    std::fs::write(cleared.join(name), bytes).expect("the folder is there");
                }
            }
            let (left, right) = (files(kept), files(cleared));
            let differ: Vec<&String> = (left.keys().chain(right.keys()))
                .filter(|name| left.get(*name) != right.get(*name))
                .collect();
            assert!(
                differ.is_empty(),
                "the two roads leave other files in {}: {differ:?}",
                kept.display()
            );
        }
        self.held_to_a_fresh_run(&with, roots, under);
        with
    }

    /// Holds `with`, the answer of a check of `roots` under `under` over some cache, to a check of the same over an empty directory.
    fn held_to_a_fresh_run(&self, with: &LibraryChecked, roots: &[&str], under: Under) {
        // Every module that a fresh run reports has its verdict here, and the two runs build or do not build alike. (By name. In the walk below, where a refused module has a seeming path
        // that is never read, a run over a cache reports in another order than a fresh one, and reports the module that the path seems to name, which the fresh one does not. It is so with
        // the record and without it. Such a module is no root, and it is held to building, so that it moves no run's verdict.)
        // So has every declaration that the fresh run does not simply admit: its row is here, with the same words, wherever the module came from. And the verdicts that are read over the
        // modules together are the same ([`crate::session::verdicts_among`]), and what is said of the files that each module's file rests on.
        let freshly_checked = self.fresh(roots, under);
        let by_name = |c: &LibraryChecked| -> BTreeMap<String, Verdict> {
            c.modules
                .iter()
                .map(|m| (m.name.clone(), m.verdict()))
                .collect()
        };
        let told_of_each = |c: &LibraryChecked| -> BTreeMap<String, _> {
            let among = crate::session::verdicts_among(&c.modules);
            (c.modules.iter().zip(among))
                .map(|(m, among)| {
                    // (that is said of a module which has a checked file in the run)
                    let has_a_file =
                        m.origin.taken_from_its_file().is_some() || m.origin.wrote_its_file();
                    let rests = has_a_file.then_some(m.over_a_file_in_part);
                    let told = (amiss(m), m.only_waiting(), among);
                    (m.name.clone(), (told, rests))
                })
                .collect()
        };
        let (warmly, freshly) = (told_of_each(with), told_of_each(&freshly_checked));
        for (name, (told, rests)) in &freshly {
            let warm = warmly.get(name);
            assert_eq!(
                warm.map(|(told, _)| told),
                Some(told),
                "{name}: with the record, and from nothing"
            );
            if let (Some(warm), Some(fresh)) = (warm.and_then(|(_, rests)| *rests), rests) {
                assert_eq!(
                    warm, *fresh,
                    "{name}: whether its file rests on a file in part, with the record, and from nothing"
                );
            }
        }
        let (warm, fresh) = (by_name(with), by_name(&freshly_checked));
        for (name, verdict) in &fresh {
            assert_eq!(
                warm.get(name),
                Some(verdict),
                "{name}: with the record, and from nothing"
            );
        }
        for (name, verdict) in warm.iter().filter(|(name, _)| !fresh.contains_key(*name)) {
            assert!(
                !roots.contains(&name.as_str()) && verdict.builds(),
                "{name}, {verdict:?}: a fresh run has no report of it"
            );
        }
        // Under `--allow-holes`: what is told of holes. Of each module that the fresh run reports, the counts and every row that has a hole or rests on one, goals and all. And over the
        // modules together, where the two runs report the same ones: the verdict, what is assumed and the axioms, whatever the order of the reports.
        if self.allows_holes(under) {
            for m in &freshly_checked.modules {
                assert_eq!(
                    with.module(&m.name).map(told_of_holes),
                    Some(told_of_holes(m)),
                    "{}: what is told of holes, with the record, and from nothing",
                    m.name
                );
            }
            if warm.len() == fresh.len() {
                let sorted = |(verdict, mut assumed, mut axioms): (Verdict, Vec<_>, Vec<_>)| {
                    assumed.sort();
                    axioms.sort();
                    (verdict, assumed, axioms)
                };
                assert_eq!(
                    sorted(told_of_all(&with.modules)),
                    sorted(told_of_all(&freshly_checked.modules)),
                    "the verdict, what is assumed and the axioms, with the record, and from nothing"
                );
            }
        }
    }

    /// [`World::run_under`] with the options as they are, told shortly.
    fn run(&self, roots: &[&str]) -> Told {
        told(&self.run_under(roots, plainly))
    }

    /// Runs until every one of `roots` stands. With nothing edited that takes two runs at most: what the first has visited and found good stands in the second.
    fn settle(&self, roots: &[&str]) {
        self.settle_under(roots, plainly)
    }

    /// [`World::settle`] by runs under `under`.
    fn settle_under(&self, roots: &[&str], under: Under) {
        let mut last = Told::new();
        for _ in 0..2 {
            last = told(&self.run_under(roots, under));
            if roots.iter().all(|root| of(&last, root) == Stands) {
                return;
            }
        }
        panic!("after two runs with nothing edited some root does not stand: {last:?}");
    }
}

/// A plug-in with three modules. It fills `G.Given` with the definition `given : Type 1`, `given = Type 0`, under the identity [`IDENTITY`]. `G.Text` and its child `G.Text.In` are texts, which it
/// does not make: a test that names them holds them in memory ([`ITS_TEXTS`]).
#[derive(Clone)]
struct Given {
    /// [`Plugin::describe`]
    describe: &'static str,
    /// what [`Plugin::mark`] answers for `G.Given`
    mark: Option<&'static str>,
    /// what it answers for `G.Text`
    mark_of_the_text: Option<&'static str>,
    /// whether it gives the children of `G.Text`, or leaves them to the `mod` lines of the text, which declare the same ([`Plugin::children`])
    gives_children: bool,
    /// [`Plugin::at_hand`]
    at_hand: bool,
    /// the names for which [`Plugin::module`] was called, in order; and among them `fill NAME` for each call of [`Plugin::fill`]
    asked: Arc<Mutex<Vec<String>>>,
    /// whether `given` is `Ax.a`, of a text, and not `Type 0`
    cites_an_axiom: bool,
    /// It fills `G.Given` with two definitions more, each at a ticket of its own, which cite the module `A` of the texts: `tie-good = A.good` and `tie-bad = A.bad`
    /// ([`in_part`]).
    cites: bool,
    /// [`Digs`]
    digs: Digs,
    /// the names under which it gives `G.Given` a tactic; `G.Text.In` gets the first
    tactics: &'static [&'static str],
    /// of those two children, the ones that it does not state, and the ones that it states as not `pub`: no mark says either
    leaves_out: &'static [&'static str],
    not_pub: &'static [&'static str],
    /// whether it also has the text `G.Text.Beside`
    beside: bool,
    /// whether it refuses to fill ([`crate::plugin::Refusal::for_this_run`])
    not_now: bool,
}

/// What more [`Given`] fills `G.Given` with, for [`with_holes`].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Digs {
    Nothing,
    /// `dug = ?`, whose name and whose hole stand at tickets of their own
    AHole,
    /// that, and `on-dug = dug`, which is declared at the very ticket of `dug`
    AHoleAndWhatRestsOnIt,
    /// first `first = A.bad`, which rests on another module's hole, and then `dug = ?`, declared at the very ticket of `first`
    WhatRestsOnAHoleAndThenAHole,
}

const IDENTITY: &str = "one identity";
const ITS_TEXTS: [(&str, &str); 2] = [("G.Text", "pub mod In\n"), ("G.Text.In", D)];

impl Given {
    /// `marks`: it states the mark of `G.Given`, as it should.
    fn new(describe: &'static str, marks: bool) -> Given {
        Given {
            describe,
            mark: marks.then_some(IDENTITY),
            mark_of_the_text: None,
            gives_children: true,
            at_hand: true,
            asked: Default::default(),
            cites_an_axiom: false,
            cites: false,
            digs: Digs::Nothing,
            tactics: &[],
            leaves_out: &[],
            not_pub: &[],
            beside: false,
            not_now: false,
        }
    }
}

impl Plugin for Given {
    fn root(&self) -> &str {
        "G"
    }
    fn describe(&self) -> String {
        self.describe.into()
    }
    fn at_hand(&self) -> bool {
        self.at_hand
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        (name != "G.Text" || self.gives_children).then(|| {
            let stated = |module: &&str| !self.leaves_out.contains(module);
            let mut all = Child::among(
                (["G.Given", "G.Text.In"].iter().copied().filter(stated))
                    .chain(self.beside.then_some("G.Text.Beside")),
                name,
            );
            for child in &mut all {
                child.public = !self
                    .not_pub
                    .contains(&format!("{name}.{}", child.name).as_str());
            }
            all
        })
    }
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
        self.asked
            .lock()
            .expect("not poisoned")
            .push(name.to_string());
        let written = crate::plugin::Stretch::at_the_margin("given", crate::span::Handle(0));
        let built = match name {
            "G.Given" => Some(crate::plugin::BuiltModule {
                stretches: vec![written],
                imports: (self.cites_an_axiom.then(|| crate::plugin::BuiltImport {
                    module: "Ax".to_string(),
                    at: crate::span::Handle(0).into(),
                }))
                .into_iter()
                .chain(self.cites.then(|| {
                    let nobody_wrote_it = crate::plugin::StatedAt::Host(crate::span::Handle(1));
                    crate::plugin::BuiltImport::new("A", nobody_wrote_it)
                }))
                .collect(),
                ..Default::default()
            }),
            "G.Text" | "G.Text.In" => None,
            "G.Text.Beside" if self.beside => None,
            _ => return Err(format!("no module {name}")),
        };
        Ok(crate::plugin::PluginModule {
            identity: if built.is_some() {
                IDENTITY.to_string()
            } else {
                String::new()
            },
            built,
            syntax: Vec::new(),
            keeps_its_imports: false,
        })
    }
    fn mark(&self, name: &str) -> Option<String> {
        let mark = match name {
            "G.Given" => self.mark,
            "G.Text" => self.mark_of_the_text,
            _ => None,
        };
        mark.map(str::to_string)
    }
    fn tactics(&self, name: &str) -> Vec<crate::plugin::NamedTactic> {
        let named = |it: &&str| crate::plugin::NamedTactic {
            name: it.to_string(),
            code: Arc::new(super::tactics::of_a_plugin::The),
        };
        let how_many = match name {
            "G.Given" => self.tactics.len(),
            "G.Text.In" => 1,
            _ => 0,
        };
        self.tactics.iter().take(how_many).map(named).collect()
    }
    fn build(
        &self,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
        unreachable!("no module has syntax")
    }
    fn format(
        &self,
        _: &crate::plugin::Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
    ) -> Result<String, crate::plugin::Refusal> {
        unreachable!("no module has syntax")
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: crate::plugin::Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
    ) -> Result<(), crate::plugin::Refusal> {
        self.asked
            .lock()
            .expect("not poisoned")
            .push(format!("fill {name}"));
        let at = crate::span::Span::new(0, 5);
        if self.not_now {
            return Err(crate::plugin::Refusal::new(at, "not now").for_this_run());
        }
        let mut g = m.builder().group(&[], &[]);
        let body = match self.cites_an_axiom {
            true => g.global(m.named("Ax", &super::nm("a"))[0].global, at),
            false => g.universe(crate::build::Level::num(0), at),
        };
        let ty = g.universe(crate::build::Level::num(1), at);
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
        let given = names.name(&super::nm(m.written(0)), at)?;
        let out = m.submit(&names, &g.function(given, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        for (nth, cited) in ["good", "bad"]
            .into_iter()
            .enumerate()
            .filter(|_| self.cites)
        {
            let cited_row = m.named("A", &super::nm(cited))[0].global;
            let at = names.place(crate::span::Handle(10 + nth as u32));
            let mut g = m.builder().group(&[], &[]);
            let ty = g.universe(crate::build::Level::num(1), at);
            let body = g.global(cited_row, at);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm(&format!("tie-{cited}")), "this test", at)?;
            // (what becomes of it is the report's to say)
            m.submit(&names, &g.function(name, ty)?);
        }
        if self.digs != Digs::Nothing {
            let (at, at_the_hole) = (
                names.place(crate::span::Handle(20)),
                names.place(crate::span::Handle(21)),
            );
            if self.digs == Digs::WhatRestsOnAHoleAndThenAHole {
                let cited = m.named("A", &super::nm("bad"))[0].global;
                let mut g = m.builder().group(&[], &[]);
                let ty = g.universe(crate::build::Level::num(1), at);
                let body = g.global(cited, at);
                g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
                let name = names.given(&super::nm("first"), "this test", at)?;
                m.submit(&names, &g.function(name, ty)?);
            }
            let mut g = m.builder().group(&[], &[]);
            let ty = g.universe(crate::build::Level::num(1), at);
            let body = g.hole(None, None, at_the_hole);
            g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm("dug"), "this test", at)?;
            let dug = m.submit(&names, &g.function(name, ty)?).minted[0].1;
            if self.digs == Digs::AHoleAndWhatRestsOnIt {
                let mut g = m.builder().group(&[], &[]);
                let ty = g.universe(crate::build::Level::num(1), at);
                let body = g.global(dug, at);
                g.clause(crate::build::Lhs::Alias, body, Vec::new(), at);
                let name = names.given(&super::nm("on-dug"), "this test", at)?;
                m.submit(&names, &g.function(name, ty)?);
            }
        }
        Ok(())
    }
}

/// A text that names the plug-in's definition by its whole path.
const USES_GIVEN: &str = "pub u : Type 1\nu = G.Given.given\n";

// ------------------------------------------------------------------------------------------------ four modules

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = s z\n";
/// [`A`] with another `x`: what is proved of the old one is false of this one.
const A_OTHER: &str =
    "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
const B: &str = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
/// It is true while `A.x` is `s z`.
const C: &str = "from A use N, z, s\nfrom B use y\n\npub p : Id N y (s z)\np = refl\n";
const D: &str = "pub data U : Type 0 where\n  u : U\n";
const FOUR: [&str; 4] = ["A", "B", "C", "D"];

fn four(test: &str) -> World {
    World::memory(test, &[("A", A), ("B", B), ("C", C), ("D", D)])
}

/// antt looks up by its name what a header brings as `Path`. Its statement needs a text three imports down, which is opened for it: the check does not start over.
#[test]
fn a_path_that_the_header_brings_opens_what_its_statement_needs() {
    let top = "from P3 use Path\n\npub t : Type 1\nt = Type 0\n";
    let path = "from P1 use Mid\n\nabbrev pub Path : Mid → Type 1\nPath _ = Type 0\n";
    let texts = [
        ("P0", "pub data Q : Type 0 where\n  q : Q\n"),
        ("P1", "from P0 use Q\n\nabbrev pub Mid : Type 0\nMid = Q\n"),
        ("P2", path),
        ("P3", "pub from P2 use Path\n"),
        ("Top", top),
    ];
    let mut w = World::memory("brought-path", &texts);
    let roots = texts.map(|(name, _)| name);
    w.settle(&roots);
    w.set("Top", &format!("{top}-- a comment\n"));
    assert!(w.run_under(&roots, plainly).first_attempt.is_none());
}

/// A text that passes another on waits like any other: `Face` is opened only when an item of it is needed, and then with the text that its row denotes.
#[test]
fn a_text_with_a_row_for_another_text_is_opened_late() {
    let texts = [
        ("Low", D),
        (
            "Face",
            "pub use Low as R\n\npub data F : Type 0 where\n  f : F\n",
        ),
        (
            "Mid",
            "from Face use F, f\n\npub m : F\nm = f\n\npub n : Type 1\nn = Type 0\n",
        ),
        ("Top", "from Mid use n\n"),
    ];
    let mut w = World::memory("late-rows", &texts);
    let roots = texts.map(|(name, _)| name);
    w.settle(&roots);
    for (top, opened) in [
        ("t : Type 1\nt = Mid.n\n", false),
        ("t : Type 1\nt = let it = Mid.m in Type 0\n", true),
    ] {
        w.set("Top", top);
        let c = w.run_under(&roots, plainly);
        assert!(c.accepted() && c.first_attempt.is_none());
        let came = ["Low", "Face"].map(|name| of(&told(&c), name) == Loaded);
        assert_eq!(came, [opened; 2]);
    }
}

/// One that passes a plug-in's module on is opened at once: that table wants what only the graph knows.
#[test]
fn a_text_with_a_row_for_a_plugins_module_does_not_wait() {
    let texts = [
        (
            "Face",
            "pub use G.Given as R\n\npub data F : Type 0 where\n",
        ),
        ("Mid", "from Face use F\n\npub n : Type 0\nn = F\n"),
        ("Top", "from Mid use n\n"),
    ];
    let mut w = World::plugged("late-rows-plugged", &texts, Given::new("version 1", true));
    let roots = ["G.Given", "Face", "Mid", "Top"];
    w.settle(&roots);
    w.set("Top", "from Mid use n\n-- a comment\n");
    assert_eq!(of(&w.run(&roots), "Face"), Loaded);
}

/// The road from an empty cache directory. The first run makes every module from its source, and makes each a line from the head of the file that it has just written. From the
/// second run on every root stands. A standing root's report has the counts of its checked file and says where the file lies, and the answer lists its imports. ([`World::run`] holds the order, the counts and the imports to the road without the record. They are written out here once.)
#[test]
fn from_the_second_run_on_every_root_stands() {
    let w = four("road");
    assert_eq!(w.run(&FOUR), all(&FOUR, Made));
    for _ in 0..3 {
        let later = w.run_under(&FOUR, plainly);
        assert_eq!(told(&later), all(&FOUR, Stands));
        for (m, declared) in later.modules.iter().zip([2, 1, 1, 1]) {
            assert!(
                matches!(m.origin, ModuleOrigin::Artifact { declarations, items, .. }
                    if declarations == declared && items >= declared),
                "{}: {:?}",
                m.name,
                m.origin
            );
            assert_eq!(m.checked_file, CheckedFile::Held(Validity::StandsAsJudged));
            assert_eq!(m.checked_file_at, Some(w.cache(WITH).path_of(&m.name)));
            assert!(
                m.decls.is_empty() && m.stopped.is_none() && m.accepted(),
                "{m:?}"
            );
        }
        let listed = [
            ("A", vec![]),
            ("B", vec!["A"]),
            ("C", vec!["A", "B"]),
            ("D", vec![]),
        ];
        let listed = listed.map(|(name, its)| {
            (
                name.to_string(),
                its.into_iter().map(String::from).collect(),
            )
        });
        assert_eq!(imports(&later), BTreeMap::from(listed));
        assert_eq!(later.sources_parsed, 0);
        assert!(later.accepted());
    }
}

/// After an edit, the roots that are visited are those that read something which has moved, and those that a visited module reaches. The rest stand. A module that the edit makes false is
/// refused in the first run after the edit, and is accepted again in the first run after the edit is undone.
#[test]
fn an_edit_unseats_what_read_it_and_nothing_else() {
    let mut w = four("edits");
    w.settle(&FOUR);
    // a leaf: nothing imports C. C's check reaches A and B, so they are visited too
    w.set("C", &format!("{C}-- a comment\n"));
    let said = w.run(&FOUR);
    assert!(kept(of(&said, "A")) && kept(of(&said, "B")), "{said:?}");
    assert_eq!((of(&said, "C"), of(&said, "D")), (Made, Stands), "{said:?}");
    w.settle(&FOUR);
    // the bottom, and C stays true
    w.set("A", &format!("{A}\nabbrev pub more : N\nmore = z\n"));
    let said = w.run(&FOUR);
    assert_eq!((of(&said, "A"), of(&said, "D")), (Made, Stands), "{said:?}");
    assert_eq!((of(&said, "B"), of(&said, "C")), (Stands, Stands));
    w.settle(&FOUR);
    // the bottom, and C becomes false
    w.set("A", A_OTHER);
    let said = w.run(&FOUR);
    assert_eq!(
        (of(&said, "C"), of(&said, "D")),
        (Refused, Stands),
        "{said:?}"
    );
    // (a refused module has no checked file, so it has no line, and it is visited in every run)
    for _ in 0..3 {
        assert_eq!(of(&w.run(&FOUR), "C"), Refused);
    }
    w.set("A", A);
    assert_eq!(of(&w.run(&FOUR), "C"), Made);
    w.settle(&FOUR);
}

/// `f` gets its kept clauses, and its type and body stay. `rw` then reads the call otherwise, in a module beside `f`'s and in its parent.
#[test]
fn kept_clauses_that_come_unseat_who_asked_for_them() {
    let f = |last: &str| {
        format!(
            "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev idle : N\nidle = z\n\nabbrev pub f : N → N → N\nf z m = m\nf (s n) z = n\nf (s n) (s k) = s ({last})\n"
        )
    };
    let h = "from R.A use N, s, f\n\nh : (Q : N → N → Type 0) (a m b : N) (e : Prim.Path N (s a) b) (t : Q b (f (s (s a)) (s m))) → Q (s a) (f (s (s a)) (s m))\nh Q a m b e t = rw e t\n";
    let (parent, before) = (format!("pub mod A\n{h}"), f("unfold idle in f n k"));
    let texts = [("R", &*parent), ("R.A", &*before), ("B", h)];
    let mut w = World::memory("kept-clauses", &texts);
    w.settle(&["R", "B"]);
    w.set("R.A", &f("f n k"));
    let said = w.run(&["R", "B"]);
    assert_eq!((of(&said, "R"), of(&said, "B")), (Refused, Refused));
}

// ------------------------------------------------------------------------------------------------ each line stands by itself

/// The story of the three tests below. `m` uses a module that `edit` gives a text under which `m` checks (true) or does not (false). Between the edit and the run over `every` root there are
/// other runs over the same cache directory, `aside`, which judge the edited module and not `m`.
///
/// EACH LINE STANDS BY ITSELF: it holds a hash of all that its module reaches, as its own judge saw that. So it does not matter who has written the other lines since. The runs
/// aside renew the edited module's line, so that every module's own mark is that of its line, and `m` still does not stand: nobody has judged it over the new text.
///
/// The story is told twice: plainly, and with the edit undone and made again in between, each time with the runs aside. After the edit is undone `m` is accepted.
fn judged_aside(
    w: &mut World,
    every: &[&str],
    m: &str,
    edit: &dyn Fn(&mut World, bool),
    aside: &dyn Fn(&mut World),
) {
    w.settle(every);
    edit(w, false);
    aside(w);
    assert_eq!(of(&w.run(every), m), Refused, "plainly");
    edit(w, true);
    w.settle(every);
    edit(w, false);
    aside(w);
    edit(w, true);
    aside(w);
    assert_ne!(of(&w.run(every), m), Refused, "the edit is undone");
    edit(w, false);
    aside(w);
    assert_eq!(of(&w.run(every), m), Refused, "the edit is made again");
}

/// It is true while `A.x` is `s z`.
const M: &str = "from A use N, z, s, x\n\npub holds : Id N x (s z)\nholds = refl\n";

fn edit_a(w: &mut World, good: bool) {
    w.set("A", if good { A } else { A_OTHER });
}

/// [`judged_aside`], where the run aside is asked for the edited module alone: a file checked by itself.
#[test]
fn a_run_for_the_edited_module_alone_does_not_let_its_user_stand() {
    let mut w = World::memory("alone", &[("A", A), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A"]);
    });
}

/// [`judged_aside`], where two sets of roots that overlap are checked in turn. The first set has the edited module and not its user. The second has the user and not the edited
/// module, so the user must be refused there already: [`World::run`] holds each run to a fresh one.
#[test]
fn two_overlapping_sets_of_roots_do_not_let_a_user_stand() {
    let mut w = World::memory("sets", &[("A", A), ("B", B), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "B", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A", "B"]);
        w.run(&["B", "M"]);
    });
    // the same, and the second set does not have the user either
    let mut w = World::memory("sets-2", &[("A", A), ("B", B), ("M", M), ("D", D)]);
    judged_aside(&mut w, &["A", "B", "M", "D"], "M", &edit_a, &|w| {
        w.run(&["A", "B"]);
        w.run(&["B", "D"]);
    });
}

/// [`judged_aside`], where the run aside is another project's, over the same cache directory. Both projects have a library `p` with a module `p.A` of the same text.
#[test]
fn another_project_over_the_same_directory_does_not_let_a_user_stand() {
    let project = r#"{"name":"p"}"#;
    let mut w = World::disk(
        "projects",
        "one/antt-project.json",
        "p",
        &[
            ("one/antt-project.json", project),
            ("one/src/Lib.antt", "pub mod A\npub mod M\n"),
            ("one/src/A.antt", A),
            ("one/src/M.antt", &M.replace("from A ", "from p.A ")),
            ("two/antt-project.json", project),
            ("two/src/Lib.antt", "pub mod A\n"),
            ("two/src/A.antt", A),
        ],
    );
    let edit = |w: &mut World, good: bool| {
        for path in ["one/src/A.antt", "two/src/A.antt"] {
            w.set(path, if good { A } else { A_OTHER });
        }
    };
    judged_aside(&mut w, &["p", "p.A", "p.M"], "p.M", &edit, &|w| {
        w.go_by("two/antt-project.json");
        w.run(&["p.A"]);
        w.go_by("one/antt-project.json");
    });
}

// ------------------------------------------------------------------------------------------------ whether a module can be had

/// A module is refused if a child that one of its `mod` lines declares cannot be had. Whether it can be had stands in no text: here the child's text goes, and neither the parent's
/// text, nor any import's, nor any `mod` line moves. So a line keeps the declared children, and its module stands only if each of them can still be had. The same one level down:
/// the module that imports the parent does not stand either.
#[test]
fn a_declared_child_whose_text_goes_unseats_its_parent() {
    let child = "pub c : Type 1\nc = Type 0\n";
    let parent = "mod C\n\npub two : Type 1\ntwo = Type 0\n";
    let mut w = World::memory("child", &[("M", parent), ("M.C", child), ("D", D)]);
    w.settle(&["M", "M.C", "D"]);
    w.remove("M.C");
    assert_eq!(w.run(&["M", "D"]), these(&[("M", Refused), ("D", Stands)]));
    // (and where the caller still names the child)
    let said = w.run(&["M", "M.C", "D"]);
    assert_eq!(
        (of(&said, "M"), of(&said, "M.C"), of(&said, "D")),
        (Refused, Refused, Stands)
    );
    w.set("M.C", child);
    w.settle(&["M", "M.C", "D"]);

    let user = "from M use two\n\npub three : Type 1\nthree = two\n";
    let texts = [("M", parent), ("M.C", child), ("User", user), ("D", D)];
    let mut w = World::memory("child-below", &texts);
    w.settle(&["M", "M.C", "User", "D"]);
    w.remove("M.C");
    let said = w.run(&["M", "User", "D"]);
    assert_eq!(
        said,
        these(&[("M", Refused), ("User", Refused), ("D", Stands)])
    );
}

/// No folder of modules may be a symbolic link. Here the folder `src/M` becomes a link to the same folder elsewhere, so every text reads the same as before, and yet `p.M.C` can no longer be
/// had, and `p.N`, which uses it, is refused. So a module has a mark only where the resolver says that the module can be had, which is more than that its file can be read.
#[cfg(unix)]
#[test]
fn a_folder_of_modules_that_becomes_a_link_unseats_what_reaches_into_it() {
    let w = World::disk(
        "link",
        "antt-project.json",
        "p",
        &[
            ("antt-project.json", r#"{"name":"p"}"#),
            ("src/Lib.antt", "pub mod M\npub mod N\n"),
            ("src/M.antt", "pub mod C\n"),
            ("src/M/C.antt", "pub c : Type 1\nc = Type 0\n"),
            ("src/N.antt", "from p.M.C use c\n\npub n : Type 1\nn = c\n"),
        ],
    );
    w.settle(&["p.N"]);
    std::fs::create_dir_all(w.at("out")).expect("made");
    std::fs::rename(w.at("src/M"), w.at("out/M")).expect("moved");
    std::os::unix::fs::symlink("../out/M", w.at("src/M")).expect("linked");
    let through_the_link = std::fs::read_to_string(w.at("src/M/C.antt")).expect("it reads");
    assert!(through_the_link.starts_with("pub c"));
    assert_eq!(w.run(&["p.N"]), these(&[("p.N", Refused)]));
}

// ------------------------------------------------------------------------------------------------ plug-ins

/// Which code made a module is part of what the module is: its checked file and its report name [`Plugin::describe`]. Here a plug-in comes back with another description under
/// the same identity and the same mark. Its module does not stand, and the report names the new description. So too for a plug-in that states no mark.
#[test]
fn a_plugin_that_describes_itself_otherwise_unseats_its_module() {
    for marks in [true, false] {
        let test = if marks { "describe-marked" } else { "describe" };
        let roots = ["G.Given", "User"];
        let mut w = World::plugged(
            test,
            &[("User", USES_GIVEN)],
            Given::new("version 1", marks),
        );
        w.settle(&roots);
        let Texts::Plugged(_, plugin) = &mut w.texts else {
            unreachable!()
        };
        plugin.describe = "version 2";
        let c = w.run_under(&roots, plainly);
        assert_eq!(of(&told(&c), "G.Given"), Made, "{marks}");
        let by = |c: &LibraryChecked| {
            let said = c.module("G.Given").expect("reported").plugin.clone();
            said.and_then(|it| it.by).expect("a plug-in's")
        };
        assert_eq!(by(&c), "version 2");
        w.settle(&roots);
        assert_eq!(by(&w.run_under(&roots, plainly)), "version 2");
    }
}

/// What the mark is for: a plug-in that states one is not asked for a module that stands. The report still says which plug-in is behind the module. A plug-in that states none is
/// asked for the module, which is hashed, and the module stands all the same.
#[test]
fn a_plugin_that_states_a_mark_is_not_asked_for_a_module_that_stands() {
    for marks in [true, false] {
        let test = if marks { "marked" } else { "unmarked" };
        let (roots, plugin) = (["G.Given", "User"], Given::new("this test", marks));
        let asked = Arc::clone(&plugin.asked);
        let w = World::plugged(test, &[("User", USES_GIVEN)], plugin);
        w.settle(&roots);
        asked.lock().expect("not poisoned").clear();
        let c = w.with_the_record(&roots, plainly).checked;
        assert_eq!(told(&c), all(&roots, Stands), "{marks}");
        let asked = asked.lock().expect("not poisoned").clone();
        match marks {
            true => assert!(asked.is_empty(), "{asked:?}"),
            false => assert!(asked.contains(&"G.Given".to_string()), "{asked:?}"),
        }
        let said = c.module("G.Given").expect("reported").plugin.as_ref();
        let by = said.and_then(|it| it.by.as_deref());
        assert_eq!(by, Some("this test"), "{marks}");
        assert_eq!(c.plugins().len(), 1, "{marks}");
    }
}

/// Nor is it asked for one that rests on an axiom: the module's line has the list, which needs no text.
#[test]
fn a_plugin_is_not_asked_for_a_module_that_stands_and_rests_on_an_axiom() {
    let plugin = Given {
        cites_an_axiom: true,
        ..Given::new("this test", true)
    };
    let (roots, asked) = (["Ax", "G.Given"], Arc::clone(&plugin.asked));
    let w = World::plugged("cites", &[("Ax", "axiom pub a : Type 1\n")], plugin);
    w.settle(&roots);
    asked.lock().expect("not poisoned").clear();
    let c = w.with_the_record(&roots, plainly).checked;
    assert_eq!(told(&c), all(&roots, Stands));
    assert_eq!(*asked.lock().expect("not poisoned"), [""; 0]);
    let rests_on = &c.module("G.Given").expect("reported").rests_on;
    assert_eq!(
        rests_on.iter().map(|a| a.whole_name()).collect::<Vec<_>>(),
        ["Ax.a"]
    );
}

/// A mark is the very string that the plug-in states as the module's identity, and is stated only for a module that the plug-in makes ([`Plugin::mark`]). antt can hold a plug-in to that
/// whenever it has the module in hand. A module whose mark is another string, or a text with a mark, gets no line, so it never stands, and neither does what imports it.
#[test]
fn a_mark_that_is_not_what_a_mark_is_to_be_lets_nothing_stand() {
    let wrong = Given {
        mark: Some("another string"),
        ..Given::new("this test", true)
    };
    let w = World::plugged("mark-other", &[("User", USES_GIVEN)], wrong);
    for run in 1..=3 {
        let said = w.run(&["G.Given", "User"]);
        assert!(
            said.iter().all(|(_, how)| *how != Stands),
            "run {run}: {said:?}"
        );
    }
    for mark_of_the_text in [None, Some("a mark")] {
        let plugin = Given {
            mark_of_the_text,
            ..Given::new("this test", true)
        };
        let test = if mark_of_the_text.is_some() {
            "mark-of-a-text"
        } else {
            "no-mark-of-a-text"
        };
        let w = World::plugged(test, &ITS_TEXTS, plugin);
        for run in 1..=3 {
            let said = w.run(&["G.Text", "G.Text.In"]);
            let stands = run > 1 && mark_of_the_text.is_none();
            assert_eq!(of(&said, "G.Text") == Stands, stands, "run {run}: {said:?}");
        }
    }
}

/// Whether a module's children are given or declared by its `mod` lines is part of its shape, though the children be the same. Here the plug-in stops giving the children of `G.Text`, whose
/// text declares the same child, and no mark moves. Neither the module nor what lies below it stands in the next run.
#[test]
fn children_that_are_no_longer_given_unseat_what_lies_below() {
    let roots = ["G.Text", "G.Text.In", "G.Given"];
    let mut w = World::plugged("given-no-more", &ITS_TEXTS, Given::new("this test", true));
    w.settle(&roots);
    let Texts::Plugged(_, plugin) = &mut w.texts else {
        unreachable!()
    };
    plugin.gives_children = false;
    let said = w.run(&roots);
    assert!(
        kept(of(&said, "G.Text")) && kept(of(&said, "G.Text.In")),
        "{said:?}"
    );
    assert_eq!(of(&said, "G.Given"), Stands, "{said:?}");
    w.settle(&roots);
}

#[test]
fn a_refusal_for_this_run_is_kept_nowhere() {
    let texts = [
        (
            "Line",
            "from G.Given use given\n\npub a : Type 1\na = given\n",
        ),
        ("Path", "pub b : Type 1\nb = G.Given.given\n"),
    ];
    let roots = ["G.Given", "Line", "Path"];
    let mut w = World::plugged("not-now", &texts, Given::new("version 1", true));
    w.settle(&roots);
    for not_now in [true, false] {
        let Texts::Plugged(_, plugin) = &mut w.texts else {
            unreachable!()
        };
        (plugin.describe, plugin.not_now) = ("version 2", not_now);
        let c = w.with_the_record(&roots, plainly).checked;
        let at_a_limit = (c.modules.iter()).all(|m| m.verdict() == Verdict::OutOfStack);
        let told = (c.accepted(), at_a_limit);
        assert_eq!(told, (!not_now, not_now));
    }
}

#[test]
fn a_text_under_a_root_that_is_not_at_hand_is_not_taken() {
    let plugin = Given {
        at_hand: false,
        ..Given::new("this test", true)
    };
    let w = World::plugged("not-at-hand", &ITS_TEXTS, plugin);
    assert_eq!(of(&w.run(&["G.Text.In"]), "G.Text.In"), Refused);
}

/// A text under a plug-in's root that stands is not read beneath an edit, and is opened when it is needed.
#[test]
fn a_plugins_text_is_not_read_beneath_an_edit() {
    let mid = "from G.Text.In use U, u\n\npub m : U\nm = u\n\npub t : Type 1\nt = Type 0\n";
    let top = |name: &str| format!("from Mid use t\n\npub {name} : Type 1\n{name} = t\n");
    let texts = [ITS_TEXTS[0], ITS_TEXTS[1], ("Mid", mid), ("Top", &top("a"))];
    let roots = ["G.Text", "G.Text.In", "Mid", "Top"];
    let mut w = World::plugged("plugins-text", &texts, Given::new("this test", true));
    w.settle(&roots);
    let needs_it = "from Mid use m\n\nabbrev pub b : G.Text.In.U\nb = m\n";
    for (top, how) in [(&*top("b"), Stands), (needs_it, Loaded)] {
        w.set("Top", top);
        let c = w.run_under(&roots, plainly);
        assert_eq!((c.unread, of(&told(&c), "G.Text.In")), (2, how));
        assert!(c.first_attempt.is_none());
    }
}

/// Modules over the two of [`Given`] that have tactics: `Low` names their definitions, and `Hands` hands a tactic on.
fn over_tactics(test: &str, marks: bool) -> (World, [&'static str; 6]) {
    let low = "from G.Text.In use U, u\n\nabbrev pub g : Type 1\ng = G.Given.given\n\nabbrev pub m : U\nm = u\n\npub t : Type 1\nt = Type 0\n";
    let plugin = Given {
        tactics: &["the", "also"],
        ..Given::new("this test", marks)
    };
    let hands = ("Hands", "pub from G.Given use the\n");
    let top = ("Top", "from Low use t\n\npub a : Type 1\na = t\n");
    let texts = [ITS_TEXTS[0], ITS_TEXTS[1], ("Low", low), hands, top];
    let roots = ["G.Given", "G.Text", "G.Text.In", "Low", "Hands", "Top"];
    let w = World::plugged(test, &texts, plugin);
    w.settle(&roots);
    (w, roots)
}

const CALLS_THE: &str = "from Hands use the\n\npub b : Type 1\nb = the (Type 1) (Type 0)\n";

/// A module to which its plug-in gives tactics is not read beneath an edit. When it is opened, for a row or for an item, its tactics enter with it.
#[test]
fn a_module_with_tactics_is_not_read_beneath_an_edit() {
    let call = "\npub b : Type 1\nb = the (Type 1) (Type 0)\n";
    let edits = [
        (
            "from Low use t\n\npub b : Type 1\nb = t\n",
            [Stands, Stands],
        ),
        (
            "from Low use g\n\npub b : Type 1\nb = g\n",
            [Loaded, Stands],
        ),
        (CALLS_THE, [Loaded, Stands]),
        (
            &format!("from G.Given use also as the\n{call}"),
            [Loaded, Stands],
        ),
        (
            "from Low use m\n\nabbrev pub b : G.Text.In.U\nb = G.Given.the G.Text.In.U m\n",
            [Loaded, Loaded],
        ),
        (
            &format!(
                "from Low use m\nfrom Hands use the\nfrom G.Text.In use U, the as its\n{call}\npub c : U\nc = its U m\n"
            ),
            [Loaded, Loaded],
        ),
    ];
    for marks in [true, false] {
        let (mut w, roots) = over_tactics(&format!("tactics-{marks}"), marks);
        for (top, [given, text]) in edits {
            w.set("Top", top);
            let c = w.run_under(&roots, plainly);
            let said = told(&c);
            let how = [of(&said, "G.Given"), of(&said, "G.Text.In")];
            assert_eq!(how, [given, text], "{marks}: {top}");
            assert!(c.accepted() && c.first_attempt.is_none(), "{marks}: {top}");
            // (what `Top`'s file has read of a tactic's row holds in the next run)
            w.settle(&roots);
        }
    }
}

/// A plug-in that breaks its word: under the same mark it gives a tactic no more, or gives a name twice. A check that opens the module says what a fresh one says.
#[test]
fn a_tactic_that_goes_under_the_same_mark_is_missed_when_its_module_is_opened() {
    for (test, now) in [("gone", &["also"][..]), ("twice", &["the", "the"])] {
        let (mut w, roots) = over_tactics(&format!("tactics-{test}"), true);
        let Texts::Plugged(_, plugin) = &mut w.texts else {
            unreachable!()
        };
        plugin.tactics = now;
        w.set("Top", CALLS_THE);
        let roots = [roots[0], roots[4], roots[5]];
        let c = w.with_the_record(&roots, plainly).checked;
        assert!(!c.accepted(), "{test}");
        w.held_to_a_fresh_run(&c, &roots, plainly);
    }
}

// ------------------------------------------------------------------------------------------------ a limit that we state

/// A LIMIT THAT WE STATE, pinned so that we hear if it widens (docs/packaging.md §4.3a, "The record of what was judged", Limits).
///
/// A session has one term arena for all its modules. A module that fills it can push another module, which reaches nothing of it, out of memory. So a fresh run over both
/// cannot tell of the second: its verdict is `out-of-memory`, which says nothing against the text. With the record the second module stands, which is a true yes. No key can hold this:
/// the second module's check does not reach the first. The record makes such a run say yes more often, and never no. It is also no wider than before the record: a run that
/// finds the second module's checked file leaves it unopened and says yes too.
///
/// The fault's own text fills the arena's table of literals, with numerals of the native extension `nat`. This crate's tests do not link that extension, so the arena is made
/// small here and its table of term nodes is filled, which is the same limit with the same verdict.
#[test]
fn a_module_that_another_one_would_push_out_of_memory_stands() {
    fn small_arena(opts: CheckOptions) -> CheckOptions {
        let arena = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
        CheckOptions {
            limits: opts.limits.with_arena(arena),
            ..opts
        }
    }
    /// A term of about four times two to the `depth` nodes. No two of its branches are equal, so about three in eight of those nodes are stored.
    fn term(depth: usize, k: usize) -> String {
        match depth {
            1 => format!("(g c{} c{})", k / 64, k % 64),
            _ => format!(
                "(g {} {})",
                term(depth - 1, 2 * k),
                term(depth - 1, 2 * k + 1)
            ),
        }
    }
    let constants: String = (0..64).map(|k| format!("  c{k} : N\n")).collect();
    let own = &format!("data N : Type 0 where\n{constants}\nabbrev g : N → N → N\ng a b = a\n\n");
    // (a tenth of the arena)
    let b = format!("{own}abbrev mid : N\nmid = {}\n", term(12, 0));
    // (more than the whole arena, in small pieces: what is left when a piece is refused has no room for B's term. Each piece has a `g` of its own, so that no two share their nodes.)
    let pieces = (0..100).map(|k| {
        let piece = term(9, 0).replace('g', &format!("g{k}"));
        format!("abbrev g{k} : N → N → N\ng{k} a b = a\n\nabbrev big{k} : N\nbig{k} = {piece}\n\n")
    });
    let filling = format!("{own}{}", pieces.collect::<String>());
    let roots = ["q.A", "q.B"];
    let mut w = World::memory("arena", &[("q.A", own), ("q.B", &b)]);
    w.run_under(&roots, small_arena);
    assert_eq!(told(&w.run_under(&roots, small_arena)), all(&roots, Stands));
    w.set("q.A", &filling);
    let fresh = w.fresh(&roots, small_arena);
    assert_eq!(
        fresh.module("q.A").expect("reported").verdict(),
        Verdict::OutOfMemory
    );
    assert_eq!(
        fresh.module("q.B").expect("reported").verdict(),
        Verdict::OutOfMemory
    );
    let with = told(&w.with_the_record(&roots, small_arena).checked);
    assert_eq!(with, these(&[("q.A", Refused), ("q.B", Stands)]));
    let without = told(&w.without_the_record(&roots, small_arena).checked);
    assert_eq!(without, these(&[("q.A", Refused), ("q.B", Unopened)]));
}

// ------------------------------------------------------------------------------------------------ files that go, and a damaged record

/// A root stands only if a file lies at its place in the cache directory, because a caller may gather the checked files by the modules' names. Here a standing root's file is
/// deleted: the root is visited and made from its source, and the file is there again. What imports it still stands: nothing that bears on its check has changed.
#[test]
fn a_root_whose_checked_file_is_gone_is_visited_and_the_file_comes_back() {
    let w = four("file-gone");
    w.settle(&FOUR);
    for which in [WITH, WITHOUT] {
        std::fs::remove_file(w.cache(which).path_of("A")).expect("it was there");
    }
    let said = w.run(&FOUR);
    assert_eq!(
        said,
        these(&[("A", Made), ("B", Stands), ("C", Stands), ("D", Stands)])
    );
    assert!(w.cache(WITH).path_of("A").is_file());
    w.settle(&FOUR);
}

/// A run can be cut off between writing a module's checked file and making its line. So a line keeps the length of the file that it was made from, and a root stands only if a file of
/// that length lies at its place. Here a file of another length is planted at a standing root's place: the root is visited, the file is found out as it always was, and the right file
/// is there again.
#[test]
fn a_root_with_a_file_of_another_length_at_its_place_is_visited() {
    let w = four("another-length");
    w.settle(&FOUR);
    let right = std::fs::read(w.cache(WITH).path_of("A")).expect("its checked file");
    for planted in [&[&right[..], b"\n"].concat()[..], &right[..right.len() - 1]] {
        for which in [WITH, WITHOUT] {
            std::fs::write(w.cache(which).path_of("A"), planted).expect("written");
        }
        let said = w.run(&FOUR);
        assert_eq!(
            said,
            these(&[("A", Made), ("B", Stands), ("C", Stands), ("D", Stands)])
        );
        assert!(std::fs::read(w.cache(WITH).path_of("A")).expect("a file") == right);
        w.settle(&FOUR);
    }
}

/// A run is cut off after it has written the files for an edited text, and the edit is undone. The file of the edited module's reader has the length and the head that were judged, and states
/// another hash for what it read. A caller that gathers the files by the modules' names must not be left with it.
#[test]
fn a_file_that_a_run_which_was_cut_off_has_left_is_made_again() {
    let record = |field: &str| format!("pub record W : Type 1 where\n  pub {field} : Type 0\n");
    let reader = "from A use W\n\nabbrev pub V : Type 1\nV = W\n";
    for under in [plainly as Under, allow_holes] {
        let mut w = World::memory("cut-off", &[("A", &record("k")), ("B", reader)]);
        w.settle_under(&["A", "B"], under);
        let read = |at: PathBuf| std::fs::read(at).expect("a file");
        let place = w.cache(WITH).path_of("B");
        let line = match w.allows_holes(under) {
            true => w.record_of_the_flag(),
            false => w.record(),
        };
        let (judged, lines) = (read(place.clone()), read(line.clone()));
        w.set("A", &record("j"));
        w.run_under(&["A", "B"], under);
        let left = read(place.clone());
        assert!(left != judged && left.len() == judged.len());
        assert_eq!(head_lines(&left), head_lines(&judged));
        std::fs::write(line, lines).expect("written");
        w.set("A", &record("k"));
        let said = told(&w.run_under(&["A", "B"], under));
        assert_eq!(said, all(&["A", "B"], Made));
        assert!(read(place) == judged);
        w.settle_under(&["A", "B"], under);
    }
}

/// A LIMIT THAT WE STATE, pinned so that we hear if it widens. Of a standing root's checked file only the length and the seal are looked at. So a file that was damaged elsewhere stays at
/// the root's place for as long as the root stands, and a caller that gathers the files by the modules' names gathers it. No verdict rests on such a file: as soon as a run opens it,
/// because something that needs it has changed, the file is found out, the check starts over, and the file is written anew.
#[test]
fn a_file_of_the_same_length_and_other_bytes_stays_while_its_root_stands() {
    let mut w = four("same-length");
    w.settle(&FOUR);
    let place = w.cache(WITH).path_of("A");
    let right = std::fs::read(&place).expect("its checked file");
    let mut planted = right.clone();
    *planted.last_mut().expect("a byte") ^= 1;
    std::fs::write(&place, &planted).expect("written");
    for _ in 0..2 {
        assert_eq!(
            told(&w.with_the_record(&FOUR, plainly).checked),
            all(&FOUR, Stands)
        );
        assert!(std::fs::read(&place).expect("a file") == planted);
    }
    w.set("B", &format!("{B}-- a comment\n"));
    let checked = w.with_the_record(&FOUR, plainly).checked;
    let said = told(&checked);
    assert_eq!((of(&said, "A"), of(&said, "B")), (Made, Made), "{said:?}");
    assert!(checked.first_attempt.is_some(), "it started over");
    assert!(std::fs::read(&place).expect("a file") == right);
}

/// The record's bytes are a function of what was checked, like those of every other file of the cache: it names no run and no date. So the same texts, checked into two empty
/// directories, leave the same record, in whatever order the roots are named, and whether the lines were made in one run or in several. A run in which everything stands leaves
/// the record as it is.
#[test]
fn the_records_bytes_are_a_function_of_what_was_checked() {
    let record = |test: &str, runs: &[&[&str]]| {
        let w = four(test);
        for roots in runs {
            w.with_the_record(roots, plainly);
        }
        std::fs::read(w.record()).expect("the record")
    };
    let first = record("bytes-1", &[&FOUR]);
    assert!(record("bytes-2", &[&FOUR]) == first, "a second directory");
    assert!(
        record("bytes-3", &[&FOUR, &FOUR, &FOUR]) == first,
        "runs in which all stand"
    );
    assert!(
        record("bytes-4", &[&["D", "C", "B", "A"]]) == first,
        "another order of the roots"
    );
    assert!(
        record("bytes-5", &[&["D"], &["B"], &["C", "A"]]) == first,
        "in several runs"
    );
}

/// The record `whole` as another build of antt would have written it: another build's id on its first line, and the checksum that fits.
fn of_another_build(whole: &[u8]) -> Vec<u8> {
    let id = crate::artifact::kernel_id();
    let at = (whole.windows(id.len()).position(|w| w == id.as_bytes())).expect("the build's id");
    let mut bytes = whole[..whole.len() - 8].to_vec();
    bytes[at + id.len() - 1] ^= 1;
    let mut sum = crate::checksum::Xxh64::new();
    sum.update(&bytes);
    bytes.extend_from_slice(&sum.finish().to_le_bytes());
    bytes
}

/// A record that is damaged, or that another build wrote, counts as no record: every root is visited, nothing panics, and since every root is then taken from its valid checked
/// file, the run after that one has them all standing again. No cut and no changed byte gets past the record's checksum.
#[test]
fn a_damaged_record_costs_one_run_of_visits() {
    let w = four("damaged");
    w.settle(&FOUR);
    let whole = std::fs::read(w.record()).expect("the record");
    let mut flipped = whole.clone();
    flipped[whole.len() / 2] ^= 1;
    for (what, bytes) in [
        ("cut short", &whole[..whole.len() - 1]),
        ("cut in the middle", &whole[..whole.len() / 2]),
        ("a byte is another", &flipped[..]),
        ("empty", &[][..]),
        ("another build's", &of_another_build(&whole)[..]),
    ] {
        std::fs::write(w.record(), bytes).expect("written");
        assert_eq!(w.run(&FOUR), all(&FOUR, Unopened), "{what}");
        assert_eq!(w.run(&FOUR), all(&FOUR, Stands), "{what}");
    }
    // every cut, and every byte: read as no record
    let aside = w.room.join("aside");
    std::fs::create_dir_all(&aside).expect("made");
    let read = |bytes: &[u8]| {
        std::fs::write(aside.join(crate::judged::FILE), bytes).expect("written");
        crate::judged::Record::read(&aside).names()
    };
    assert!(read(&whole) >= FOUR.len());
    for at in 0..whole.len() {
        assert_eq!(read(&whole[..at]), 0, "cut at {at}");
        let mut other = whole.clone();
        other[at] ^= 0x10;
        assert_eq!(read(&other), 0, "another byte at {at}");
    }
}

// ------------------------------------------------------------------------------------------------ what a run says of a module that it does not open

const AXIOM: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\naxiom pub a : Two\n";
const USES_THE_AXIOM: &str = "from Ax use Two, a\n\npub b : Two\nb = a\n";

/// An axiom in a file that nobody has edited is in every run's report and on every run's list. If it were not, a library with an axiom would read as proved from the second run
/// on. A module that states an axiom stands like any other, and its line brings the axiom's row, read by the reader of a checked file's head. Where the module
/// with the axiom is no root it is visited, as every module that is no root is.
#[test]
fn an_axiom_is_reported_in_every_run_also_where_its_module_stands() {
    for roots in [&["Ax", "User"][..], &["User"][..]] {
        let test = format!("axiom-{}", roots.len());
        let w = World::memory(&test, &[("Ax", AXIOM), ("User", USES_THE_AXIOM)]);
        for run in 1..=4 {
            let c = w.run_under(roots, plainly);
            let ax = c.module("Ax").expect("reported");
            let row = ax
                .decls
                .iter()
                .find(|d| d.name == "a")
                .expect("the axiom's row");
            assert_eq!(
                (row.status, row.assumed),
                (Status::Axiom, true),
                "run {run}"
            );
            let verdict = ax.verdict_were_its_axioms_accepted();
            assert_eq!(verdict, Verdict::AcceptedWithAxioms, "run {run}");
            assert_eq!(axioms(&c), ["Ax.a"], "run {run}");
            let wanted = match (run, roots.len()) {
                (1, _) => [Made, Made],
                (_, 2) => [Stands, Stands],
                _ => [Unopened, Stands],
            };
            assert_eq!(
                told(&c),
                these(&[("Ax", wanted[0]), ("User", wanted[1])]),
                "run {run}"
            );
        }
    }
}

/// What a line says is read before the loop, and a root whose line cannot be read is visited: it does not stand with less to say. Here the record's bytes are changed where the axioms'
/// line lies, and its sum is made anew, so that the record is read and that one line's list is no list. The run that visits the module makes the line anew.
#[test]
fn a_root_whose_line_cannot_be_read_is_visited() {
    let w = World::memory("unreadable", &[("Ax", AXIOM), ("User", USES_THE_AXIOM)]);
    w.settle(&["Ax", "User"]);
    let mut bytes = std::fs::read(w.record()).expect("the record");
    let body = bytes.len() - 8;
    let list = br#"[{""#;
    let at =
        (bytes[..body].windows(list.len()).rposition(|at| at == list)).expect("the axioms' list");
    bytes[at] = b'(';
    let sum = crate::judged::sum(&bytes[..body]);
    bytes[body..].copy_from_slice(&sum.to_le_bytes());
    std::fs::write(w.record(), bytes).expect("written");
    let c = w.with_the_record(&["Ax", "User"], plainly).checked;
    assert_eq!(told(&c), these(&[("Ax", Unopened), ("User", Stands)]));
    assert_eq!(axioms(&c), ["Ax.a"]);
    // (and that run has made the line anew)
    let c = w.with_the_record(&["Ax", "User"], plainly).checked;
    assert_eq!(told(&c), all(&["Ax", "User"], Stands));
    assert_eq!(axioms(&c), ["Ax.a"]);
}

/// What a run says of a module that it leaves unopened, it also says of one that stands: the notes of its declarations, the leaves of its `use` lines that nothing uses, and the
/// warnings of its header. Their places are places of the module's text, so the report has the text and its path too. [`World::run`] holds all of that to the road without the
/// record. This test sees to it that there is something to hold.
#[test]
fn a_standing_module_has_its_notes_its_unused_leaves_and_its_warnings() {
    let noted = "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev idle : Type 1\nidle = Type 0\n\npub Two-set : IsSet Two\nunfolding idle\nTwo-set = hlevel\n";
    let covers = "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n  pub g : U\n\nabbrev pub f : Type 1\nf = Type 0\n";
    let warned = "use lib.R\nfrom lib.R use R\n\nabbrev pub t : Type 1\nt = Type 0\n";
    let idle = "from lib.Two use Two, ff, tt\n\nabbrev pub one : Two\none = ff\n";
    let w = World::disk(
        "says",
        "antt-project.json",
        "lib",
        &[
            ("antt-project.json", r#"{"name":"lib"}"#),
            (
                "src/Lib.antt",
                "pub mod Two\npub mod R\npub mod Warned\npub mod Idle\n",
            ),
            ("src/Two.antt", noted),
            ("src/R.antt", covers),
            ("src/Warned.antt", warned),
            ("src/Idle.antt", idle),
        ],
    );
    let roots = ["lib", "lib.Two", "lib.R", "lib.Warned", "lib.Idle"];
    w.settle(&roots);
    let c = w.run_under(&roots, plainly);
    assert!(
        told(&c).iter().all(|(_, how)| *how == Stands),
        "{:?}",
        told(&c)
    );
    let of = |name: &str| c.module(name).expect("reported");
    let ModuleOrigin::Artifact { notes, .. } = &of("lib.Two").origin else {
        unreachable!("it stands")
    };
    assert!(
        matches!(&notes[..], [d] if d.name == "Two-set" && d.notes[0].1.starts_with("`idle` is an")),
        "{notes:?}"
    );
    assert_eq!(&*of("lib.Two").src, noted);
    assert_eq!(of("lib.Two").path, Some(w.at("src/Two.antt")));
    let unused: Vec<&str> = (of("lib.Idle").unused.iter())
        .map(|at| at.text(idle))
        .collect();
    assert_eq!(unused, ["tt"]);
    assert_eq!(&*of("lib.Idle").src, idle);
    assert!(!of("lib.Warned").header_warnings.is_empty());
    assert_eq!(&*of("lib.Warned").src, warned);
}

/// Where a standing module's names led is told by its line, and not by its file, whose head may be damaged.
#[test]
fn a_standing_module_tells_where_its_names_led_whatever_lies_at_its_place() {
    let over_a = "from A use N\n\nabbrev pub t : Type 0\nt = N\n";
    let w = World::memory("led", &[("A", A), ("T", over_a)]);
    w.settle(&["T"]);
    let place = w.cache(WITH).path_of("T");
    let head = crate::artifact::read_head(&place).expect("written").len();
    let mut damaged = std::fs::read(&place).expect("written");
    let seal = crate::artifact::seal_of(&damaged).expect("a seal").len();
    damaged[seal..head].fill(b'-');
    std::fs::write(&place, damaged).expect("written");
    let c = w.with_the_record(&["T"], plainly).checked;
    assert_eq!(of(&told(&c), "T"), Stands);
    let led = &c.module("T").expect("reported").walked;
    assert!(
        matches!(&led[..], [to] if &*to.module == "A" && to.by == crate::scope::Led::ByName),
        "{led:?}"
    );
}

// ------------------------------------------------------------------------------------------------ roots, and their order

/// Only a root stands. A module that is no root, and that a standing root's line leads to, is judged in every run from the file that lies there, as it always was: a caller that
/// hands antt the libraries beneath its own modules holds each run's word of them to the files that it served.
#[test]
fn a_module_that_is_no_root_never_stands() {
    let w = World::memory("roots", &[("A", A), ("B", B)]);
    assert_eq!(w.run(&["B"]), these(&[("A", Made), ("B", Made)]));
    for _ in 0..3 {
        assert_eq!(w.run(&["B"]), these(&[("A", Unopened), ("B", Stands)]));
    }
}

/// The reports stand in one order, that of a run over all roots, whichever of them were visited: the roots in the order named, each module after what it imports. antt's own
/// command and its callers go by that order. Here six modules are edited one after the other, under three orders of naming the roots, and [`World::run`] holds the order of each run
/// to that of the road without the record. The test itself sees to it that half of the runs or more have both kinds of module.
#[test]
fn the_reports_have_the_order_of_a_run_over_all_roots() {
    let e = "from A use N, z\nfrom D use U\n\nabbrev pub e : N\ne = z\n\nabbrev pub d : Type 0\nd = U\n";
    let f = "from A use N\nfrom B use y\nfrom E use e\n\nabbrev pub f : N\nf = y\n\nabbrev pub g : N\ng = e\n";
    let texts = [("A", A), ("B", B), ("C", C), ("D", D), ("E", e), ("F", f)];
    let mut w = World::memory("order", &texts);
    let orders = [
        ["A", "B", "C", "D", "E", "F"],
        ["F", "E", "D", "C", "B", "A"],
        ["D", "F", "B", "E", "A", "C"],
    ];
    w.settle(&orders[0]);
    let (mut edits, mut mixed) = (0, 0);
    for order in orders {
        for (name, text) in texts {
            edits += 1;
            w.set(name, &format!("{text}-- edit {edits}\n"));
            let said = w.run(&order);
            let standing = said.iter().filter(|(_, how)| *how == Stands).count();
            mixed += usize::from(0 < standing && standing < said.len());
        }
    }
    assert!(2 * mixed >= edits, "{mixed} of {edits} runs had both kinds");
}

/// A path behind a refusal is read ahead and not by the check. Its module is reported where a run from nothing has it, before the text that names it: while that text's file states the path, and once it has none.
#[test]
fn a_path_behind_a_refusal_orders_the_reports_as_in_a_run_from_nothing() {
    let low = "abbrev pub T : Type 1\nT = Type 0\n";
    let app = "use Low\n\npub cited : Low.T\ncited = Far.U\n";
    let texts = [("App", app), ("A", A), ("Far", D), ("Low", low)];
    let roots = texts.map(|(name, _)| name);
    let mut w = World::memory("order-behind-a-refusal", &texts);
    w.settle(&roots);
    w.set("Low", &low.replace("T ", "S "));
    let names = |c: &LibraryChecked| Vec::from_iter(c.modules.iter().map(|m| m.name.clone()));
    assert_eq!(names(&w.fresh(&roots, plainly)), ["Low", "Far", "App", "A"]);
    for _ in 0..3 {
        let c = w.run_under(&roots, plainly);
        assert_eq!(names(&c), ["Low", "Far", "App", "A"]);
        assert_eq!(of(&told(&c), "A"), Stands);
    }
}

/// A root that can no longer be loaded is reported last, and has no say in the order of the others, though the record still has a line for it. Here `B`, which is named first and
/// uses `A`, loses its text. `A` then comes where `M` brings it in, after `D`.
#[test]
fn the_line_of_a_root_that_cannot_be_loaded_does_not_move_the_order() {
    let mut w = World::memory("order-gone", &[("A", A), ("B", B), ("D", D), ("M", M)]);
    let roots = ["B", "D", "M"];
    w.run(&roots);
    let said = w.run(&roots);
    assert_eq!(
        said,
        these(&[("A", Unopened), ("B", Stands), ("D", Stands), ("M", Stands)])
    );
    w.remove("B");
    let said = w.run(&roots);
    assert_eq!(
        said,
        these(&[
            ("D", Stands),
            ("A", Unopened),
            ("M", Stands),
            ("B", Refused)
        ])
    );
}

/// Whoever listens to a check is told of the modules that it visits as their turns end, a root that could not be loaded last among them. The roots that stand have no turn: they are
/// told after all those, in the order of their own reports. [`check_and_hear`] holds every check of this file to that. Here the three cases are
/// written out: all stand, and one of them imports another that is named after it; some are visited; a root cannot be loaded.
#[test]
fn whoever_listens_is_told_of_the_visited_and_then_of_those_that_stand() {
    let glob = "pub mod Basic\npub from P.Basic use *\n";
    let texts = [("A", A), ("B", B), ("M", M), ("P", glob), ("P.Basic", D)];
    let roots = ["A", "B", "M", "P", "P.Basic"];
    let mut w = World::memory("told", &texts);
    let hear = |w: &World, roots: &[&str]| {
        let answer = w.with_the_record(roots, plainly);
        (told(&answer.checked), answer.heard)
    };
    hear(&w, &roots);
    let (said, heard) = hear(&w, &roots);
    assert_eq!(said, all(&["A", "B", "M", "P.Basic", "P"], Stands));
    assert_eq!(heard, ["A", "B", "M", "P.Basic", "P"]);
    w.set("M", &format!("{M}-- a comment\n"));
    let (said, heard) = hear(&w, &roots);
    assert_eq!((of(&said, "M"), of(&said, "B")), (Made, Stands), "{said:?}");
    assert_eq!(heard, ["A", "M", "B", "P.Basic", "P"]);
    let (said, heard) = hear(&w, &["A", "Nowhere", "B"]);
    assert_eq!(
        said,
        these(&[("A", Stands), ("B", Stands), ("Nowhere", Refused)])
    );
    assert_eq!(heard, ["Nowhere", "A", "B"]);
}

/// Jobs hold the readers' files to the old file of `Mid`, whose text stands. What reads `m` falls all the same once `Mid` is made anew, and what reads `k` is kept.
#[test]
fn a_file_that_was_judged_ahead_goes_by_what_its_owner_shows_now() {
    fn places(opts: CheckOptions) -> CheckOptions {
        let places = Arc::new(crate::session::Threads::new(4, || None));
        CheckOptions {
            places: Some(places),
            ..opts
        }
    }
    let two = "pub data N : Type 0 where\n  z : N\n  o : N\n";
    let low = |pick: &str| format!("pub from Two use {pick} as pick\n");
    let mid = "from Two use N, z\nfrom Via use pick\n\nabbrev pub m : N\nm = pick\n\nabbrev pub k : N\nk = z\n";
    let reader = |of: &str| format!("from Two use N, z\n\nt : Path N Mid.{of} z\nt = λ i. z\n");
    let via = "pub from Low use pick\n";
    let texts = [("Two", two), ("Low", &low("z")), ("Via", via), ("Mid", mid)];
    let mut w = World::memory("judged-ahead", &texts);
    let names = Vec::from_iter((0..40).map(|n| format!("R{n}")));
    for (n, name) in names.iter().enumerate() {
        w.set(name, &reader(["m", "k"][n % 2]));
    }
    // (the helpers above want the modules told in one thread's order)
    let run = |w: &World| {
        let Texts::Memory(texts) = w.texts.clone() else {
            unreachable!()
        };
        let (dirs, roots) = (w.dirs(WITH, plainly), names.clone());
        // (by the record the readers would come late)
        super::without_the_record(&dirs.own);
        antt_terms::with_large_stack(move |stack| {
            let mut texts = MemoryModules(texts.into_iter().collect());
            let opts = options(&dirs, stack, places);
            told(&check_modules(&roots, &mut texts, opts).expect("opened"))
        })
    };
    let said = run(&w);
    assert!(said.iter().all(|it| it.1 == Made), "{said:?}");
    w.set("Low", &low("o"));
    let said = run(&w);
    for (n, name) in names.iter().enumerate() {
        let (how, falls) = (of(&said, name), n % 2 == 0);
        assert_eq!((how == Refused, kept(how)), (falls, !falls), "{said:?}");
    }
}

/// Texts that are walked on threads get what they need of cached modules while a long row of other cached modules is judged.
#[test]
fn walks_do_not_wait_for_a_row_of_cached_modules() {
    use crate::session::{Event, Progress};
    let two = "pub data N : Type 0 where\n  z : N\n";
    let each = |n, line: &dyn Fn(usize) -> String| String::from_iter((0..n).map(line));
    let mid = each(6, &|n| format!("\nabbrev pub m{n} : N\nm{n} = z\n"));
    let mid = format!("from Two use N, z\n{mid}");
    let mut w = World::memory("a-row", &[("Two", two), ("Mid", &mid)]);
    let last = each(200, &|n| format!("use R{n}\n"));
    // (the longer texts begin first, and want something of `Mid` only after a while)
    let long = each(300, &|n| format!("\nx{n} : N\nx{n} = z\n"));
    let early = |n| format!("from Two use N, z\n{long}\nt : Path N Mid.m{n} z\nt = λ i. z\n");
    let roots = Vec::from_iter((0..6).map(|n| format!("E{n}")).chain(["Last".into()]));
    (0..200).for_each(|n| w.set(&format!("R{n}"), ""));
    let mut run = |edit: &str| {
        (0..6).for_each(|n| w.set(&roots[n], &early(n).replace("x", edit)));
        w.set("Last", &format!("{last}-- {edit}\n"));
        let Texts::Memory(texts) = w.texts.clone() else {
            unreachable!()
        };
        let (dirs, roots) = (w.dirs(WITH, plainly), roots.clone());
        super::without_the_record(&dirs.own);
        let done = Arc::new(std::sync::Mutex::new(Vec::new()));
        let (told, pause) = (done.clone(), if edit == "x" { 0 } else { 20 });
        let progress = Progress::to(move |event| {
            if let Event::Done { module, .. } = event {
                told.lock().expect("held").push(module.to_string());
                std::thread::sleep(std::time::Duration::from_millis(pause));
            }
        });
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                places: Some(Arc::new(crate::session::Threads::new(2, || None))),
                progress: Some(progress),
                ..options(&dirs, stack, plainly)
            };
            let mut texts = MemoryModules(texts.into_iter().collect());
            assert!(check_modules(&roots, &mut texts, opts).is_ok_and(|it| it.accepted()));
        });
        let done = done.lock().expect("held");
        let first = done.iter().position(|it| it.starts_with('E'));
        first.is_some() && first < done.iter().rposition(|it| it.starts_with('R'))
    };
    run("x");
    assert!(run("y"));
}

/// One load opens more modules than keep their interface lines parsed, and their names are used afterward.
#[test]
fn a_load_of_many_modules_enters_the_rows_of_all() {
    fn places(opts: CheckOptions) -> CheckOptions {
        let places = Arc::new(crate::session::Threads::new(4, || None));
        CheckOptions {
            places: Some(places),
            ..opts
        }
    }
    let lets = String::from_iter((0..80).map(|n| format!("let a{n} : N = L{n}.v in ")));
    let mid = format!("from Two use N, z\n\nabbrev pub m : N\nm = {lets}z\n");
    let top = "from Two use N, z\n\nt : Path N Mid.m z\nt = λ i. z\n";
    let two = "pub data N : Type 0 where\n  z : N\n";
    for how in [plainly, places] {
        let mut w = World::memory("many-at-once", &[("Two", two), ("Mid", &mid), ("Top", top)]);
        for n in 0..80 {
            w.set(
                &format!("L{n}"),
                "from Two use N, z\n\nabbrev pub v : N\nv = z\n",
            );
        }
        let run = |w: &World| {
            let Texts::Memory(texts) = w.texts.clone() else {
                unreachable!()
            };
            let dirs = w.dirs(WITH, plainly);
            antt_terms::with_large_stack(move |stack| {
                let mut texts = MemoryModules(texts.into_iter().collect());
                let opts = options(&dirs, stack, how);
                told(&check_modules(&["Top".into()], &mut texts, opts).expect("opened"))
            })
        };
        assert_eq!(of(&run(&w), "Top"), Made);
        w.set(
            "Top",
            &format!("{top}\nu : Path N L79.v L0.v\nu = λ i. z\n"),
        );
        let said = run(&w);
        assert!(
            of(&said, "Top") == Made && kept(of(&said, "Mid")),
            "{said:?}"
        );
    }
}

/// The cache's own threads change nothing of this: they read files ahead and save record packs.
#[test]
fn with_threads_for_the_cache_the_same_stand() {
    fn threads(opts: CheckOptions) -> CheckOptions {
        let cache = opts.cache.map(|cache| Cache {
            threads: 3,
            ..cache
        });
        CheckOptions { cache, ..opts }
    }
    let mut w = four("threads");
    assert_eq!(told(&w.run_under(&FOUR, threads)), all(&FOUR, Made));
    assert_eq!(told(&w.run_under(&FOUR, threads)), all(&FOUR, Stands));
    w.set("B", &format!("{B}-- a comment\n"));
    let said = told(&w.run_under(&FOUR, threads));
    assert_eq!((of(&said, "B"), of(&said, "D")), (Made, Stands), "{said:?}");
    assert_eq!(told(&w.run_under(&FOUR, threads)), all(&FOUR, Stands));
}

/// A check of a whole library names every module of the library as a root, so all of them stand from the second run on. The modules of a library that it depends on are no
/// roots of that check: they are judged in every run. After an edit in the dependency, what uses the edited module is visited.
#[test]
fn a_whole_library_stands_over_a_dependency_that_is_judged_in_every_run() {
    let mut w = World::disk(
        "library",
        "antt-project.json",
        "app",
        &[
            (
                "antt-project.json",
                r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            ),
            ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
            ("base/Lib.antt", "pub mod A\n"),
            ("base/A.antt", A),
            ("app/Lib.antt", "pub mod M\npub mod D\n"),
            ("app/M.antt", &M.replace("from A ", "from base.A ")),
            ("app/D.antt", D),
        ],
    );
    let Texts::Disk(project, library) = w.texts.clone() else {
        unreachable!()
    };
    w.texts = Texts::Library(project, library);
    let made = w.run(&[]);
    assert!(made.iter().all(|(_, how)| *how == Made), "{made:?}");
    let own = ["app", "app.M", "app.D"];
    for _ in 0..2 {
        let said = w.run(&[]);
        assert!(own.iter().all(|name| of(&said, name) == Stands), "{said:?}");
        assert_eq!(of(&said, "base.A"), Unopened, "{said:?}");
    }
    w.set("base/A.antt", A_OTHER);
    let said = w.run(&[]);
    assert_eq!(
        (of(&said, "app.M"), of(&said, "app.D")),
        (Refused, Stands),
        "{said:?}"
    );
}

/// A check of a whole project, which is what `antt check DIR` asks for, names every module of every library as a root of one session. So all stand from the second run on, those of a
/// dependency too, and the answer still says which reports are each library's part of the session, which goes by the imports. After an edit in the dependency, what uses the
/// edited module is visited, and the rest stands.
#[test]
fn a_whole_project_stands() {
    let mut w = World::disk(
        "project",
        "antt-project.json",
        "app",
        &[
            (
                "antt-project.json",
                r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            ),
            ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
            ("base/Lib.antt", "pub mod A\npub mod D\n"),
            ("base/A.antt", A),
            ("base/D.antt", D),
            ("app/Lib.antt", "pub mod M\npub mod D\n"),
            ("app/M.antt", &M.replace("from A ", "from base.A ")),
            ("app/D.antt", D),
        ],
    );
    w.texts = Texts::Project(w.at("antt-project.json"));
    let made = w.run(&[]);
    assert_eq!(made.len(), 6, "{made:?}");
    assert!(made.iter().all(|(_, how)| *how == Made), "{made:?}");
    let answer = w.with_the_record(&[], plainly);
    let said = told(&answer.checked);
    assert!(said.iter().all(|(_, how)| *how == Stands), "{said:?}");
    let app = answer
        .parts
        .iter()
        .find(|part| part.contains(&"app.M".to_string()));
    assert!(
        app.is_some_and(|part| part.contains(&"base.A".to_string())),
        "{:?}",
        answer.parts
    );
    w.run(&[]);
    w.set("base/A.antt", A_OTHER);
    let said = w.run(&[]);
    assert_eq!(
        (of(&said, "base.A"), of(&said, "app.M")),
        (Made, Refused),
        "{said:?}"
    );
    for name in ["base", "base.D", "app", "app.D"] {
        assert_eq!(of(&said, name), Stands, "{said:?}");
    }
}

// ------------------------------------------------------------------------------------------------ the key

/// The limits of a run bear on every module's check, so they are under every line. After a run under other limits nothing stands. The lines are then renewed under those limits.
#[test]
fn under_other_limits_nothing_stands() {
    let w = four("limits");
    w.settle(&FOUR);
    assert_eq!(told(&w.run_under(&FOUR, more_steps)), all(&FOUR, Made));
    assert_eq!(told(&w.run_under(&FOUR, more_steps)), all(&FOUR, Stands));
    assert_eq!(w.run(&FOUR), all(&FOUR, Unopened));
    assert_eq!(w.run(&FOUR), all(&FOUR, Stands));
}

/// What the project file says of the libraries bears on how every path is read, so it is under every line. Here a library gets a dependency, which no text names: nothing stands in
/// the next run.
#[test]
fn after_a_dependency_is_added_nothing_stands() {
    let mut w = World::disk(
        "deps",
        "antt-project.json",
        "p",
        &[
            ("antt-project.json", r#"{"name":"p"}"#),
            ("src/Lib.antt", "pub mod A\npub mod D\n"),
            ("src/A.antt", A),
            ("src/D.antt", D),
            ("other/Lib.antt", "pub o : Type 1\no = Type 0\n"),
        ],
    );
    let roots = ["p", "p.A", "p.D"];
    w.settle(&roots);
    w.set(
        "antt-project.json",
        r#"{"name": "p", "mounts": {"o": "other"}}"#,
    );
    w.set("other/antt-project.json", r#"{"name": "o", "src": "."}"#);
    let said = w.run(&roots);
    assert!(said.iter().all(|(_, how)| kept(*how)), "{said:?}");
    w.settle(&roots);
}

/// A line can lead to a module of a library that the project no longer has. Here the library `base` leaves the project file, and `app.M`, whose text still names it, has a line that leads
/// to `base.A`. The resolver knows no such library by now. The run says what a fresh one says: `app.M` is refused. So for a check of the whole project, and for one of the library `app`.
#[test]
fn a_line_that_leads_into_a_library_that_has_left_the_project_is_no_trouble() {
    for whole_project in [true, false] {
        let mut w = World::disk(
            if whole_project {
                "library-left"
            } else {
                "library-left-own"
            },
            "antt-project.json",
            "app",
            &[
                (
                    "antt-project.json",
                    r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
                ),
                ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
                ("base/Lib.antt", "pub mod A\n"),
                ("base/A.antt", A),
                ("app/Lib.antt", "pub mod M\npub mod D\n"),
                ("app/M.antt", &M.replace("from A ", "from base.A ")),
                ("app/D.antt", D),
            ],
        );
        if whole_project {
            w.texts = Texts::Project(w.at("antt-project.json"));
        }
        let roots = ["app", "app.M", "app.D"];
        w.run(&roots);
        assert_eq!(of(&w.run(&roots), "app.M"), Stands);
        w.set("antt-project.json", r#"{"name": "app", "src": "app"}"#);
        let said = w.run(&roots);
        assert_eq!(of(&said, "app.M"), Refused, "{said:?}");
        assert!(said.iter().all(|(name, _)| name != "base.A"), "{said:?}");
    }
}

// ------------------------------------------------------------------------------------------------ the tree of modules

/// A path walks through modules that its writer does not import, and a child is a module by its parent's word. So a module's line holds the `mod` lines of every module above it and above
/// what it reaches. Here `l.Reader` names `l.Deep.Leaf` and imports nothing of `l.Deep`. When `pub` comes off the line `mod Leaf`, the reader is refused. When `l.Deep` gets a child more, or
/// loses it again, all stay accepted, and `l.Deep.Leaf` and its reader are not visited. A module that has nothing to do with them stands throughout.
#[test]
fn a_mod_line_that_changes_unseats_what_walks_through_it() {
    let leaf = "pub data N : Type 0 where\n  z : N\n";
    let reader = "from l.Deep.Leaf use N, z\n\npub r : N\nr = z\n";
    let texts = [
        ("l.Deep", "pub mod Leaf\n"),
        ("l.Deep.Leaf", leaf),
        ("l.Reader", reader),
        ("l.Alone", D),
    ];
    let roots = ["l.Deep", "l.Deep.Leaf", "l.Reader", "l.Alone"];
    let mut w = World::memory("shape", &texts);
    w.settle(&roots);
    w.set("l.Deep", "mod Leaf\n");
    let said = w.run(&roots);
    assert_eq!(
        (of(&said, "l.Reader"), of(&said, "l.Alone")),
        (Refused, Stands),
        "{said:?}"
    );
    w.set("l.Deep", "pub mod Leaf\n");
    w.settle(&roots);
    // a child comes
    let more = [
        "l.Deep",
        "l.Deep.Leaf",
        "l.Deep.Other",
        "l.Reader",
        "l.Alone",
    ];
    w.set("l.Deep", "pub mod Leaf\npub mod Other\n");
    w.set("l.Deep.Other", D);
    let said = w.run(&more);
    let came = more.map(|name| of(&said, name));
    assert_eq!(came, [Made, Stands, Made, Stands, Stands]);
    w.settle(&more);
    // and goes
    w.set("l.Deep", "pub mod Leaf\n");
    w.remove("l.Deep.Other");
    let said = w.run(&roots);
    let came = roots.map(|name| of(&said, name));
    assert_eq!(came, [Made, Stands, Stands, Stands]);
    w.settle(&roots);
}

// ------------------------------------------------------------------------------------------------ where the record is not gone by

/// A caller that wants the session needs every module in it. For such a caller nothing ever stands, with `--allow-holes` or without it, whether the cache directory has seen only such runs
/// or has a record in which everything stands. Such a run makes no record, and one that makes no module from its source leaves the records that it finds as they are. (A check that allows
/// holes and wants no session goes by a record: [`with_holes`].)
#[test]
fn for_a_caller_that_wants_the_session_nothing_stands() {
    fn wanted_with_holes(opts: CheckOptions) -> CheckOptions {
        session_wanted(allow_holes(opts))
    }
    let none_stands = |c: &LibraryChecked| told(c).iter().all(|(_, how)| *how != Stands);
    for (test, under, settled_under) in [
        ("wanted", session_wanted as Under, plainly as Under),
        (
            "wanted-with-holes",
            wanted_with_holes as Under,
            allow_holes as Under,
        ),
    ] {
        let w = four(test);
        for run in 1..=4 {
            let c = w.run_under(&FOUR, under);
            assert!(none_stands(&c), "{test}, run {run}: {:?}", told(&c));
        }
        let records = || [w.record(), w.record_of_the_flag()];
        assert!(!records().iter().any(|record| record.exists()), "{test}");
        let w = four(&format!("{test}-settled"));
        w.settle_under(&FOUR, settled_under);
        let records =
            || [w.record(), w.record_of_the_flag()].map(|record| std::fs::read(record).ok());
        let before = records();
        assert!(before.iter().any(Option::is_some), "PREMISE: a record");
        let c = w.run_under(&FOUR, under);
        assert!(none_stands(&c), "{test}, over a record: {:?}", told(&c));
        assert!(records() == before, "{test}");
        w.settle_under(&FOUR, settled_under);
    }
}

/// A check starts over when a checked file that it has left unopened cannot be loaded once it is wanted. The second attempt goes over all roots and does not go by the record: nothing
/// stands in its answer. Here another run writes another file at `A`'s place after this run has read the head of the file there, and before `B`, which was edited, asks for the rest.
/// `C` is kept. The runs that follow find their way back.
#[test]
fn after_a_check_has_started_over_nothing_stands() {
    let mut w = four("starts-over");
    w.settle(&FOUR);
    // (an honest file, of a text in which `x` has another name)
    let other = World::memory("starts-over-other", &[("A", &A.replace("x", "w"))]);
    other.run(&["A"]);
    let other = std::fs::read(other.cache(WITH).path_of("A")).expect("the other file");
    w.set("B", &format!("{B}-- a comment\n"));
    // (`D` is edited too, and named first: so the first attempt makes it and writes its file, and the second makes it again)
    w.set("D", &format!("{D}-- a comment\n"));
    MEDDLE.set(Some(("A", w.cache(WITH).path_of("A"), other)));
    let c = w.with_the_record(&["D", "A", "B", "C"], plainly).checked;
    assert!(
        c.first_attempt.is_some(),
        "the test wants a check that starts over"
    );
    let said = told(&c);
    assert_eq!((of(&said, "A"), of(&said, "B")), (Made, Made), "{said:?}");
    assert!(kept(of(&said, "C")) && of(&said, "D") == Made, "{said:?}");
    let written = |c: &LibraryChecked| -> Vec<String> {
        let written = c.modules.iter().filter(|m| m.file_written);
        written.map(|m| m.name.clone()).collect()
    };
    assert_eq!(written(&c), ["D", "A", "B"]);
    let first = c.first_attempt.as_ref().expect("it started over");
    assert!(
        first
            .modules
            .iter()
            .any(|m| m.name == "D" && m.file_written)
    );
    let said = told(&w.with_the_record(&FOUR, plainly).checked);
    assert!(
        said.iter().all(|(_, how)| *how != Made && *how != Refused),
        "{said:?}"
    );
    let said = told(&w.with_the_record(&FOUR, plainly).checked);
    assert_eq!(said, all(&FOUR, Stands));
}

/// [`ModuleReport::file_written`], told as a story; every check in this file is held to it besides ([`check_and_hear`]). From nothing, every module's file is written. Then none. A module that
/// is refused gets a checked file in part at its place, and what uses it keeps its file. The next run makes the refused module again, comes to the very bytes that lie
/// there, and writes nothing. The mend writes that one file again. Then a refusal after which the module can have no file, since antt's two readings of its names differ: it gets a source-only mark at its place, and so
/// does what uses it, which has lost its file's footing. The next run makes both again and writes both marks again. The mend writes both files again.
#[test]
fn a_report_says_whether_the_call_put_a_file_at_the_modules_place() {
    let mut w = four("written");
    let written = |w: &World| -> Vec<String> {
        let c = w.with_the_record(&FOUR, plainly).checked;
        let written = c.modules.iter().filter(|m| m.file_written);
        written.map(|m| m.name.clone()).collect()
    };
    assert_eq!(written(&w), FOUR);
    assert!(written(&w).is_empty());
    w.set("B", &format!("{B}\nwrong : Type 0\nwrong = Type 0\n"));
    assert_eq!(written(&w), ["B"]);
    assert!(written(&w).is_empty());
    w.set("B", B);
    assert_eq!(written(&w), ["B"]);
    assert!(written(&w).is_empty());
    w.set("B", &format!("{B}\nwrong : Type 0\nwrong = nowhere D.U\n"));
    assert_eq!(written(&w), ["B", "C"]);
    assert_eq!(written(&w), ["B", "C"]);
    w.set("B", B);
    assert_eq!(written(&w), ["B", "C"]);
    assert!(written(&w).is_empty());
}

// ------------------------------------------------------------------------------------------------ a whole path in a term

const T: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const BASE: &str = "from l.T use N, z, s\n\nabbrev pub a : N\na = s z\n";
const ALT: &str = "from l.T use N, z\n\nabbrev pub a : N\na = z\n";

/// A text whose `r` is what the path `term` names, with no `use` line for it, and a proof that is true while that is `s z`.
fn reader_of(term: &str) -> String {
    format!(
        "from l.T use N, z, s\n\nabbrev pub r : N\nr = {term}\n\npub p : Id N r (s z)\np = refl\n"
    )
}

/// A reader may write a whole path in a term, with no `use` line. Where the path goes through a `pub use` row of another module, the reader's checked file lists that module only among
/// those that its check looked at, not among its imports. A line's edges take in both lists. Here the row comes to denote another module, under which the reader's proof is false:
/// the reader does not stand, and is refused.
#[test]
fn a_path_in_a_term_through_a_row_that_moves_unseats_its_reader() {
    let texts = [
        ("l.T", T),
        ("l.Base", BASE),
        ("l.Alt", ALT),
        ("l.Face", "pub use l.Base as K\n"),
        ("l.Reader", &reader_of("l.Face.K.a")),
        ("l.Alone", D),
    ];
    let roots = texts.map(|(name, _)| name);
    let mut w = World::memory("row", &texts);
    w.settle(&roots);
    w.set("l.Face", "pub use l.Alt as K\n");
    let said = w.run(&roots);
    assert_eq!(
        (of(&said, "l.Reader"), of(&said, "l.Alone")),
        (Refused, Stands),
        "{said:?}"
    );
}

/// The same through a glob. The parent passes on all that its child has, and the reader names one of those names through the parent. Then the glob line goes.
#[test]
fn a_path_in_a_term_through_a_glob_that_goes_unseats_its_reader() {
    let texts = [
        ("l.T", T),
        ("l.P", "pub mod Basic\npub from l.P.Basic use *\n"),
        ("l.P.Basic", BASE),
        ("l.Reader", &reader_of("l.P.a")),
        ("l.Alone", D),
    ];
    let roots = texts.map(|(name, _)| name);
    let mut w = World::memory("glob", &texts);
    w.settle(&roots);
    w.set("l.P", "pub mod Basic\n");
    let said = w.run(&roots);
    assert_eq!(
        (of(&said, "l.Reader"), of(&said, "l.Alone")),
        (Refused, Stands),
        "{said:?}"
    );
}

/// An order of events. A run makes the reader from its source, after an edit by which the reader comes to name `a` by a whole path through another module, which it does not
/// import. `l.Above` rests on the reader and is kept in that run. Both get lines at the end of that run, and the reader's must already hold the module that its path goes through:
/// it is made from the head of the file that the run has just written. Before the next run that module is edited so that the reader means something else, under which the
/// module above is false. Neither may stand in the next run, and the module above is refused there, not one run later.
#[test]
fn a_module_made_in_the_last_run_stands_on_all_that_its_check_looked_at() {
    let above = "from l.T use N, z, s\nfrom l.Reader use r\n\npub q : Id N r (s z)\nq = refl\n";
    let plain =
        |from: &str| format!("from l.T use N\nfrom {from} use a\n\nabbrev pub r : N\nr = a\n");
    let through = |path: &str| format!("from l.T use N\n\nabbrev pub r : N\nr = {path}\n");
    // (the test's name; where the reader has `a` from at first; the module that its path then goes through, before and after that is edited; the path)
    for (test, from, walked, before, after, path) in [
        (
            "made-last-row",
            "l.Base",
            "l.Face",
            "pub use l.Base as K\n",
            "pub use l.Alt as K\n",
            "l.Face.K.a",
        ),
        (
            "made-last-glob",
            "l.P.One",
            "l.P",
            "pub mod One\npub mod Two\npub from l.P.One use *\n",
            "pub mod One\npub mod Two\npub from l.P.Two use *\n",
            "l.P.a",
        ),
    ] {
        let plain = plain(from);
        let texts = [
            ("l.T", T),
            ("l.Base", BASE),
            ("l.Alt", ALT),
            ("l.P.One", BASE),
            ("l.P.Two", ALT),
            (walked, before),
            ("l.Reader", &plain[..]),
            ("l.Above", above),
        ];
        // (the two children of `l.P` are modules only where `l.P` is there to declare them)
        let there = |name: &str| walked == "l.P" || !name.starts_with("l.P.");
        let texts: Vec<(&str, &str)> = texts.into_iter().filter(|(name, _)| there(name)).collect();
        let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
        let mut w = World::memory(test, &texts);
        w.settle(&roots);
        w.set("l.Reader", &through(path));
        let said = w.run(&roots);
        assert_eq!(of(&said, "l.Reader"), Made, "{test}: {said:?}");
        assert!(
            kept(of(&said, "l.Above")),
            "{test}: the test wants it kept here: {said:?}"
        );
        w.set(walked, after);
        let said = w.run(&roots);
        assert_eq!(
            (of(&said, "l.Reader"), of(&said, "l.Above")),
            (Made, Refused),
            "{test}: {said:?}"
        );
    }
}

// ------------------------------------------------------------------------------------------------ modules with no line

/// A module that has no checked file gets no line, and neither does a module that imports it. Both are visited, and made from their texts, in every run. So when the refused module is
/// mended, the module above it is visited and accepted in that very run: no earlier word is kept for it. (A refused declaration alone does not leave a module without
/// a file: the next test. Here `x` is refused by the scope check with a whole path behind the name that it refuses, so antt's two readings of the module's names differ, and it gets a mark.)
#[test]
fn what_rests_on_a_module_with_no_file_is_visited_until_that_is_mended() {
    let wrong = A.replace("x = s z", "x = nowhere Aside.u");
    let texts = [("A", &*wrong), ("M", M), ("D", D), ("Aside", D)];
    let mut w = World::memory("no-file-below", &texts);
    let roots = ["A", "M", "D"];
    // (of the roots: the module that the path seems to name is reported too, or not, as the run comes by it)
    let run = |w: &World| -> Told {
        let of_the_roots = |(name, _): &(String, How)| roots.contains(&name.as_str());
        w.run(&roots).into_iter().filter(of_the_roots).collect()
    };
    assert_eq!(
        run(&w),
        these(&[("A", Refused), ("M", Refused), ("D", Made)])
    );
    for _ in 0..3 {
        assert_eq!(
            run(&w),
            these(&[("A", Refused), ("M", Refused), ("D", Stands)])
        );
    }
    w.set("A", A);
    assert_eq!(
        w.run(&roots),
        these(&[("A", Made), ("M", Made), ("D", Stands)])
    );
    assert_eq!(w.run(&roots), all(&roots, Stands));
}

/// A module with a refusal of its own has a checked file in part, and a line that does not let it stand: it is visited, and made from its text, in every run. What rests on the refused
/// declaration is skipped, and stands so, refused as it was judged, with its row ([`in_part`] has the whole of that). When the refused module is mended, the module above it is visited, since
/// the text of something that it reaches has changed; it is made again, since what it read of the mended name has changed; and it is accepted in that very run.
#[test]
fn what_rests_on_a_refused_declaration_stands_refused_until_that_is_mended() {
    let wrong = A.replace("x = s z", "x = N");
    let mut w = World::memory("refused-below", &[("A", &wrong), ("M", M), ("D", D)]);
    let roots = ["A", "M", "D"];
    assert_eq!(
        w.run(&roots),
        these(&[("A", Refused), ("M", Refused), ("D", Made)])
    );
    for _ in 0..3 {
        assert_eq!(
            w.run(&roots),
            these(&[("A", Refused), ("M", StandsInPart), ("D", Stands)])
        );
    }
    w.set("A", A);
    assert_eq!(
        w.run(&roots),
        these(&[("A", Made), ("M", Made), ("D", Stands)])
    );
    assert_eq!(w.run(&roots), all(&roots, Stands));
}

// ------------------------------------------------------------------------------------------------ how the roots are named

/// A module is reported once, however often it is named among the roots, and under whichever of its spellings: over a project a root may be named whole, or from its library's
/// top.
#[test]
fn a_root_that_is_named_twice_is_reported_once() {
    let w = four("twice");
    let roots = ["A", "B", "A", "C", "D", "D"];
    assert_eq!(w.run(&roots), all(&FOUR, Made));
    assert_eq!(w.run(&roots), all(&FOUR, Stands));
    let w = World::disk(
        "twice-spelled",
        "antt-project.json",
        "p",
        &[
            ("antt-project.json", r#"{"name":"p"}"#),
            ("src/Lib.antt", "pub mod A\npub mod D\n"),
            ("src/A.antt", A),
            ("src/D.antt", D),
        ],
    );
    let roots = ["p.A", "A", "D", "p.D"];
    assert_eq!(w.run(&roots), all(&["p.A", "p.D"], Made));
    assert_eq!(w.run(&roots), all(&["p.A", "p.D"], Stands));
}

// ------------------------------------------------------------------------------------------------ runs of two kinds over one directory

/// A run that does not go by the record still writes checked files into the same directory: an editor's session, for one, which wants the session. Here such a run comes between an
/// edit and its undoing. It writes a file for the edited text at the module's place. After the undoing the module is again what its line said. A caller may gather the checked files by
/// the modules' names, so a root must not stand over another text's file. Its line states the checksum of its own, so the
/// module is visited in the next run. [`World::run`] sees to the outcome: the two roads must leave the same files.
#[test]
fn a_file_written_by_a_run_that_does_not_go_by_the_record_is_not_left_under_a_standing_root() {
    let mut w = four("two-kinds");
    w.settle(&FOUR);
    let file = |w: &World| std::fs::read(w.cache(WITH).path_of("D")).expect("its checked file");
    let judged = file(&w);
    w.set("D", &format!("{D}\npub data W : Type 0 where\n  w : W\n"));
    let between = w.run_under(&FOUR, session_wanted);
    assert!(
        file(&w) != judged,
        "the run between wrote a file for the edited text: {:?}",
        between
            .module("D")
            .map(|m| (&m.origin, &m.checked_file, &m.src))
    );
    w.set("D", D);
    let said = w.run(&FOUR);
    assert!(file(&w) == judged, "{said:?}");
    w.settle(&FOUR);
}

/// The same, where the run between is the check of one file, which makes what the file imports and writes checked files for that.
#[test]
fn a_file_written_by_the_check_of_one_file_is_not_left_under_a_standing_root() {
    let mut w = four("one-file");
    w.settle(&FOUR);
    let file = |w: &World| std::fs::read(w.cache(WITH).path_of("A")).expect("its checked file");
    let judged = file(&w);
    w.set("A", &format!("{A}\nabbrev pub more : N\nmore = z\n"));
    for which in [WITH, WITHOUT] {
        let (Texts::Memory(texts), cache) = (w.texts.clone(), w.cache(which)) else {
            unreachable!()
        };
        let c = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(cache),
                ..CheckOptions::on(stack)
            };
            let mut resolve = MemoryModules(texts.into_iter().collect());
            crate::session::check_with("from B use y\n", "File", &mut resolve, opts)
        });
        assert!(c.verdict().builds(), "{:?}", c.stopped);
    }
    assert!(
        file(&w) != judged,
        "the check of the file wrote a file for the edited text"
    );
    w.set("A", A);
    let said = w.run(&FOUR);
    assert!(file(&w) == judged, "{said:?}");
    w.settle(&FOUR);
}

// ------------------------------------------------------------------------------------------------ lines that are out of date

/// A run reports the roots and what they reach now, not what a line says that they once reached. Here the reader's path led to `l.Alt`, which is no root. Then the row that the path goes
/// through comes to denote `l.Base`, and at the same time `l.Alt` is broken. The reader's own text has not changed, so its line is read, and that line still leads to `l.Alt`. Nothing
/// reaches `l.Alt` any more, so it is not reported, and the run accepts, as a fresh run does.
#[test]
fn a_module_that_only_a_line_out_of_date_leads_to_is_not_reported() {
    let texts = [
        ("l.T", T),
        ("l.Base", BASE),
        ("l.Alt", BASE),
        ("l.Face", "pub use l.Alt as K\n"),
        ("l.Reader", &reader_of("l.Face.K.a")),
    ];
    let roots = ["l.T", "l.Base", "l.Face", "l.Reader"];
    let mut w = World::memory("stale-edge", &texts);
    w.run(&roots);
    let said = w.run(&roots);
    assert_eq!(
        (of(&said, "l.Reader"), of(&said, "l.Alt")),
        (Stands, Unopened),
        "{said:?}"
    );
    w.set("l.Face", "pub use l.Base as K\n");
    w.set("l.Alt", "pub a : Type 0\na = Type 0\n");
    let c = w.run_under(&roots, plainly);
    assert!(
        c.module("l.Alt").is_none() && c.accepted(),
        "{:?}",
        told(&c)
    );
}

/// A root that stands can still come into the loop's graph: a visited module's text seems to name it by a path, so it is loaded, and then the path turns out to be none, and the edge
/// is dropped. A module that was loaded for nothing is listed apart from the reports, but a root is reported whatever reaches it. Here `M` names `Base.a`. Then its child, whose
/// names it takes by a glob, gets a `Base` of its own, which covers the module's name. `Base` is a root, and stands. So too where another root that stands imports it.
#[test]
fn a_standing_root_that_is_loaded_for_an_edge_that_is_dropped_is_still_reported() {
    let base = "from A use N, z, s\n\nabbrev pub a : N\na = s z\n";
    let m = "mod C\nfrom M.C use *\nfrom A use N\n\nabbrev pub r : N\nr = Base.a\n";
    let q = "from A use N\nfrom Base use a\n\nabbrev pub q : N\nq = a\n";
    for with_q in [false, true] {
        let mut texts = vec![("A", A), ("Base", base), ("M", m), ("M.C", D)];
        texts.extend(with_q.then_some(("Q", q)));
        let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
        let mut w = World::memory(
            if with_q {
                "dropped-edge-q"
            } else {
                "dropped-edge"
            },
            &texts,
        );
        w.settle(&roots);
        w.set("M.C", &format!("{D}\npub Base : U\nBase = u\n"));
        let c = w.run_under(&roots, plainly);
        assert!(
            c.module("Base").is_some() && c.opened_for_nothing.is_empty(),
            "{:?}",
            told(&c)
        );
        assert_eq!(c.modules.len(), roots.len(), "{:?}", told(&c));
    }
}

/// No mark speaks of a module's children ([`Plugin::children`]). So a child that goes, or stops being `pub`, moves what walks to it, though every identity and text stays, and back again.
#[test]
fn a_child_that_goes_or_is_no_longer_pub_moves_what_walks_to_it() {
    let users = [
        USES_GIVEN,
        "from G.Given use given\n\npub u : Type 1\nu = given\n",
        "use G.Given as R\n\npub u : Type 1\nu = R.given\n",
        "pub u : Type 1\nu = let k = G.Text.In.u in Type 0\n",
    ];
    let states: [(&[&str], &[&str]); 5] = [
        (&[], &[]),
        (&["G.Given"], &[]),
        (&[], &["G.Given"]),
        (&["G.Text.In"], &[]),
        (&[], &["G.Text.In"]),
    ];
    let mut moved = 0;
    for (u, user) in users.iter().enumerate() {
        for (i, was) in states.iter().enumerate() {
            for (j, now) in states.iter().enumerate().filter(|(j, _)| *j != i) {
                for marks in [true, false] {
                    let plugin = Given {
                        leaves_out: was.0,
                        not_pub: was.1,
                        ..Given::new("a plug-in whose children move", marks)
                    };
                    let mut texts = ITS_TEXTS.to_vec();
                    texts.extend([
                        ("T", *user),
                        ("Over", "from T use u\n\npub o : Type 1\no = u\n"),
                    ]);
                    let test = format!("children-{u}-{i}-{j}-{marks}");
                    let mut w = World::plugged(&test, &texts, plugin);
                    let roots = ["Over"];
                    let before = w.run_under(&roots, plainly).accepted();
                    w.run(&roots);
                    let Texts::Plugged(_, plugin) = &mut w.texts else {
                        unreachable!("it was made so")
                    };
                    (plugin.leaves_out, plugin.not_pub) = *now;
                    moved += usize::from(w.run_under(&roots, plainly).accepted() != before);
                    w.run(&roots);
                }
            }
        }
    }
    assert!(moved >= 40, "only {moved} edits moved a verdict");
}

// ------------------------------------------------------------------------------------------------ a walk

/// A walk of edits, made by a fixed rule, over a tree that has one of each thing that the tests above turn on: a proof that rests on a definition two modules away, a whole path
/// through a row and one through a glob, children that are declared, a name that comes to cover a path's first word, an axiom and its user, a note, a hole, a proof that fails with a chain of modules that wait for it and one that stands whole above them, and a module by itself. Each step gives one module another of its texts, under some
/// of which other modules are false, or takes its text away, and then checks some of the modules, named in some order. Now and then a root is named twice, a name is no module's, a
/// checked file goes, or the check is one that does not go by the record or has other limits.
/// [`World::run`] holds every step to the road without the record and to a fresh run. The test itself sees to it that the walk has runs in which some roots stand and some are
/// visited, runs in which something is refused, and runs in which a module that waits for a refused proof is taken from its checked file in part.
#[test]
fn a_walk_of_edits_and_sets_of_roots_says_what_a_fresh_run_says() {
    let (mixed, refusing, in_part, looked_up) = walk(2026, 60);
    assert!(
        mixed >= 20 && refusing >= 10 && in_part >= 5,
        "{mixed} mixed, {refusing} with a refusal, {in_part} with a module taken from a file in part"
    );
    assert!(
        looked_up.iter().all(|runs| *runs > 0),
        "a look-up over the walk's instances was refused, and held, in {looked_up:?} runs"
    );
}

/// The same walk from sixteen other starts, each of a hundred steps.
#[test]
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing.rs or crates/antt-elab/src/judged.rs"]
fn longer_walks_from_other_starts_say_what_a_fresh_run_says() {
    let starts: Vec<u64> = (1..=16).collect();
    // (eight at a time)
    for some in starts.chunks(8) {
        std::thread::scope(|scope| {
            let walks: Vec<_> = (some.iter())
                .map(|&start| scope.spawn(move || walk(start, 100)))
                .collect();
            for walk in walks {
                if let Err(panic) = walk.join() {
                    std::panic::resume_unwind(panic);
                }
            }
        });
    }
}

/// The walk of `steps` steps that begins at `start`. It gives the number of runs in which some modules stood and some did not, the number of runs in which something was refused, the
/// number of runs in which a module was taken from a checked file in part, and of the runs that reported `l.Looks`, how many refused it and how many did not.
fn walk(start: u64, steps: usize) -> (usize, usize, usize, [usize; 2]) {
    let one = "pub mod One\npub mod Two\npub from l.P.One use *\n";
    let two = "pub mod One\npub mod Two\npub from l.P.Two use *\n";
    let shut = "pub mod One\nmod Two\npub from l.P.One use *\n";
    let reader = "from l.T use N\n\nabbrev pub r : N\nr = l.Face.K.a\n";
    let above = "from l.T use N, z, s\nfrom l.Reader use r\n\npub q : Id N r (s z)\nq = refl\n";
    // (a proof that fails at the start; two modules that wait for it, one behind the other; and one that uses what is admitted of the first of those)
    let fails =
        "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 0\nbad = Type 0\n";
    let mended = fails.replace("bad : Type 0", "bad : Type 1");
    let rests = "from l.Fails use good, bad\n\nabbrev pub fine : Type 1\nfine = good\n\nabbrev pub rests : Type 1\nrests = bad\n";
    let further = "from l.Rests use rests\n\nabbrev pub further : Type 1\nfurther = rests\n";
    let whole = "from l.Rests use fine\n\nabbrev pub whole : Type 1\nwhole = fine\n";
    let globbed = reader_of("l.P.a");
    let inside = "from l.T use N\nfrom l.P.Two use a\n\nabbrev pub i : N\ni = a\n";
    let noted = "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev idle : Type 1\nidle = Type 0\n\npub Two-set : IsSet Two\nunfolding idle\nTwo-set = hlevel\n";
    let covers = "mod C\nfrom l.Covers.C use *\nfrom l.T use N\n\nabbrev pub c : N\nc = l.Base.a\n";
    let axiom = AXIOM;
    let user = USES_THE_AXIOM.replace("from Ax ", "from l.Ax ");
    let commented = |text: &str| format!("{text}-- a comment\n");
    // (A class with two instances, whose marks and values move, a module that passes them on, a look-up over that, and a proof by computing what it found. A pattern in another module than its match.)
    let class = "from l.T use N\n\npub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n";
    let instances = |first: &str, second: &str, value: &str| {
        format!(
            "from l.T use N, z, s\nfrom l.Cl use Cl\n\n{first}abbrev pub i : Cl\ni = record {{ v = {value} }}\n\n{second}abbrev pub j : Cl\nj = record {{ v = s z }}\n"
        )
    };
    let marked = [
        ("instance ", "", "z"),
        ("instance ", "instance ", "z"),
        ("", "instance ", "z"),
        ("", "", "z"),
        ("instance ", "", "s z"),
    ];
    let looks =
        "from l.T use N\nfrom l.Cl use get\nfrom l.Via use i, j\n\nabbrev pub g : N\ng = get\n";
    let proved = "from l.T use N, z\nfrom l.Looks use g\n\npub p : Id N g z\np = refl\n";
    let pattern = |mark: &str, body: &str| {
        format!("from l.T use N, z, s\n\n{mark}abbrev pub two : N → N\ntwo n = {body}\n")
    };
    let matches = "from l.T use N, z, s\nfrom l.Pattern use two\n\nabbrev pub less : N → N\nless z = z\nless (s z) = z\nless (two n) = n\n\npub q : Id N (less (s (s z))) z\nq = refl\n";
    // (Numbered fields, one with a name behind `as`, and an `open` line over them. A catch-all clause, as constructors come and go. A set that `hlevel` goes by.)
    let numbered = |first: &str, second: &str| {
        format!(
            "from l.T use N, z, s\n\npub record Rc : Type 0 where\n  {first}\n  {second}\n\nabbrev pub r : Rc\nr = record {{ 0 = z; 1 = s z }}\n"
        )
    };
    let opens = "from l.T use N, z, s\nfrom l.Rc use r\n\nopen r use «1» as one\n\npub o : Id N one (s z)\no = refl\n";
    let colors = "pub data Cs : Type 0 where\n  a : Cs\n  b : Cs\n";
    let catches = "from l.T use N, z, s\nfrom l.Colors use Cs, a, b\n\nabbrev pub code : Cs → N\ncode a = z\ncode _ = s z\n\npub c : Id N (code b) (s z)\nc = refl\n";
    let sets = |list: &str| {
        format!(
            "pub data O : Type 0 where\n  o : O\n\nunfoldable pub Z : Type 0\nZ = O\n\npub z_set : IsSet Z\nunfolding Z\nz_set = hlevel\n\npub other : IsSet O\nother = hlevel\n\npub ruleset H = ({list})\n"
        )
    };
    let by_a_set = "from l.Sets use Z, H\n\npub it : IsSet (Z × Z)\nit = hlevel H\n";
    // each module with the texts that it can have, the first at the start. (`gone`: it has none.)
    let gone = String::new;
    let tree: Vec<(&str, Vec<String>)> = vec![
        ("l.T", vec![T.into(), commented(T)]),
        ("l.Base", vec![BASE.into(), commented(BASE), ALT.into()]),
        ("l.Alt", vec![ALT.into(), commented(ALT)]),
        (
            "l.Face",
            vec![
                "pub use l.Base as K\n".into(),
                "pub use l.Alt as K\n".into(),
            ],
        ),
        ("l.Reader", vec![reader.into(), commented(reader)]),
        ("l.Above", vec![above.into(), commented(above)]),
        ("l.Fails", vec![fails.into(), commented(fails), mended]),
        ("l.Rests", vec![rests.into(), commented(rests)]),
        ("l.Further", vec![further.into(), commented(further)]),
        ("l.Whole", vec![whole.into(), commented(whole)]),
        ("l.P", vec![one.into(), two.into(), shut.into()]),
        ("l.P.One", vec![BASE.into(), commented(BASE)]),
        ("l.P.Two", vec![ALT.into(), BASE.into(), gone()]),
        ("l.Globbed", vec![globbed.clone(), commented(&globbed)]),
        ("l.Inside", vec![inside.into(), commented(inside)]),
        ("l.Noted", vec![noted.into(), commented(noted)]),
        ("l.Ax", vec![axiom.into(), commented(axiom)]),
        ("l.User", vec![user.clone(), commented(&user)]),
        ("l.Alone", vec![D.into(), commented(D), gone()]),
        (
            "l.Holed",
            vec![D.into(), format!("{D}\npub h : U\nh = ?\n")],
        ),
        // (a name of the child, which the parent takes by a glob, covers the first word of the parent's path)
        ("l.Covers", vec![covers.into(), commented(covers)]),
        (
            "l.Covers.C",
            vec![D.into(), format!("{D}\npub l : U\nl = u\n")],
        ),
        (
            "l.Cl",
            vec![
                class.into(),
                class.replace("⦃c : Cl⦄", "(c : Cl)").replace("⦃c⦄", "c"),
            ],
        ),
        ("l.In", marked.map(|(a, b, v)| instances(a, b, v)).to_vec()),
        (
            "l.Via",
            vec![
                "pub from l.In use i, j\n".into(),
                "pub from l.In use j as i, i as j\n".into(),
            ],
        ),
        ("l.Looks", vec![looks.into(), commented(looks)]),
        ("l.Proved", vec![proved.into(), commented(proved)]),
        (
            "l.Pattern",
            vec![
                pattern("pattern ", "s (s n)"),
                pattern("", "s (s n)"),
                pattern("pattern ", "s n"),
            ],
        ),
        ("l.Matches", vec![matches.into(), commented(matches)]),
        (
            "l.Rc",
            vec![
                numbered("pub 0 : N", "pub 1 as b : N"),
                numbered("pub 1 as b : N", "pub 0 : N"),
                numbered("pub 0 : N", "1 : N"),
            ],
        ),
        ("l.Opens", vec![opens.into(), commented(opens)]),
        (
            "l.Colors",
            vec![
                colors.into(),
                format!("{colors}  c : Cs\n"),
                colors.replace("  b : Cs\n", ""),
            ],
        ),
        ("l.Catches", vec![catches.into(), commented(catches)]),
        (
            "l.Sets",
            vec![sets("z_set"), sets("other"), sets("z_set, other")],
        ),
        ("l.BySet", vec![by_a_set.into(), commented(by_a_set)]),
    ];
    let at_first: Vec<(&str, &str)> = tree
        .iter()
        .map(|(name, texts)| (*name, &texts[0][..]))
        .collect();
    let mut w = World::memory(&format!("walk-{start}"), &at_first);
    let every: Vec<&str> = tree.iter().map(|(name, _)| *name).collect();
    w.run(&every);
    // (a generator of the plainest kind: the same walk in every run of the test)
    let mut state = start;
    let mut next = |below: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize % below
    };
    /// Says where a walk was when a comparison failed.
    struct At(u64, std::cell::Cell<usize>);
    impl Drop for At {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!(
                    "the walk that begins at {} stopped at step {}",
                    self.0,
                    self.1.get()
                );
            }
        }
    }
    let at = At(start, Default::default());
    let (mut mixed, mut refusing, mut in_part, mut looked_up) = (0, 0, 0, [0, 0]);
    for step in 0..steps {
        at.1.set(step);
        let (name, texts) = &tree[next(tree.len())];
        match &texts[next(texts.len())] {
            text if !text.is_empty() => w.set(name, text),
            _ if w.has(name) => w.remove(name),
            _ => {}
        }
        // (every other step the marks move: among so many modules a draw would seldom come to them)
        if step % 2 == 0 {
            let marks = (tree.iter())
                .find(|it| it.0 == "l.In")
                .expect("it is in the tree");
            w.set("l.In", &marks.1[step / 2 % marks.1.len()]);
        }
        // every third step is over all the modules; the others over those that a mask picks, from some place on, round
        let (mask, from) = (
            next(1 << tree.len()) | 1 << next(tree.len()),
            next(tree.len()),
        );
        let mut roots: Vec<&str> = (0..tree.len())
            .map(|k| (k + from) % tree.len())
            .filter(|k| step % 3 == 0 || mask & (1 << k) != 0)
            .map(|k| every[k])
            .collect();
        // now and then: a root is named twice, and one that is no module; a checked file goes; the run does not go by the record, or has other limits
        if step % 4 == 1 {
            roots.extend([roots[0], "l.Nowhere"]);
        }
        if step % 5 == 4 {
            let name = every[next(tree.len())];
            for which in [WITH, WITHOUT] {
                let _ = std::fs::remove_file(w.cache(which).path_of(name));
            }
        }
        let under: Under = match step {
            _ if step % 7 == 3 => session_wanted,
            _ if step % 11 == 5 => allow_holes,
            _ if step % 13 == 7 => more_steps,
            _ => plainly,
        };
        let said = told(&w.run_under(&roots, under));
        let standing = said.iter().filter(|(_, how)| stands(*how)).count();
        mixed += usize::from(0 < standing && standing < said.len());
        refusing += usize::from(
            said.iter()
                .any(|(_, how)| *how == Refused || taken_in_part(*how)),
        );
        in_part += usize::from(said.iter().any(|(_, how)| taken_in_part(*how)));
        for (_, how) in said.iter().filter(|(name, _)| name == "l.Looks") {
            looked_up[usize::from(*how != Refused)] += 1;
        }
    }
    (mixed, refusing, in_part, looked_up)
}

/// What a host is told before a check: a module has moved if no line has its own mark. An edit beneath it does not move it.
#[test]
fn a_host_is_told_which_modules_have_moved() {
    let dir = std::env::temp_dir().join(format!("antt-have-moved-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let room = dir.clone();
    antt_terms::with_large_stack(move |stack| {
        let names = ["A", "B", "C"].map(str::to_string);
        let opts = |allow_holes| CheckOptions {
            cache: Some(Cache {
                dir: room.clone(),
                threads: 0,
            }),
            allow_holes,
            session_wanted: false,
            ..CheckOptions::on(stack)
        };
        let texts = |a: &str| {
            let b = "from A use T\n\nabbrev pub U : Type 1\nU = T\n";
            let texts = [("A", a), ("B", b), ("C", "")];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            crate::session::MemoryModules(texts.into_iter().collect())
        };
        let a = "abbrev pub T : Type 1\nT = Type 0\n";
        let moved =
            |a: &str, holes| crate::session::have_moved(&names, &mut texts(a), &opts(holes));
        assert_eq!(moved(a, false), names);
        check_modules(&names[..2], &mut texts(a), opts(false)).expect("the session opens");
        for holes in [false, true] {
            assert_eq!(moved(a, holes), ["C"]);
            assert_eq!(moved(&format!("{a}-- edited\n"), holes), ["A", "C"]);
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// A line that lists walked modules keeps the head's `handles`, by which their places are told, though the head says nothing else.
#[test]
fn a_line_with_walked_modules_keeps_the_handles() {
    use crate::artifact::{HeadAlone, head_of, resealed, said_by};
    let over_a = "from A use N\n\nabbrev pub t : Type 0\nt = N\n";
    let w = World::memory("handles", &[("A", A), ("T", over_a)]);
    w.settle(&["T"]);
    let file = std::fs::read(w.cache(WITH).path_of("T")).expect("written");
    let (line, with) = (&b"--@ handles \n"[..], &b"--@ handles 70 71\n"[..]);
    let at = file
        .windows(line.len())
        .position(|w| w == line)
        .expect("the line");
    let forged = [&file[..at], with, &file[at + line.len()..]].concat();
    let forged = resealed(&forged).expect("a body line");
    let says = |file: &[u8], walks: bool| {
        let bytes = head_of(file).expect("it reads");
        let head = HeadAlone::parse(&bytes).expect("a head");
        said_by(head.head(), &bytes, false, walks, String::new()).expect("a text")
    };
    assert!(says(&file, true).is_none() && says(&forged, false).is_none());
    assert_eq!(says(&forged, true).expect("it says")[3], "70 71");
}
