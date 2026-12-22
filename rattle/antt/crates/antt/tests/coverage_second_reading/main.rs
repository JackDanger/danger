// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A second reading of coverage. antt compiles a function's clauses to eliminators; the kernel types
//! the result, but that the clauses are ALL the cases is the word of the compiler of matches
//! alone. This test reads coverage a
//! second time, from the parsed and scoped source, with code that shares nothing with the compiler
//! (`crates/antt-matches`), and compares the two verdicts on every function by clauses, and
//! on the cases of every `elim` expression, of the trees it is given. It is still not the kernel's
//! word: the two readings would have to fail alike.
//!
//! RED, and the test fails naming file and function: antt admits what this reading finds a case
//! missing in, or antt reports `MissingCases` where this reading finds every case covered. Where this
//! reading cannot decide it counts the function under the reason and never guesses.
//!
//! How sharp it is on a tree's own code is measured in the same run: of every function on which the
//! two agree, each clause is left out in turn and the rest read again. The figures printed per tree
//! say how often the reading then finds the case missing, how often it cannot decide (there a slip
//! of the compiler's would go unseen), and how often the rest still covers; about each of the last,
//! antt is asked what it makes of the text without that clause, and `MissingCases` there is RED too.
//!
//! The trees: the repository's `lib`, `bench`, `port/*`, `fixtures/surface/{accept,reject}`, and every
//! directory named in the environment variable `ANTT_COVER_TREES` (colon-separated). With
//! `ANTT_COVER_LIST` set, every clause that can be left out is listed by name. To ask about files of
//! one's own: `ANTT_COVER_EACH=dir:dir` reads those directories ALONE and prints, for each function
//! and each `elim` expression, both verdicts on a line that begins `EACH`.
//!
//! The test fails on RED, on a job that panics, on a `MissingCases` of antt's that it cannot lay to a
//! function, and if it compares next to nothing. Every other count is printed only, per tree in words
//! and once more as JSON on the last line, which begins `COVERAGE-JSON`.
//!
//! `read.rs` gets the patterns and declarations out of a text, `decide.rs` decides, `strikes.rs` shows
//! on small programs that the test bites.

mod decide;
#[path = "../../../antt-elab/tests/common/internal.rs"]
mod internal;
mod read;
mod strikes;

use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use antt_elab::ast::TmRef;
use antt_elab::elab::error::{ElabError, ElabErrorKind};
use antt_elab::project::{PROJECT_FILE, Project};
use antt_elab::scope::Clause;
use antt_elab::session::{self, CheckOptions, DeclReport, ProjectModules, Status};
use antt_elab::span::Span;

use decide::{Reading, Verdict, Why};
use read::{Function, Module, Reader};

/// What antt said of one function's clauses, or of one `elim` expression's cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Antt {
    Admits,
    /// `MissingCases`, reported at these very clauses or cases
    MissingCases,
    /// The declaration was not admitted for another reason: another error, a hole, a declaration it
    /// waits on, a `MissingCases` reported elsewhere in it.
    Otherwise,
}

/// The comparisons made in one tree, over functions by clauses or over `elim` expressions.
#[derive(Default)]
pub struct Tally {
    pub read: usize,
    /// functions in which no pattern is a constructor or a tuple: they cover whatever the types
    /// are, and are counted in `agreed_covered` too
    pub only_variables: usize,
    pub agreed_covered: usize,
    pub agreed_missing: usize,
    /// of the agreed, those where some column's type was unread and its sort was taken from the
    /// constructors that the patterns name
    pub by_patterns: usize,
    /// antt did not admit the declaration, for a reason other than this coverage: not compared
    pub not_compared: usize,
    /// per reason: how many, and the first one's place
    pub undecided: BTreeMap<Why, (usize, String)>,
    pub red: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.read += other.read;
        self.only_variables += other.only_variables;
        self.agreed_covered += other.agreed_covered;
        self.agreed_missing += other.agreed_missing;
        self.by_patterns += other.by_patterns;
        self.not_compared += other.not_compared;
        for (why, (n, example)) in other.undecided {
            self.undecided.entry(why).or_insert((0, example)).0 += n;
        }
        self.red.extend(other.red);
    }

    /// Compare the two verdicts on one function's clauses or one `elim`'s cases.
    pub fn compare(&mut self, place: &str, antt: Antt, reading: Reading) {
        self.read += 1;
        let agreed = usize::from(reading.by_patterns);
        match (antt, reading.verdict) {
            (Antt::Otherwise, _) => self.not_compared += 1,
            (_, Verdict::Undecided(why)) => {
                self.undecided.entry(why).or_insert((0, place.to_string())).0 += 1;
            }
            (Antt::Admits, Verdict::Covered) => {
                self.agreed_covered += 1;
                self.by_patterns += agreed;
            }
            (Antt::MissingCases, Verdict::Missing(_)) => {
                self.agreed_missing += 1;
                self.by_patterns += agreed;
            }
            (Antt::Admits, Verdict::Missing(row)) => self.red.push(format!(
                "{place}: antt admits it, and the second reading finds nothing for: {row}"
            )),
            (Antt::MissingCases, Verdict::Covered) => self.red.push(format!(
                "{place}: antt reports MissingCases, and the second reading finds every case covered"
            )),
        }
    }

    /// How many got a verdict from both, those apart whose patterns are all variables.
    fn compared(&self) -> usize {
        self.agreed_covered - self.only_variables + self.agreed_missing + self.red.len()
    }

    fn json(&self) -> serde_json::Value {
        let undecided: serde_json::Map<String, serde_json::Value> = (self.undecided.iter())
            .map(|(why, (n, _))| (format!("{why:?}"), (*n).into()))
            .collect();
        serde_json::json!({
            "read": self.read,
            "agreed_covered": self.agreed_covered,
            "only_variables": self.only_variables,
            "agreed_missing": self.agreed_missing,
            "by_patterns": self.by_patterns,
            "not_compared": self.not_compared,
            "undecided": undecided,
            "red": self.red.len(),
        })
    }

    fn line(&self, what: &str) -> String {
        let undecided: usize = self.undecided.values().map(|(n, _)| n).sum();
        let mut line = format!(
            "{} {what}: {} agreed covered ({} with variables only), {} agreed missing (in {} of the agreed some column's data type was read off its patterns), {} not compared, {undecided} undecided, {} RED",
            self.read,
            self.agreed_covered,
            self.only_variables,
            self.agreed_missing,
            self.by_patterns,
            self.not_compared,
            self.red.len(),
        );
        for (why, (n, example)) in &self.undecided {
            line.push_str(&format!(
                "\n      undecided {n}: {} (e.g. {example})",
                why.words()
            ));
        }
        line
    }
}

/// Everything counted in one tree.
#[derive(Default)]
struct Tree {
    clauses: Tally,
    elims: Tally,
    /// texts that antt itself stopped on (a parse error, an import it cannot resolve): what it
    /// reported before the stop is compared, the rest is nobody's
    antt_stopped: usize,
    /// texts that only THIS reading's parse or scope pass stopped on, and declaration groups that
    /// only it could not read although antt admitted them: nothing of them is read
    stopped: Vec<String>,
    unscoped: Vec<String>,
    /// functions for whose declaration antt gave no report
    unreported: Vec<String>,
    /// `elim` expressions outside functions with clauses (in data and record declarations, say),
    /// which this reading does not read
    elims_elsewhere: usize,
    /// jobs that panicked, antt's session or this reading, and faults of antt's own that its reports show: the test fails
    panicked: Vec<String>,
    /// under `ANTT_COVER_EACH`: both verdicts on each function and each `elim` expression, a line each
    each: Vec<String>,
    /// texts in which a `MissingCases` of antt's could not be laid to any function: it would go
    /// uncompared, so the test fails
    unplaced: Vec<String>,
    /// How sharp the reading is on this tree's own code. Of every function agreed covered that has
    /// two clauses or more and some constructor or tuple pattern, each clause was left out in turn
    /// and the rest read again (antt is not asked): how often the reading then finds a case
    /// missing, cannot decide, or still finds the clauses covering (the case left out is excused by
    /// an empty argument, or another clause overlaps it).
    struck_missing: usize,
    struck_undecided: BTreeMap<Why, usize>,
    /// … and of those, the ones that antt, asked about the text without that clause, admits too
    struck_covered_with_antt: Vec<String>,
    /// … and the rest, each with what antt said instead (a `MissingCases` there is RED)
    struck_covered: Vec<String>,
}

/// A clause that the reading does not miss when it is left out.
struct Spare {
    place: String,
    /// where the name of the declaration stands under which antt reports the function
    owner: Span,
    function: Span,
    clause: Span,
}

impl Tree {
    fn add(&mut self, other: Tree) {
        self.clauses.add(other.clauses);
        self.elims.add(other.elims);
        self.antt_stopped += other.antt_stopped;
        self.stopped.extend(other.stopped);
        self.unscoped.extend(other.unscoped);
        self.unreported.extend(other.unreported);
        self.unplaced.extend(other.unplaced);
        self.each.extend(other.each);
        self.elims_elsewhere += other.elims_elsewhere;
        self.panicked.extend(other.panicked);
        self.struck_missing += other.struck_missing;
        for (why, n) in other.struck_undecided {
            *self.struck_undecided.entry(why).or_default() += n;
        }
        self.struck_covered_with_antt
            .extend(other.struck_covered_with_antt);
        self.struck_covered.extend(other.struck_covered);
    }

    fn json(&self) -> serde_json::Value {
        let undecided: serde_json::Map<String, serde_json::Value> = (self.struck_undecided.iter())
            .map(|(why, n)| (format!("{why:?}"), (*n).into()))
            .collect();
        serde_json::json!({
            "functions": self.clauses.json(),
            "elims": self.elims.json(),
            "not_read": {
                "texts_antt_stopped_on": self.antt_stopped,
                "texts_only_the_reading_stopped_on": self.stopped.len(),
                "groups_only_the_reading_could_not_scope": self.unscoped.len(),
                "functions_without_a_report": self.unreported.len(),
                "elims_outside_functions_with_clauses": self.elims_elsewhere,
            },
            "a_clause_left_out": {
                "found_missing": self.struck_missing,
                "undecided": undecided,
                "still_covered_and_antt_admits": self.struck_covered_with_antt.len(),
                "still_covered_otherwise": self.struck_covered.len(),
            },
        })
    }

    fn lines(&self, tree: &str) -> String {
        let mut lines = format!(
            "COVERAGE {tree}: {}\n  and {}\n  not read: {} text(s) antt stopped on, {} text(s) only this reading stopped on, {} group(s) only it could not read, {} function(s) without a report, {} elim expression(s) outside functions with clauses\n  a clause left out: {} time(s) found missing, {} undecided, {} still covered and antt admits it so too, {} still covered otherwise",
            self.clauses.line("function(s) by clauses"),
            self.elims.line("elim expression(s)"),
            self.antt_stopped,
            self.stopped.len(),
            self.unscoped.len(),
            self.unreported.len(),
            self.elims_elsewhere,
            self.struck_missing,
            self.struck_undecided.values().sum::<usize>(),
            self.struck_covered_with_antt.len(),
            self.struck_covered.len(),
        );
        for (why, n) in &self.struck_undecided {
            lines.push_str(&format!("\n      then undecided {n}: {}", why.words()));
        }
        for first in [&self.stopped, &self.unscoped, &self.unreported]
            .into_iter()
            .filter_map(|v| v.first())
        {
            lines.push_str(&format!("\n      e.g. {first}"));
        }
        lines
    }
}

fn within(outer: Span, at: Span) -> bool {
    outer.start <= at.start && at.end <= outer.end
}

/// What antt said of each thing read of `f`, from the report of the declaration `f` belongs to: of
/// its clauses, then of the `elim` expressions `nodes`. A `MissingCases` error belongs to the
/// innermost `elim` expression it is reported inside; inside none, to the innermost function whose
/// text it is reported inside. Last, how many such errors were found to belong to `f`.
fn antt_says(
    f: &Function,
    all: &[Function],
    nodes: &[TmRef],
    report: &DeclReport,
) -> (Antt, Vec<Antt>, usize) {
    if report.status == Status::Admitted {
        return (Antt::Admits, vec![Antt::Admits; nodes.len()], 0);
    }
    let span = |n: &TmRef| f.home.ast.span(*n);
    let (mut clauses, mut elims) = (Antt::Otherwise, vec![Antt::Otherwise; nodes.len()]);
    let mut placed = 0;
    for e in report
        .errors
        .iter()
        .filter(|e| e.kind == ElabErrorKind::MissingCases)
    {
        let deeper = |g: &Function| {
            g.owner == f.owner
                && g.name != f.name
                && within(f.extent(), g.extent())
                && within(g.extent(), e.span)
        };
        if !within(f.extent(), e.span) || all.iter().any(deeper) {
            continue;
        }
        placed += 1;
        let holding = (0..nodes.len()).filter(|&k| within(span(&nodes[k]), e.span));
        match holding.min_by_key(|&k| span(&nodes[k]).end - span(&nodes[k]).start) {
            Some(k) => elims[k] = Antt::MissingCases,
            None => clauses = Antt::MissingCases,
        }
    }
    (clauses, elims, placed)
}

/// Read every function of one text and compare with antt's reports of the same text. What comes
/// back: the clauses that the reading does not miss when they are left out.
fn compare_text(
    tree: &mut Tree,
    reader: &Reader,
    shown: &str,
    module: &Module,
    reports: &[DeclReport],
    each: bool,
) -> Vec<Spare> {
    let (mut spares, mut placed): (Vec<Spare>, usize) = (Vec::new(), 0);
    tree.elims_elsewhere += module.elims_elsewhere;
    let both = |place: &str, reading: &Reading, report: &DeclReport, antt: Antt| {
        let read = match &reading.verdict {
            Verdict::Covered => "covered".to_string(),
            Verdict::Missing(row) => format!("MISSING {row}"),
            Verdict::Undecided(why) => format!("undecided ({})", why.words()),
        };
        let by = if reading.by_patterns {
            ", some column's data type read off its patterns"
        } else {
            ""
        };
        let first = report.errors.first().map_or(String::new(), |e| {
            format!(", first error {}", e.kind.name())
        });
        let compared = match antt {
            Antt::Admits => "compared as admitted",
            Antt::MissingCases => "compared as MissingCases",
            Antt::Otherwise => "not compared (antt refused the declaration, but not over this)",
        };
        format!(
            "EACH {place}: the reading: {read}{by}; antt: {}{first}; {compared}",
            report.status.name()
        )
    };
    let report_at = |at: Span| reports.iter().find(|d| within(d.span, at));
    // a group that antt refused too (a scope error is a scope error) is no gap of this reading's
    for (name, at, why) in &module.unscoped {
        if report_at(*at).is_none_or(|d| d.status == Status::Admitted) {
            tree.unscoped.push(format!("{shown}: {name} ({why})"));
        }
    }
    for (f, (readings, fixed)) in module.functions.iter().zip(module.readings(&reader.prog)) {
        let place = format!("{shown}: {}", f.spelled());
        let Some(report) = report_at(module.text.toks.span(f.owner)) else {
            tree.unreported.push(place);
            continue;
        };
        let reached = readings.reached;
        let nodes: Vec<TmRef> = readings.elims.iter().map(|(node, _)| *node).collect();
        let (of_clauses, of_elims, here) = antt_says(f, &module.functions, &nodes, report);
        placed += here;
        if let Some(reading) = readings.clauses {
            let agreed = of_clauses == Antt::Admits && matches!(reading.verdict, Verdict::Covered);
            tree.clauses.only_variables += usize::from(agreed && f.only_variables());
            tree.each
                .extend(each.then(|| both(&place, &reading, report, of_clauses)));
            tree.clauses.compare(&place, of_clauses, reading);
            // would the reading have noticed? each clause left out in turn
            if agreed && !f.only_variables() && f.clauses.len() > 1 {
                for k in 0..f.clauses.len() {
                    let struck = f.readings(&reader.prog, &fixed, Some(k));
                    // why the rest may still cover: by the leaves that each clause reaches
                    let leaves =
                        |all: &[TmRef], c: &Clause| all.iter().filter(|b| **b == c.body).count();
                    let mut others = f.clauses.iter().enumerate().filter(|(i, _)| *i != k);
                    let same =
                        others.all(|(_, c)| leaves(&struck.reached, c) == leaves(&reached, c));
                    let how = match (leaves(&reached, &f.clauses[k]), same) {
                        (0, _) => "the clause reached no case in the first place",
                        (_, false) => "another clause takes the case over",
                        (_, true) => {
                            "no other clause takes the case over: an empty argument excuses it"
                        }
                    };
                    match struck.clauses.map(|r| r.verdict) {
                        Some(Verdict::Missing(_)) => tree.struck_missing += 1,
                        Some(Verdict::Undecided(why)) => {
                            *tree.struck_undecided.entry(why).or_default() += 1;
                        }
                        _ => spares.push(Spare {
                            place: format!("{place}, clause {}: {how}", k + 1),
                            owner: module.text.toks.span(f.owner),
                            function: module.text.toks.span(f.name),
                            clause: f.clauses[k].span,
                        }),
                    }
                }
            }
        }
        for ((node, reading), antt) in readings.elims.into_iter().zip(of_elims) {
            let before = &module.text.src[..f.home.ast.span(node).start as usize];
            let place = format!(
                "{place}, the elim in line {}",
                before.lines().count().max(1)
            );
            tree.each
                .extend(each.then(|| both(&place, &reading, report, antt)));
            tree.elims.compare(&place, antt, reading);
        }
    }
    let missing = |e: &&ElabError| e.kind == ElabErrorKind::MissingCases;
    let told = reports
        .iter()
        .filter(|d| !module.unscoped.iter().any(|it| within(d.span, it.1)))
        .flat_map(|d| d.errors.iter().filter(missing))
        .count();
    if told != placed {
        tree.unplaced.push(format!(
            "{shown}: {told} such error(s), {placed} laid to something"
        ));
    }
    spares
}

/// A piece of work that takes one session of antt's.
enum Job {
    Library(Project, usize),
    File(PathBuf),
    /// What does antt make of the text `src` of the file `path` without the clauses `spares`?
    Without {
        path: PathBuf,
        src: String,
        spares: Vec<Spare>,
    },
}

impl Job {
    fn shown(&self) -> String {
        match self {
            Job::Library(project, k) => {
                format!(
                    "library {} of {}",
                    project.libraries[*k].name,
                    project.file.display()
                )
            }
            Job::File(path) => path.display().to_string(),
            Job::Without { path, .. } => format!("{} less some clauses", path.display()),
        }
    }
}

/// The jobs that ask antt about `spares`: one clause of each function at a time, all the functions of
/// the text together.
fn ask_antt(path: Option<&Path>, src: &str, mut spares: Vec<Spare>, tree: &mut Tree) -> Vec<Job> {
    let Some(path) = path else {
        tree.struck_covered.extend(
            spares
                .into_iter()
                .map(|s| format!("{} (antt not asked)", s.place)),
        );
        return Vec::new();
    };
    let mut jobs = Vec::new();
    while !spares.is_empty() {
        let mut round: Vec<Spare> = Vec::new();
        let (first, later) = spares.into_iter().partition(|s: &Spare| {
            let first = !round.iter().any(|r: &Spare| r.function == s.function);
            if first {
                round.push(Spare {
                    place: String::new(),
                    ..*s
                });
            }
            first
        });
        spares = later;
        jobs.push(Job::Without {
            path: path.to_path_buf(),
            src: src.to_string(),
            spares: first,
        });
    }
    jobs
}

/// Do one job: what it counted, and the jobs that follow from it.
fn run(job: Job, root: &Path, each: bool, stack: antt_terms::StackBudget) -> (Tree, Vec<Job>) {
    let (mut tree, mut more) = (Tree::default(), Vec::new());
    // (with the `nat` extension on, for the texts that import its module: the others meet nothing of it)
    let opts = CheckOptions {
        natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered"),
        ..CheckOptions::on(stack)
    };
    let shown = |p: &Path| p.strip_prefix(root).unwrap_or(p).display().to_string();
    let mut reader = Reader::new();
    // one text: antt's reports of it against this reading of it
    let mut text = |reader: &Reader,
                    path: Option<&Path>,
                    name: &str,
                    module: Option<&Module>,
                    stopped: bool,
                    reports: &[DeclReport]| {
        let shown = path.map_or_else(|| name.to_string(), shown);
        tree.antt_stopped += usize::from(stopped);
        match (module, stopped) {
            (None, false) => tree.stopped.push(format!("{shown}: could not be read")),
            (None, true) => {}
            (Some(module), _) => {
                if let (Some(why), false) = (&module.stopped, stopped) {
                    tree.stopped.push(format!("{shown}: {why}"));
                }
                let spares = compare_text(&mut tree, reader, &shown, module, reports, each);
                more.extend(ask_antt(path, &module.text.src, spares, &mut tree));
            }
        }
    };
    // faults of antt's own in its reports
    let mut caught: Vec<String> = Vec::new();
    match job {
        Job::Library(project, library) => {
            let checked = session::check_library(&project, library, opts)
                .unwrap_or_else(|e| panic!("{}: {e}", project.file.display()));
            caught.extend(internal::in_modules(checked.own_modules()));
            let mut resolve = ProjectModules::new(project, library);
            for m in checked.own_modules() {
                let _ = reader.module(&m.name, &mut resolve);
                let module = reader.modules.get(&m.name);
                text(
                    &reader,
                    m.path.as_deref(),
                    &m.name,
                    module,
                    m.stopped.is_some(),
                    &m.decls,
                );
            }
        }
        Job::File(path) => {
            let src = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            // (a text that is no module of a library, as one of port/cubical/overrides is: antt checks none of it, so
            // there is nothing to hold a reading against)
            let stack = antt_terms::StackBudget::UNLIMITED;
            if let Ok((name, mut resolve)) = session::resolver_for(&path, stack) {
                let checked = session::check_path(&path, &src, opts);
                caught.extend(internal::in_checked(&shown(&path), &checked));
                let (module, _) = reader.text(&name, src, &mut *resolve);
                text(
                    &reader,
                    Some(&path),
                    "",
                    Some(&module),
                    checked.stopped.is_some(),
                    &checked.decls,
                );
            }
        }
        Job::Without { path, src, spares } => {
            // (blanked, not cut, so that everything else stays where antt's reports place it)
            let mut text = String::with_capacity(src.len());
            for (at, c) in src.char_indices() {
                let out = spares
                    .iter()
                    .any(|s| s.clause.start as usize <= at && at < s.clause.end as usize);
                match c {
                    _ if !out || c == '\n' => text.push(c),
                    _ => text.extend(std::iter::repeat_n(' ', c.len_utf8())),
                }
            }
            let reports = session::check_path(&path, &text, opts).decls;
            let together = spares.len() > 1;
            for spare in spares {
                let missing = |e: &&ElabError| e.kind == ElabErrorKind::MissingCases;
                let (said, words) = match reports.iter().find(|d| within(d.span, spare.owner)) {
                    None => ("no report of it".to_string(), String::new()),
                    Some(report) if report.status == Status::Admitted => {
                        tree.struck_covered_with_antt.push(spare.place);
                        continue;
                    }
                    Some(report) => {
                        match report.errors.iter().find(missing).or(report.errors.first()) {
                            None => (report.status.name().to_string(), String::new()),
                            Some(e) => (
                                e.kind.name(),
                                e.message.finding().chars().take(200).collect(),
                            ),
                        }
                    }
                };
                if together {
                    // (it may only be waiting on another function struck in the same text)
                    let (path, src) = (path.clone(), src.clone());
                    more.push(Job::Without {
                        path,
                        src,
                        spares: vec![spare],
                    });
                } else if said == ElabErrorKind::MissingCases.name() {
                    tree.clauses.red.push(format!(
                        "{}: left out, antt reports MissingCases, and the second reading finds the rest covering",
                        spare.place
                    ));
                } else {
                    tree.struck_covered
                        .push(format!("{} (antt then: {said}: {words})", spare.place));
                }
            }
        }
    }
    // (only the repository's own texts: a tree from `ANTT_COVER_TREES` may be ill typed)
    if root.starts_with(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")) {
        tree.panicked.extend(caught);
    }
    (tree, more)
}

/// Every file below `dir`, sorted.
fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out)
        } else {
            out.push(p)
        }
    }
}

/// The jobs of one tree: each library whose sources lie below `tree`, whole; every other surface file
/// on its own.
fn jobs(tree: &Path) -> Vec<Job> {
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let (mut files, mut jobs, mut roots) = (Vec::new(), Vec::new(), Vec::<PathBuf>::new());
    walk(tree, &mut files);
    for file in files
        .iter()
        .filter(|p| p.file_name().is_some_and(|n| n == PROJECT_FILE))
    {
        let project = Project::read(file).unwrap_or_else(|e| panic!("{e}"));
        for (k, library) in project.libraries.iter().enumerate() {
            let src = canon(library.src().expect("a library of files"));
            if src.starts_with(canon(tree)) && !roots.contains(&src) {
                roots.push(src);
                jobs.push(Job::Library(project.clone(), k));
            }
        }
    }
    for file in files {
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let surface = name.ends_with(".antt") && !name.ends_with(".core.antt");
        // (by its folder: under Bazel the file itself can be a link to another tree)
        let folder = canon(file.parent().expect("a file has a folder"));
        if surface && !roots.iter().any(|r| folder.starts_with(r)) {
            jobs.push(Job::File(file));
        }
    }
    jobs
}

/// Do the jobs of `queue`, each with the index of its tree, and those that follow from them, at most
/// 16 at a time: what was counted, per tree. A job that panics is named in its tree's `panicked`.
fn work(trees: &[PathBuf], queue: VecDeque<(usize, Job)>, each: bool) -> Vec<Tree> {
    // (with the count of jobs being done, each of which may add to the queue)
    let queue = Mutex::new((queue, 0usize));
    let counted: Mutex<Vec<Tree>> = Mutex::new(trees.iter().map(|_| Tree::default()).collect());
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(16));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let next = {
                        let mut queue = queue.lock().unwrap();
                        let next = queue.0.pop_front();
                        if next.is_none() && queue.1 == 0 {
                            return;
                        }
                        queue.1 += usize::from(next.is_some());
                        next
                    };
                    let Some((k, job)) = next else {
                        std::thread::sleep(std::time::Duration::from_millis(20));
                        continue;
                    };
                    let (root, what) = (trees[k].clone(), job.shown());
                    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                        antt_terms::with_large_stack(move |stack| run(job, &root, each, stack))
                    }));
                    let more = match done {
                        Ok((tree, more)) => {
                            counted.lock().unwrap()[k].add(tree);
                            more
                        }
                        Err(_) => {
                            counted.lock().unwrap()[k].panicked.push(what);
                            Vec::new()
                        }
                    };
                    let mut queue = queue.lock().unwrap();
                    queue.0.extend(more.into_iter().map(|job| (k, job)));
                    queue.1 -= 1;
                }
            });
        }
    });
    counted.into_inner().unwrap()
}

#[test]
fn the_two_readings_of_coverage_agree() {
    let started = std::time::Instant::now();
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut trees: Vec<PathBuf> = [
        "lib",
        "bench",
        "fixtures/surface/accept",
        "fixtures/surface/reject",
    ]
    .iter()
    .map(|t| repo.join(t))
    .collect();
    let mut ports: Vec<PathBuf> = std::fs::read_dir(repo.join("port"))
        .expect("the repository has port/")
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    ports.sort();
    trees.extend(ports);
    let named = |list: String| -> Vec<PathBuf> {
        list.split(':')
            .filter(|t| !t.is_empty())
            .map(PathBuf::from)
            .collect()
    };
    let of_the_repository = trees.len();
    trees.extend(std::env::var("ANTT_COVER_TREES").map_or(Vec::new(), named));
    let each = std::env::var("ANTT_COVER_EACH").ok().map(named);
    if let Some(alone) = &each {
        trees.clone_from(alone);
    }
    let each = each.is_some();
    // the libraries first (the longest jobs), then the files; at most 16 at a time
    let mut queue: VecDeque<(usize, Job)> = VecDeque::new();
    for (k, tree) in trees.iter().enumerate() {
        assert!(tree.is_dir(), "{} is no directory", tree.display());
        for job in jobs(tree) {
            match job {
                Job::Library(..) => queue.push_front((k, job)),
                _ => queue.push_back((k, job)),
            }
        }
    }
    let counted = work(&trees, queue, each);
    let (mut total, mut compared, mut json) = (Tree::default(), 0, serde_json::Map::new());
    for (k, (tree, counts)) in trees.iter().zip(counted).enumerate() {
        let shown = tree
            .strip_prefix(&repo)
            .unwrap_or(tree)
            .display()
            .to_string();
        let mut each = counts.each.clone();
        each.sort();
        each.iter().for_each(|line| eprintln!("{line}"));
        eprintln!("{}", counts.lines(&shown));
        if k < of_the_repository {
            compared += counts.clauses.compared();
        }
        json.insert(shown, counts.json());
        total.add(counts);
    }
    eprintln!("{}", total.lines("TOTAL"));
    for place in &total.struck_covered {
        eprintln!("COVERAGE still covered without {place}");
    }
    if std::env::var_os("ANTT_COVER_LIST").is_some() {
        for place in &total.struck_covered_with_antt {
            eprintln!("COVERAGE still covered, and admitted by antt, without {place}");
        }
    }
    eprintln!("COVERAGE took {:.0?}", started.elapsed());
    // every count once more, on one line, for whoever keeps the figures from run to run
    json.insert("TOTAL".to_string(), total.json());
    json.insert("seconds".to_string(), started.elapsed().as_secs().into());
    eprintln!("COVERAGE-JSON {}", serde_json::Value::Object(json));
    assert!(
        total.panicked.is_empty(),
        "these jobs panicked (the panic's own message is above), so nothing of them was compared, or antt reported a fault of its own: {:#?}",
        total.panicked
    );
    assert!(
        total.clauses.read > 0,
        "no function by clauses was read: the test refuses to pass vacuously"
    );
    assert!(
        total.unplaced.is_empty(),
        "a fault of this test, not of antt: in these texts it could not tell which function or elim expression some MissingCases error of antt's is about, so that error went uncompared (see antt_says): {:#?}",
        total.unplaced
    );
    let red: Vec<&String> = total.clauses.red.iter().chain(&total.elims.red).collect();
    assert!(
        red.is_empty(),
        "the two readings of coverage differ in {} place(s). Either may be at fault: the clause compiler, or this test's reading (decide.rs). To see both verdicts on a small program, put it in a directory and run this test with ANTT_COVER_EACH=<that directory>.\n{red:#?}",
        red.len()
    );
    // (a guard against reading next to nothing, set far below what the trees hold)
    assert!(
        each || compared >= 2_000,
        "only {compared} functions with a constructor or tuple pattern, of the repository's own trees, were compared with antt's verdict: this reading has lost sight of the rest (the lines \"not read\", \"not compared\" and \"undecided\" above say where)"
    );
}
