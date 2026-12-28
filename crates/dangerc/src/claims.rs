//! The claims a program makes, and the one status each ends a run with.
//!
//! The list comes from the source, never from an engine, so a claim that no engine answers stays
//! in it as `unchecked`.

use std::collections::{BTreeMap, BTreeSet};

use danger_rt::claims::{Answers, Claim, Claims, Growing, Kind, Outcome, Scope, Status};

use crate::ast::{Program, Temporal, Verdict};
use crate::cli::quoted;
use crate::diag::{Error, Result};
use crate::lexer::Token;

pub(crate) const BUILT_IN: [Kind; 4] = [Kind::Panic, Kind::Overflow, Kind::Deadlock, Kind::Leak];

/// The source for a compiler that knows neither `accept` nor `expect .. => proved ..`, with each of
/// them blanked out so that every other line and column stays where it was.
pub(crate) fn plain(text: &str) -> Option<String> {
    let tokens = crate::lexer::lex(text).ok()?;
    let mut starts = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        let word = |k: usize, text: &str| tokens.get(i + k).is_some_and(|t| t.is(text));
        let item =
            i == 0 || tokens[i - 1].is(";") || tokens[i - 1].is("}") || tokens[i - 1].is("]");
        if item && t.is("accept") && word(2, ":") && tokens.get(i + 1).is_some_and(Token::is_ident)
        {
            starts.push((t.line, "accept"));
        } else if item && t.is("expect") && word(1, "[") {
            let end = tokens[i..].iter().position(|t| t.is(";")).unwrap_or(0);
            if tokens[i..i + end]
                .windows(2)
                .any(|w| w[0].is("=>") && w[1].is("proved"))
            {
                starts.push((t.line, "expect"));
            }
        }
    }
    if starts.is_empty() {
        return None;
    }
    let mut out: Vec<char> = text.chars().collect();
    let lines: Vec<usize> = [0]
        .into_iter()
        .chain(
            out.iter()
                .enumerate()
                .filter(|(_, c)| **c == '\n')
                .map(|(i, _)| i + 1),
        )
        .collect();
    for (line, word) in starts {
        let from = *lines.get(line as usize - 1)?;
        let word: Vec<char> = word.chars().collect();
        let mut at = from + out[from..].windows(word.len()).position(|w| w == word)?;
        let mut quoted = false;
        while at < out.len() {
            let c = out[at];
            quoted ^= c == '"';
            if c != '\n' {
                out[at] = ' ';
            }
            if c == ';' && !quoted {
                break;
            }
            at += 1;
        }
    }
    Some(out.into_iter().collect())
}

const UNANSWERED: &str = "no engine answered it";

fn unanswered(kind: Kind, id: &str, line: Option<u32>) -> Claim {
    Claim {
        kind,
        id: id.to_owned(),
        line,
        status: Status::Unchecked,
        reason: UNANSWERED.to_owned(),
        next: String::new(),
        accepted: None,
    }
}

fn first(tokens: &[Token]) -> Option<u32> {
    tokens.first().map(|t| t.line)
}

/// Every claim of the program, or of its specification `spec`, before anything is known.
pub(crate) fn declared(program: &Program, spec: Option<&str>) -> Vec<Claim> {
    let property = |p: &crate::ast::Property| {
        let expr = match &p.formula {
            Temporal::LeadsTo { p, .. }
            | Temporal::AlwaysEventually { p }
            | Temporal::Eventually { p }
            | Temporal::EventuallyAlways { p } => p,
        };
        unanswered(Kind::LeadsTo, &p.name, first(expr))
    };
    let mut out = Vec::new();
    match spec {
        Some(name) => {
            for s in program.specs.iter().filter(|s| s.name == name) {
                out.extend(
                    s.invariants
                        .iter()
                        .map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))),
                );
                out.extend(s.properties.iter().map(property));
            }
        }
        None => {
            out.extend(
                program
                    .invariants
                    .iter()
                    .map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))),
            );
            out.extend(
                program
                    .transitions
                    .iter()
                    .map(|t| unanswered(Kind::Transition, &t.name, first(&t.expr))),
            );
            out.extend(program.properties.iter().map(property));
            let hot = program
                .monitors
                .iter()
                .filter(|m| m.states.iter().any(|s| s.hot));
            out.extend(hot.map(|m| unanswered(Kind::LeadsTo, &m.name, Some(m.line))));
            out.extend(
                program
                    .refinements
                    .iter()
                    .map(|r| unanswered(Kind::Refinement, &r.spec, Some(r.line))),
            );
        }
    }
    out.extend(BUILT_IN.map(|kind| unanswered(kind, kind.slug(), None)));
    out
}

/// Two claims under one name would share their answers, and so would a claim named after a
/// built-in one.
pub(crate) fn distinct(program: &Program) -> Result<()> {
    let specs = program.specs.iter().map(|s| Some(s.name.as_str()));
    for spec in [None].into_iter().chain(specs) {
        let mut seen: BTreeMap<String, Kind> = BTreeMap::new();
        for claim in declared(program, spec).into_iter().rev() {
            let line = claim.line.unwrap_or(1);
            match seen.insert(claim.id.clone(), claim.kind) {
                Some(kind) if BUILT_IN.contains(&kind) => {
                    return Err(Error::at(
                        line,
                        format!(
                            "`{}` names a built-in claim: rename this {}",
                            claim.id,
                            claim.kind.slug()
                        ),
                    ));
                }
                Some(kind) => {
                    return Err(Error::at(
                        line,
                        format!(
                            "`{}` is also the name of a {}: each claim needs its own name",
                            claim.id,
                            kind.slug()
                        ),
                    ));
                }
                None => {}
            }
        }
    }
    let claims = declared(program, None);
    for (k, accept) in program.acceptances.iter().enumerate() {
        // `danger audit` answers for these two: a break it makes, and a variant no `expect` runs.
        let audited = accept.claim.starts_with("break_")
            || program.variants.iter().any(|v| v.name == accept.claim);
        if !audited && !claims.iter().any(|c| c.id == accept.claim) {
            let known: Vec<&str> = claims.iter().map(|c| c.id.as_str()).collect();
            return Err(Error::at(
                accept.line,
                format!(
                    "`accept {}` names no claim of this program: its claims are {}",
                    accept.claim,
                    known.join(", ")
                ),
            ));
        }
        if program.acceptances[..k]
            .iter()
            .any(|a| a.claim == accept.claim)
        {
            return Err(Error::at(
                accept.line,
                format!("`{}` is accepted twice", accept.claim),
            ));
        }
    }
    for expect in &program.expectations {
        for verdict in [Some(&expect.verdict), expect.local_verdict.as_ref()]
            .into_iter()
            .flatten()
        {
            let Verdict::Proved { claim, given } = verdict else {
                continue;
            };
            if let Some(unknown) = [claim]
                .into_iter()
                .chain(given)
                .find(|id| !claims.iter().any(|c| c.id == **id))
            {
                return Err(Error::at(
                    expect.line,
                    format!("`{unknown}` in this `expect` names no claim of this program"),
                ));
            }
        }
    }
    Ok(())
}

/// How a run ends, across every engine and claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Overall {
    Settled,
    Accepted,
    Undecided,
    /// Undecided, and the program may have behaviors that the search does not explore.
    Refused,
    Broken,
    /// The source accepts a gap that is not there.
    Stale,
}

impl Overall {
    pub(crate) fn slug(self) -> &'static str {
        match self {
            Self::Settled => "settled",
            Self::Accepted => "accepted",
            Self::Undecided => "undecided",
            Self::Refused => "refused",
            Self::Broken => "broken",
            Self::Stale => "stale_acceptance",
        }
    }

    pub(crate) fn code(self) -> u8 {
        match self {
            Self::Settled | Self::Accepted => 0,
            Self::Broken => 1,
            Self::Undecided => 2,
            Self::Refused => 3,
            Self::Stale => 4,
        }
    }
}

/// Every claim of one run, with what each engine said.
#[derive(Clone, Debug, Default)]
pub(crate) struct Report {
    file: String,
    claims: Claims,
    order: Vec<String>,
    refused: Option<String>,
    /// The search failed, and its output does not say which claim that breaks.
    unnamed: Option<String>,
    /// Whether an acceptance must still be needed: only the default case decides that.
    default: bool,
    proving: bool,
    cut_short: bool,
    states: Option<u64>,
    growing: Option<Growing>,
    /// These are a specification's claims, which `--prove` and `accept` do not cover.
    spec: bool,
    /// The lemmas, which a search does not read.
    lemmas: Vec<String>,
}

/// A claim as a reader sees it: one status, one reason, one thing to do.
pub(crate) struct Row {
    pub claim: Claim,
    pub outcome: Outcome,
}

fn listed(ids: &[&str]) -> String {
    ids.iter()
        .map(|id| format!("`{id}`"))
        .collect::<Vec<_>>()
        .join(" and ")
}

impl Report {
    /// The claims of a `.dg` program under one selection, all still open.
    pub(crate) fn of(program: &Program, file: &str, spec: Option<&str>, default: bool) -> Self {
        let mut report = Report {
            file: file.to_owned(),
            default: default && spec.is_none(),
            spec: spec.is_some(),
            ..Report::default()
        };
        report.lemmas = program.lemmas.iter().map(|l| l.name.clone()).collect();
        for mut claim in declared(program, spec) {
            if spec.is_none() {
                claim.accepted = program
                    .acceptances
                    .iter()
                    .find(|a| a.claim == claim.id)
                    .map(|a| a.reason.clone());
            }
            report.add(claim);
        }
        report
    }

    /// The claims of a program that declares none of its own.
    pub(crate) fn built_in(file: &str) -> Self {
        let mut report = Report {
            file: file.to_owned(),
            ..Report::default()
        };
        BUILT_IN
            .into_iter()
            .for_each(|kind| report.add(unanswered(kind, kind.slug(), None)));
        report
    }

    fn add(&mut self, claim: Claim) {
        if !self.order.contains(&claim.id) {
            self.order.push(claim.id.clone());
        }
        self.claims.add(claim);
    }

    pub(crate) fn searched(&mut self, answers: &Answers) {
        self.refused.clone_from(&answers.refused);
        self.cut_short = answers.stopped;
        self.states = answers.states;
        self.growing.clone_from(&answers.growing);
        answers.claims.iter().cloned().for_each(|c| self.add(c));
    }

    pub(crate) fn proved(&mut self, answers: &[Claim]) {
        self.proving = true;
        answers.iter().cloned().for_each(|c| self.add(c));
    }

    pub(crate) fn states(&self) -> Option<usize> {
        self.states.and_then(|n| n.try_into().ok())
    }

    /// Whether the last search left states out because of a bound on their number.
    pub(crate) fn stopped_at_bound(&self) -> bool {
        self.cut_short
    }

    /// Whether every claim is settled without the search that is still to come. An accepted claim
    /// is not: the search could find the run that breaks it.
    pub(crate) fn needs_no_search(&self) -> bool {
        self.order
            .iter()
            .all(|id| self.claims.settled(id).is_some())
    }

    pub(crate) fn failed_without_a_name(&mut self, why: &str) {
        self.unnamed = Some(why.to_owned());
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = (Kind, &str)> {
        self.order
            .iter()
            .filter_map(|id| Some((self.claims.answers(id).first()?.kind, id.as_str())))
    }

    /// The answer that `expect .. => proved CLAIM given ..;` asks about.
    pub(crate) fn proofs(&self, id: &str) -> impl Iterator<Item = &BTreeSet<String>> {
        self.claims
            .answers(id)
            .iter()
            .filter_map(|c| match &c.status {
                Status::Proved { given, .. } => Some(given),
                _ => None,
            })
    }

    /// The claims that a run breaks.
    pub(crate) fn broken(&self) -> Vec<String> {
        self.order
            .iter()
            .filter(|id| self.claims.outcome(id) == Outcome::Broken)
            .cloned()
            .collect()
    }

    pub(crate) fn overall(&self) -> Overall {
        if self.unnamed.is_some() {
            return Overall::Broken;
        }
        match self.claims.verdict() {
            Outcome::Broken => Overall::Broken,
            _ if !self.stale().is_empty() => Overall::Stale,
            Outcome::Settled => Overall::Settled,
            Outcome::Accepted => Overall::Accepted,
            Outcome::Undecided if self.refused.is_some() => Overall::Refused,
            Outcome::Undecided => Overall::Undecided,
        }
    }

    /// Accepted claims that this run settles, unless a saved `.proof` beside the model still cites
    /// the claim as its proof's `given`: then the acceptance belongs to the prove tier — that
    /// proof rests on the claim however far this search is from reaching it — and this run does
    /// not call it stale.
    fn stale(&self) -> Vec<&str> {
        let accepted = |id: &&String| self.claims.answers(id).iter().any(|c| c.accepted.is_some());
        let settled = |id: &&String| self.claims.settled(id).is_some();
        let leased = self.proof_givens();
        let on_the_document = |id: &&String| {
            leased
                .as_ref()
                .is_some_and(|givens| givens.contains(id.as_str()))
        };
        let ids = self
            .order
            .iter()
            .filter(|_| self.default)
            .filter(accepted)
            .filter(|id| settled(id))
            .filter(|id| !(self.proving || on_the_document(id)));
        ids.map(String::as_str).collect()
    }

    /// The claims that a saved `.proof` beside this model lists as its proofs' `given`, when one
    /// is there: `proof limit { .. given overflow; .. }` keeps `overflow` open on the prove tier
    /// (a.saved certificate's own list of what it does not settle).
    fn proof_givens(&self) -> Option<BTreeSet<String>> {
        let path = std::path::Path::new(&self.file).with_extension("proof");
        let text = std::fs::read_to_string(path).ok()?;
        let mut out = BTreeSet::new();
        let mut reading = false;
        for token in text.split_whitespace() {
            let word = token
                .trim_end_matches(';')
                .trim_matches(|c| c == '{' || c == '}');
            match word {
                "given" => reading = true,
                "fact" | "proof" if reading => reading = false,
                _ if reading => {
                    if word != "{" {
                        out.insert(word.to_owned());
                    }
                    reading = false;
                }
                _ => {}
            }
            if token.ends_with(';') {
                reading = false;
            }
        }
        (!out.is_empty()).then_some(out)
    }

    /// Whether all that keeps the claims open is a left side that no run reached.
    pub(crate) fn vacuous(&self) -> bool {
        let open: Vec<Row> = self
            .rows()
            .into_iter()
            .filter(|r| r.outcome == Outcome::Undecided)
            .collect();
        !open.is_empty()
            && open.iter().all(|r| {
                r.claim.reason.contains("never put to the test")
                    || r.claim.reason.contains("no processes")
            })
    }

    pub(crate) fn rows(&self) -> Vec<Row> {
        self.order.iter().map(|id| self.row(id)).collect()
    }

    fn row(&self, id: &str) -> Row {
        let outcome = self.claims.outcome(id);
        let answers = self.claims.answers(id);
        let mut claim = self
            .claims
            .telling(id)
            .cloned()
            .expect("a listed claim has an answer");
        claim.line = answers
            .iter()
            .find_map(|c| c.line.filter(|_| matches!(c.status, Status::Broken { .. })))
            .or(answers[0].line)
            .or(claim.line);
        claim.accepted = answers.iter().find_map(|c| c.accepted.clone());
        let elsewhere = answers.iter().find(|c| {
            matches!(
                c.status,
                Status::Unproved {
                    elsewhere: true,
                    ..
                }
            )
        });
        let failed = answers
            .iter()
            .find(|c| matches!(c.status, Status::Unproved { .. }));
        let open = |c: &&Claim| matches!(c.status, Status::Unchecked) && c.reason != UNANSWERED;
        let mut undecided: Vec<&Claim> = Vec::new();
        for c in answers.iter().filter(open) {
            if !undecided.iter().any(|u| u.reason == c.reason) {
                undecided.push(c);
            }
        }
        if let (Some(settled), Status::Proved { scope, .. } | Status::Checked { scope }) =
            (self.claims.settled(id), &mut claim.status)
        {
            *scope = settled;
        }
        match (&claim.status, outcome) {
            (_, Outcome::Undecided) if elsewhere.is_some() => {
                claim = elsewhere.cloned().unwrap_or(claim);
                claim.line = answers[0].line.or(claim.line);
            }
            (_, Outcome::Broken) => {
                claim.next = format!(
                    "fix the program so that no run breaks `{id}`: the trace is a real run"
                );
            }
            (Status::Proved { given, .. }, _) if !given.is_empty() => {
                let given: Vec<&str> = given.iter().map(String::as_str).collect();
                let missing: Vec<&str> = given
                    .iter()
                    .copied()
                    .filter(|g| self.claims.settled(g).is_none())
                    .collect();
                claim
                    .reason
                    .push_str(&format!(", given {}", listed(&given)));
                claim.next.clear();
                if !missing.is_empty() {
                    let word = if missing.len() == 1 { "is" } else { "are" };
                    claim
                        .reason
                        .push_str(&format!(", but {} {word} not settled", listed(&missing)));
                    claim.next = format!("settle {}", listed(&missing));
                }
            }
            (Status::Checked { .. }, Outcome::Settled) => {
                claim.next.clear();
                if let Some(failed) = failed {
                    claim
                        .reason
                        .push_str(&format!("; no proof reaches further: {}", failed.reason));
                }
            }
            (Status::Unproved { .. }, _) => {
                let search: Vec<&str> = undecided.iter().map(|c| c.reason.as_str()).collect();
                claim.reason = [&[claim.reason.as_str()], search.as_slice()]
                    .concat()
                    .join("; ");
                if claim.next.is_empty() {
                    claim.next = "state the fact that rules out the stuck step as `lemma NAME: ..;`, and check again with --prove".into();
                }
            }
            (Status::Unchecked, _) => {
                if !undecided.is_empty() {
                    claim.reason = undecided
                        .iter()
                        .map(|c| c.reason.as_str())
                        .collect::<Vec<_>>()
                        .join("; ");
                }
                // The prover answers last, and knows better than a search that was cut short.
                claim.next = undecided
                    .iter()
                    .rev()
                    .map(|c| c.next.as_str())
                    .find(|n| !n.is_empty())
                    .unwrap_or_default()
                    .to_owned();
                if claim.next.is_empty() {
                    claim.next = self.beyond_search();
                }
            }
            _ => claim.next.clear(),
        }
        if outcome == Outcome::Accepted {
            claim.next.clear();
        }
        Row { claim, outcome }
    }

    /// What to do for a claim that a longer search is no help with.
    fn beyond_search(&self) -> String {
        let bound = |g: &Growing| {
            match &g.constraint {
            Some(c) => format!("add `constraint {c};` to the `model {{ .. }}` block, so that the search ends and settles this within it"),
            None => format!("give what makes `{}` grow a bound in the `model {{ .. }}` block, and check again", g.word),
        }
        };
        match &self.growing {
            _ if !self.proving && !self.spec => {
                "check again with --prove, which covers runs of every length".into()
            }
            Some(g) if self.spec => bound(g),
            Some(g) => format!(
                "{}, or write `accept CLAIM: \"REASON\";` for a gap that is acceptable",
                bound(g)
            ),
            None => {
                "give the params small values in a `model { .. }` block, and check again".into()
            }
        }
    }

    fn place(&self, line: Option<u32>) -> String {
        line.map_or_else(String::new, |line| format!("  {}:{line}", self.file))
    }

    /// One line for each claim, then what is known of each one still open.
    pub(crate) fn text(&self) -> String {
        let rows = self.rows();
        let width = rows.iter().map(|r| r.claim.id.len()).max().unwrap_or(0);
        let mut out = String::from("\nclaims\n");
        for Row { claim, outcome } in &rows {
            let mark = match outcome {
                Outcome::Settled => "ok",
                Outcome::Accepted => "accepted",
                Outcome::Undecided => "OPEN",
                Outcome::Broken => "BROKEN",
            };
            let what = match (&claim.status, outcome) {
                (Status::Proved { scope, given }, _) => {
                    let given: Vec<&str> = given.iter().map(String::as_str).collect();
                    let given = if given.is_empty() {
                        String::new()
                    } else {
                        format!(", given {}", listed(&given))
                    };
                    format!("proved, {}{given}", runs(*scope))
                }
                (Status::Checked { scope }, _) => format!("checked, {}", runs(*scope)),
                (status, _) => status.slug().to_owned(),
            };
            let line = format!(
                "  {mark:<8}  {:<width$}  {what}{}",
                claim.id,
                self.place(claim.line)
            );
            out.push_str(line.trim_end());
            out.push('\n');
        }
        let mut told: Vec<(Vec<&str>, &Row)> = Vec::new();
        for row in rows.iter().filter(|r| r.outcome != Outcome::Settled) {
            let same = |other: &Row| {
                other.outcome == row.outcome
                    && other.claim.accepted == row.claim.accepted
                    && other.claim.status == row.claim.status
                    && other.claim.reason == row.claim.reason
                    && other.claim.next == row.claim.next
            };
            match told.iter_mut().find(|(_, first)| same(first)) {
                Some((ids, _)) => ids.push(&row.claim.id),
                None => told.push((vec![&row.claim.id], row)),
            }
        }
        let several = rows.iter().filter(|r| r.outcome == Outcome::Broken).count() > 1;
        for (ids, Row { claim, .. }) in told {
            out.push_str(&format!(
                "\n{}{}\n",
                ids.join(", "),
                if ids.len() == 1 {
                    self.place(claim.line)
                } else {
                    String::new()
                }
            ));
            out.push_str(&format!("  why: {}\n", claim.reason));
            if let Some(accepted) = &claim.accepted {
                out.push_str(&format!("  accepted in the source: {accepted}\n"));
            }
            match &claim.status {
                Status::Unproved {
                    stuck: Some(stuck),
                    elsewhere: true,
                } => {
                    out.push_str(&format!(
                        "  the prover's run ends in:\n{}\n",
                        indented(stuck)
                    ));
                }
                Status::Unproved {
                    stuck: Some(stuck), ..
                } => {
                    out.push_str(&format!("  stuck step, which the program may never take, so it is no evidence of a bug:\n{}\n", indented(stuck)));
                }
                Status::Broken { trace: Some(trace) } if several => {
                    out.push_str(&format!(
                        "  trace: above, from the line \"{}\"\n",
                        trace.lines().next().unwrap_or_default()
                    ));
                }
                Status::Broken { trace: Some(_) } => {
                    out.push_str("  trace: the counterexample above\n")
                }
                _ => {}
            }
            if !claim.next.is_empty() {
                out.push_str(&format!("  next: {}\n", claim.next));
            }
        }
        if let Some(unread) = self.unread() {
            out.push_str(&format!("\nnot checked: {unread}\n"));
        }
        for id in self.stale() {
            out.push_str(&format!("\nerror: `accept {id}` accepts a gap that this run closes\n  next: delete the `accept {id}` line\n"));
        }
        if let Some(why) = &self.unnamed {
            out.push_str(&format!("\nThe search failed: {why}\n"));
        }
        out
    }

    /// The lemmas that this run says nothing about.
    fn unread(&self) -> Option<String> {
        let lemmas: Vec<&str> = self.lemmas.iter().map(String::as_str).collect();
        let (verb, one) = if lemmas.len() == 1 {
            ("is a lemma", "it")
        } else {
            ("are lemmas", "one")
        };
        (!self.proving && !self.spec && !lemmas.is_empty())
            .then(|| format!("{} {verb}, which only `danger prove` reads. To check {one}, write it as an `invariant`", listed(&lemmas)))
    }

    /// `2 of 5 claims settled`, with the accepted ones, and those that wait only for another claim.
    pub(crate) fn tally(&self) -> String {
        let outcomes: Vec<Outcome> = self
            .order
            .iter()
            .map(|id| self.claims.outcome(id))
            .collect();
        let count = |o: Outcome| outcomes.iter().filter(|x| **x == o).count();
        let mut out = format!(
            "{} of {} claims settled",
            count(Outcome::Settled),
            outcomes.len()
        );
        if count(Outcome::Accepted) > 0 {
            out.push_str(&format!(", {} accepted", count(Outcome::Accepted)));
        }
        let mut waiting: BTreeMap<BTreeSet<String>, Vec<String>> = BTreeMap::new();
        for Row { claim, .. } in self
            .rows()
            .into_iter()
            .filter(|r| r.outcome == Outcome::Undecided)
        {
            if let Status::Proved { given, .. } = claim.status {
                waiting.entry(given).or_default().push(claim.id);
            }
        }
        for (given, ids) in waiting {
            let given: Vec<&str> = given.iter().map(String::as_str).collect();
            let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
            let what = if ids.len() > 3 {
                format!("{} claims", ids.len())
            } else {
                listed(&ids)
            };
            out.push_str(&format!("; {what} proved given {}", listed(&given)));
        }
        out
    }

    /// `"overall":..,"claims":[..]`, and the acceptances that have to go.
    pub(crate) fn json(&self) -> String {
        let rows: Vec<String> = self.rows().iter().map(|r| json(r, &self.file)).collect();
        let stale: Vec<String> = self.stale().into_iter().map(quoted).collect();
        let mut out = format!(
            "\"overall\":{},\"claims\":[{}]",
            quoted(self.overall().slug()),
            rows.join(",")
        );
        if !stale.is_empty() {
            out.push_str(&format!(",\"stale_acceptances\":[{}]", stale.join(",")));
        }
        if let Some(unread) = self.unread() {
            out.push_str(&format!(",\"not_checked\":{}", quoted(&unread)));
        }
        out
    }
}

fn runs(scope: Scope) -> &'static str {
    match scope {
        Scope::Every => "every value of the params",
        Scope::Model => "the model's values",
        Scope::Constrained => "only within the model's constraints",
    }
}

fn indented(text: &str) -> String {
    text.trim_matches('\n')
        .lines()
        .map(|l| format!("    {}", l.trim_start_matches("    ")))
        .collect::<Vec<_>>()
        .join("\n")
}

fn json(Row { claim, outcome }: &Row, file: &str) -> String {
    let text = |value: Option<&str>| value.map_or_else(|| "null".to_owned(), quoted);
    let (scope, given, evidence) = match &claim.status {
        Status::Proved { scope, given } => (
            Some(scope.slug()),
            given.iter().map(|g| quoted(g)).collect(),
            None,
        ),
        Status::Checked { scope } => (Some(scope.slug()), Vec::new(), None),
        Status::Broken { trace } => (None, Vec::new(), Some(("trace", trace.as_deref()))),
        Status::Unproved { stuck, .. } => (None, Vec::new(), Some(("stuck", stuck.as_deref()))),
        Status::Unchecked => (None, Vec::new(), None),
    };
    let mut out = format!(
        "{{\"id\":{},\"kind\":{},\"file\":{},\"line\":{},\"outcome\":{},\"status\":{},\"scope\":{},\"given\":[{}],\"reason\":{},\"next\":{},\"accepted\":{}",
        quoted(&claim.id),
        quoted(claim.kind.slug()),
        quoted(file),
        claim.line.map_or_else(|| "null".to_owned(), |l| l.to_string()),
        quoted(outcome.slug()),
        quoted(claim.status.slug()),
        text(scope),
        given.join(","),
        quoted(&claim.reason),
        text(Some(claim.next.as_str()).filter(|n| !n.is_empty())),
        text(claim.accepted.as_deref()),
    );
    if let Some((name, value)) = evidence {
        out.push_str(&format!(",\"{name}\":{}", text(value)));
    }
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use crate::{lexer, parser};

    fn refusal(source: &str) -> String {
        parser::parse(lexer::lex(source).unwrap())
            .err()
            .map(|e| e.message)
            .unwrap_or_default()
    }

    #[test]
    fn the_new_lines_are_blanked_in_place_for_the_other_compiler() {
        let text = "shared x: u8 = 0;\naccept overflow: \"at most; 2\"; // why\nexpect [] => proved a\n    given overflow;\nexpect [] => pass;\n";
        let plain = super::plain(text).unwrap();
        assert_eq!(plain.len(), text.len());
        assert_eq!(
            plain.lines().map(str::trim).collect::<Vec<_>>(),
            ["shared x: u8 = 0;", "// why", "", "", "expect [] => pass;"]
        );
        assert_eq!(super::plain("expect [] => pass;"), None);
    }

    #[test]
    fn an_acceptance_names_one_claim_and_gives_a_reason() {
        let model = "shared x: u8 = 0; proc p { store x = 1; } invariant a: x <= 1;";
        assert_eq!(refusal(&format!("{model} accept overflow: \"rare\";")), "");
        assert!(refusal(&format!("{model} accept b: \"rare\";"))
            .contains("names no claim of this program: its claims are a, panic"));
        assert!(
            refusal(&format!("{model} accept a: \"x\"; accept a: \"y\";"))
                .contains("accepted twice")
        );
        assert!(refusal(&format!("{model} expect [] => proved b;")).contains("names no claim"));
        assert!(
            refusal(&format!("{model} expect [] => proved a given b;")).contains("names no claim")
        );
        for bad in ["accept a: \"  \";", "accept a: 3;", "accept a: ;"] {
            assert!(
                parser::parse(lexer::lex(bad).unwrap())
                    .unwrap_err()
                    .message
                    .contains("say why"),
                "{bad}"
            );
        }
    }

    #[test]
    fn no_claim_can_take_the_name_of_another_or_of_a_built_in_one() {
        let model = "shared x: u8 = 0; proc p { store x = 1; }";
        assert!(refusal(&format!("{model} invariant overflow: x <= 1;")).contains("built-in claim"));
        assert!(
            refusal(&format!("{model} property deadlock: eventually (x == 1);"))
                .contains("built-in claim")
        );
        assert!(refusal(&format!(
            "{model} invariant a: x <= 1; transition a: old.x <= x;"
        ))
        .contains("also the name"));
        assert!(refusal(&format!(
            "{model} invariant a: x <= 1; invariant a: x <= 2;"
        ))
        .contains("also the name"));
        assert_eq!(
            refusal(&format!(
                "{model} invariant a: x <= 1; transition b: old.x <= x;"
            )),
            ""
        );
    }
}
