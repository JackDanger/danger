// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The refusals of a module that stands as judged. Its line in the record (`crate::judged`) says them, in place of the `skipped` line of its file's head, and so
//! they hold under the line's deep mark: the build, the limits, and the texts of all that the module reaches.

use super::*;
use crate::artifact::{Head, Says};
use crate::wire::Wire;

pub(crate) struct KeptRefusals {
    /// the `head` line of the checked file that was written with them
    head: Vec<u8>,
    /// the reports of all that was not admitted, as they stood when the check was over
    pub rows: Vec<DeclReport>,
}

crate::wire!(struct KeptRefusals { head, rows });

/// What such a saying begins with. The bytes follow, a character for each: eight for [`room`], the value, and eight for a checksum.
const MARK: &str = "kept ";

/// The note on a kept refusal at the step limit.
pub(crate) const MET_EARLIER: &str = "an earlier check met this limit, and antt did not try again: nothing that the declaration reaches has changed. To try again, check without the cache, or under a higher step limit";

fn sum(bytes: &[u8]) -> [u8; 8] {
    let mut sum = crate::checksum::Xxh64::new();
    sum.update(bytes);
    sum.finish().to_le_bytes()
}

/// How much room the process's address-space limit leaves a term arena. No key holds it. A display that meets it says less, so words serve no run with more room than their maker's.
pub(crate) fn room() -> u64 {
    antt_terms::syntax::ArenaCapacity::for_this_process().nodes as u64
}

/// `value` as a line says it, behind `mark`.
fn said_as<T: Wire>(mark: &str, value: &T) -> Option<String> {
    let bytes = [&room().to_le_bytes()[..], &crate::wire::bytes_of(value)?].concat();
    let bytes = bytes.iter().copied().chain(sum(&bytes)).map(char::from);
    Some(mark.chars().chain(bytes).collect())
}

fn read_as<T: Wire>(mark: &str, saying: &str) -> Option<T> {
    let bytes = (saying.strip_prefix(mark)?.chars()).map(|c| u8::try_from(c).ok());
    let bytes = bytes.collect::<Option<Vec<u8>>>()?;
    let (bytes, stated) = bytes.split_last_chunk::<8>()?;
    let (made_in, value) = bytes.split_first_chunk::<8>()?;
    let holds = sum(bytes) == *stated && u64::from_le_bytes(*made_in) >= room();
    holds.then(|| crate::wire::value_of(value))?
}

/// What stopped a root before its first declaration. Such a module has no checked file, so its line says all that its report has.
pub(super) struct KeptStop {
    /// the paths that led to no module that could be had, and the children that it declares: each run asks about them again ([`super::what_is_at`])
    pub lost: Vec<String>,
    pub stopped: ElabError,
    pub walked: Vec<crate::scope::Walked>,
    pub handles: Vec<crate::span::Handle>,
}

crate::wire!(struct KeptStop { lost, stopped, walked, handles });

const STOPPED: &str = "stopped ";

impl KeptStop {
    pub(super) fn read(says: Option<[&str; crate::artifact::SAID]>) -> Option<KeptStop> {
        read_as(STOPPED, says?[6])
    }

    /// What the line of `report`'s module says. `None`: the report has more than that, or the error cannot be read back.
    pub(super) fn saying(report: &ModuleReport, lost: Vec<String>) -> Option<Says> {
        let nothing_else = report.decls.is_empty()
            && report.caught.is_empty()
            && report.unused.is_empty()
            && report.header_warnings.is_empty()
            && report.rests_on.is_empty();
        let kept = KeptStop {
            lost,
            stopped: report.stopped.clone().filter(|_| nothing_else)?,
            walked: report.walked.clone(),
            handles: report.handles.clone(),
        };
        let mut says = Says::default();
        says[6] = said_as(STOPPED, &kept)?;
        read_as::<KeptStop>(STOPPED, &says[6]).map(|_| says)
    }
}

impl KeptRefusals {
    pub(crate) fn is_said_by(saying: &str) -> bool {
        saying.starts_with(MARK)
    }

    pub(crate) fn read(saying: &str) -> Option<KeptRefusals> {
        read_as(MARK, saying).filter(|kept: &KeptRefusals| !kept.rows.is_empty())
    }

    /// Whether the checked file that begins with `file` is the one that they were written with.
    pub(in crate::session) fn go_with(&self, file: &[u8]) -> bool {
        crate::artifact::seal_of(file) == Some(&self.head)
    }

    /// Of a file that a lower step of a build wrote, and that this check cannot make again ([`crate::carried`]): the names that it states as refused, without the words, and what was skipped.
    pub(in crate::session) fn of_a_lower_step(head: Head<'_>, src: &str) -> Option<KeptRefusals> {
        let mut rows = head.skipped_rows(src).ok()?;
        rows.extend(head.refused().iter().map(|name| {
            let (kind, at) = (crate::report::DeclKind::Definition, Span::default());
            let mut row = DeclReport::new(name.clone(), kind, at, Status::Rejected);
            let why = crate::matter::scope::Finding::RefusedInALowerStep;
            row.errors.push(ElabError::of(at, why));
            row
        }));
        let head = Vec::new();
        Some(KeptRefusals { head, rows })
    }

    /// The refusals of `report` as a line says them. `None`: one of them cannot be read back, or a declaration that was not admitted, or that the file states as refused (`refused`), would come back with no row.
    fn saying(
        report: &ModuleReport,
        (file, refused): (&[u8], &[String]),
        allow_holes: bool,
    ) -> Option<String> {
        let amiss = report.decls.iter().filter(|d| !is_filed(d, allow_holes));
        let rows = amiss.map(|d| {
            let mut row = DeclReport {
                reused: true,
                record: RecordUse::NotAsked,
                counters: DeclCounters {
                    elab_micros: 0,
                    kernel_micros: 0,
                    ..d.counters
                },
                ..d.clone()
            };
            let told = row.notes.iter().any(|(_, words)| words == MET_EARLIER);
            if !told && row.errors.iter().any(ElabError::at_a_limit) {
                row.note(Note::new(row.span, NoteKind::WhichRunIsTold, MET_EARLIER));
            }
            row
        });
        let kept = KeptRefusals {
            head: crate::artifact::seal_of(file)?.to_vec(),
            rows: rows.collect(),
        };
        let saying = said_as(MARK, &kept)?;
        let back = KeptRefusals::read(&saying)?.rows;
        let back: crate::hash::TextSet<&str> = back.iter().map(|d| &*d.name).collect();
        let refused: crate::hash::TextSet<&str> = refused.iter().map(String::as_str).collect();
        (report.decls.iter())
            .filter(|d| refused.contains(&*d.name) || !(d.status == Status::Admitted || d.assumed))
            .all(|d| back.contains(&*d.name))
            .then_some(saying)
    }
}

/// Of the line of `report`'s module, whose checked file begins with `file`: whether it is marked to be visited, and what it says. `said`: what the head gives.
pub(super) fn on_the_line(
    report: &ModuleReport,
    (head, file): (Head<'_>, &[u8]),
    said: Option<Says>,
    allow_holes: bool,
) -> (bool, Option<Says>) {
    if head.refused().is_empty() {
        return (false, said);
    }
    // (A file that does not know all that its check looked at may rest on something that the mark does not hold.)
    let saying = (head.knows_what_it_read())
        .then(|| KeptRefusals::saying(report, (file, head.refused()), allow_holes))
        .flatten();
    let Some(saying) = saying else {
        return (true, said);
    };
    let mut says = said.unwrap_or_else(|| {
        let mut nothing = Says::default();
        let handles = report.handles.iter().map(|h| h.0.to_string());
        (nothing[0], nothing[5]) = ("[]".into(), "[]".into());
        nothing[3] = handles.collect::<Vec<_>>().join(" ");
        nothing
    });
    says[6] = saying;
    (false, Some(says))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A file that does not know all that its check looked at may rest on what no mark holds. So its refusals are not kept, and its module is visited in every run.
    #[test]
    fn a_file_that_does_not_know_what_it_read_keeps_no_refusals() {
        let dir = std::env::temp_dir().join(format!("antt-kept-unowned-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = Cache {
            dir: dir.clone(),
            threads: 0,
        };
        let place = cache.path_of("M");
        let checked = antt_terms::with_large_stack(move |stack| {
            let text = (
                "M".to_string(),
                "abbrev pub bad : Type 0\nbad = Type 0\n".to_string(),
            );
            let opts = CheckOptions {
                cache: Some(cache),
                ..CheckOptions::on(stack)
            };
            let mut texts = MemoryModules(crate::hash::Map::from_iter([text]));
            check_modules(&["M".to_string()], &mut texts, opts).expect("the session opens")
        });
        let report = checked.module("M").expect("reported");
        let file = std::fs::read(&place).expect("written");
        let (line, marked) = ("--@ reaches ", "--@ unowned\n--@ reaches ");
        let at = (file.windows(line.len())).position(|w| w == line.as_bytes());
        let at = at.expect("the line");
        let forged = [&file[..at], marked.as_bytes(), &file[at + line.len()..]].concat();
        let forged = crate::artifact::resealed(&forged).expect("a body line");
        let visited = [&file, &forged].map(|bytes| {
            let head = crate::artifact::head_of(&bytes[..]).expect("it reads");
            let head = crate::artifact::HeadAlone::parse(&head).expect("a head");
            on_the_line(report, (head.head(), bytes), None, false).0
        });
        assert_eq!(visited, [false, true]);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
