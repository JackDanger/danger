// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session's makers of a datum of a message (`crate::matter`): each makes it of the THING, and no other file of the session calls the raw makers
//! (`matter::tests::the_makers_of_a_datum_are_called_in_six_files`). (Those that give a `NotYet` make a clause that is not data yet, of its words.)

use super::*;
use crate::matter::{FilePath, NamedItem, NamedModule, NotYet, Outstanding};

/// A definition that a refusal asked for: its whole name, its module, and how the refused declaration's own `unfolding` line can write it; where antt knows no such spelling, the whole
/// name.
pub(in crate::session) fn asked_for(asked: &crate::report::Asked) -> NamedItem {
    let spelled = match &asked.written_as {
        Some(written) => written.clone(),
        None => crate::names::shown(&asked.definition).into_owned(),
    };
    NamedItem::made(Some(&asked.definition), asked.module(), spelled, false)
}

/// A definition that was declared as `name`, and that the file writes as `here`.
pub(in crate::session) fn declared(whole: &str, name: &str, here: &str) -> NamedItem {
    let module = (whole.strip_suffix(name)).and_then(|it| it.strip_suffix('.'));
    NamedItem::made(Some(whole), module, written(here), false)
}

/// `name` as a text writes it, escaped where it must be: how a finding states a name of the language.
fn written(name: &str) -> String {
    crate::names::shown(name).into_owned()
}

/// A name that antt knows by its spelling alone.
pub(in crate::session) fn spelled(name: String) -> NamedItem {
    NamedItem::made(None, None, name, false)
}

/// An item of the module whose items' names begin with `prefix` (`lib.M.`), by its whole name.
fn of_the_module(prefix: &str, whole: &str, spelled: String) -> NamedItem {
    let module = prefix.strip_suffix('.');
    NamedItem::made(
        Some(whole),
        module.filter(|m| !m.is_empty()),
        spelled,
        false,
    )
}

impl Elaborating {
    /// What stops the module, if its check may have gone on without a name that the whole of another module has. Where something was refused, that is told already; a skip tells nothing of it.
    pub(in crate::session) fn asked_in_vain(
        &self,
        asked: &std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    ) -> Option<crate::elab::error::ElabError> {
        use crate::matter::{internal, scope::Finding};
        let in_vain = |it: &crate::scope::AskedOfView| it.in_vain || it.not_had.is_some();
        let (module, views) = (asked.iter().find(|(_, views)| views.iter().any(in_vain)))
            .filter(|_| self.decls.iter().all(|d| d.status != Status::Rejected))?;
        let module = module_spelled(module, &self.table.home.mounts.written(module));
        let stop = |finding| crate::elab::error::ElabError::of(crate::span::Span::at(0), finding);
        let Some(not_had) = &views[0].not_had else {
            return Some(stop(Finding::AskedOfAPartThatLacksNames { module }));
        };
        let why = said_by_the_loader(&not_had.by(&self.table.home.mounts).words());
        let e = stop(Finding::WentOnWithoutAModule { module, why });
        let bottom = match &**not_had {
            WhyNot::Stopped { bottom, .. } => bottom,
            WhyNot::AtALimit { limit, .. } => return Some(e.limited_by(Some(*limit))),
            _ => return Some(e),
        };
        // (this stop counts as the limit or fault that stopped that module, as at a `use` line)
        let below = bottom.error();
        let e = e.limited_by(below.limit);
        Some(match below.limit.is_none() && below.blames_antt() {
            true => e.told_anew(
                |refusal| internal::Finding::ImportedModuleStoppedOnAFaultOfAntt { refusal },
            ),
            false => e,
        })
    }

    /// What the module that is being checked declares under `name`, admitted or not. Its whole name is the one that the kernel is given for it ([`TaskCx::kernel_name`]).
    pub(in crate::session) fn declared_as(&self, name: &str) -> NamedItem {
        of_the_module(
            &self.kernel_prefix,
            &self.cx().kernel_name(name),
            written(name),
        )
    }
}

/// What a row of the table names, by its bare name, as the elaborator's makers give a row ([`crate::elab::shows::Elab::named_bare`]): with no whole name so far.
pub(in crate::session) fn row(row: &crate::elab::Global) -> NamedItem {
    spelled(written(&row.name))
}

/// The data types of the constructors `sharing`, which share a name, in their order.
pub(in crate::session) fn data_types_of(table: &Table, sharing: &[GlobalId]) -> Vec<NamedItem> {
    (sharing.iter())
        // (nothing of the kernel's items is needed: no miss is noted)
        .filter_map(
            |constructor| match table.whether_it_waits_or_not(*constructor).kind {
                GlobalKind::Con { sort } => Some(row(table.whether_it_waits_or_not(sort))),
                _ => None,
            },
        )
        .collect()
}

/// An item by the name `whole` under which the kernel has it, or was handed it, spelled `short`, as it is written inside the module in hand ([`antt_text::show::Home::short`]).
/// `prefix`: what the names of that module's own items begin with. Of one of its own items, which `short` writes without the prefix, the module is given too; of another module's it is not known here.
pub(in crate::session) fn known_to_the_kernel_as(
    prefix: &str,
    whole: &str,
    short: &str,
) -> Box<NamedItem> {
    // (`short` knows the modules beneath this one, whose items' names begin with `prefix` too: it leaves those whole)
    Box::new(match whole.strip_prefix(prefix) == Some(short) {
        true => of_the_module(prefix, whole, written(short)),
        false => NamedItem::made(Some(whole), None, written(short), false),
    })
}

/// A module, by the name that the sentences on what stops a module write as it is: the session's name for a module of its graph; a root as a host asked for it, where it did not load; the name that
/// a native extension's Rust code gives its module. (Known as `crate::session::module_as_it_is_named`: `Plugin::fill`'s provided body names the module that it was asked to fill.)
pub(crate) fn module(name: &str) -> Box<NamedModule> {
    Box::new(NamedModule(NamedItem::made(
        Some(name),
        None,
        name.to_string(),
        false,
    )))
}

/// The module whose whole name is `whole`, which the sentence spells `as_it_says`, as it is: its name inside its library.
pub(in crate::session) fn module_spelled(whole: &str, as_it_says: &str) -> Box<NamedModule> {
    Box::new(NamedModule(NamedItem::made(
        Some(whole),
        None,
        as_it_says.to_string(),
        false,
    )))
}

/// A library, by the name that the project file gives it. It is no item of the language: it has no whole name, and is written as it is.
pub(in crate::session) fn library(name: &str) -> Box<NamedItem> {
    Box::new(spelled(name.to_string()))
}

/// Why what governs a file could not be found out, in the words of [`crate::project::Project::locate`].
pub(in crate::session) fn said_of_the_project_file(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhyAProjectFileCannotBeUsed;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// Why a module's name is not usable, in the words of [`crate::project::Project::usable_module`], less the advice, which the finding gives.
pub(in crate::session) fn said_of_the_name_of_a_module(why: &str) -> Box<NotYet> {
    let why = (why.strip_suffix(crate::project::RENAME_OR_MOVE)).unwrap_or(why);
    let tag = Outstanding::WhyAModuleNameIsNotUsable;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// Why a text is no module, in the words of a host's own resolver.
pub(in crate::session) fn said_by_the_resolver_of_a_host(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhyAHostSaysThatATextIsNoModule;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// A file, by its path as this run has it.
pub(in crate::session) fn file(path: &std::path::Path) -> Box<FilePath> {
    Box::new(FilePath::of(path))
}

/// Why a module, or what was written of it, cannot be had or used, in the loader's words.
pub(in crate::session) fn said_by_the_loader(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhyOfTheLoader;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// What is wrong with the native extensions that the project file names, in [`natives_of`]'s words.
pub(in crate::session) fn said_of_the_native_extensions(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhatIsWrongWithTheNativeExtensionsNamed;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// Why the prelude did not elaborate, in the words of whatever stopped it.
pub(in crate::session) fn said_of_the_prelude(why: &str) -> Box<NotYet> {
    let tag = Outstanding::WhyThePreludeFailed;
    Box::new(NotYet::of(tag, why.to_string().into()))
}

/// What became of an artifact that failed to load, with what the system said where it could not be got out of the way.
pub(in crate::session) fn retired(retired: &Retired) -> crate::matter::internal::Retired {
    use crate::matter::internal::Retired as Became;
    let said = |e: &std::io::Error| {
        let tag = Outstanding::WhatTheSystemSaid;
        Box::new(NotYet::of(tag, e.to_string().into()))
    };
    match retired {
        Retired::Marked => Became::Marked,
        Retired::Removed => Became::Removed,
        Retired::Stuck(e) => Became::Stuck { on: said(e) },
        Retired::StaysBelow(e) => Became::StaysBelow { on: said(e) },
    }
}

/// A plug-in, as it describes itself ([`crate::plugin::Plugin::describe`]), or a native extension, by the name that it gives itself. Neither is an item of the language: it has no whole
/// name, and is written as it is. (Known as `crate::session::as_it_calls_itself`: the reader blames a plug-in too.)
pub(crate) fn as_it_calls_itself(name: &str) -> Box<NamedItem> {
    Box::new(spelled(name.to_string()))
}

/// A constructor, by the name that a text writes: antt has not looked it up.
pub(in crate::session) fn constructor(name: &str) -> NamedItem {
    spelled(written(name))
}

/// A level parameter, by the name that its declaration writes.
pub(in crate::session) fn level(name: &str) -> NamedItem {
    spelled(written(name))
}

/// A sentence of the kernel's, quoted in an error that blames antt.
pub(in crate::session) fn sentence_of_the_kernel(sentence: &str) -> Box<NotYet> {
    let tag = Outstanding::SentenceOfTheKernel;
    Box::new(NotYet::of(tag, sentence.to_string().into()))
}

/// What an internal check of antt's said when it stopped a task.
pub(in crate::session) fn said_by_an_internal_check(what: &str) -> Box<NotYet> {
    let tag = Outstanding::WhatAnInternalCheckSaid;
    Box::new(NotYet::of(tag, what.to_string().into()))
}

/// A clause of a refusal at a limit that is still made as words; none where it says nothing.
pub(in crate::session) fn said_at_a_limit(
    what: Outstanding,
    said: crate::message::Parts,
) -> Option<NotYet> {
    (!said.is_empty()).then(|| NotYet::of(what, said))
}

/// A task's steps by what they were spent on. Empty where the task kept none, or where they do not add up to its `steps`.
pub(in crate::session) fn spent_on(
    by_phase: crate::elab::PhaseSteps,
    steps: u64,
) -> Vec<crate::matter::at_a_limit::SpentOn> {
    use crate::elab::Phase;
    use crate::matter::at_a_limit as data;
    if steps == 0 || by_phase.0.iter().sum::<u64>() != steps {
        return Vec::new();
    }
    (Phase::ALL.into_iter())
        .map(|phase| data::SpentOn {
            phase: match phase {
                Phase::Signature => data::Phase::Signature,
                Phase::Terms => data::Phase::Terms,
                Phase::Unification => data::Phase::Unification,
                Phase::Clauses => data::Phase::Clauses,
                Phase::Confirmation => data::Phase::Confirmation,
                Phase::Zonking => data::Phase::Zonking,
            },
            steps: by_phase.0[phase as usize],
        })
        .collect()
}

/// The range `at` of `src`, as [`crate::message::Place::range`] writes it.
pub(in crate::session) fn stretch(
    src: &str,
    lines: &crate::span::LineMap,
    at: crate::span::Span,
) -> crate::matter::at_a_limit::Stretch {
    use crate::message::Place;
    let end = crate::span::Span {
        start: at.end,
        end: at.end,
    };
    crate::matter::at_a_limit::Stretch {
        from: Place::new(src, lines, at),
        to: match at.placed() {
            crate::span::Placed::Ticket(_) => None,
            _ => Some(Place::new(src, lines, end)),
        },
    }
}

/// What a task was deciding when a limit stopped it, or what is told about that question, in the words of the note that it left.
pub(in crate::session) fn of_what_a_task_was_deciding(said: String) -> NotYet {
    NotYet::of(Outstanding::WhatATaskWasDeciding, said.into())
}

#[cfg(test)]
mod tests {
    use crate::matter::internal::Retired as Became;

    /// Each of the four things that become of an artifact is told as itself, with the system's words where there are any. (Tests draw `Marked` and `StaysBelow`: `tests/modules.rs`, `tests/below.rs`.)
    #[test]
    fn what_became_of_an_artifact_is_told_as_itself() {
        let system = || std::io::Error::other("no room");
        let said = |on: &crate::matter::NotYet| {
            assert_eq!(on.what(), crate::matter::Outstanding::WhatTheSystemSaid);
            match on.parts() {
                [crate::message::Part::Unsorted(said)] => said.clone(),
                other => panic!("{other:?}"),
            }
        };
        use super::Retired;
        assert_eq!(super::retired(&Retired::Marked), Became::Marked);
        assert_eq!(super::retired(&Retired::Removed), Became::Removed);
        let Became::Stuck { on } = super::retired(&Retired::Stuck(system())) else {
            panic!("stuck")
        };
        assert_eq!(said(&on), "no room");
        let Became::StaysBelow { on } = super::retired(&Retired::StaysBelow(system())) else {
            panic!("it stays below")
        };
        assert_eq!(said(&on), "no room");
    }
}
