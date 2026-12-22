// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One session for many texts of one module. What the module imports is judged and loaded once. Each text is made APART, with a hand of the kernel whose items never settle
//! ([`Globals::hand_apart`]) and a part of the table that is never set aside, so no text sees another. The session waits on a thread of its own.

use super::*;
use crate::project::Looked;
use std::cell::{Cell, RefCell};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};

/// For the checks of one text after another by an editor or `antt info` ([`crate::ide::Surface::holding`], [`crate::fillings::answer_in`]). It holds the session of the last one, with its memory, and checks as a new session would.
pub struct Held {
    open: RefCell<Option<Open>>,
    watches: bool,
    /// how many sessions it has opened
    #[cfg(test)]
    pub(crate) opened: Cell<usize>,
}

/// The file, what its project file says, [`found_by`] and [`loads_by`].
type Of = (PathBuf, Located, String, Vec<u8>);

struct Open {
    of: Of,
    looked: Looked,
    asks: Option<Sender<Ask>>,
    made: Receiver<Made>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Drop for Open {
    fn drop(&mut self) {
        self.asks = None;
        _ = self.thread.take().map(|it| it.join());
    }
}

/// The options, whether the editor keeps the session, and what the text gathers.
type Asked = (CheckOptions, bool, Gather);
type Ask = (Arc<str>, Asked);

enum Made {
    Apart(Checked),
    /// The session is over. Its answer counts for its first text alone.
    Over(std::thread::Result<Option<Result<Checked, SessionRefused>>>),
}

/// The session thread's end of the two channels.
pub(super) struct More {
    asks: Receiver<Ask>,
    made: Sender<Made>,
    opts: crate::appended::Appended<CheckOptions>,
    /// whether this attempt makes the text apart
    pub may: Cell<bool>,
    /// whether files may change between two texts
    pub watches: bool,
    pub built_in: RefCell<Map<Site, String>>,
    /// how many nodes the arena had when the first text was handed over
    nodes: Cell<Option<usize>>,
}

impl More {
    pub(super) fn has_handed_over(&self) -> bool {
        self.nodes.get().is_some()
    }

    /// `false`: a new session may have the room that `own` lacked.
    pub(super) fn had_room(&self, own: &ModuleReport) -> bool {
        let mut errors = (own.decls.iter().flat_map(|it| &it.errors)).chain(&own.stopped);
        use Limit::{Arena, Ids, Memory, Stack};
        let shared = |it| matches!(it, Some(Ids | Arena | Memory | Stack));
        !(self.has_handed_over() && errors.any(|it| shared(it.limit)))
    }

    /// Hands `made` over, and waits for the next text. `None`: there is none, a check of antt's failed, or what the texts have left behind outweighs what they share.
    pub(super) fn next<'a>(
        &'a self,
        (module, told): (&str, &OfTheNamed),
        made: LibraryChecked,
        all: &CheckOptions,
    ) -> Option<(Arc<str>, &'a CheckOptions)> {
        let nodes = made.globals.terms().final_lengths()[0];
        let first = self.nodes.get().unwrap_or(nodes);
        self.nodes.set(Some(first));
        let seen = told.for_the_editor.take()?;
        let made = of_the_root(made, module).for_the_editor(&told.text.borrow(), seen);
        let serves = nodes <= 2 * first && made.all_caught().is_empty();
        self.made.send(Made::Apart(made)).ok()?;
        let (src, (opts, kept, gather)) = serves.then(|| self.asks.recv().ok())??;
        told.text.replace(Arc::clone(&src));
        told.kept.set(kept);
        told.gather.set(gather);
        Some((src, self.opts.push(of_the_text(all, opts))))
    }
}

/// The session's options, with what `its` asks of the named text alone.
pub(super) fn of_the_text(all: &CheckOptions, its: CheckOptions) -> CheckOptions {
    CheckOptions {
        allow_holes: its.allow_holes,
        implicits_shown: its.implicits_shown,
        whole_types: its.whole_types,
        types_within: its.types_within,
        computed_types: its.computed_types,
        normal_form_of: its.normal_form_of,
        keeps_records: its.keeps_records,
        ..all.clone()
    }
}

/// All the other options, if a session under them can be held.
fn loads_by(opts: &CheckOptions) -> Option<Vec<u8>> {
    let CheckOptions {
        // [`of_the_text`]
        allow_holes: _,
        implicits_shown: _,
        whole_types: _,
        types_within: _,
        computed_types: _,
        normal_form_of: _,
        keeps_records: _,
        // in the key's prefix
        folds: _,
        heads: _,
        parts_of_the_goal: _,
        limits: _,
        natives: _,
        kernel: _,
        // `Surface` and `fillings` set these alike
        item_encoder: _,
        keeps_files: _,
        shows_goals: _,
        lists_tactics: _,
        record_info: true,
        session_wanted: false,
        for_a_report: false,
        no_advice: false,
        interfaces: crate::interface::Taken::Mounted,
        cache: Some(cache),
        carry: None,
        progress: None,
        places: None,
        cache_below,
        passes,
        axioms,
        by_statement,
    } = opts
    else {
        return None;
    };
    let rest = format!("{cache:?} {axioms:?} {by_statement}").into_bytes();
    // (under a limit the arena and the thread's stack would take the room of other sessions)
    let room = antt_text::pool::limit_on_stacks().is_none();
    (room && cache_below.is_empty() && passes.is_empty())
        .then(|| [key_prefix_under(opts, false), rest].concat())
}

/// What a resolver has found as it was made: the module's name, the interfaces' sums, and what they stand for.
fn found_by(module: &str, resolve: &Resolve<'_>) -> String {
    let plugins = resolve.plugins();
    let interfaces = crate::interface::sums(plugins.interfaces().iter());
    format!("{module} {interfaces:?} {:?}", plugins.absent())
}

impl Held {
    /// `watches`: files may change between two checks, so all that the session has read is read again before each.
    pub fn new(watches: bool) -> Held {
        Held {
            open: RefCell::default(),
            watches,
            #[cfg(test)]
            opened: Cell::default(),
        }
    }

    /// As a check by need of `src`, with the resolver that `said` gives. `looked` is told where the session looked for files. `None`: the caller is to open a session itself.
    pub(crate) fn check(
        &self,
        (path, src): (&Path, &str),
        (module, resolve): (&str, &mut Resolve<'_>),
        (said, looked): (&Located, &Looked),
        asked: &Asked,
    ) -> Option<Result<Checked, SessionRefused>> {
        let (limits, plugins) = (asked.0.limits, resolve.plugins());
        let (found, under) = (found_by(module, resolve), loads_by(&asked.0)?);
        let of = (path.to_path_buf(), said.clone(), found, under);
        parse_module(src, token::Guests::new(&plugins, limits.stack)).ok()?;
        let ask = || (Arc::<str>::from(src), asked.clone());
        let mut open = self.open.borrow_mut();
        let again = open.as_ref().filter(|it| it.of == of).and_then(|it| {
            it.asks.as_ref()?.send(ask()).ok()?;
            Some(it.made.recv().ok()?).filter(|it| matches!(it, Made::Apart(_)))
        });
        let made = again.or_else(|| {
            *open = None;
            let new = open.insert(self.opens(of, ask())?);
            new.made.recv().ok()
        })?;
        (open.iter()).for_each(|it| looked.absorb(&it.looked));
        let made = match made {
            Made::Apart(it) => Ok(it),
            Made::Over(it) => {
                *open = None;
                it.unwrap_or_else(|it| std::panic::resume_unwind(it))?
            }
        };
        Some(made.map(|mut it| {
            (it.globals).set_limits(it.globals.limits().with_stack(limits.stack));
            it
        }))
    }

    fn opens(&self, of: Of, ask: Ask) -> Option<Open> {
        #[cfg(test)]
        self.opened.update(|it| it + 1);
        let ((asks, asked), (answers, made)) = (channel(), channel());
        let (looked, watches) = (Looked::noted(), self.watches);
        let ((path, said, found, _), noted) = (of.clone(), looked.clone());
        let (src, (opts, kept, gather)) = ask;
        let like = opts.limits.stack;
        let bytes = like.is_limited().then(|| like.bytes());
        let session = move || {
            let stack = bytes.map_or(like, antt_terms::StackBudget::at_thread_entry);
            let limits = opts.limits.with_stack(stack);
            let more = More {
                asks: asked,
                made: answers.clone(),
                opts: Default::default(),
                may: false.into(),
                watches,
                built_in: Default::default(),
                nodes: None.into(),
            };
            let check = || {
                let how = (stack, &crate::interface::Taken::Mounted);
                let (module, mut resolve) = resolver_under(&path, said, how, noted).ok()?;
                // (a file may have changed since the caller's resolver read it)
                (found_by(&module, &*resolve) == found).then_some(())?;
                let opts = CheckOptions { limits, ..opts };
                let asked = (opts, (None, kept), gather);
                check_and_hold((&path, &src), &module, &mut *resolve, asked, Some(more)).transpose()
            };
            let over = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check));
            _ = answers.send(Made::Over(over));
        };
        let thread = std::thread::Builder::new().name("antt-session".into());
        let thread = thread.stack_size(bytes.unwrap_or(antt_terms::STACK_BYTES));
        Some(Open {
            thread: Some(thread.spawn(session).ok()?),
            of,
            looked,
            asks: Some(asks),
            made,
        })
    }
}
