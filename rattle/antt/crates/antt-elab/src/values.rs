// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tasks on the elaborator's values (`antt_values`), and the copy of a session's items that they and the core's runs share.

use crate::appended::Appended;
use crate::elab::seen::Seen;
use antt_terms::Globals;
use antt_terms::behind::Copies;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, RecordId, TmId};
use antt_terms::trace::{Read, ReadKind, Trace};
use antt_values::limit::caught;
use antt_values::{Late, Limit, Machine, Session, Source, Stopped, Tm, Worker};
use std::sync::{Arc, Mutex};

mod audit;
pub(crate) mod calls;
pub(crate) mod context;
pub(crate) mod declared;
pub(crate) mod denied;
mod fired;
pub(crate) mod heads;
pub(crate) mod lets;
mod marks;
mod metas;
pub(crate) mod proofs;
pub(crate) mod read;
pub(crate) mod refused;
pub(crate) mod share;
mod simplified;
pub(crate) mod walk;

/// Items that have been loaded, and the idle machines over them.
pub(crate) struct Loaded {
    pub(crate) session: Session,
    pub(crate) idle: Mutex<Vec<Worker>>,
    pub(crate) cores: Mutex<Vec<(std::thread::ThreadId, antt_refiner::Worker)>>,
}

impl Loaded {
    fn new() -> Arc<Loaded> {
        let (session, (idle, cores)) = (Session::new(), Default::default());
        Arc::new(Loaded {
            session,
            idle,
            cores,
        })
    }
}

/// A new copy is begun once this one holds more than so many words, and four times what it held after its first [`FIRST_TASKS`] tasks.
const MUCH: usize = 1 << 25;
const FIRST_TASKS: u32 = 1 << 10;

/// The copy in use, how many of its first tasks have begun, and the words that it held at the last of those.
type Now = Mutex<(Arc<Loaded>, u32, usize)>;

pub(crate) struct Copy {
    now: Now,
    /// a second copy, whose bodies are marked
    shown: std::sync::OnceLock<Now>,
    marked: marks::Marked,
}

#[expect(
    clippy::disallowed_methods,
    reason = "a task hands in what its machine has read"
)]
fn behind(g: &Globals) -> &dyn Copies {
    g.behind().expect("a kernel is behind")
}

fn copy_of(g: &Globals) -> &Copy {
    let made = || {
        let (now, (shown, marked)) = (Mutex::new((Loaded::new(), 0, 0)), Default::default());
        Box::new(Copy { now, shown, marked }) as Box<_>
    };
    (behind(g).copy().get_or_init(made).downcast_ref()).expect("this one")
}

/// The copy for a task that begins. To make the first may meet [`Limit::Memory`].
pub(crate) fn loaded(g: &Globals) -> Arc<Loaded> {
    renewed(&copy_of(g).now)
}

fn renewed(now: &Now) -> Arc<Loaded> {
    let mut now = now
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let (words, mut before) = (now.0.session.words(), None);
    #[cfg(antt_second_reading)]
    if crate::second_reading::acts(crate::second_reading::Flip::Fresh) {
        now.0 = Loaded::new();
    }
    if now.1 < FIRST_TASKS {
        (now.1, now.2) = (now.1 + 1, words);
    } else if words > MUCH.max(4 * now.2)
        && let Ok(new) = caught(Loaded::new)
    {
        before = Some(std::mem::replace(&mut *now, (new, 0, 0)));
    }
    let it = Arc::clone(&now.0);
    drop((now, before));
    it
}

/// The body that was kept for a promise is withdrawn from every copy: the one `in_use`, the session's, and the one for what is shown.
pub(crate) fn take_back(g: &Globals, in_use: Option<&Loaded>, d: DefId) {
    let Some(in_use) = in_use else { return };
    in_use.session.take_back(d.0);
    for now in [&copy_of(g).now].into_iter().chain(copy_of(g).shown.get()) {
        let now = Arc::clone(
            &now.lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .0,
        );
        now.session.take_back(d.0);
    }
}

fn item(table: u8, id: u32) -> ItemRef {
    match table {
        0 => ItemRef::Def(DefId(id)),
        1 => ItemRef::Data(DataId(id)),
        _ => ItemRef::Record(RecordId(id)),
    }
}

/// The session's items as a machine loads them. With marks, each body comes late.
struct Items<'g>(
    &'g Globals,
    Appended<Vec<u8>>,
    Option<&'g marks::Marked>,
    Option<Seen<'g>>,
);

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "what the machine reads of these is handed to the caller"
)]
impl Source for Items<'_> {
    fn item(&self, table: u8, id: u32) -> &[u8] {
        let whole = self.2.is_none();
        (self.1).push(behind(self.0).part(self.0.showing(), (item(table, id), whole)))
    }

    fn late(&self, def: u32) -> Late<'_> {
        let g = self.0;
        match g.def(DefId(def)).expect("it is held").body {
            DefBody::Checked(it) => {
                let it = self
                    .2
                    .map_or(it, |all| marks::marked(g, (DefId(def), it), all));
                Late::Given(self.1.push(behind(g).gift(g.showing(), DefId(def), it)))
            }
            DefBody::Withheld => Late::NotYet,
            _ => Late::Never,
        }
    }

    fn has_holes(&self, def: u32) -> bool {
        (self.3).is_some_and(|it| it.stands_by_its_signature(DefId(def)).is_some())
    }

    fn bindings(&self, from: usize) -> Vec<Vec<u8>> {
        let all = behind(self.0).bindings(from);
        all.into_iter().map(|it| it.1).collect()
    }
}

/// The session's terms as the machine's. They hold no metavariable.
#[expect(
    clippy::disallowed_methods,
    reason = "the machine notes what it reads of the items that they name"
)]
pub(crate) fn taken(g: &Globals, m: &mut Machine<'_>, terms: &[TmId]) -> Vec<Tm> {
    let (nodes, roots) = antt_text::door::nodes_of(g.showing(), terms);
    m.terms_from(&nodes, &roots).expect("terms")
}

/// What a task has read, of items that the session shows; whether an item or a body was among it that the session does not show;
/// the limits that were caught in it; and an item that it has taken in by itself.
type SoFar = (
    std::cell::RefCell<(Trace, bool)>,
    std::cell::RefCell<Vec<Resource>>,
    std::cell::Cell<Option<ItemRef>>,
);

fn note_reads(g: &Globals, m: &mut Machine<'_>, so_far: &SoFar) {
    let (own, so_far) = (so_far.2.get(), &mut *so_far.0.borrow_mut());
    m.reads_so_far(|what, id| note_a_read(g, own.as_slice(), (what, id), so_far));
}

/// A machine's read (table × 4 + kind, id), unless it is of an `own` item and not of a symbol's body.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "it makes the list of reads"
)]
pub(crate) fn note_a_read(
    g: &Globals,
    own: &[ItemRef],
    (what, id): (u8, u32),
    to: &mut (Trace, bool),
) {
    use ReadKind::{Answer, Body, Interface, Rank};
    let (it, kind) = (
        item(what >> 2, id),
        [Interface, Body, Answer, Rank][what as usize & 3],
    );
    let (items, (Trace { reads }, unseen)) = (g.items(), to);
    // (the built-in definitions go with the build; `incr::of_others` puts its bound in place of an own symbol)
    let symbol = |d| (items.def(d)).is_some_and(|it| matches!(it.body, DefBody::Symbol(_)));
    let bound = || kind == Body && matches!(it, ItemRef::Def(d) if symbol(d));
    if own.contains(&it) && !bound() || matches!(it, ItemRef::Def(d) if g.is_prelude(d)) {
        return;
    }
    let withheld = |d| items.def(d).is_some_and(|it| it.body == DefBody::Withheld);
    let in_view = items.name_of(it).is_some();
    *unseen |= !in_view || kind == Body && matches!(it, ItemRef::Def(d) if withheld(d));
    reads.extend(in_view.then(|| Read::of(it, kind)));
}

pub(crate) struct Ended<R> {
    /// `Err(None)`: it broke
    pub(crate) found: Result<R, Option<ResourceLimitExceeded>>,
    reads: Trace,
    pub(crate) steps: u64,
    broke: Option<Box<dyn std::any::Any + Send>>,
}

impl<R> Ended<R> {
    /// If it broke, that unwinds further.
    pub(crate) fn or_broke(self) -> Result<R, ResourceLimitExceeded> {
        let broke = || std::panic::resume_unwind(self.broke.expect("what it broke with"));
        self.found.map_err(|it| it.unwrap_or_else(broke))
    }

    /// For a print, which can do without: `None` if it broke, which `rec` is told.
    pub(crate) fn or_noted(
        self,
        rec: &crate::incr::Recorder,
    ) -> Option<Result<R, ResourceLimitExceeded>> {
        match self.found {
            Ok(it) => Some(Ok(it)),
            Err(Some(met)) => Some(Err(met)),
            Err(None) => {
                let said = crate::session::bug_sentence(self.broke.expect("what it broke with"));
                rec.a_print_broke(said.unwrap_or_default());
                None
            }
        }
    }
}

pub(crate) fn met(it: Limit, limits: Limits, (steps, bytes): (u64, u64)) -> ResourceLimitExceeded {
    let (resource, limit) = match it {
        Limit::Steps => (Resource::Steps, limits.max_steps),
        Limit::Bytes => (Resource::StoreBytes, limits.max_bytes),
        Limit::Memory => (Resource::Memory, 0),
        Limit::Stack | Limit::Nesting => (Resource::Stack, limits.stack.bytes() as u64),
        Limit::Body => (Resource::Body, 0),
        Limit::Rows => (Resource::Rows, 0),
        Limit::ForAll => (Resource::Rows, antt_text::words::FOR_ALL_TASKS),
        Limit::Ids => (Resource::Ids, 0),
    };
    ResourceLimitExceeded {
        resource,
        bytes,
        limit,
        steps,
    }
}

/// `work` in a task of its own, whose reads are listed however it ends.
pub(crate) fn in_a_task<R>(
    seen: Seen<'_>,
    limits: Limits,
    work: impl for<'h> FnOnce(&mut Machine<'h>) -> R,
) -> Ended<R> {
    run(seen, limits, false, |m, _| work(m))
}

/// The same for what is computed to the end, and read back.
#[expect(clippy::disallowed_methods, reason = "the task lists what it reads")]
pub(crate) fn computing<R>(
    seen: Seen<'_>,
    limits: Limits,
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
) -> Ended<R> {
    run(seen, limits, false, |m, so_far| {
        work(&mut read::Reader::new(seen.parts().1, m, so_far))
    })
}

/// Values are computed on what a kernel holds.
#[expect(clippy::disallowed_methods, reason = "no item is read")]
pub(crate) fn has_a_kernel(g: &Globals) -> Result<(), antt_text::refusal::Refusal> {
    let none = || {
        let kind = antt_terms::ErrorKind::NotYetSupported;
        antt_text::refusal::Refusal::new(kind, "this session has no kernel")
    };
    g.behind().map(drop).ok_or_else(none)
}

/// [`computing`] over all that `g` holds, for whoever has no tables of a session: no read is listed.
pub(crate) fn over_the_items<R>(
    g: &Globals,
    limits: Limits,
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
) -> Result<R, ResourceLimitExceeded> {
    limits.stack.check_thread();
    let ended = caught(|| {
        let copy = loaded(g);
        let on = (&copy.session, &copy.idle, None);
        run_on((g, None), limits, on, |m, so_far| {
            work(&mut read::Reader::new(g, m, so_far))
        })
    });
    ended.map_err(|it| met(it, limits, (0, 0)))?.or_broke()
}

/// The same for what is read back to be shown: bodies are marked, and arguments stay folded.
#[expect(clippy::disallowed_methods, reason = "the task lists what it reads")]
pub(crate) fn to_be_shown<R>(
    seen: Seen<'_>,
    limits: Limits,
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
) -> Ended<R> {
    run(seen, limits, true, |m, so_far| {
        (m.keeps_folded, m.lazily, m.names_atoms) = (true, true, true);
        work(&mut read::Reader::new(seen.parts().1, m, so_far))
    })
}

fn run<R>(
    seen: Seen<'_>,
    limits: Limits,
    shown: bool,
    work: impl for<'h> FnOnce(&mut Machine<'h>, &SoFar) -> R,
) -> Ended<R> {
    #[expect(
        clippy::disallowed_methods,
        reason = "here the task's reads are listed"
    )]
    let (table, g, recorder) = seen.parts();
    let ended = caught(|| match shown {
        true => {
            let copy = copy_of(g);
            let shown = renewed(copy.shown.get_or_init(|| Mutex::new((Loaded::new(), 0, 0))));
            run_on(
                (g, Some(seen)),
                limits,
                (&shown.session, &shown.idle, Some(&copy.marked)),
                work,
            )
        }
        false => {
            let copy = loaded(g);
            let on = (&copy.session, &copy.idle, None);
            run_on((g, Some(seen)), limits, on, work)
        }
    });
    let mut ended = ended.unwrap_or_else(|it| {
        let met = met(it, limits, (0, 0));
        recorder.limit_felt(crate::elab::error::Limit::of(met.resource));
        Ended {
            found: Err(Some(met)),
            reads: Trace::default(),
            steps: 0,
            broke: None,
        }
    });
    (ended.reads.reads.iter()).for_each(|it| seen.tells_a_hole_from_an_axiom(it));
    if let Err(met) = recorder.kernel(table.hashes(g), &ended.reads) {
        ended.found = Err(Some(met));
    }
    ended
}

fn run_on<R>(
    (g, seen): (&Globals, Option<Seen<'_>>),
    limits: Limits,
    (session, all_idle, marked): (&Session, &Mutex<Vec<Worker>>, Option<&marks::Marked>),
    work: impl for<'h> FnOnce(&mut Machine<'h>, &SoFar) -> R,
) -> Ended<R> {
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    let (so_far, mut broke) = (SoFar::default(), None);
    let idle = all_idle.lock().expect("no panic").pop();
    let mut worker = idle.unwrap_or_else(|| Worker::new(session));
    let its = antt_values::Limits {
        steps: limits
            .max_steps
            .saturating_mul(if marked.is_some() { 16 } else { 1 }),
        bytes: limits.max_bytes,
        floor: limits.stack.floor(),
    };
    let ended = {
        let items = Items(g, Default::default(), marked, seen);
        let (found, cost, one_charge) = worker.task(&items, its, |m| {
            // (what is shown goes by the work of evaluation and reading alone)
            if marked.is_some() {
                m.meter
                    .narrow(limits.max_steps.saturating_mul(read::A_STEP));
            }
            let found = m.catch(
                |m| match catch_unwind(AssertUnwindSafe(|| work(m, &so_far))) {
                    Ok(it) => it,
                    Err(limit) if limit.is::<Limit>() => resume_unwind(limit),
                    Err(payload) => resume_unwind(Box::new(broke.replace(payload))),
                },
            );
            // (also what was caught further in, and gone on from)
            let within = m.broke.drain(..).next().filter(|_| broke.is_none());
            let found =
                found.and_then(|it| within.as_ref().map_or(Ok(it), |_| Err(Stopped::Broke)));
            broke = broke.take().or(within.map(|it| Box::new(it) as _));
            note_reads(g, m, &so_far);
            (so_far.1.borrow_mut()).extend(m.felt().map(|it| met(it, limits, (0, 0)).resource));
            let (steps, bytes) = m.cost();
            let steps = if marked.is_some() {
                m.meter.spent() / read::A_STEP
            } else {
                steps
            };
            let one_charge = m.meter.before_a_charge_over(its.steps);
            (found, (steps, bytes), one_charge)
        });
        let (reads, unseen) = so_far.0.take();
        let found = match found {
            _ if unseen => Err(Some(met(Limit::Body, limits, cost))),
            Ok(it) => Ok(it),
            Err(Stopped::Limit(it)) => {
                let before = (one_charge.unwrap_or(cost.0), cost.1);
                Err(Some(met(it, limits, before)))
            }
            Err(Stopped::Broke) => Err(broke.as_ref().and_then(|it| it.downcast_ref().cloned())),
        };
        // (of steps and of a body that is not there, the caller knows what turns on them)
        let of_the_run = |it: &Resource| !matches!(it, Resource::Steps | Resource::Body);
        let last = found
            .as_ref()
            .err()
            .copied()
            .flatten()
            .map(|it| it.resource);
        for met in so_far.1.take().into_iter().chain(last).filter(of_the_run) {
            seen.inspect(|it| it.limit_felt(crate::elab::error::Limit::of(met)));
        }
        let steps = cost.0;
        Ended {
            found,
            reads,
            steps,
            broke,
        }
    };
    if !matches!(ended.found, Err(None)) {
        all_idle.lock().expect("no panic").push(worker);
    }
    ended
}
