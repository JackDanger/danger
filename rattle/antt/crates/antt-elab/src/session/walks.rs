// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Modules walked side by side on threads. One thread keeps the graph and chooses. [`make`] takes all it needs by value and gives back all it leaves, so it can run on any thread.

use super::*;
use std::sync::{Arc, Condvar, Mutex, PoisonError};

/// The loader, while nobody loads, and the tables of the modules that walks have opened late.
pub(super) struct Rack(
    Mutex<(Option<crate::by_need::Loader>, crate::by_need::OpenedLate)>,
    Arc<Condvar>,
    /// whether it is lost: something unwound out of whoever had it, and that ends the check
    std::sync::atomic::AtomicBool,
    /// what those who wait for the loader fetch for it meanwhile
    Option<Arc<ForLoads>>,
    /// how many wait for it
    std::sync::atomic::AtomicUsize,
);

/// What unwinds out of a walk that wants a loader which is lost.
struct Lost;

/// Dropped in an unwinding, it says that the loader is lost.
pub(super) struct WhileItIsHeld<'r>(pub &'r Rack);

impl Drop for WhileItIsHeld<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let _held = self.0.0.lock().unwrap_or_else(PoisonError::into_inner);
            self.0.2.store(true, SeqCst);
            self.0.1.notify_all();
        }
    }
}

impl Rack {
    /// `nothing`: no table, and the session's views.
    pub(super) fn new(nothing: crate::by_need::OpenedLate, ahead: Option<Arc<ForLoads>>) -> Rack {
        let changed = Arc::new(Condvar::new());
        ahead.iter().for_each(|it| it.wakes(changed.clone()));
        let held = Mutex::new((None, nothing));
        Rack(held, changed, false.into(), ahead, 0.into())
    }

    /// The loader, for a walk. It waits for whoever has it, and unwinds if it is lost.
    pub(super) fn take(&self) -> (crate::by_need::Loader, crate::by_need::OpenedLate) {
        (self.unless_it_is_lost()).unwrap_or_else(|| std::panic::resume_unwind(Box::new(Lost)))
    }

    /// It waits for whoever has the loader, and fetches for them meanwhile.
    pub(super) fn unless_it_is_lost(
        &self,
    ) -> Option<(crate::by_need::Loader, crate::by_need::OpenedLate)> {
        let mut held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        self.4.fetch_add(1, SeqCst);
        loop {
            if let Some(loader) = held.0.take() {
                self.4.fetch_sub(1, SeqCst);
                // (for [`Rack::until_it_is_taken`])
                self.1.notify_all();
                let (tables, views) = (std::mem::take(&mut held.1.tables), held.1.views.clone());
                return Some((loader, crate::by_need::OpenedLate { tables, views }));
            }
            if self.2.load(SeqCst) {
                self.4.fetch_sub(1, SeqCst);
                return None;
            }
            drop(held);
            let helped = self.3.as_ref().is_some_and(|it| it.one(None));
            held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            if !helped && held.0.is_none() && !self.2.load(SeqCst) {
                held = self.1.wait(held).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        (self.0.lock().unwrap_or_else(PoisonError::into_inner).0).is_none()
    }

    pub(super) fn is_wanted(&self) -> bool {
        self.4.load(SeqCst) > 0
    }

    /// Waits until the loader is taken or nobody waits for it: whoever has just put it back would else be the first to take it again.
    pub(super) fn until_it_is_taken(&self) {
        let held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let lies = |held: &mut (Option<_>, _)| held.0.is_some() && self.is_wanted();
        drop(self.1.wait_while(held, lies));
    }

    pub(super) fn put(&self, loader: crate::by_need::Loader, opened: crate::by_need::OpenedLate) {
        let mut held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        held.0 = Some(loader);
        held.1.tables.extend(opened.tables);
        // (one who waits may not want to take it)
        self.1.notify_all();
    }
}

/// How a walk has the loader.
pub(super) enum Lent {
    Alone(Box<crate::by_need::Loader>),
    /// For a text that is made apart ([`super::held`]), with the handle through which what it loads comes in for all.
    Apart(Box<(crate::by_need::Loader, Globals)>),
    InTurn {
        rack: Arc<Rack>,
        in_hand: (usize, u128),
        /// [`crate::by_need::Loader::holds_all_it_can`], or `none_to_be_had` after this walk's last load
        no_attempt_brings_more: [bool; 2],
    },
}

/// What the resolver says for a scope check of a module.
#[derive(Clone)]
pub(super) struct OfTheResolver {
    pub absent: Vec<(String, String)>,
    pub given_children: Vec<String>,
    pub not_at_hand: Vec<String>,
    pub libraries: Option<Arc<[String]>>,
    pub mounts: antt_text::show::Mounts,
}

pub(super) enum How {
    Filled(entry::ForTheHeader),
    Read {
        header: Arc<tree::Header>,
        begins: Vec<(Link, bool)>,
        unused: Vec<Span>,
        heads: Arc<tree::Heads>,
        mentioned: Vec<String>,
        mod_lines: Arc<tree::ModLines>,
        homes: Arc<Map<FileId, String>>,
        asked: OfTheResolver,
    },
}

/// All that the making of a module takes.
pub(super) struct ToMake {
    pub admit: Elaborating,
    pub scope: GlobalTable,
    pub text: ModuleText,
    pub parsed: Box<Result<(Tokens, Cst), ElabError>>,
    pub how: How,
    pub available: Arc<crate::scope::LoadedModules>,
    pub prim_exports: Arc<crate::scope::ModuleExports>,
    pub read_ahead: Option<ByNamesAlone>,
    pub printed_here: bool,
    pub places: Option<Arc<dyn Places>>,
    pub workers: Arc<Workers>,
    pub begun: Begun,
    /// if it has a pack of records: the check's options, the module's library, and where a save is noted
    pub opens_its_pack: Option<(Arc<CheckOptions>, String, crate::incr::reuse::AllSaved)>,
    /// where the walk saves its records itself
    pub saves_in: Option<Cache>,
}

/// All that it leaves.
pub(super) struct Walked {
    pub admit: Left,
    pub parsed: Box<Result<(Tokens, Cst), ElabError>>,
    pub stopped: Option<ElabError>,
    pub waits_on: Option<String>,
    pub exports: crate::scope::ModuleExports,
    pub asked: std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    pub really_read: Vec<crate::scope::PathRead>,
    pub handles: Vec<crate::span::Handle>,
    pub printed: Option<crate::print::Printed>,
    pub not_read_alike: bool,
    pub read_ahead: Option<ByNamesAlone>,
    /// `None`: something did not come that it needed, and the check starts over
    pub read: Option<ItRead>,
    pub pack_lost: Option<PackLost>,
    /// a fault that a test planted
    pub file_not_read_back: bool,
}

pub(super) type Tables = (Globals, Table, GlobalTable);

/// What it gives back.
pub(super) struct GivenBack {
    pub tables: Tables,
    pub rests_on: RestsOn,
    pub row_index: crate::incr::NameIndex,
    pub loader: Option<Lent>,
}

/// What the loop keeps of a module's turn until the module is made.
pub(super) struct Turn {
    pub k: usize,
    /// its direct imports that resolved, by name: those that its `use` lines wrote. (A module that is only mentioned in the
    /// text has a line in the checked file if it was looked at, as any other such module has: `--@ saw`)
    pub import_names: Vec<(String, usize)>,
    pub met: Set<usize>,
    pub source_hash: String,
    /// the module's library: the session's own for one of its own modules (empty in a session
    /// with no library), the dependency's for a dependency's
    pub library: String,
    /// It is made though its checked file may hold, and that file is left as it is: to be printed, or as the file that was named.
    pub printed_here: bool,
    /// the content hash of the checked file of a module that is printed, if the file holds: its importers' files are judged by it, if the fill shows the same
    pub file_kept: Option<String>,
    pub checked_file: CheckedFile,
    /// a source-only marker valid for this source and build: why (the write route keeps it)
    pub sticky_source_only: Option<String>,
    /// whether this run refused the module's written artifact (then a marker is WRITTEN)
    pub refused_text: bool,
    /// whether the module has an artifact of this build and this source that this run leaves
    /// unused only for its own options' sake (the file states another step limit, a byte budget that does not serve this run or a
    /// roomier arena, or names an extension the run lacks, taking it in went over this run's limits, or one of
    /// these is so of an import of which this run has no file): then no marker replaces it, for it serves other runs.
    /// The limits that a file in part states do not set it.
    pub for_other_limits: std::cell::Cell<bool>,
    /// whether that would be so of the file in part that lies at the module's place: if this run comes to have no file in part of its
    /// own for the module, it leaves that one, and what stands above it
    pub of_other_options: std::cell::Cell<bool>,
    pub made_with_more_room: std::cell::Cell<bool>,
    /// the limits that such a file states, when it holds for this source and these imports:
    /// the file this run writes over it goes on stating them, beside this run's own, if the two
    /// files are the same but for that (other limits can give other items, notes or reads)
    pub valid_under: std::cell::RefCell<Vec<crate::artifact::MadeUnder>>,
    pub reached: Option<crate::elab::reached::Reached>,
}

/// A text that is to be read with nothing elaborated, and parsed for its walk.
pub(super) struct ToRead {
    pub text: ModuleText,
    pub file: FileId,
    pub given: How,
    pub available: Arc<crate::scope::LoadedModules>,
    pub prim_exports: Arc<crate::scope::ModuleExports>,
    pub scope: GlobalTable,
    pub fault: TestFault,
}

pub(super) struct Reading {
    /// how often edges had moved when it began, and the first id of its rows
    pub began: (u64, u32),
    pub read: Option<ByNamesAlone>,
    pub parsed: Result<(Tokens, Cst), ElabError>,
}

/// With `ANTT_TEST_DRAWS=N` the checks of this crate's tests go by a drawn order ([`Places::draws`]). Those that pin the order of telling or dense ids fail then.
#[cfg(test)]
pub(super) fn drawn_for_all_tests() -> Option<Arc<dyn Places>> {
    let seed = std::env::var("ANTT_TEST_DRAWS").ok()?.parse().ok()?;
    Some(Arc::new(Drawn(4, seed)))
}

/// How many places there are, and the seed of the draws.
#[cfg(test)]
pub(crate) struct Drawn(pub usize, pub u64);

#[cfg(test)]
impl Places for Drawn {
    fn jobs(&self) -> usize {
        self.0
    }
    fn draws(&self) -> Option<u64> {
        Some(self.1)
    }
    fn one_is_idle(&self) -> bool {
        false
    }
    fn one_is_wanted(&self) -> bool {
        false
    }
    fn take(&self) -> Option<usize> {
        None
    }
    fn give_back(&self, _: usize) {}
}

pub(super) enum Ended {
    Walk(Box<Walked>, Box<Tables>),
    Reading(Box<Reading>),
    Written(Written),
    /// `None`: only for want of the loader, which another job has lost
    Unwound(Option<Box<dyn std::any::Any + Send>>),
}

type Job = Box<dyn FnOnce(antt_terms::StackBudget, crate::plugin::Plugins) -> Ended + Send>;

/// The most jobs under way. Each takes a run of ids for its rows, and there are 192 runs (`crate::elab::parts`).
const MOST_UNDER_WAY: usize = 128;

/// Whose a job is. A short one goes first, then the walks, the heaviest chain first.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Of {
    AReadingOrAFile,
    /// [`super::fetched`]
    AFetch,
    /// with the weight of its chain ([`super::to_come::ToCome::chain`])
    AWalk(usize),
    /// `true`: they go first
    Bodies(bool),
}

impl Of {
    fn is_a_modules(self) -> bool {
        matches!(self, Of::AReadingOrAFile | Of::AWalk(_))
    }
}

type Work = Box<dyn FnOnce(antt_terms::StackBudget) + Send>;

#[derive(Default)]
struct Queue {
    waiting: std::collections::VecDeque<(Of, Work)>,
    threads: Vec<std::thread::JoinHandle<()>>,
    /// how many of them wait for a job
    idle: usize,
    /// how many there may be
    most: usize,
    has_ended: bool,
}

/// The one queue of jobs, and the threads that take them. They are started as they are wanted.
pub(super) struct Workers {
    queue: Mutex<Queue>,
    more: Condvar,
    /// how many of the jobs that wait are a module's
    modules_wait: std::sync::atomic::AtomicUsize,
    /// [`super::to_come::ToCome::work_left`], and the heaviest chain in it
    left: [std::sync::atomic::AtomicUsize; 2],
    /// how many helpers are lent
    lent: std::sync::atomic::AtomicUsize,
    to_spare: std::sync::OnceLock<usize>,
    stack: antt_terms::StackBudget,
    places: Option<Arc<dyn Places>>,
}

/// When this is dropped the jobs that wait are dropped, and the threads end.
pub(super) struct Employed(pub Arc<Workers>);

impl Employed {
    pub(super) fn at(places: Option<Arc<dyn Places>>, stack: antt_terms::StackBudget) -> Employed {
        let most = (places.as_ref()).map_or(1, |it| it.jobs().min(MOST_UNDER_WAY / 2));
        Employed::new(most, stack, places)
    }

    pub(super) fn new(
        most: usize,
        stack: antt_terms::StackBudget,
        places: Option<Arc<dyn Places>>,
    ) -> Employed {
        let queue = Queue {
            most,
            ..Queue::default()
        };
        Employed(Arc::new(Workers {
            queue: queue.into(),
            more: Condvar::new(),
            modules_wait: 0.into(),
            left: Default::default(),
            lent: 0.into(),
            to_spare: Default::default(),
            stack,
            places,
        }))
    }
}

impl Drop for Employed {
    fn drop(&mut self) {
        let mut queue = self.0.queue();
        queue.has_ended = true;
        let (waiting, threads) = (
            std::mem::take(&mut queue.waiting),
            std::mem::take(&mut queue.threads),
        );
        drop((queue, waiting));
        self.0.more.notify_all();
        // (Joined, since a handle that is dropped detaches its thread.)
        threads.into_iter().for_each(|thread| _ = thread.join());
    }
}

impl Workers {
    fn queue(&self) -> std::sync::MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// How many may fetch at a time: all but one, as far as there was room for them when this was first asked.
    pub(super) fn to_spare(&self) -> usize {
        let room = |n: &usize| (self.places.as_ref()).is_none_or(|it| it.have_room_beside(*n));
        let count = || (1..self.queue().most).rev().find(room).unwrap_or(0);
        *self.to_spare.get_or_init(count)
    }

    /// [`Places::room_for`]
    pub(super) fn room_for(&self, most: usize) -> usize {
        (self.places.as_ref()).map_or(most, |it| it.room_for(most))
    }

    pub(super) fn have_room_to_fetch(&self) -> bool {
        (self.places.as_ref()).is_none_or(|it| it.have_room_to_fetch())
    }

    /// [`Places::draws`]
    pub(super) fn draws(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.draws().is_some())
    }

    pub(super) fn a_module_waits(&self) -> bool {
        self.modules_wait.load(SeqCst) > 0
    }

    /// Whether a chain of that weight will end after what is left, were that shared among `jobs`.
    pub(super) fn all_wait_for(&self, chain: usize, jobs: usize) -> bool {
        chain.saturating_mul(jobs) >= self.left[0].load(SeqCst)
    }

    pub(super) fn is_among_the_heaviest(&self, chain: usize) -> bool {
        chain + chain / 32 >= self.left[1].load(SeqCst)
    }

    pub(super) fn lend_one_of(&self, most: usize) -> bool {
        let more = |n| (n < most).then_some(n + 1);
        self.lent.try_update(SeqCst, SeqCst, more).is_ok()
    }

    pub(super) fn one_is_back(&self) {
        self.lent.fetch_sub(1, SeqCst);
    }

    /// Puts `work` in the queue. It comes back if there is no thread to do it.
    pub(super) fn run(self: &Arc<Self>, of: Of, work: Work) -> Result<(), Work> {
        let to_spare = if of == Of::AFetch { self.to_spare() } else { 0 };
        let mut queue = self.queue();
        let threads = queue.threads.len();
        let room = |it: &Arc<dyn Places>| threads == 0 || it.have_room_beside(threads);
        let room = || match of {
            Of::Bodies(_) => true,
            Of::AFetch => threads < to_spare,
            _ => self.places.as_ref().is_none_or(room),
        };
        if !queue.has_ended && queue.idle <= queue.waiting.len() && threads < queue.most && room() {
            let (all, like) = (Arc::clone(self), self.stack);
            let bytes = Some(like).filter(|it| it.is_limited());
            let bytes = bytes.map_or(antt_terms::STACK_BYTES, |it| it.bytes());
            let thread = std::thread::Builder::new().name("antt-walk".into());
            let begun = thread.stack_size(bytes).spawn(move || {
                let stack = match like.is_limited() {
                    true => antt_terms::StackBudget::at_thread_entry(bytes),
                    false => like,
                };
                while let Some(work) = all.next() {
                    work(stack);
                }
            });
            match begun {
                Ok(thread) => queue.threads.push(thread),
                Err(why) => {
                    crate::report::say(format_args!(
                        "antt: the system started only {threads} of {} threads ({why}), so the check goes on with fewer",
                        queue.most
                    ));
                    queue.most = threads;
                }
            }
        }
        if queue.has_ended || queue.threads.is_empty() {
            return Err(work);
        }
        (self.modules_wait).fetch_add(usize::from(of.is_a_modules()), SeqCst);
        match of {
            Of::AReadingOrAFile | Of::AFetch | Of::Bodies(true) => {
                queue.waiting.push_front((of, work))
            }
            Of::AWalk(chain) => {
                let lighter = |it: &(Of, Work)| matches!(it.0, Of::AWalk(its) if its < chain);
                let at = queue.waiting.iter().position(lighter);
                let at = at.unwrap_or(queue.waiting.len());
                queue.waiting.insert(at, (of, work));
            }
            Of::Bodies(false) => queue.waiting.push_back((of, work)),
        }
        self.more.notify_one();
        Ok(())
    }

    fn next(&self) -> Option<Work> {
        let mut queue = self.queue();
        queue.idle += 1;
        let none = |it: &mut Queue| it.waiting.is_empty() && !it.has_ended;
        let mut queue = (self.more.wait_while(queue, none)).unwrap_or_else(PoisonError::into_inner);
        queue.idle -= 1;
        let (of, work) = queue.waiting.pop_front()?;
        (self.modules_wait).fetch_sub(usize::from(of.is_a_modules()), SeqCst);
        Some(work)
    }
}

#[cfg(test)]
thread_local! {
    /// how many walks the checks on this thread gave the pool, and beside how many other jobs at most
    pub(crate) static GIVEN: std::cell::Cell<[usize; 2]> = const { std::cell::Cell::new([0; 2]) };
}

/// The modules' jobs: to read, walk and write.
pub(super) struct Pool {
    ends: std::sync::mpsc::Sender<(usize, std::thread::Result<Ended>)>,
    ended: std::sync::mpsc::Receiver<(usize, std::thread::Result<Ended>)>,
    /// how many jobs have been given whose ends have not been taken
    under_way: usize,
    stack: antt_terms::StackBudget,
    pub rack: Option<Arc<Rack>>,
    places: Option<Arc<dyn Places>>,
    plugins: crate::plugin::Plugins,
    /// `Some`: the jobs are done on this thread, when it waits for one, in an order that the number draws
    draws: Option<u64>,
    put_off: Vec<Work>,
    workers: Employed,
}

impl Pool {
    pub(super) fn new(workers: Employed, plugins: crate::plugin::Plugins) -> Pool {
        let (ends, ended) = std::sync::mpsc::channel();
        let (stack, places) = (workers.0.stack, workers.0.places.clone());
        Pool {
            workers,
            draws: places.as_ref().and_then(|it| it.draws()),
            places,
            ends,
            ended,
            under_way: 0,
            stack,
            rack: None,
            plugins,
            put_off: Vec::new(),
        }
    }

    pub(super) fn draws(&self) -> bool {
        self.draws.is_some()
    }

    pub(super) fn has_room_for_two(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.have_room_beside(1))
    }

    /// Whether another module may begin. Some more are given out than there are threads, so that none waits for the next.
    pub(super) fn has_room(&self) -> bool {
        let (jobs, busy) = (self.workers.0.queue().most.max(1), self.under_way);
        let memory = |it: &Arc<dyn Places>| it.have_room_beside(busy.min(jobs));
        busy == 0 || (busy < jobs + jobs / 2 && self.places.as_ref().is_none_or(memory))
    }

    pub(super) fn has_left(&self, left: [usize; 2]) {
        (self.workers.0.left.iter().zip(left)).for_each(|(it, now)| it.store(now, SeqCst));
    }

    pub(super) fn is_full(&self) -> bool {
        self.under_way >= MOST_UNDER_WAY
    }

    pub(super) fn has_threads(&self) -> bool {
        self.draws.is_none()
    }

    pub(super) fn workers(&self) -> Arc<Workers> {
        Arc::clone(&self.workers.0)
    }

    pub(super) fn under_way(&self) -> usize {
        self.under_way
    }

    /// A job that has ended, with its module; if `wait`, the next that does.  `has_waited`: and has done nothing since, so that in a drawn order
    /// a second job can end before the first is closed.
    pub(super) fn ended(&mut self, wait: bool, has_waited: bool) -> Option<(usize, Ended)> {
        if let Some(seed) = &mut self.draws {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let one_ends = wait || (has_waited && *seed >> 63 == 1);
            let waiting = Some(self.put_off.len()).filter(|n| one_ends && *n > 0)?;
            let at = (*seed >> 33) as usize % waiting;
            self.put_off.swap_remove(at)(self.stack);
        }
        let (k, ended) = match wait {
            true => self.ended.recv().ok()?,
            false => self.ended.try_recv().ok()?,
        };
        self.under_way -= 1;
        Some((k, ended_so(ended)))
    }

    fn run(&mut self, k: usize, of: Of, job: Job) {
        self.under_way += 1;
        let (ends, plugins) = (self.ends.clone(), self.plugins.clone());
        let work: Work = Box::new(move |stack| {
            let job = std::panic::AssertUnwindSafe(|| job(stack, plugins));
            _ = ends.send((k, std::panic::catch_unwind(job)));
        });
        let left = match self.draws {
            Some(_) => Err(work),
            None => self.workers.0.run(of, work),
        };
        // (also where the system gives no thread)
        if let Err(work) = left {
            self.draws.get_or_insert(0);
            self.put_off.push(work);
        }
    }

    pub(super) fn walk(&mut self, (k, chain): (usize, usize), mut it: ToMake) {
        it.admit.ahead.chain = chain;
        #[cfg(test)]
        GIVEN.set([GIVEN.get()[0] + 1, GIVEN.get()[1].max(self.under_way)]);
        let walk = move |stack, plugins| {
            let (limits, recording) = (it.admit.globals.limits(), it.begun.recording);
            it.admit.globals.set_limits(limits.with_stack(stack));
            let (walked, mut back) = make(it, plugins, stack);
            let (globals, table, scope) = &mut back.tables;
            table.ends_its_walk(globals, scope);
            if recording {
                back.row_index.catch_up(table, globals);
            }
            Ended::Walk(Box::new(walked), Box::new(back.tables))
        };
        self.run(k, Of::AWalk(chain), Box::new(walk));
    }

    /// `at`: where the file is put, if nothing else is to be asked first, and a file that it replaces elsewhere.
    pub(super) fn write(
        &mut self,
        mut closing: Box<Closing>,
        it: ToWrite,
        at: Option<(std::path::PathBuf, Option<std::path::PathBuf>)>,
    ) {
        let k = closing.turn.k;
        let job = move |stack, _| {
            let (mut globals, table, scope) = closing.its.take().expect("it was walked apart");
            globals.set_limits(globals.limits().with_stack(stack));
            let written = write(&closing, it, (&globals, &table, &scope));
            if let (Ok(written), Some((at, replaced))) = (&written, at) {
                _ = replaced.map(std::fs::remove_file);
                let dir = at.parent().map_or(Ok(()), std::fs::create_dir_all);
                let put = |()| crate::atomic_write::write_atomic(&at, &written.bytes);
                closing.put = Some(dir.and_then(put));
            }
            closing.its = Some((globals, table, scope));
            Ended::Written((closing, written))
        };
        self.run(k, Of::AReadingOrAFile, Box::new(job));
    }

    pub(super) fn read(&mut self, (k, moved): (usize, u64), mut it: ToRead) {
        let read = move |stack, plugins: crate::plugin::Plugins| {
            let How::Read {
                header,
                begins,
                heads,
                mentioned,
                mod_lines,
                homes,
                asked,
                ..
            } = it.given
            else {
                unreachable!("a text is read")
            };
            let given = Given {
                module: &it.text.name,
                keeps_its_imports: it.text.keeps_its_imports(),
                header: &header,
                begins: &begins,
                heads,
                mentioned,
                mod_lines,
                available: it.available,
                homes,
                prim_exports: &it.prim_exports,
            };
            let text = (&*it.text.src, it.file);
            let began = (moved, it.scope.len() as u32);
            let parsed = parse_module(text.0, token::Guests::new(&plugins, stack));
            let read = (parsed.as_ref().ok()).map(|parsed| {
                let (text, asked) = ((text.0, text.1, parsed), (asked, plugins));
                read_as_asked(text, &given, &mut it.scope, asked, stack, &it.fault)
            });
            Ended::Reading(Box::new(Reading {
                began,
                read,
                parsed,
            }))
        };
        self.run(k, Of::AReadingOrAFile, Box::new(read));
    }
}

fn ended_so(ended: std::thread::Result<Ended>) -> Ended {
    ended.unwrap_or_else(|unwound| Ended::Unwound(Some(unwound).filter(|it| !it.is::<Lost>())))
}

impl Drop for Pool {
    fn drop(&mut self) {
        drop(self.rack.as_deref().map(WhileItIsHeld));
    }
}

pub(super) fn make(
    it: ToMake,
    plugins: crate::plugin::Plugins,
    stack: antt_terms::StackBudget,
) -> (Walked, GivenBack) {
    let ToMake {
        mut admit,
        mut scope,
        text,
        parsed,
        how,
        available,
        prim_exports,
        mut read_ahead,
        printed_here,
        places,
        workers,
        begun,
        opens_its_pack,
        saves_in,
    } = it;
    if let Some((opts, library, saved)) = opens_its_pack
        && let Some(cache) = &opts.cache
    {
        let (mut pack, why) = pack_for(&opts, cache, &text.name, &library);
        pack.saved = Some(saved);
        if let Some(why) = why {
            admit.cache_note(format_args!("no usable records ({why})"));
        }
        admit.pack = Some(pack);
    }
    let (scope_globals, prim_exports, file) = (&mut scope, &prim_exports, admit.file);
    let rows_before = admit.table.mark();
    admit.ahead.begins(places, workers);
    // (`asked`: what the scope check asked of other modules' tables; for a module that a plug-in builds, what the plug-in asked, and
    // the scope checks of its `use` lines and of the terms that antt read for it)
    // (the dotted names that the check reads as paths, each once)
    let (mut really_read, mut all_ahead) = (Vec::<crate::scope::PathRead>::new(), true);
    // (the host's handles for the places of what it builds: [`ModuleReport::handles`])
    let mut handles: Vec<crate::span::Handle> = Vec::new();
    let (waits_on, mut printed);
    let (mut for_the_editor, mut last_listed) = (None, None);
    let (stopped, exports, asked): (Option<ElabError>, _, _) = match how {
        How::Filled(header) => {
            let filled = entry::fill(
                admit,
                scope_globals,
                &text,
                &available,
                header,
                prim_exports,
                plugins,
                stack,
                printed_here,
            );
            admit = filled.admit;
            handles = filled.handles;
            (waits_on, printed) = (filled.waits_on, filled.printed);
            admit.nothing_kept();
            (filled.stopped, filled.exports, filled.asked)
        }
        How::Read {
            header,
            begins,
            unused,
            heads,
            mentioned,
            mod_lines,
            homes,
            asked,
        } => {
            let (mtoks, mcst) = (*parsed).as_ref().expect("it has parsed");
            let it = Given {
                module: &text.name,
                keeps_its_imports: text.keeps_its_imports(),
                header: &header,
                begins: &begins,
                heads,
                mentioned,
                mod_lines,
                available: Arc::clone(&available),
                homes,
                prim_exports,
            };
            let scoper = Scoper::new(&text.src, mtoks, mcst, file, scope_globals, stack);
            let mut scoper = with_what_was_asked(scoper, &it, asked, plugins);
            let stopped = scoper.file(&mcst.file, &mut admit).err().map(Into::into);
            (waits_on, printed) = (scoper.waits_on().map(str::to_string), None);
            admit.nothing_kept();
            report_loose_scope_errors(&mut scoper, &mut admit);
            // (before what the check asked of the tables is taken: the warnings are held to what they asked)
            admit.header_warnings = scoper.header_warnings();
            // ([`Admit::brought`] is not called for a text that is all header)
            admit.covered = scoper.covered_for_good();
            let asked = scoper.asked();
            let (walked, asked_for) = (scoper.walked(), scoper.sought());
            really_read = each_once(scoper.paths());
            if !scoper.missed().is_empty() || admit.table.a_row_was_missed() {
                admit.not_entered = Some((begun.k, a_row_was_missed()));
                read_ahead = None;
            }
            if let Some(read) = read_ahead.as_ref().filter(|read| read.cut_short.is_none()) {
                let of = (&*text.name, scoper.refused_a_line());
                all_ahead = every_path_was_read_ahead(of, &mut really_read, &read.paths);
            }
            // (Where something was refused, a look-up for the words of the refusal may have marked a leaf. A false warning matters where
            // the text is accepted.)
            if stopped.is_none() && admit.decls.iter().all(|d| d.errors.is_empty()) {
                no_unused_leaf_was_used(&text.name, &text.src, &unused, &scoper.used_leaves());
            }
            // (The reading ahead met a limit that the check did not. So nothing was fetched for the text's paths, and it is not known which lines are unused, on which
            // the module's number depends. The module is told of the limit. So too where its readings did not settle.)
            let limit = (read_ahead.as_ref()).and_then(|read| read.cut_short.clone().flatten());
            let felt = (limit.as_ref()).map(|it| it.limit.unwrap_or(Limit::Stack));
            admit.limit_felt = admit.limit_felt.or(felt);
            let stopped = stopped.or(limit);
            // (where the real check stopped, or left text for what hangs on a type, it has not read all that the other has)
            let read_all = stopped.is_none() && !scoper.may_have_read_less();
            let none_refused = || admit.decls.iter().all(|d| d.errors.is_empty());
            let whole = |read: &&ByNamesAlone| read.whole && (!read.passed_over || none_refused());
            if let Some(read) = (read_ahead.as_ref()).filter(|_| read_all).filter(whole) {
                #[cfg(test)]
                COMPARED.with_borrow_mut(|log| log.push(text.name.clone()));
                let by_names_alone = (&read.led_into, &read.asked_for);
                let really = (&by_name(walked.clone()), &asked_for);
                debug_assert_eq!(
                    by_names_alone, really,
                    "internal error: module `{}`: a scope check that elaborates nothing (left) and the real one (right) disagree on the modules that the text's names lead into, or on those that they ask for; this is a bug in antt, not in the file being checked: please report this",
                    text.name
                );
            }
            admit.led_into(walked);
            admit.asked_outside.extend(scoper.asked_outside());
            // (after the module's own table is made, so that a look which that should come to take is not lost)
            let exports = scoper.module_exports(text.name.clone());
            admit.table.table_made(&exports);
            admit.looked_at.absorb(scoper.looked_at());
            last_listed = scoper.last_listed.take();
            for_the_editor = admit.note_types.then(|| {
                Box::new(ForTheEditor {
                    filled: std::mem::take(&mut admit.filled),
                    globs: scoper.globs_read(),
                    names_of_the_header: scoper.names_of_the_header(),
                    resolutions: scoper.finish(),
                    ..Default::default()
                })
            });
            (stopped, exports, asked)
        }
    };
    // Whether the reading ahead, by which the module's edges stand, took other names for paths than the check has.
    let not_read_alike = match read_ahead.as_ref().filter(|read| read.cut_short.is_none()) {
        Some(read) => !all_ahead || read.paths.len() != really_read.len(),
        None => !really_read.is_empty(),
    };
    let passed_on = admit.items_passed_on(&exports, Some(&mut *scope_globals));
    let stopped = stopped.or_else(|| admit.asked_in_vain(&asked));
    // the tactics that its plug-in gives the module are its exports too: rows with no text, at places past the text's end
    let (mut stopped, mut exports) = (stopped, exports);
    let given = (text.plugin.iter()).flat_map(|s| s.tactics.iter().map(move |t| (s, t)));
    for (n, (supplied, t)) in given.enumerate().filter(|_| stopped.is_none()) {
        #[expect(
            clippy::disallowed_methods,
            reason = "the module's own table, in the making"
        )]
        let taken = !exports.named(&t.name).is_empty();
        if taken {
            let finding = crate::matter::scope::Finding::PluginGivesATacticOfATakenName {
                name: Box::new(admit.declared_as(&t.name)),
                plugin: found::as_it_calls_itself(supplied.by.as_deref().unwrap_or_default()),
            };
            stopped = Some(ElabError::of(Span::at(0), finding));
            break;
        }
        let table = &mut admit.table;
        let global = enter_given_tactic(&text, n, supplied, t, file, table, scope_globals);
        #[expect(
            clippy::disallowed_fields,
            reason = "the module's own table, in the making"
        )]
        exports.names.insert(crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: t.name.clone(),
            global,
            fixity: None,
            public: true,
            unfold: true,
        });
    }
    admit.settle_depends_on_holes(0, Some(rows_before));
    admit.groups.retain(|items| items.len() > 1);
    admit.decls.sort_by_key(|d| d.span.start);
    let mut asked = asked;
    // (what follows goes by names, so a load that is under way is waited for)
    admit.enter(Vec::new(), None);
    if admit.table.a_row_was_missed() {
        (admit.not_entered).get_or_insert((begun.k, a_row_was_missed()));
    }
    let all_came = admit.not_entered.is_none() && admit.table.asked_of_the_unopened.get().is_none();
    let its = (&*text.name, &begun);
    let read = all_came.then(|| what_it_read(&mut admit, &scope, its, &passed_on, &mut asked));
    #[cfg(test)]
    {
        let spoiled = (admit.cx()).faulted(FaultAt::PackNotReadBack, &text.name);
        (admit.pack.iter_mut()).for_each(|pf| pf.spoiled = spoiled);
    }
    let sound = !a_check_failed(&admit.caught);
    let pack = (admit.pack).take_if(|_| sound && all_came && saves_in.is_some());
    let pack_lost = pack.and_then(|pf| save_pack(&text.name, pf, saves_in.as_ref()));
    #[cfg(test)]
    let file_not_read_back = (admit.cx()).faulted(FaultAt::FileNotReadBack, &text.name);
    #[cfg(not(test))]
    let file_not_read_back = false;
    let back = GivenBack {
        tables: (admit.globals, admit.table, scope),
        rests_on: admit.rests_on,
        row_index: admit.row_index,
        loader: admit.loader,
    };
    let walked = Walked {
        admit: Left {
            decls: admit.decls,
            group_reads: admit.group_reads,
            walked: admit.walked,
            asked_outside: admit.asked_outside,
            header_warnings: admit.header_warnings,
            tactic_calls: admit.tactic_calls,
            covered: admit.covered,
            reads_missing: admit.reads_missing,
            skipped_on_reads_unknown: admit.skipped_on_reads_unknown,
            groups: admit.groups,
            lists: admit.lists,
            limit_felt: admit.limit_felt,
            felt_as_stated: admit.felt_as_stated,
            caught: admit.caught,
            pack: admit.pack,
            info: admit.info,
            for_the_editor,
            last_listed,
            sealed_as: admit.sealed_as,
            not_entered: admit.not_entered,
            opened_late: admit.opened_late,
            came_upon: admit.came_upon,
        },
        parsed,
        stopped,
        waits_on,
        exports,
        asked,
        really_read,
        handles,
        printed: printed.take(),
        not_read_alike,
        read_ahead,
        read,
        pack_lost,
        file_not_read_back,
    };
    (walked, back)
}

/// Where a module's own rows and items begin, for [`what_it_read`].
pub(super) struct Begun {
    pub k: usize,
    pub rows_from: crate::elab::RowMark,
    pub items_from: usize,
    pub first_of_its_own: [u32; 3],
    /// [`CheckOptions::allow_holes`]
    pub allow_holes: bool,
    pub recording: bool,
    pub natives: antt_terms::native::NativeSet,
}

/// What a module's checked file says of it, as far as that goes by the module and the tables alone.
pub(super) struct ItRead {
    pub own_rows: Vec<GlobalId>,
    pub written: std::collections::BTreeMap<String, Option<antt_text::show::Spelling>>,
    pub printed: std::collections::BTreeSet<String>,
    pub own_items: crate::artifact::Own,
    pub own_refs: Vec<antt_terms::globals::ItemRef>,
    pub rests_on: Vec<RestedOn>,
    pub axioms_under: Map<antt_terms::globals::ItemRef, Vec<antt_terms::syntax::DefId>>,
    pub items_resting: Vec<(Arc<str>, antt_text::hash::Digest)>,
    pub module_reads: Option<Vec<crate::records::Read>>,
    pub stands: Vec<Vec<usize>>,
    pub owners: Vec<Option<usize>>,
    pub unowned: bool,
}

fn what_it_read(
    admit: &mut Elaborating,
    scope_globals: &GlobalTable,
    (name, it): (&str, &Begun),
    (passed_on, left_waiting, sorts): &super::admit::PassedOn,
    asked: &mut std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
) -> ItRead {
    let (k, file, recording) = (it.k, admit.file, it.recording);
    let others: crate::hash::Set<FileId> = (admit
        .opened_late
        .tables
        .iter()
        .map(|(j, _)| FileId(*j as u32 + 1)))
    .collect();
    if recording {
        admit.row_index.catch_up(&admit.table, &admit.globals);
    }
    let (table, globals) = (&admit.table, &admit.globals);
    // (the rows of what was opened on the way are not this module's)
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: the module's own rows, for its checked file"
    )]
    let own_rows: Vec<GlobalId> = (table.entered_since(it.rows_from).iter().copied())
        .filter(|g| !others.contains(&table.whether_it_waits_or_not(*g).site.file))
        .collect();
    // Where a report rests on how an item is written to whose own module no path leads from here, it rests on what the tables of the modules on
    // the way say of the item's name: that goes with what the scope check asked. It goes by the groups' reads, so a
    // file says the same whether its groups were elaborated or taken from their records.
    // So too on the fixity of an operator that a print supposes a line to bring. The built-in modules go by the build.
    let reads = admit.group_reads.iter().flat_map(|gr| &*gr.reads);
    // (many groups share a read: it adds nothing again unless `asked` has grown since)
    let mut met: crate::hash::TextMap<&str, usize> = Default::default();
    for r in reads.filter(|r| r.kind == crate::records::ReadKind::HeaderBrings) {
        if met.insert(&r.name, asked.len()) == Some(asked.len()) {
            continue;
        }
        let (of, words) = OfTheHeader::asked_by(&r.name);
        let whole = words.split_once(' ');
        let Some((module, spelling)) = whole.and_then(|(whole, _)| whole.rsplit_once('.')) else {
            continue;
        };
        if of == OfTheHeader::AFixity && antt_text::show::first_name(module) != PRIM_MODULE_NAME {
            #[expect(clippy::disallowed_fields, reason = "the cache's own code")]
            let block_in = table.around.as_ref().map_or(0, |it| it.block_in(module));
            let view = &mut asked.entry(module.into()).or_default()[0];
            view.spellings.insert(spelling.into());
            view.block_in = block_in;
        }
        // (and on what each module that the file asked says of the name of an item that a print supposes a line to bring: any of them may pass it on, by a `pub` row)
        if of == OfTheHeader::PassedOn {
            (asked.values_mut()).for_each(|views| _ = views[0].spellings.insert(spelling.into()));
        }
    }
    // And on the answer itself, which hangs on more than those tables: the file keeps it, and is held to it ([`crate::artifact::Header::written`]).
    let mut written: std::collections::BTreeMap<String, Option<antt_text::show::Spelling>> =
        Default::default();
    #[expect(
        clippy::disallowed_fields,
        reason = "the cache's own code: it makes the reads of what the display's answers rest on"
    )]
    if let Some(around) = &table.around {
        let mut met = Set::new();
        for r in (admit.group_reads.iter().flat_map(|gr| &*gr.reads))
            .filter(|r| r.kind == crate::records::ReadKind::Brought && met.insert(*r))
            .filter(|r| crate::incr::asked_what_lies_out_of_reach(r, &table.home))
        {
            for (module, all, spelling) in around.rests_on(&r.name) {
                let block_in = around.block_in(&module);
                let view = &mut asked.entry(module).or_default()[usize::from(all)];
                view.spellings.insert(spelling);
                view.block_in = block_in;
            }
            written.insert(r.name.to_string(), around.way_to(&r.name));
        }
        // (A refusal's words are not always in the reads. Nothing but this line holds them to modules that this one does not reach.)
        if (admit.decls.iter()).any(|d| d.status == Status::Rejected) {
            written.extend(around.told_by_files(table.asked_around.take()));
        }
    }
    // (a note or a goal that the file keeps has those names as the mounts write them)
    if (admit.decls.iter())
        .any(|d| !(d.noted.is_empty() && d.goals.is_empty() && d.obligations.is_empty()))
    {
        for (name, way) in &written {
            let whole = way.as_ref().map_or(name.into(), |way| way.text(name));
            let applying = match way {
                Some(antt_text::show::Spelling::OutOfReach(ways)) => &ways[..],
                _ => &[],
            };
            for whole in applying.iter().map(|it| &*it.module).chain([&*whole]) {
                (admit.asked_outside).extend(tree::asked_to_write(&table.home.mounts, whole));
            }
        }
    }
    let begins = (admit.group_reads.iter().flat_map(|gr| &*gr.reads))
        .filter(|r| r.kind == crate::records::ReadKind::BeginsAPath)
        .map(|r| AskedOutside::Begins(r.name.to_string(), r.hash == crate::records::NAME_TAKEN));
    admit.asked_outside.extend(begins);
    // the own names of the items of which the display asked how the header lets them be written: behind a qualifier an item is written by its
    // own name or not at all, and a name that a line of the header brings is asked of its table by the scope check ([`Admit::brought`])
    let printed: std::collections::BTreeSet<&str> = (admit.group_reads.iter())
        .flat_map(|gr| &*gr.reads)
        .filter(|r| r.kind == crate::records::ReadKind::Brought)
        .filter_map(|r| r.name.rsplit('.').find(|it| !it.is_empty()))
        .collect();
    let printed: std::collections::BTreeSet<String> =
        printed.into_iter().map(str::to_string).collect();
    if !printed.is_empty() {
        admit.looked_at.something_is_printed();
    }
    // the module's reads of OTHER modules' items, for its artifact (format 12): every
    // top-level group left its sealed reads in group_reads, reused or elaborated, and its scope check left what it
    // looked at in looked_at — complete
    // exactly when this session records at all and no group's reads are missing (`reads_missing`, or
    // `limit_felt` for one too deep for its key's walk: such a module is written no artifact below)
    // (nothing that entered earlier as this module's still stands)
    let own_items = DepGraph::own_items((table, it.items_from), k, globals);
    // (where nothing of another module enters while a module is elaborated)
    assert!(
        admit.loader.is_some()
            || table.is_in_parts()
            || own_items.same_items(
                &crate::artifact::Own::from_up(globals, it.first_of_its_own),
                globals
            ),
        "the kernel items that are listed as {name}'s are not those that came in since its elaboration began"
    );
    let own_refs: Vec<antt_terms::globals::ItemRef> = own_items.refs(globals).collect();
    let rests_on = admit
        .rests_on
        .of_a_module((globals, table), &own_refs, passed_on);
    // `of_mentions` holds that list in the module's file: a read of each item of another module that one of its items mentions, or that it passes on. (The
    // build's own items move only with the build.) `items_resting` is what the modules above read of its own items.
    let axioms_under: Map<_, Vec<_>> = (own_refs.iter())
        .filter(|_| recording && !rests_on.is_empty())
        .map(|&it| (it, admit.rests_on.axioms_under((globals, table), it)))
        .collect();
    let (of_mentions, items_resting) = match recording {
        false => Default::default(),
        true => {
            use antt_terms::globals::ItemRef;
            // (A sort can leave its `mutual` block. So each is shown under its own name, and one that is passed on is read under it.)
            #[expect(clippy::disallowed_methods, reason = "names, which go with the item")]
            let sorts_of = |it| match it {
                ItemRef::Data(x) => globals.data(x).map_or(&[][..], |it| &it.sorts),
                _ => &[],
            };
            let name = |it, sort: usize| match sorts_of(it).get(sort) {
                Some(sort) => sort.name.clone(),
                None => crate::artifact::item_name(globals, it).into(),
            };
            #[expect(
                clippy::disallowed_methods,
                reason = "the cache's own code: it makes the reads that hold the file's list of axioms"
            )]
            let mentioned: std::collections::BTreeSet<(ItemRef, usize)> = (own_refs.iter())
                .flat_map(|&it| globals.mentions_of(it).iter().map(|it| (*it, 0)))
                .chain(passed_on.iter().copied().zip(sorts.iter().copied()))
                .collect();
            let mut as_read = admit.rests_on.all_as_read((globals, table));
            let of_mentions: Vec<crate::records::Read> = (mentioned.into_iter())
                .filter(|&(it, _)| match DepGraph::owner_of((table, globals), it) {
                    Whose::Module(j) => j != k,
                    Whose::TheBuilds => false,
                    Whose::Nobodys => true,
                })
                .map(|(it, sort)| crate::records::Read {
                    kind: crate::records::ReadKind::RestsOn,
                    name: name(it, sort),
                    hash: as_read(it),
                })
                .chain(left_waiting.iter().map(|name| crate::records::Read {
                    kind: crate::records::ReadKind::RestsOn,
                    name: name.clone(),
                    hash: crate::records::NAME_FREE,
                }))
                .collect();
            let items_resting: Vec<_> = (own_refs.iter())
                .map(|&it| (it, as_read(it)))
                .filter(|(_, hash)| *hash != crate::records::NAME_FREE)
                .flat_map(|(it, hash)| {
                    (0..sorts_of(it).len().max(1)).map(move |sort| (name(it, sort), hash))
                })
                .collect();
            (of_mentions, items_resting)
        }
    };
    let module_reads = recording.then(|| {
            // this module's OWN items by stable name (for a read OF an item a name prefix would not do: a
            // module `M` may import a module `M.Sub`), constructors as "<first sort> <constructor>"
            let mut own: Vec<Arc<str>> = Vec::new();
            for (_, d) in own_items.defs(globals) {
                own.push(Arc::clone(&d.name));
            }
            for d in own_items.datas(globals) {
                for s in &d.sorts {
                    own.push(Arc::clone(&s.name));
                }
                for c in &d.cons {
                    own.push(format!("{} {}", d.sorts[0].name, c.name).into());
                }
            }
            for r in own_items.records(globals) {
                own.push(Arc::clone(&r.name));
            }
            // (and its own sets, and its own declarations that were not admitted, none of which the kernel holds: a read of one, judged
            // before the module is loaded, would find no row, and the file would never be held by its reads)
            #[expect(clippy::disallowed_methods, reason = "the cache's own code: the module's own names, by which its reads of itself are left out")]
            for &g in &own_rows {
                if matches!(
                    table.get(g).kernel,
                    KernelRef::Set | KernelRef::Unadmitted
                ) {
                    own.push(table.stable_name(globals, g));
                }
            }
            let own = crate::incr::Few::of(own.iter().map(|it| &**it));
            // Nor does it say anything of another module whether an exact name under this module's prefix was free or
            // taken (of the names of `M.Sub`, `M` asks only for those of kept clauses): that goes by how far `M`'s elaboration had
            // come. Judged before `M` is loaded it is free, so a file that found it taken would never be held.
            let own_prefix = format!("{name}.");
            // Nor what this module's own header brings: that goes by its text, and by what is asked of the tables below.
            #[expect(clippy::disallowed_methods, reason = "the cache's own code: what was withdrawn is no other module's")]
            let elsewhere = |r: &crate::records::Read| {
                !(own.contains(&r.name)
                    || r.kind == crate::records::ReadKind::Brought
                    || r.kind == crate::records::ReadKind::HeaderBrings
                    || r.kind == crate::records::ReadKind::Instances
                    || r.kind == crate::records::ReadKind::BeginsAPath
                    || r.kind == crate::records::ReadKind::Entails
                    || (r.kind == crate::records::ReadKind::NameTaken
                        && r.name.starts_with(&own_prefix)
                        && (antt_text::names::Made::Clauses.above(&r.name))
                            .is_none_or(|of| own.contains(of) || globals.lookup(of).is_none())))
            };
            // Each row of another module that the scope check, or a plug-in, looked at is a read, whether or not a group's tree holds it:
            // `use M.{R.f}` holds while `R` has the field, used or not. The build's own rows are left out, as from a group's reads.
            #[expect(clippy::disallowed_methods, reason = "the cache's own code: it makes the reads of what the scope check looked at")]
            let of_looks: Vec<crate::records::Read> = (admit.looked_at.rows().into_iter())
                .filter(|&g| ![file, PRIM_FILE, DERIVE_LIB_FILE].contains(&scope_globals.get(g).site.file))
                .map(|g| crate::records::Read {
                    kind: crate::records::ReadKind::Scope,
                    name: table.stable_name(globals, g),
                    hash: table.rhash(globals, g),
                })
                .collect();
            // Nor is what the header's end asked of the SESSION: whether a qualifier is spelled as a module that this one reaches is
            // named. Such a qualifier is passed over, and what would be written behind it is printed whole, which leaves no
            // question of the display's about it. (It counts only where something of another module is printed.)
            let of_the_qualifiers: Vec<crate::records::Read> =
                (admit.qualifiers_like_modules.iter())
                    .filter(|_| !printed.is_empty())
                    .map(|(first, named)| crate::records::Read {
                        kind: crate::records::ReadKind::ModuleNamed,
                        name: first.as_str().into(),
                        hash: match named {
                            true => crate::records::NAME_TAKEN,
                            false => crate::records::NAME_FREE,
                        },
                    })
                    .collect();
            // (A file that states a refusal lists the reads of its admitted groups alone. The file holds no refusal by reads.)
            let refuses = (admit.decls.iter()).any(|d| {
                !is_filed(d, it.allow_holes) && !crate::incr::reuse::is_plainly_skipped(d)
            });
            let listed = (admit.group_reads.iter()).filter(|gr| gr.admitted || !refuses);
            let entailed = crate::incr::one_by_one(listed.clone().flat_map(|gr| &*gr.reads), table, globals);
            let lists = (listed.map(|gr| &*gr.reads).chain([&entailed[..]]))
                .chain((of_looks.chunks(1)).chain(of_the_qualifiers.chunks(1)).chain(of_mentions.chunks(1)));
            // (`seen` drops most repeats by the name's address; the rest go after the sort. Reads of one name and kind stand by the list that has them first, then by hash.)
            let mut seen: Map<_, &antt_text::hash::Digest> = Map::default();
            let mut all: Vec<(usize, &crate::records::Read)> = Vec::new();
            for (list, reads) in lists.enumerate() {
                for r in reads {
                    let before = seen.insert((r.name.as_ptr(), r.name.len(), r.kind), &r.hash);
                    if before != Some(&r.hash) && elsewhere(r) {
                        all.push((list, r));
                    }
                }
            }
            all.sort_unstable_by(|(i, a), (j, b)| {
                (&*a.name, a.kind.word(), i, &a.hash.0).cmp(&(&*b.name, b.kind.word(), j, &b.hash.0))
            });
            let mut out: Vec<crate::records::Read> = Vec::with_capacity(all.len());
            for (_, r) in all {
                let alike = |it: &&crate::records::Read| it.kind == r.kind && it.name == r.name;
                if !out.iter().rev().take_while(alike).any(|it| it.hash == r.hash) {
                    out.push(r.clone());
                }
            }
            out
        });
    // (A group's read of ranks names definitions. The file has their modules, in its head: no read sees their
    // order. This module stands above all that it reaches, and the build's own items
    // below. The order of two or more definitions of ONE other module is a read of that module's: it moves only
    // with the module's text.)
    let mut stands: Vec<Vec<usize>> = Vec::new();
    let module_reads = module_reads.map(|mut reads| {
        use crate::records::{NAME_TAKEN, Read, ReadKind::Standing};
        let mut of_one_module: std::collections::BTreeSet<String> = Default::default();
        #[expect(
            clippy::disallowed_methods,
            reason = "the cache's own code: whose definitions a Standing read is of"
        )]
        let module = |d| match DepGraph::owner_of(
            (table, globals),
            antt_terms::globals::ItemRef::Def(globals.lookup(d)?),
        ) {
            Whose::Module(j) if j != k => Some(j),
            _ => None,
        };
        let mut found: Map<&str, Option<usize>> = Map::default();
        for r in reads.iter().filter(|r| r.kind == Standing) {
            let named: Vec<(usize, &str)> = (r.name.split(' '))
                .filter_map(|d| Some(((*found.entry(d).or_insert_with(|| module(d)))?, d)))
                .collect();
            // (the ranks of one module's definitions differ in their low bits alone, so they stand together)
            let runs = named.chunk_by(|a, b| a.0 == b.0);
            stands.push(runs.clone().map(|run| run[0].0).collect());
            of_one_module.extend(
                runs.filter(|run| run.len() > 1)
                    .map(|run| (run.iter().map(|(_, d)| *d).collect::<Vec<_>>()).join(" ")),
            );
        }
        reads.retain(|r| r.kind != Standing);
        reads.extend(of_one_module.into_iter().map(|names| Read {
            kind: Standing,
            name: names.into(),
            hash: NAME_TAKEN,
        }));
        reads.sort_by(|a, b| {
            (a.name.as_ref(), a.kind.word()).cmp(&(b.name.as_ref(), b.kind.word()))
        });
        reads
    });
    stands.retain(|row| row.len() > 1);
    let reads = module_reads.as_deref().unwrap_or_default();
    let (owners, unowned) = DepGraph::owners(reads, &admit.row_index, table, globals, it.natives);
    ItRead {
        own_rows,
        written,
        printed,
        own_items,
        own_refs,
        rests_on,
        axioms_under,
        items_resting,
        module_reads,
        stands,
        owners,
        unowned,
    }
}

/// What is still wanted of a module's [`Elaborating`] when it is made.
pub(super) struct Left {
    pub decls: Vec<DeclReport>,
    pub group_reads: Vec<crate::incr::GroupRecord>,
    pub walked: Vec<crate::scope::Walked>,
    pub asked_outside: std::collections::BTreeSet<AskedOutside>,
    pub header_warnings: Vec<crate::scope::HeaderWarning>,
    pub tactic_calls: Option<Vec<TacticCall>>,
    pub covered: Vec<String>,
    pub reads_missing: Option<String>,
    pub skipped_on_reads_unknown: crate::hash::TextSet<String>,
    pub groups: Vec<Vec<antt_terms::globals::ItemRef>>,
    pub lists: antt_text::binary::NodeLists,
    pub limit_felt: Option<Limit>,
    pub felt_as_stated: Option<Limit>,
    pub caught: std::cell::RefCell<Vec<crate::report::Caught>>,
    pub pack: Option<crate::incr::reuse::PackFile>,
    pub info: Vec<Info>,
    /// of a text whose types were recorded: what its scope check has for an editor
    pub for_the_editor: Option<Box<ForTheEditor>>,
    pub last_listed: LastListed,
    pub sealed_as: SealedAs,
    pub not_entered: Option<crate::by_need::NotEntered>,
    pub opened_late: crate::by_need::OpenedLate,
    pub came_upon: Option<String>,
}

/// A module that is made, until its file is written and it is reported.
pub(super) struct Closing {
    pub turn: Turn,
    pub admit: Left,
    pub read: ItRead,
    pub stopped: Option<ElabError>,
    pub asked: std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    pub really_read: Vec<crate::scope::PathRead>,
    pub handles: Vec<crate::span::Handle>,
    pub not_read_alike: bool,
    pub read_ahead: Option<ByNamesAlone>,
    /// a fault that a test planted
    pub file_not_read_back: bool,
    /// the tables of its walk, if that was on another thread
    pub its: Option<Tables>,
    pub looked_at: std::collections::BTreeMap<usize, [bool; 2]>,
    pub all_admitted: bool,
    /// how it went when its file was put in the cache, if that has been done
    pub put: Option<std::io::Result<()>>,
}

pub(super) type Written = (
    Box<Closing>,
    Result<crate::artifact::Written, crate::artifact::NotWritten>,
);

/// For each module that owns a read of this one: the list of what its file shows. The key is the address of the owner's name, which all its reads share.
/// `None`: nothing is to be looked up, because the owner is a part, or has no list (`makes_its_lines` has then set `unowned`, unless the file was lost).
#[derive(Default)]
pub(super) struct Lists(pub Map<usize, Option<Arc<crate::artifact::Shown>>>);

impl Lists {
    /// Whether each read whose owner has a list stands in that list with the hash that was read. `reads` must be those that the lists were made for.
    pub(super) fn show(&self, reads: &[crate::artifact::OwnedRead]) -> bool {
        reads.iter().all(|r| {
            let list = (r.owner.as_ref()).and_then(|it| self.0[&(it.as_ptr() as usize)].as_ref());
            list.is_none_or(|shows| held_by(shows, r.by_ref()))
        })
    }
}

#[cfg(test)]
#[test]
fn a_read_is_shown_only_with_the_hash_that_its_owner_lists() {
    use crate::records::{Read, ReadKind};
    let read = |hash: u8| Read {
        name: "A.x".into(),
        kind: ReadKind::Iface,
        hash: antt_text::hash::Digest([hash; 32]),
    };
    let (a, part): (Arc<str>, Arc<str>) = ("A".into(), "B".into());
    let list = Arc::new(crate::artifact::Shown::of_reads(&[read(1)]));
    let mut lists = Lists::default();
    lists.0.insert(a.as_ptr() as usize, Some(list));
    lists.0.insert(part.as_ptr() as usize, None);
    let shown = |hash, owner: Option<&Arc<str>>| {
        let (read, owner) = (read(hash), owner.cloned());
        lists.show(&[crate::artifact::OwnedRead { read, owner }])
    };
    assert!(shown(1, Some(&a)) && !shown(2, Some(&a)));
    assert!(shown(2, Some(&part)) && shown(2, None));
}

/// What the graph says for a module's checked file ([`crate::artifact::ModuleSlice`]).
pub(super) struct ToWrite {
    pub name: String,
    pub imports: Vec<(String, Option<crate::artifact::SeenLine>)>,
    pub saw: Vec<(String, Option<crate::artifact::SeenLine>)>,
    pub stands: Vec<Vec<String>>,
    pub passes: Vec<crate::elab::around::Row>,
    /// before `lists` are asked ([`write`] asks them)
    pub unowned: bool,
    pub lists: Lists,
    pub over_parts: bool,
    pub reads: Option<Vec<crate::artifact::OwnedRead>>,
    pub imports_written: Vec<String>,
    pub not_had: Vec<String>,
    pub asked: Vec<AskedOutside>,
    pub unadmitted: Option<(Vec<DeclReport>, Vec<String>)>,
    pub made_under: Vec<crate::artifact::MadeUnder>,
    pub paths: Vec<crate::scope::PathRead>,
    pub unused: Vec<Span>,
    pub natives: Vec<String>,
    pub src: Arc<str>,
    pub numbering: antt_text::binary::Numbering,
    pub homes: Arc<Map<FileId, String>>,
    pub exports: Arc<crate::scope::ModuleExports>,
    pub encode: crate::artifact::ItemEncoder,
    /// a fault that a test planted
    pub axioms_line_is_dropped: bool,
    /// [`CheckOptions::keeps_files`]
    pub in_name_only: bool,
}

pub(super) fn write(
    of: &Closing,
    it: ToWrite,
    (globals, table, scope): (&Globals, &Table, &GlobalTable),
) -> Result<crate::artifact::Written, crate::artifact::NotWritten> {
    let (admit, read) = (&of.admit, &of.read);
    if it.in_name_only {
        let lines = it.imports.iter().chain(&it.saw);
        let of = (&*it.name, &*of.turn.library, &*of.turn.source_hash);
        return crate::artifact::in_name_only(of, lines, &it.made_under, &it.natives);
    }
    let (skipped, refused) = it.unadmitted.unwrap_or_default();
    crate::artifact::write(
        globals,
        table,
        scope,
        &crate::artifact::ModuleSlice {
            name: &it.name,
            library: &of.turn.library,
            source_hash: of.turn.source_hash.clone(),
            imports: it.imports,
            saw: it.saw,
            stands: it.stands,
            written: read.written.clone().into_iter().collect(),
            passes: it.passes,
            reaches: of.turn.reached.iter().flat_map(|r| r.sorted()).collect(),
            unowned: it.unowned || !it.lists.show(it.reads.as_deref().unwrap_or_default()),
            over_parts: it.over_parts,
            reads: it.reads,
            imports_written: &it.imports_written,
            not_had: &it.not_had,
            asked: &it.asked,
            file: FileId(of.turn.k as u32 + 1),
            declarations: (admit.decls.iter())
                .filter(|d| d.status == Status::Admitted)
                .count(),
            // (With their goals as a record has them: a host may show a loaded module's goals. What they show was printed for a reader of
            // this module, and what printing them read is among the file's reads.)
            holes: crate::incr::reuse::encode_reports(
                &(admit.decls.iter())
                    .filter_map(crate::incr::reuse::for_the_holes_line)
                    .collect::<Vec<_>>(),
                Default::default(),
            ),
            axioms: crate::artifact::axioms_line(
                &(admit.decls.iter())
                    .filter(|d| crate::incr::reuse::is_an_axiom(d))
                    .filter(|_| !it.axioms_line_is_dropped)
                    .cloned()
                    .collect::<Vec<_>>(),
            ),
            rests_on: &read.rests_on,
            items_resting: &read.items_resting,
            axioms_under: &read.axioms_under,
            skipped: crate::incr::reuse::encode_skipped(&skipped, Default::default()),
            refused,
            made_under: it.made_under,
            walked: &admit.walked,
            paths: &it.paths,
            unused: &it.unused,
            warnings: &admit.header_warnings,
            tactic_calls: admit.tactic_calls.as_deref(),
            handles: &of.handles,
            natives: it.natives,
            // (a declaration on the holes line or the axioms line has its notes there; one that was not admitted has none that is kept)
            notes: crate::artifact::NotedDecl::of(
                &(admit.decls.iter())
                    .filter(|d| d.status == Status::Admitted && !d.assumed)
                    .cloned()
                    .collect::<Vec<_>>(),
            ),
            src: &it.src,
            rows: &read.own_rows,
            own: &read.own_items,
            numbering: it.numbering,
            groups: &admit.groups,
            module_of: &|item| match DepGraph::owner_of((table, globals), item) {
                Whose::Module(j) => Some(it.homes[&FileId(j as u32 + 1)].clone()),
                Whose::TheBuilds | Whose::Nobodys => None,
            },
            exports: &it.exports,
            encode: it.encode,
            lists: &admit.lists,
        },
    )
}
