// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the thread that chooses is about to read, read ahead of it by jobs of the pool. A fetched value is what that thread would have read itself, held to the same sums;
//! what has not been fetched it reads as ever. What a job works out from other modules' files ([`Held`]) counts only if their files in this run have the same content hashes. So a fetched value lets nothing through that its turn would find wrong. But a visit that would have run out of stack may go on, and a file that another run has written since is not looked at again.

use super::graph::ReadAhead;
use super::walks::{Of, Workers};
use super::*;
use crate::artifact::{Header, LateFile, ReadLate, Shown};
use antt_formats::rows::Rows;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

/// [`Fetched::most`], for visits, turns and openings.
const MOST: usize = 64 << 20;

/// A value, about how many bytes it holds, and what will be wanted after it.
pub(super) type Came<K, A, V> = (V, usize, Vec<(K, A)>);

/// What a job may use of its thread's stack. `None`: it is not known, and nothing is parsed that could go deep.
type Stack = Option<antt_terms::StackBudget>;

/// A small part of it, since many jobs run at once.
const A_JOBS_STACK: usize = 4 << 20;

enum Slot<V> {
    InHand,
    /// (A panic of the fetch is raised again where the value is taken. Boxed, since nearly all slots are `Taken`.)
    Ready(Box<std::thread::Result<V>>, usize),
    Taken,
}

struct State<K, A, V> {
    todo: std::collections::VecDeque<(K, A)>,
    slots: crate::hash::TextMap<K, Slot<V>>,
    bytes: usize,
    jobs: usize,
}

/// Values by `K`, each fetched from an `A`.
pub(crate) struct Fetched<K, A, V> {
    state: Mutex<State<K, A, V>>,
    came: Condvar,
    /// where threads wait that can fetch meanwhile
    idle: OnceLock<Arc<Condvar>>,
    workers: Arc<Workers>,
    /// it stops when what lies untaken comes to about this many bytes
    most: usize,
    /// whether a job ends when a module's job waits for its thread
    gives_way: bool,
    #[allow(clippy::type_complexity)]
    fetch: Box<dyn Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync>,
}

impl<K, A, V> Fetched<K, A, V>
where
    K: Clone + Eq + std::hash::Hash + Send + 'static,
    A: Send + 'static,
    V: Send + 'static,
{
    pub(super) fn new(
        (workers, most, gives_way): (Arc<Workers>, usize, bool),
        fetch: impl Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync + 'static,
    ) -> Arc<Self> {
        let state = State {
            todo: Default::default(),
            slots: Default::default(),
            bytes: 0,
            jobs: 0,
        };
        let (state, came, fetch) = (state.into(), Condvar::new(), Box::new(fetch));
        Arc::new(Fetched {
            state,
            came,
            idle: OnceLock::new(),
            workers,
            most,
            gives_way,
            fetch,
        })
    }

    fn held(&self) -> MutexGuard<'_, State<K, A, V>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// These will be wanted, in this order: `first`, or after all that is wanted so far.
    pub(crate) fn wanted(self: &Arc<Self>, all: Vec<(K, A)>, first: bool) {
        let (mut held, new) = (self.held(), all.len());
        match first {
            true => all
                .into_iter()
                .rev()
                .for_each(|it| held.todo.push_front(it)),
            false => held.todo.extend(all),
        }
        drop(held);
        self.idle.get().inspect(|it| it.notify_all());
        (0..new)
            .take_while(|_| self.goes_on(self.held()))
            .for_each(drop);
    }

    pub(super) fn wakes(&self, idle: Arc<Condvar>) {
        _ = self.idle.set(idle);
    }

    /// `None`: it has not been fetched, and will not be.
    pub(crate) fn take(self: &Arc<Self>, k: &K) -> Option<V> {
        let in_hand = |it: &mut State<K, A, V>| matches!(it.slots.get(k), Some(Slot::InHand));
        let held = self.came.wait_while(self.held(), in_hand);
        let mut held = held.unwrap_or_else(PoisonError::into_inner);
        let Some(Slot::Ready(it, bytes)) = held.slots.insert(k.clone(), Slot::Taken) else {
            return None;
        };
        held.bytes -= bytes;
        self.goes_on(held);
        Some(it.unwrap_or_else(|unwound| std::panic::resume_unwind(unwound)))
    }

    /// Lets go of all that lies fetched, and fetches nothing more.
    pub(super) fn end(&self) {
        let mut held = self.held();
        (held.todo, held.slots, held.bytes) = (Default::default(), Default::default(), usize::MAX);
    }

    /// Lets go of all that lies fetched or is wanted so far. `the_taken`: what has been taken may be fetched again.
    pub(crate) fn forgets(&self, the_taken: bool) {
        let mut held = self.held();
        let ended = held.bytes == usize::MAX;
        held.bytes = if ended { usize::MAX } else { 0 };
        held.todo = Default::default();
        match the_taken {
            true => held.slots = Default::default(),
            false => held.slots.retain(|_, it| matches!(it, Slot::Taken)),
        }
    }

    /// Gives out one more job, if there is work and room for it. It says whether the pool took it.
    fn goes_on(self: &Arc<Self>, mut held: MutexGuard<'_, State<K, A, V>>) -> bool {
        let full = held.bytes >= self.most / 2 || held.jobs >= self.workers.to_spare();
        if full || held.todo.is_empty() {
            return false;
        }
        held.jobs += 1;
        drop(held);
        let it = Arc::clone(self);
        if self.workers.draws() {
            // (a test's order: two are fetched at once, on this thread)
            (0..2).take_while(|_| self.one(None)).for_each(drop);
        } else if (self
            .workers
            .run(Of::AFetch, Box::new(move |stack| it.a_job(stack))))
        .is_ok()
        {
            return true;
        }
        self.held().jobs -= 1;
        false
    }

    fn a_job(&self, stack: antt_terms::StackBudget) {
        let roomy = !stack.is_limited() || stack.bytes() >= 4 * A_JOBS_STACK;
        let stack = roomy.then(|| antt_terms::StackBudget::at_thread_entry(A_JOBS_STACK));
        while !(self.gives_way && self.workers.a_module_waits()) && self.one(stack) {}
        self.held().jobs -= 1;
    }

    /// Fetches what is wanted first. It says whether it did.
    pub(super) fn one(&self, stack: Stack) -> bool {
        if !self.workers.have_room_to_fetch() {
            return false;
        }
        let mut held = self.held();
        let (k, from) = loop {
            match (held.bytes < self.most).then(|| held.todo.pop_front()) {
                Some(Some((k, _))) if held.slots.contains_key(&k) => {}
                Some(Some(next)) => break next,
                _ => return false,
            }
        };
        held.slots.insert(k.clone(), Slot::InHand);
        drop(held);
        let fetch = std::panic::AssertUnwindSafe(|| (self.fetch)(&k, from, stack));
        let (it, bytes, next) = match std::panic::catch_unwind(fetch) {
            Ok((it, bytes, next)) => (Ok(it), bytes, next),
            Err(unwound) => (Err(unwound), 0, Vec::new()),
        };
        let mut held = self.held();
        if let Some(slot @ Slot::InHand) = held.slots.get_mut(&k) {
            *slot = Slot::Ready(Box::new(it), bytes);
            held.bytes += bytes;
            let new = next.into_iter().rev();
            new.for_each(|it| held.todo.push_front(it));
        }
        self.came.notify_all();
        true
    }
}

/// What the plug-in said, and the look of the module if the plug-in builds it.
type Said = Option<(crate::plugin::SaidAhead, Option<Looked>)>;

/// A look, with the text and what its plug-in said, which are all that it was made of. It holds the text, so that the text's address is not used again.
type Looked = (Arc<str>, Option<crate::plugin::Supplied>, tree::Look);

/// What the visits will ask of plug-ins, of the cache and of the parts. (The texts of files go to the resolver: [`tree::ReaderAhead`].)
pub(super) struct ForVisits {
    /// by name, each with whether it is sure to be read
    all: Arc<Fetched<String, bool, (Said, Option<ReadAhead>)>>,
    /// The same for the modules that are not at hand, whose parts go to `parts`. They are not counted: a part that is visited stays till the end of the check, and another till [`ForVisits::forgets`].
    not_at_hand: Arc<Fetched<String, bool, ()>>,
    /// of the modules that have been read and not yet visited
    files: Arc<Mutex<crate::hash::TextMap<String, ReadAhead>>>,
    /// of the last module whose fetched answer was taken
    look: Arc<Mutex<Option<Looked>>>,
    plugins: crate::plugin::Plugins,
    parts: Arc<tree::Parts>,
}

impl ForVisits {
    pub(super) fn begin(
        g: &mut DepGraph,
        (cache, workers): (&Cache, &walks::Employed),
        resolve: &mut Resolve<'_>,
    ) -> ForVisits {
        let (plugins, reads) = (resolve.plugins(), tree::reader_ahead(resolve));
        let (cache, below, plain) = (cache.clone(), g.below.clone(), g.plain_below.clone());
        let (head_alone, holes, over_parts) = (g.leave_unopened, g.allow_holes, g.over_parts);
        let [spared, unread] = [(); 2].map(|_| g.front.as_ref().map(|it| it.0.may_be_unread()));
        let (asked, parts) = (plugins.clone(), g.tree.parts());
        let (carried, told) = (parts.clone(), g.tree.by_parts[0].of.clone());
        let fetch = move |name: &String, sure: bool, _| {
            if !sure && unread.as_ref().is_some_and(|it| it(name)) {
                return Default::default();
            }
            let above = name.match_indices('.').map(|it| &name[..it.0]);
            (above.filter(|it| asked.lack(it) && !told.contains(*it)))
                .for_each(|it| carried.read_marks_ahead(it));
            let part = carried.read_ahead(name);
            let lines = part.iter().flat_map(|it| &it.1.imports);
            let lines = lines.filter(|it| asked.lack(&it.module));
            ((), 0, lines.map(|it| (it.module.clone(), false)).collect())
        };
        let not_at_hand = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let (asked, lacking) = (plugins.clone(), not_at_hand.clone());
        let fetch = move |name: &String, sure: bool, stack: Stack| {
            let plugin = asked.of_module(name);
            if is_builtin_module(name) || !sure && spared.as_ref().is_some_and(|it| it(name)) {
                return Default::default();
            }
            let said = plugin.map(|it| asked.said_ahead(&**it, name));
            let text = said.iter().flatten().flatten().next();
            let built = text.and_then(|it| it.plugin.as_ref()?.built.as_ref());
            let stated = built.iter().flat_map(|it| &it.imports);
            let mut next = Vec::from_iter(stated.map(|it| (it.0.to_string(), false)));
            // (a guess: most `use` lines end in an item, so the module is the path without its last name)
            let used = built.iter().flat_map(|it| &it.uses);
            let used = used.filter_map(|it| Some(it.path.rsplit_once('.')?.0));
            next.extend((used.filter(|it| asked.lack(it))).map(|it| (it.to_string(), false)));
            let look = |it: &ModuleText| {
                let look = tree::Look::of_what_is_built(it)?;
                Some((it.src.clone(), it.plugin.clone(), look))
            };
            let look = text.and_then(look);
            let (at, read) =
                read_for_the_visit(&cache, &below, name, head_alone, holes, over_parts);
            // (only a missing file is "no artifact" here: any other failure, such as too many open files, is left to the visit)
            let artifact = match read {
                Err(Err(e)) if e.kind() != std::io::ErrorKind::NotFound => None,
                read => Some(read.map_err(|why| why.unwrap_or_else(|_| NO_ARTIFACT.into()))),
            };
            let file = artifact.as_ref().and_then(|it| it.as_ref().ok());
            let library = antt_text::show::first_name;
            let afar = |it: &&crate::artifact::SeenLine| library(&it.module) != library(name);
            let lines = file.map(CachedFile::head);
            let lines = lines.filter(|it| it.kernel() == crate::artifact::kernel_id());
            let has_lines = lines.is_some();
            let lines = lines.map(|it| it.imports().iter().chain(it.saw().iter().filter(afar)));
            // (An own file may be of an older text. No plug-in is asked on its word for what the text may no longer name.)
            let sure = |it: &&str| at.lies_below() || asked.leave_to_a_file(it);
            let lines = lines.into_iter().flatten().map(|it| &*it.module);
            next.extend(lines.filter(sure).map(|it| (it.to_string(), false)));
            // (parsed, a head or a list of names takes about three times its bytes)
            let head = file.map_or(0, |it| it.bytes().len());
            let mut read = 0;
            if let Some(reads) = reads.as_ref().filter(|_| plugin.is_none()) {
                // (the `mod` lines above it are read on the way to it)
                let above = name.match_indices('.').map(|it| &name[..it.0]);
                read +=
                    (above.filter_map(|it| reads.read(it, stack))).fold(0, |all, it| all + it.0);
                let (bytes, header) = reads.read(name, stack).unwrap_or_default();
                let header = header.filter(|_| !has_lines);
                let led_to = header.map(|it| reads.led_to(name, &it));
                next.extend(led_to.into_iter().flatten().map(|it| (it, false)));
                read += bytes;
            }
            lacking.wanted(next.extract_if(.., |it| asked.lack(&it.0)).collect(), true);
            let texts = text.map_or(0, |it| it.src.len()) + read;
            let bytes = 3 * head + texts + 128 * next.len() + 1024;
            let intact = file.and_then(CachedFile::intact);
            let hashes_stated =
                (over_parts && at.is_a_steps(&plain, name)).then(|| Stated::is_there(&below, name));
            let file = artifact.map(|artifact| ReadAhead {
                at,
                artifact,
                intact,
                hashes_stated,
            });
            ((said.map(|it| (it, look)), file), bytes, next)
        };
        let all = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let it = ForVisits {
            all,
            not_at_hand,
            files: Default::default(),
            look: Default::default(),
            plugins,
            parts,
        };
        let (all, files, last) = (it.all.clone(), it.files.clone(), it.look.clone());
        let asks = move |name: &str| {
            let (said, file) = all.take(&name.to_string())?;
            let mut files = files.lock().expect("nothing unwinds under it");
            files.extend(file.map(|it| (name.to_string(), it)));
            let (said, look) = said?;
            *last.lock().expect("nothing unwinds under it") = look;
            Some(said)
        };
        (it.plugins).are_asked_ahead_by(Some(Arc::new(asks)));
        it
    }

    /// These will be visited before what is wanted so far, in this order.
    pub(super) fn wanted(&self, mut all: Vec<(String, bool)>) {
        let lacking = all.extract_if(.., |it| self.plugins.lack(&it.0));
        self.not_at_hand.wanted(lacking.collect(), true);
        self.all.wanted(all, true);
    }

    /// Lets go of what no visit has asked for.
    pub(super) fn forgets(&self) {
        self.all.forgets(false);
        self.not_at_hand.forgets(true);
        self.parts.forget_what_was_read_ahead();
        *self.files.lock().expect("nothing unwinds under it") = Default::default();
    }

    /// [`tree::Look::of`] this very text, if it was made ahead for the last answer taken. The look is let go either way.
    pub(super) fn look(&self, text: &ModuleText) -> Option<tree::Look> {
        let (src, said, look) = (self.look.lock().expect("nothing unwinds under it")).take()?;
        (Arc::ptr_eq(&src, &text.src) && said == text.plugin).then_some(look)
    }

    pub(super) fn file(&self, name: &str) -> Option<ReadAhead> {
        let kept = (self.files.lock().expect("nothing unwinds under it")).remove(name);
        kept.or_else(|| self.all.take(&name.to_string())?.1)
    }
}

impl Drop for ForVisits {
    fn drop(&mut self) {
        self.all.end();
        self.not_at_hand.end();
        self.parts.forget_what_was_read_ahead();
        self.plugins.are_asked_ahead_by(None);
    }
}

/// What a turn works out from a file with nothing of the session.
pub(super) struct WithTheFile {
    pub intact: Option<Result<(), String>>,
    pub stated: Option<Option<Stated>>,
    pub shown: Option<Option<Arc<Shown>>>,
    pub held: Option<Held>,
}

/// All the reads of a file that have an owner hold against the lists under these content hashes: how many they are, and each owner's place in the graph with its hash.
type Held = (usize, Vec<(usize, Arc<str>)>);

/// A module's place in the graph, a content hash, and what a file with that hash shows.
type List = (usize, Arc<str>, Arc<Shown>);

/// By module. A job makes the cell of its file as it begins, and fills it before it waits for another.
#[derive(Default)]
struct Lists(Mutex<crate::hash::TextMap<String, Arc<OnceLock<Option<List>>>>>);

impl Lists {
    fn put(&self, name: &str, cell: Option<Arc<OnceLock<Option<List>>>>) {
        let mut all = self.0.lock().expect("nothing unwinds under it");
        match cell {
            Some(cell) => all.insert(name.to_string(), cell),
            None => all.remove(name),
        };
    }

    fn hold(&self, header: &Header, bytes: &[u8]) -> Option<Held> {
        let reads = header.owned_reads(bytes)?;
        let cells = vec![std::cell::OnceCell::new(); reads.names()];
        let mut in_turn = ReadsInTurn::default();
        for (r, place) in reads.with_owners_places() {
            let (place, owner) = place.zip(r.owner)?;
            let cell = || (self.0.lock().expect("nothing unwinds under it").get(owner)).cloned();
            let list = cells[place].get_or_init(cell).as_ref()?.wait().as_ref()?;
            in_turn.holds(&list.2, r, place).then_some(())?;
        }
        let lists = cells
            .iter()
            .filter_map(|it| it.get()?.as_ref()?.get()?.as_ref());
        let owners = lists.map(|(k, content, _)| (*k, content.clone()));
        Some((reads.len(), owners.collect()))
    }
}

/// A module's name, its file with the head that was read, and whether hashes are stated for it.
type ToFetch = (String, LateFile, bool);

type WholeFile = Option<(CachedFile, WithTheFile)>;

/// Files, read whole for their modules' turns.
pub(super) struct ForTurns {
    pub all: Arc<Fetched<usize, ToFetch, WholeFile>>,
    /// by module: whether it has been wanted
    asked: Vec<bool>,
    /// how many of those have not had their turns
    left: usize,
    /// for [`open_unopened`]
    pub openings: Arc<ForLoads>,
    #[allow(clippy::type_complexity)]
    pub lists_of_parts:
        Arc<Fetched<usize, (tree::Part, Arc<Vec<tree::Part>>), Option<checking::ListAhead>>>,
    lists: Arc<Lists>,
}

impl ForTurns {
    pub(super) fn begin(g: &DepGraph, workers: Arc<Workers>) -> ForTurns {
        let below = g.below.clone();
        let lists = Arc::<Lists>::default();
        let known = lists.clone();
        let fetch = move |k: &usize, (name, file, hashed): ToFetch, _| {
            /// Whoever waits for the list is answered, however the job ends.
            struct Answers(Arc<OnceLock<Option<List>>>);
            impl Drop for Answers {
                fn drop(&mut self) {
                    _ = self.0.set(None);
                }
            }
            let list = Answers(Default::default());
            known.put(&name, Some(list.0.clone()));
            let Ok((bytes, header)) = file.whole() else {
                return Default::default();
            };
            let shown = header.shown(&bytes).ok().map(Arc::new);
            let content = || header.head().content().into();
            _ = (list.0).set(shown.clone().map(|it| (*k, content(), it)));
            let tie = || Stated::tie(&header.content, header.head().rests_on());
            let with = WithTheFile {
                intact: Some(header.intact(&bytes)),
                // (what does not fit may be a read that failed: the turn reads again)
                stated: (hashed.then(|| Stated::of(&below, &name, &tie())))
                    .filter(|it| it.as_ref().is_some_and(Stated::fits)),
                shown: Some(shown),
                held: known.hold(&header, &bytes),
            };
            let held = 3 * bytes.len();
            let file = CachedFile::Whole(bytes, Box::new(header));
            (Some((file, with)), held, Vec::new())
        };
        let lists_of_parts = Fetched::new((workers.clone(), MOST, false), |_, (part, large), _| {
            let list = checking::ListAhead::of(part, large);
            let held = list.as_ref().map_or(0, checking::ListAhead::bytes);
            (list, held, Vec::new())
        });
        let parts = || (g.order[g.admitted_upto..].iter()).filter_map(|&k| Some((k, g.part(k)?)));
        let large = parts()
            .map(|it| it.1)
            .filter(|it| checking::ListAhead::is_large(it));
        let large = Arc::new(Vec::from_iter(large.cloned()));
        let all = parts().map(|(k, part)| (k, (part.clone(), large.clone())));
        lists_of_parts.wanted(all.collect(), false);
        ForTurns {
            lists_of_parts,
            openings: late_files(workers.clone(), MOST),
            // (one thread takes all the turns, and later modules cannot begin before it has)
            all: Fetched::new((workers, MOST, false), fetch),
            asked: Vec::new(),
            left: 0,
            lists,
        }
    }
}

/// The files of the modules that a load is about to open.
pub(crate) type ForLoads = Fetched<usize, LateFile, Option<ReadLate>>;

impl ForLoads {
    /// [`Workers::room_for`]
    pub(crate) fn room_for(&self, most: usize) -> usize {
        self.workers.room_for(most)
    }

    /// Jobs that parse interface lines, on the same threads.
    pub(crate) fn lines(&self) -> Arc<Fetched<usize, Arc<[u8]>, Option<Rows>>> {
        Fetched::new(
            (self.workers.clone(), MOST, true),
            |_, line: Arc<[u8]>, _| {
                let parsed = serde_json::from_slice::<serde_json::Value>(&line).ok();
                (parsed.as_ref().map(Rows::from), 3 * line.len(), Vec::new())
            },
        )
    }
}

pub(super) fn for_loads(workers: Arc<Workers>) -> Arc<ForLoads> {
    // (what a load has not taken goes when it ends)
    late_files(workers, 4 * MOST)
}

fn late_files(workers: Arc<Workers>, most: usize) -> Arc<ForLoads> {
    Fetched::new((workers, most, true), |_, file: LateFile, _| {
        // (the load reads again what failed, which may be for too many open files)
        let read = file.read().ok();
        let held = read.as_ref().map_or(0, |it| 3 * it.bytes());
        (read, held, Vec::new())
    })
}

impl DepGraph {
    /// What the module `k` shows under the hash `content` is kept from now on, for those who judge its readers' files.
    pub(super) fn keeps_the_list(&self, k: usize, content: &str, list: Option<Arc<Shown>>) {
        let told = (list.clone()).map(|it| Some((k, content.into(), it)));
        self.tells_the_jobs(k, told.map(|it| OnceLock::from(it).into()));
        (self.shown.borrow_mut()).insert(k, (content.to_string(), list));
    }

    pub(super) fn tells_the_jobs(&self, k: usize, list: Option<Arc<OnceLock<Option<List>>>>) {
        if let Some(it) = &self.for_turns {
            it.lists.put(&self.mods[k].text.name, list);
        }
    }

    /// The file of the unopened module `k`, if its rest is to be read from where it lies.
    pub(super) fn file_to_open(&self, k: usize) -> Option<LateFile> {
        let m = &self.mods[k];
        let head = match (&m.unread, &m.artifact) {
            _ if m.is_part() || self.kept_whole.borrow().contains_key(&k) => return None,
            (Some(unread), _) => unread.head.clone(),
            (None, Some(CachedFile::Head(kept, head))) => head.by_its_seal(kept),
            _ => return None,
        };
        let src = (!m.lacks_its_text()).then(|| m.text.src.clone());
        let at = m.cached_at.clone()?;
        Some(LateFile { at, head, src })
    }

    pub(super) fn fetch_in_order(&mut self, at: usize, known: (&[bool], &[bool])) {
        let order = std::mem::take(&mut self.order);
        self.fetch_ahead(order[at..].iter().copied(), known);
        self.order = order;
    }

    /// The first module of `list` has its turn. The files are fetched of those after it that can have theirs soon: all that they import is `taken`, fetched, or neither `stale` nor a file to read.
    pub(super) fn fetch_ahead(
        &mut self,
        mut list: impl Iterator<Item = usize>,
        (taken, stale): (&[bool], &[bool]),
    ) {
        let Some(mut ahead) = self.for_turns.take() else {
            return;
        };
        let judged = |m: &DepModule, file: crate::artifact::Head<'_>| {
            (!self.over_parts && m.unread.is_none() && !file.source_only())
                && (file.source() == m.source_hash && file.refused().is_empty())
        };
        let file = |k: usize| match (&self.mods[k].artifact, &self.mods[k].cached_at) {
            (Some(CachedFile::Head(kept, head)), Some(at))
                if head.lacks_lines() || judged(&self.mods[k], head.head()) =>
            {
                Some((kept, head, at))
            }
            _ => None,
        };
        ahead.asked.resize(self.mods.len(), false);
        let its = list.next().filter(|&k| file(k).is_some());
        let missed = its.is_some_and(|k| !std::mem::replace(&mut ahead.asked[k], true));
        ahead.left = (ahead.left).saturating_sub(usize::from(its.is_some() && !missed));
        let mut wanted = Vec::new();
        let looks = its.is_some() && (missed || ahead.left < 128);
        for k in list.take(if looks { 1024 } else { 0 }) {
            let soon = |i: usize| taken[i] || ahead.asked[i] || !stale[i] && file(i).is_none();
            if let Some((kept, head, at)) = file(k).filter(|_| !taken[k] && !ahead.asked[k])
                && wanted.len() < 128
                && self.imports(k).all(soon)
            {
                let hashed = self.over_parts && self.is_hashed(k);
                let file = LateFile {
                    at: at.clone(),
                    head: head.by_its_seal(kept),
                    src: None,
                };
                wanted.push((k, (self.mods[k].text.name.clone(), file, hashed)));
                ahead.asked[k] = true;
            }
        }
        ahead.left += wanted.len();
        ahead.all.wanted(wanted, missed);
        self.for_turns = Some(ahead);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Number `k` leads to `k + 1`, and holds a quarter of the room. Number 5 unwinds.
    #[test]
    fn what_is_fetched_is_bounded_taken_once_and_unwinds_where_it_is_taken() {
        let workers =
            super::super::walks::Employed::new(2, antt_terms::StackBudget::UNLIMITED, None);
        let all = Fetched::new((workers.0.clone(), MOST, true), |k: &usize, (), _| {
            if *k == 5 {
                std::panic::resume_unwind(Box::new(*k));
            }
            (2 * k, MOST / 4, vec![(k + 1, ())])
        });
        let rests = |ready: usize| {
            let is = |it: &State<_, _, _>| it.jobs == 0 && it.slots.len() == ready;
            let began = std::time::Instant::now();
            while !is(&all.held()) {
                assert!(began.elapsed().as_secs() < 60, "it does not rest");
                std::thread::yield_now();
            }
        };
        all.wanted(vec![(0, ())], true);
        rests(4);
        assert_eq!(
            [0, 0, 1, 2].map(|k| all.take(&k)),
            [Some(0), None, Some(2), Some(4)]
        );
        rests(6);
        let it = Arc::clone(&all);
        let unwound = std::thread::spawn(move || it.take(&5)).join();
        assert_eq!(
            unwound.expect_err("it unwinds").downcast_ref(),
            Some(&5usize)
        );
        all.end();
        assert_eq!(all.take(&4), None);
    }
}
