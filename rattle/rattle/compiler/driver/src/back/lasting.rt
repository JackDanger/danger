// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an edit to plain bodies leaves as it was, so that the next output costs only those bodies.
//!
//! A plain body's MIR is read by its own batch's queries alone, but for the headers of its functions.
//! Nothing that was made before has read a declaration that an edit adds.
//!
//! Who forgets what:
//! - `forget_outputs` drops all of it: for a new scope, other generators or real types, an edit to more than
//!   functions, and a change below that an output may have used or a hidden type may hold.
//! - `forget_exported` drops the codegen interface's: for a header that changed, or an item that was added.
//! - `touch` notes each batch that is set.
//!
//! What the last object names only grows until then, as do the kept bodies' constants and the claims.

ghost { from Rattle.driver.specs.Inputs use HasBatch };
ghost { from Rattle.driver.specs.Ranks use IsOfAnItem };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk };

use crate::back::Compiled;
use crate::back::foreign::ForeignHeaders;
use crate::back::mentions::outside_mentions;
use crate::back::used::Used;
use crate::batch::Kind;
use crate::checked::Checked;
use crate::imports::more_imports;
use crate::outputs::{Errors, headers_among, object_of, report_all};
use crate::query::Passes;
use crate::results::{self, build_headers, build_items};
use crate::{Key, Session};
use base::ItemId;
use engine::Mode;
use mir::PackedDeclaration;
use object::{Declaration, Object};
use pool::Pool;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use types::Items;

/// Each is forgotten when the list of generators or a definition changes, other than a plain function's
/// or a new one, or something that it used of a dependency.
#[derive(Drop)]
pub struct Lasting {
    /// Of the last codegen interface, which reads no plain body.
    exported: Option<MadeFrom>,
    laid_out: Option<MadeFrom>,
    object: Option<Linked>,
    /// The batches that were set since the optimizer was last given the bodies.
    given: Option<HashSet<ItemId>>,
}

/// The MIR that an output with no error was made from.
#[derive(Drop)]
struct MadeFrom {
    checked: HashMap<ItemId, Arc<Checked>>,
    /// The batches that were set since.
    touched: HashSet<ItemId>,
    /// How often it has taken in an edit.
    updates: u32,
}

/// The last object, and what its batches name. Those may be of bodies that have been replaced.
#[derive(Drop)]
struct Linked {
    from: MadeFrom,
    compiled: HashMap<ItemId, Arc<Compiled>>,
    callees: HashSet<ItemId>,
    /// See [`Used`].
    reached: HashSet<ItemId>,
    /// The keys of the symbols that have been looked at for imports.
    outside: HashSet<u128>,
    imports: Vec<Declaration>,
}

/// Batches of plain bodies, or of declarations that have only become more, with their MIR.
#[derive(Drop)]
struct Edited {
    ids: Vec<ItemId>,
    checked: Vec<Arc<Checked>>,
    /// An item of a batch that is gone has gone too, or is in one of the others.
    gone: Vec<ItemId>,
}

/// What is kept of each batch, in order, and the batches that are wanted between those.
#[derive(Drop)]
struct Gaps<T> {
    kept: Vec<Arc<T>>,
    wanted: Vec<ItemId>,
    /// How many are kept before each that is wanted, since the last.
    runs: Vec<usize>,
}

impl<T: Drop> Gaps<T> {
    fn of(batches: &[ItemId], known: &HashMap<ItemId, Arc<T>>, edited: &Edited) -> Self
        ensures has {
            (inputs : _)
            → All (HasBatch inputs) batches.now
            → All (HasBatch inputs) result.wanted
        }
        ensures each { length result.runs ≡ length result.wanted }
    {
        let replaced: HashSet<ItemId> = edited.ids.iter().copied().collect();
        let (mut kept, mut wanted) = (Vec::with_capacity(batches.len()), Vec::new());
        let (mut runs, mut run) = (Vec::new(), 0usize);
        for &batch in batches {
            match known.get(&batch) {
                Some(it) if !replaced.contains(&batch) => {
                    kept.push(it.clone());
                    run = run.saturating_add(1);
                }
                _ => {
                    wanted.push(batch);
                    runs.push(std::mem::replace(&mut run, 0));
                }
            }
        }
        Gaps { kept, wanted, runs }
    }

    fn filled(&self, made: &[Arc<T>]) -> Vec<Arc<T>>
        requires { length made.now ≡ length self.now.runs }
    {
        let (mut all, mut kept) = (Vec::new(), self.kept.iter());
        for index in 0..made.len() {
            all.extend(kept.by_ref().take(self.runs[index]).map(|it| it.clone()));
            all.push(made[index].clone());
        }
        all.extend(kept.map(|it| it.clone()));
        all
    }
}

impl Lasting {
    pub fn none() -> Self {
        Lasting {
            exported: None,
            laid_out: None,
            object: None,
            given: None,
        }
    }

    /// It may have the header of a function that a constant points to.
    pub fn forget_exported(&mut self) {
        self.exported = None;
    }

    /// Whether the search for what the object uses has met this item.
    pub fn has_reached(&self, id: ItemId) -> bool {
        matches!(&self.object, Some(it) if it.reached.contains(&id))
    }

    pub fn renew_given(&mut self) -> Option<HashSet<ItemId>> {
        self.given.replace(HashSet::new())
    }

    pub fn touch(&mut self, batch: ItemId) {
        if let Some(it) = &mut self.exported {
            it.touched.insert(batch);
        }
        if let Some(it) = &mut self.laid_out {
            it.touched.insert(batch);
        }
        if let Some(it) = &mut self.object {
            it.from.touched.insert(batch);
        }
        if let Some(touched) = &mut self.given {
            touched.insert(batch);
        }
    }
}

impl MadeFrom {
    fn new(ids: &[ItemId], checked: &[Arc<Checked>]) -> Self {
        let mut made = MadeFrom {
            checked: HashMap::with_capacity(ids.len()),
            touched: HashSet::new(),
            updates: 0,
        };
        made.renew(ids, checked);
        made
    }

    fn renew(&mut self, ids: &[ItemId], checked: &[Arc<Checked>]) {
        for (id, batch) in ids.iter().zip(checked.iter()) {
            self.checked.insert(*id, batch.clone());
        }
        self.touched.clear();
    }

    fn has(&self, id: ItemId, checked: &Arc<Checked>) -> bool {
        matches!(self.checked.get(&id), Some(old) if Arc::ptr_eq(old, checked))
    }

    /// Those that were set since, or that it wasn't made from.
    fn unknown(&self, batches: &[ItemId]) -> HashSet<ItemId> {
        let mut unknown = self.touched.clone();
        for &id in batches {
            if !self.checked.contains_key(&id) {
                unknown.insert(id);
            }
        }
        unknown
    }

    fn take_in(&mut self, edited: &Edited) {
        for id in &edited.gone {
            self.checked.remove(id);
        }
        self.renew(&edited.ids, &edited.checked);
        self.updates = self.updates.wrapping_add(1);
    }

    /// Whether each of these functions that was in an edited batch has the header that it had.
    fn has_headers(&self, edited: &Edited, called: &HashSet<ItemId>) -> bool {
        let mut now = HashMap::new();
        for batch in &edited.checked {
            for header in &batch.headers {
                now.insert(header.id, &header.function);
            }
        }
        for id in edited.ids.iter().chain(edited.gone.iter()) {
            if let Some(old) = self.checked.get(id)
                && !old.headers.iter().all(|it| {
                    !called.contains(&it.id)
                        || matches!(now.get(&it.id), Some(new) if new.is_same(&it.function))
                })
            {
                return false;
            }
        }
        true
    }

    /// The layouts of the declarations that other batches can name and that are new. It is `None` if an
    /// earlier one has changed or gone.
    fn new_layouts(&self, session: &Session, edited: &Edited) -> Option<Vec<Key>>
        ensures { IfSome result (λ it. All IsOfAnItem it) }
    {
        let mut now = HashMap::new();
        'now: for (id, batch) in edited.ids.iter().zip(edited.checked.iter()) {
            if !session.is_plain(*id) {
                now.extend(
                    batch
                        .unit
                        .declarations()
                        .iter()
                        .map(|it| (it.id(), it.item())),
                );
            }
        }
        'earlier: for id in edited.ids.iter().chain(edited.gone.iter()) {
            if let Some(old) = self.checked.get(id)
                && !session.is_plain(*id)
                && !take_kept(session.items(), old, &mut now)
            {
                return None;
            }
        }

        let mut keys = Vec::with_capacity(now.len());
        'new: for &id in now.keys() {
            if session.last_value(Key::Layout(id)).is_some() {
                return None;
            }
            keys.push(Key::Layout(id));
        }
        Some(keys)
    }
}

/// Takes a batch's declarations out of `now`, and says whether each was there. Those of bodies, which
/// are of no item, may have gone with them. An edit that takes a type away has forgotten the outputs.
fn take_kept(items: &Items, old: &Checked, now: &mut HashMap<ItemId, &PackedDeclaration>) -> bool {
    let all = old.unit.declarations();
    !all.iter().any(|it| items.find(it.id()).is_some())
        || all.iter().all(|it| matches!(now.remove(&it.id()), Some(new) if new.is_same(it.item())))
}

impl Linked {
    fn add(
        &mut self,
        ids: &[ItemId],
        checked: &[Arc<Checked>],
        compiled: &[Arc<Compiled>],
        used: Used,
        imports: &[Declaration],
    ) {
        for batch in checked {
            self.callees.extend(batch.callees.iter().copied());
        }
        for (id, batch) in ids.iter().zip(compiled.iter()) {
            self.outside
                .extend(batch.outside.iter().map(|it| it.1.key()));
            self.compiled.insert(*id, batch.clone());
        }
        self.reached.extend(used.reached.iter().copied());
        self.outside
            .extend(imports.iter().map(|it| it.symbol().key()));
        self.imports.extend_from_slice(imports);
    }

    /// The layouts and headers that the edited code is likely to read. It starts over at each that isn't built.
    fn first_read(&self, edited: &Edited, used: &Used) -> Vec<Key>
        ensures { All IsOfAnItem result }
    {
        let mut keys = headers_among(&edited.checked, &self.callees, &used.generic_functions);
        'batches: for batch in &edited.checked {
            'callees: for id in &batch.callees {
                if !self.callees.contains(id) {
                    keys.push(Key::Header(*id));
                }
            }
        }
        'earlier: for id in edited.ids.iter().chain(edited.gone.iter()) {
            if let Some(old) = self.compiled.get(id) {
                add_read(old, &mut keys);
            }
        }
        'layouts: for id in &used.declarations {
            keys.push(Key::Layout(*id));
        }
        keys
    }

    /// Whether each batch names just what it did, so that the imports are those of a clean build.
    fn names_the_same(
        &self,
        context: &Passes,
        edited: &Edited,
        ids: &[ItemId],
        compiled: &[Arc<Compiled>],
    ) -> bool {
        let mut is_same = edited.gone.is_empty();
        'code: for (id, new) in ids.iter().zip(compiled) {
            is_same &= matches!(self.compiled.get(id), Some(old) if old.outside == new.outside);
        }
        'mir: for (id, new) in edited.ids.iter().zip(&edited.checked) {
            is_same &=
                matches!(self.from.checked.get(id), Some(old) if outside_mentions(context, old) == outside_mentions(context, new));
        }
        is_same
    }
}

impl Session {
    /// How often the object, or else the layouts, followed from the last ones since a whole build.
    pub fn output_updates(&self) -> u32 {
        match (&self.lasting.object, &self.lasting.laid_out) {
            (Some(object), _) => object.from.updates,
            (None, Some(laid_out)) => laid_out.updates,
            (None, None) => 0,
        }
    }

    fn is_kept(&self) -> bool {
        matches!(self.passes.mode, Mode::Incremental)
    }

    /// Whether no other batch's queries read its items, but for their headers.
    fn is_plain(&self, batch: ItemId) -> bool {
        matches!(self.batches.find(batch), Some(it) if matches!(it.kind, Kind::Bodies | Kind::Derived))
            && !self.is_generator(batch)
    }

    fn is_generator(&self, batch: ItemId) -> bool {
        !matches!(self.find(Key::Generators), Some(it) if !it.ids().contains(&batch))
    }

    pub(crate) fn keep_exported(&mut self, ids: &[ItemId], checked: &[Arc<Checked>]) {
        if self.is_kept() {
            self.lasting.exported = Some(MadeFrom::new(ids, checked));
        }
    }

    pub(crate) fn keep_laid_out(&mut self, checked: &[Arc<Checked>]) {
        if self.is_kept() {
            self.lasting.laid_out = Some(MadeFrom::new(&self.all_batches(), checked));
        }
    }

    pub(crate) fn keep_object(
        &mut self,
        ids: &[ItemId],
        checked: &[Arc<Checked>],
        compiled: &[Arc<Compiled>],
        used: Used,
        imports: &[Declaration],
    ) {
        if self.is_kept() {
            let mut linked = Linked {
                from: MadeFrom::new(ids, checked),
                compiled: HashMap::with_capacity(ids.len()),
                callees: HashSet::new(),
                reached: HashSet::new(),
                outside: HashSet::new(),
                imports: Vec::new(),
            };
            linked.add(ids, checked, compiled, used, imports);
            self.lasting.object = Some(linked);
        }
    }
}

/// Whether all that the last codegen interface read is as it was.
pub(crate) fn has_same_exports(session: &mut Session, pool: &Pool) -> Result<bool, Errors> {
    let Some(mut from) = session.lasting.exported.take() else {
        return Ok(false);
    };
    let touched = from.touched.iter().copied();
    let touched: HashSet<ItemId> = touched.filter(|id| !session.is_plain(*id)).collect();
    let ids = among(&session.all_batches(), &touched);
    let checked = results::mir(session, &ids, pool)?;
    if !ids
        .iter()
        .zip(checked.iter())
        .all(|(id, it)| from.has(*id, it))
    {
        return Ok(false);
    }
    from.touched.clear();
    session.lasting.exported = Some(from);
    Ok(true)
}

/// Every batch's MIR, if the types are laid out as they were.
pub(crate) fn still_laid_out(
    session: &mut Session,
    pool: &Pool,
) -> Result<Option<Vec<Arc<Checked>>>, Errors> {
    let Some(mut from) = session.lasting.laid_out.take() else {
        return Ok(None);
    };
    let outcome = take_edited(session, &mut from, pool);
    session.lasting.laid_out = Some(from);
    outcome
}

fn take_edited(
    session: &mut Session,
    from: &mut MadeFrom,
    pool: &Pool,
) -> Result<Option<Vec<Arc<Checked>>>, Errors> {
    let Some(edited) = check_edited(session, from, pool)? else {
        return Ok(None);
    };
    let gaps = Gaps::of(&session.all_batches(), &from.checked, &edited);
    let made = results::mir(session, &gaps.wanted, pool)?;
    from.take_in(&edited);
    Ok(Some(gaps.filled(&made)))
}

/// The object, if only plain functions have changed, and no header that code has read.
pub(crate) fn updated_object(session: &mut Session, pool: &Pool) -> Result<Option<Object>, Errors> {
    let Some(mut linked) = session.lasting.object.take() else {
        return Ok(None);
    };
    let outcome = update_edited(session, &mut linked, pool);
    if !matches!(outcome, Ok(None)) {
        session.lasting.object = Some(linked);
    }
    outcome
}

fn update_edited(
    session: &mut Session,
    linked: &mut Linked,
    pool: &Pool,
) -> Result<Option<Object>, Errors> {
    let Some(edited) = check_edited(session, &linked.from, pool)? else {
        return Ok(None);
    };
    if !linked.from.has_headers(&edited, &linked.callees) {
        return Ok(None);
    }

    // Only the whole build knows which of these errors comes first.
    let (none, mentions) = (
        ForeignHeaders::none(),
        results::mentions(session, &edited.ids, pool)?,
    );
    let Ok(used) = Used::of(session, &none, mentions, &linked.reached) else {
        return Ok(None);
    };
    let keys = linked.first_read(&edited, &used);
    if build_headers(session, &none, &keys, pool).is_err() {
        return Ok(None);
    }

    let gaps = Gaps::of(&session.all_batches(), &linked.compiled, &edited);
    let (compiled, mut outside) = (results::code(session, &gaps.wanted, pool)?, Vec::new());
    for batch in &compiled {
        if !batch.failures.is_empty() {
            return Ok(None);
        }
        outside.extend_from_slice(&batch.outside);
    }
    // A caller that leaves the impls to the driver gets nothing more than they and the code need.
    if !session.given.omits_unused_impls
        && !linked.names_the_same(&session.passes, &edited, &gaps.wanted, &compiled)
    {
        return Ok(None);
    }
    let imports = more_imports(session, outside, &used, &linked.outside, pool)?;

    for id in &edited.gone {
        linked.compiled.remove(id);
    }
    linked.from.take_in(&edited);
    linked.add(&gaps.wanted, &edited.checked, &compiled, used, &imports);
    Ok(Some(object_of(&gaps.filled(&compiled), linked.imports.clone())))
}

/// Checks the batches whose MIR differs, unless other batches have read what differs. No other can have
/// an error.
fn check_edited(
    session: &mut Session,
    from: &MadeFrom,
    pool: &Pool,
) -> Result<Option<Edited>, Errors>
    ensures {
        IfOk result
          λ it. IfSome it λ edited. All (HasBatch session.new.engine.inputs) edited.ids
    }
{
    let batches = session.all_batches();
    let touched = among(&batches, &from.unknown(&batches));
    let now = results::mir(session, &touched, pool)?;
    let (mut changed, mut checked) = (HashSet::new(), Vec::new());
    for (&id, batch) in touched.iter().zip(now.iter()) {
        if from.has(id, batch) {
            continue;
        }
        if session.is_generator(id) {
            return Ok(None);
        }
        changed.insert(id);
        checked.push(batch.clone());
    }

    let mut gone: Vec<ItemId> = from.touched.iter().copied().collect();
    gone.retain(|id| session.batches.find(*id).is_none());
    let ids = among(&touched, &changed);
    let edited = Edited { ids, checked, gone };
    let Some(layouts) = from.new_layouts(session, &edited) else {
        return Ok(None);
    };
    if !session
        .claims
        .add_edited(&session.passes.scope, &edited.ids, &edited.checked)
    {
        return Ok(None);
    }
    report_all(session, &edited.checked, pool)?;
    // Only the whole build knows which type of a cycle comes first.
    if build_items(session, &layouts, pool).is_err() {
        return Ok(None);
    }
    Ok(Some(edited))
}

fn add_read(compiled: &Compiled, keys: &mut Vec<Key>)
    requires { All IsOfAnItem keys.old }
    ensures { All IsOfAnItem keys.new }
{
    'layouts: for id in &compiled.layouts {
        keys.push(Key::Layout(*id));
    }
    'headers: for id in &compiled.headers {
        keys.push(Key::Header(*id));
    }
}

fn among(batches: &[ItemId], wanted: &HashSet<ItemId>) -> Vec<ItemId>
    ensures {
        (inputs : _) → All (HasBatch inputs) batches.now → All (HasBatch inputs) result
    }
{
    let mut found = Vec::new();
    for &batch in batches {
        if wanted.contains(&batch) {
            found.push(batch);
        }
    }
    found
}
