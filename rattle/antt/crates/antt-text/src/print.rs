// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A plain printer for core terms. The kernel prints nothing: a refusal of its carries the terms that it shows, and
//! `refusal.rs`, beside this file, prints them by this. It knows the core syntax and the binder-name hints
//! and nothing else, and uses the kernel's public items only. The kernel's unit tests compile this
//! file by its path, which is why it says `antt_terms::` and never `crate::`.
//!
//! Grammar printed (lowest precedence first):
//!
//! ```text
//! t ::= λx. t | let x : t = t in t | (x : t) → t | t → t        binders, arrows (right-assoc)
//!     | (x : t) × t × …                                           the positional record type
//!                                                                 {0 : t; 1 : t; …}, flat, tighter than →
//!     | t t | the t t | Type ℓ | c {ℓ, …}                       application (left-assoc)
//!     | t.f                                                       projection
//!     | x | c | X.c | {f : t; …} | record {f = t; …} | (t)       X.c: a constructor by its sort, where
//!                                                                 another declaration in view has a c
//! ```
//!
//! Shadowed or hint-less binder names are made unique by suffixing, so the output re-parses to
//! the same de Bruijn term.

// (Not `crate::hashed::Map`, the type without iteration: the kernel's tests compile this file too, and the
// kernel cannot depend on antt-text, where that type lives. The maps and the set here are looked up and filled, and
// walked by this file's tests alone, which assert on each entry by itself.)
#![allow(clippy::disallowed_types)]

use antt_terms::syntax::{Fields, Name, Terms, Tm, TmId};
use std::collections::HashMap;
use std::sync::Arc;

/// What a pass over a term has been through: a node, with the number that the pass carries to it (how
/// many binders it has passed, or which index it looks for; 0 for a pass that carries none). A term is a
/// graph, in which one node can stand many times, and a pass that goes through a node again for the same
/// number learns nothing new. Without this record forty nodes, each holding the one before it twice, are
/// walked as a tree of 2⁴⁰ leaves.
type Walked = std::collections::HashSet<(TmId, u32), antt_terms::store::FixedState>;

/// What [`Printer::collect_fixed_names`]'s walk over a term carries.
struct Fixed<'o> {
    /// the names that binders keep off
    names: &'o mut Names,
    seen: Walked,
    /// whether the first segment of a definition's dotted name is listed too
    heads: bool,
    /// where the labels of record types are listed, if not among `names` ([`Printer::collect_fixed_names_and_labels`])
    labels: Option<&'o mut Names>,
}

impl<'o> Fixed<'o> {
    fn listing(names: &'o mut Names, heads: bool) -> Fixed<'o> {
        Fixed {
            names,
            seen: Walked::default(),
            heads,
            labels: None,
        }
    }
}

use antt_terms::published::NameWriter;

/// An argument's place in a surface name (`antt_text::atoms::HOLE`, which this file cannot name).
pub(crate) const HOLE: char = '◌';

/// The numbers under which the metavariables of a task are shown. There is one space of numbers. The holes of the text take the first numbers: each is
/// numbered by its rank among the holes, which is also its goal's number. Every other metavariable has the number of holes plus its rank among the others, in the order in which they were made. So
/// no number that is shown can be taken for a goal's when it is not one; and where the text has no hole, as in the default, a metavariable is shown by its own number.
///
/// Its copies share one list: a copy that was taken early, with a goal's record, knows of a hole that the task came to later, which a text that is printed when the task is over may show.
#[derive(Clone, Debug, Default)]
pub struct MetaNumbers {
    /// how many holes the text has
    holes: u32,
    /// The metavariables that stand for a hole of the text, rising, each with the hole's number. (A hole that is elaborated twice has two.)
    of_holes: std::sync::Arc<std::sync::RwLock<Vec<(u32, u32)>>>,
}

impl MetaNumbers {
    /// For a text that has `holes` holes, none of which has a metavariable yet.
    pub fn over(holes: u32) -> MetaNumbers {
        MetaNumbers {
            holes,
            of_holes: Default::default(),
        }
    }

    /// The metavariable `m`, the last that was made, stands for the hole of this number.
    pub fn stands_for_a_hole(&self, m: u32, number: u32) {
        let mut of_holes = self.of_holes.write().unwrap_or_else(|e| e.into_inner());
        // The list must stay sorted, because `of` searches it by halving.
        assert!(
            of_holes.last().is_none_or(|(last, _)| *last < m),
            "metavariables are told of in the order in which they are made"
        );
        of_holes.push((m, number));
    }

    /// The number under which the metavariable `m` is shown.
    pub fn of(&self, m: u32) -> u32 {
        let of_holes = self.of_holes.read().unwrap_or_else(|e| e.into_inner());
        match of_holes.binary_search_by_key(&m, |(id, _)| *id) {
            Ok(k) => of_holes[k].1,
            // (`before` of those that were made before it stand for holes)
            Err(before) => self.holes + m - before as u32,
        }
    }

    /// The metavariable `m` as it is shown: `?3`.
    pub fn shown(&self, m: u32) -> String {
        format!("?{}", self.of(m))
    }
}

pub struct Printer<'g> {
    /// [`Printer::writing_names`]; `None`: [`as_it_is`]
    names: Option<NameWriter>,
    /// [`Printer::writing_labels`]
    labels: Option<NameWriter>,
    /// [`Printer::marking_literals`]
    literals_marked: bool,
    terms: &'g Terms,
    items: antt_terms::published::Items<'g>,
    /// The enclosing definition's names for its level parameters, if known (else `α0, α1, …`).
    level_names: Vec<Arc<str>>,
    /// whether `level_names` are texts to be written as they stand
    /// ([`Printer::with_written_levels`])
    levels_written: bool,
    /// [`Printer::naming_the_levels_past_those`]
    spare_levels: Option<fn(u32) -> String>,
    /// [`Printer::numbering_the_metavariables`]
    metas: MetaNumbers,
    /// Printing recurses as deep as the term, and probes this budget like the kernel's other
    /// recursions (`stack.rs`): see [`Printer::new`].
    stack: antt_terms::StackBudget,
    /// Stop printing once the output holds this many bytes ([`Printer::with_output_cap`]): the
    /// text ends there with [`CUT_MARKER`] and nothing beneath is visited — for displays that
    /// cap their text anyway (a goal, a hover), so that a huge type is not printed whole only to
    /// be cut. A kernel refusal's terms are printed under one too ([`SHOWN_BYTES`]). `None`: print everything
    /// (`antt nf` of a core file, `antt print`, a front end's messages where it sets none).
    output_cap: Option<usize>,
    /// [`Printer::for_texts_of_at_most`]
    longest_text: Option<usize>,
    /// where in the output a capped print stopped, if it has ([`Printer::capped`] resets it per
    /// printed term and trims the text there)
    cut: std::cell::Cell<Option<usize>>,
    /// per `Pi` node met: whether its codomain mentions its variable (`(x : A) → B` rather than
    /// `A → B`) — decided for a whole Π spine in one pass from whichever of its nodes is asked
    /// first ([`Printer::pi_binder_used`]), since asking `occurs` at each binder walks the rest
    /// of the spine each time (quadratic: a 100,000-arrow type took 48 s to print a goal). A
    /// printer holds these node ids, and borrows the arena they are of.
    pi_uses: std::cell::RefCell<HashMap<TmId, bool, antt_terms::store::FixedState>>,
    /// per positional record type met: which of its fields a later field's type mentions, decided for a whole chain of pairs in one pass
    /// ([`fields_used`])
    times_uses: std::cell::RefCell<FieldsUsed>,
    /// what the passes behind `pi_uses`, `times_uses` and [`Self::fixed_names`] remember of nodes' free indices
    free: std::cell::RefCell<FreeIndices>,
    /// nodes that those passes have visited so far (the tests read it: `nodes_walked`)
    walked: std::cell::Cell<u64>,
}

/// Appended where a capped print stopped ([`Printer::with_output_cap`]); `report::cap` leaves a
/// text ending in it as it is.
pub const CUT_MARKER: &str = "…[cut: the text would exceed the display's cap]";

/// A native literal as it is written where no text of more than `longest` bytes is shown (`None`: a print of any length): in its extension's syntax, decimal for ℕ. If
/// that is longer than `longest`, `Err`: a mark that says what it is and how large, `‹nat literal of 1048577 bytes›`. The text ENDS with that mark, and is marked as
/// cut there ([`CUT_MARKER`]): so whatever asks whether a text is whole, or holds two texts against each other, is told.
///
/// A literal is written whole or not at all: the first digits of a number read as another number. A payload of more than `longest` bytes is not even written out to
/// be measured. Each byte of a payload makes a byte or more of text in `nat`'s, `char`'s and `string`'s syntax, and the decimal conversion of a megabyte takes half a
/// second, which no step counts. (Of an extension whose text is shorter than its payload, such a literal gets the mark though its text might have fitted.)
pub(crate) fn literal(
    natives: &antt_terms::native::NativeBindings,
    lit: &antt_terms::syntax::Lit,
    longest: Option<usize>,
) -> Result<String, String> {
    let Some(scalar) = natives.scalar(lit.ext) else {
        // (a printer with no view of the session's extensions, over a bare arena, can only say which extension and how many bytes)
        return Ok(format!(
            "«literal of native extension #{}, {} byte(s)»",
            lit.ext.index(),
            lit.bytes.len()
        ));
    };
    let too_long = |bytes: usize| longest.is_some_and(|longest| bytes > longest);
    let text = (!too_long(lit.bytes.len())).then(|| scalar.print(&lit.bytes));
    match text {
        Some(text) if !too_long(text.len()) => Ok(text),
        _ => Err(format!(
            "‹{} literal of {} bytes›",
            natives.name(lit.ext).unwrap_or("native"),
            lit.bytes.len()
        )),
    }
}

/// Where the printing of one term that a kernel refusal shows stops, and marks the cut: 4,096 bytes with a space and
/// [`CUT_MARKER`]. The bound is needed because a term is printed as a tree, whatever it shares: forty shared nodes can
/// print as 2⁴⁰ leaves. antt-elab's displays stop at the same place, and a compile-time check there holds the two equal.
pub const SHOWN_BYTES: usize = 4_096 - 1 - CUT_MARKER.len();

/// The names taken while a term is printed — the enclosing definition's level parameters, the
/// fixed names the term mentions, then one per variable in scope, by de Bruijn level — and what
/// it takes to choose a binder's printed name without scanning them: for every base name, how
/// many taken names ARE the base and which suffixes of it are in use (`x'` is 1, `x''` is 2,
/// `xk` is k ≥ 3), so that [`Names::fresh`] is the base if free, else one past the highest
/// suffix in use; and which positions hold exactly it, so that how many names hide a name is a
/// search ([`Names::held_from`]). Names are pushed and popped as the printer passes binders; a name can also be
/// taken with no position ([`Names::reserve`]) or replaced in place ([`Names::rename`]) — both
/// undoably, rolled back to a [`Names::mark`] or with the pop of the innermost name of the time.
/// (The printer itself only pushes, pops and asks for fresh names. The undoable half is for
/// `live_scope.rs` in `antt-elab`, which keeps a context's names in this table and prints
/// through it.) Everything is O(1) per name, up to hashing it, the suffixes one base carries (a sorted
/// map: logarithmic in their number) and the positions that hold one exact name (a sorted list, in which a
/// name replaced in place is inserted or removed: few, since binders' names are made to differ); scanning instead made each print quadratic in the depth
/// of the scope it starts under, and hover information for a file — one print per identifier —
/// cubic.
#[derive(Clone, Default)]
pub struct Names {
    names: Vec<Arc<str>>,
    /// every base met so far (a taken name, or a name read as base + suffix), interned
    base_ids: HashMap<Arc<str>, u32, antt_terms::store::FixedState>,
    bases: Vec<Base>,
    /// what to restore, oldest first: a name reserved without a position, a positional name
    /// replaced in place
    undo: Vec<Undo>,
    /// per name in `names`: `undo.len()` before it was pushed
    marks: Vec<usize>,
    /// the positions holding each exact name PLACED by rename/reassign, innermost last (pushed
    /// names — the printer's binders, a scope's level parameters — and the placeholders `_` and
    /// `‹hidden›` are not tracked)
    positions: HashMap<Arc<str>, Vec<usize>, antt_terms::store::FixedState>,
    /// the positions that hold a name with a hole, in order ([`Names::holed_from`])
    holed: Vec<usize>,
    /// the positions that hold a LABEL `_`, in order ([`Names::push_label`]). The placeholder `_`, of a binder that is not written, stands at none of them
    underscore_labels: Vec<usize>,
}

#[derive(Clone)]
enum Undo {
    /// a name taken with no position ([`Names::reserve`])
    Reserved(Arc<str>),
    /// position `i` held this name before [`Names::rename`]
    Renamed(usize, Arc<str>),
}

/// Per base: how many taken names ARE the base, the suffixes of it in use with their
/// multiplicities, ascending (`x'` is 1, `x''` is 2, `xk` is k ≥ 3), and the positions that hold exactly the base,
/// ascending ([`Names::held_from`]; none is kept for the placeholders `_` and `‹hidden›`).
#[derive(Clone, Default)]
struct Base {
    taken: u32,
    suffixes: std::collections::BTreeMap<u64, u32>,
    held: Vec<usize>,
}

/// Suffixes from this one on are not counted, so that counting on from the highest cannot overflow. A name with such a suffix may be taken, so [`Names::fresh`] goes on from a name at this bound.
const COUNTED_BELOW: u64 = 1 << 63;

impl Names {
    /// The names that `levels` take, one position each. A level's name may come with its marks, `«in»`, and a binder's has none.
    pub fn of_levels(levels: &[Arc<str>]) -> Names {
        let mut taken = Names::default();
        for level in levels {
            let unmarked = (level.strip_prefix('«')).and_then(|it| it.strip_suffix('»'));
            taken.push(unmarked.map_or_else(|| Arc::clone(level), Arc::from));
        }
        taken
    }

    pub fn len(&self) -> usize {
        self.names.len()
    }

    #[cfg(test)]
    pub(crate) fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// How many times `name` itself is taken (positions, reservations).
    pub fn count_of(&self, name: &str) -> u32 {
        self.base_ids
            .get(name)
            .map_or(0, |&id| self.bases[id as usize].taken)
    }

    /// Whether `name` itself is taken.
    pub fn contains(&self, name: &str) -> bool {
        self.base_ids
            .get(name)
            .is_some_and(|&id| self.bases[id as usize].taken > 0)
    }

    fn base_id(&mut self, base: &str) -> u32 {
        match self.base_ids.get(base) {
            Some(&id) => id,
            None => {
                let id = self.bases.len() as u32;
                self.bases.push(Base::default());
                self.base_ids.insert(Arc::from(base), id);
                id
            }
        }
    }

    /// Every way a later `fresh` could read `s` as base + suffix — primes, or a decimal suffix
    /// ≥ 3 with no leading zero that fits u64 (so at most 20 digits): (base, suffix) pairs.
    ///
    /// After a hole or a number a decimal suffix has a prime before it, so `x◌'3` is suffix 3 of `x◌` as well as of `x◌'` ([`Names::suffixed`]).
    pub fn readings(s: &str, f: &mut dyn FnMut(&str, u64)) {
        if let Some(base) = s.strip_suffix("''") {
            f(base, 2);
        }
        if let Some(base) = s.strip_suffix('\'') {
            f(base, 1);
        }
        let digits = s.len() - s.trim_end_matches(|c: char| c.is_ascii_digit()).len();
        for j in 1..=digits.min(20) {
            let (base, rest) = s.split_at(s.len() - j);
            if !rest.starts_with('0')
                && let Ok(k) = rest.parse::<u64>()
                && k >= 3
            {
                f(base, k);
                if let Some(primed) = base.strip_suffix('\'').filter(|it| wants_a_prime(it)) {
                    f(primed, k);
                }
            }
        }
    }

    /// How many of the positions from `nearer` on hold exactly `name`: a search in the few positions that do, not a look
    /// through all of them. Of `_` only the labels count: as a placeholder it hides nothing. (The positions of `‹hidden›` are not kept: the names are looked
    /// through.)
    pub fn held_from(&self, name: &str, nearer: usize) -> usize {
        if name == "_" {
            let labels = &self.underscore_labels;
            return labels.len() - labels.partition_point(|&p| p < nearer);
        }
        if !Self::tracked(name) {
            let from = nearer.min(self.names.len());
            return self.names[from..].iter().filter(|n| &***n == name).count();
        }
        self.base_ids.get(name).map_or(0, |&id| {
            let held = &self.bases[id as usize].held;
            held.len() - held.partition_point(|&p| p < nearer)
        })
    }

    /// Whether `name` is taken by levels, the first `levels` names, and by nothing else. A variable that a text writes so keeps the name: levels are read apart from terms.
    pub fn held_by_a_level_alone(&self, levels: usize, name: &str) -> bool {
        let held = self.names[..levels]
            .iter()
            .filter(|level| ***level == *name);
        let held = held.count();
        held > 0 && held == self.count_of(name) as usize
    }

    /// The names with a hole at the positions from `nearer` on: all that can be an operator's, and so have parts. Few names are such. It is
    /// asked for each operator that is written and each binder that is named, so it must be cheap.
    pub fn holed_from(&self, nearer: usize) -> impl Iterator<Item = &str> {
        let from = self.holed.partition_point(|&p| p < nearer);
        self.holed[from..].iter().map(|&p| &*self.names[p])
    }

    /// Count `name` in, at the position `at` if it has one: its own base taken once more, and each of its readings'
    /// suffixes in use once more (`fresh` never asks for the empty base, and a suffix from [`COUNTED_BELOW`] on is not counted).
    fn take(&mut self, name: &str, at: Option<usize>) {
        let id = self.base_id(name);
        self.bases[id as usize].taken += 1;
        if let Some(i) = at.filter(|_| Self::tracked(name)) {
            let held = &mut self.bases[id as usize].held;
            held.insert(held.partition_point(|&p| p < i), i);
            if name.contains(HOLE) {
                let among = self.holed.partition_point(|&p| p < i);
                self.holed.insert(among, i);
            }
        }
        Self::readings(name, &mut |b, k| {
            if b.is_empty() || k >= COUNTED_BELOW {
                return;
            }
            let id = self.base_id(b);
            *self.bases[id as usize].suffixes.entry(k).or_default() += 1;
        });
    }

    /// Undo [`Self::take`].
    fn release(&mut self, name: &str, at: Option<usize>) {
        let id = self.base_id(name);
        let taken = &mut self.bases[id as usize].taken;
        *taken = taken.saturating_sub(1);
        if let Some(i) = at.filter(|_| Self::tracked(name)) {
            let held = &mut self.bases[id as usize].held;
            held.remove(held.binary_search(&i).expect("the position held the name"));
            if name.contains(HOLE) {
                let among = self.holed.binary_search(&i);
                (self.holed).remove(among.expect("the position held the name"));
            }
        }
        Self::readings(name, &mut |b, k| {
            if b.is_empty() || k >= COUNTED_BELOW {
                return;
            }
            let id = self.base_id(b);
            let sfx = &mut self.bases[id as usize].suffixes;
            if let Some(c) = sfx.get_mut(&k) {
                *c -= 1;
                if *c == 0 {
                    sfx.remove(&k);
                }
            }
        });
    }

    /// Take `name` (the innermost binder's, until popped). Not entered in `positions`: the printer
    /// pushes and pops a name per binder it passes, and only names PLACED ([`Names::rename`],
    /// [`Names::reassign`]) are ever looked up by [`Names::holder`].
    pub fn push(&mut self, name: Arc<str>) {
        self.marks.push(self.undo.len());
        self.take(&name, Some(self.names.len()));
        self.names.push(name);
    }

    /// [`Names::push`] of a label of a record type, or of a declared record's field. In core text it binds whatever its spelling, so a label `_` hides what else is
    /// spelled `_` (docs/listing.md, "What a name means in core text").
    pub fn push_label(&mut self, name: Arc<str>) {
        if &*name == "_" {
            self.underscore_labels.push(self.names.len());
        }
        self.push(name);
    }

    /// Whether a text can mean the name at position `i`: not the placeholder `_` of a binder that is not written.
    pub fn can_be_meant(&self, i: usize) -> bool {
        &*self.names[i] != "_" || self.underscore_labels.binary_search(&i).is_ok()
    }

    fn tracked(name: &str) -> bool {
        name != "_" && name != "‹hidden›"
    }

    fn track(&mut self, i: usize, name: &Arc<str>) {
        if Self::tracked(name) {
            self.positions.entry(name.clone()).or_default().push(i);
        }
    }

    fn untrack(&mut self, i: usize, name: &str) {
        if Self::tracked(name)
            && let Some(v) = self.positions.get_mut(name)
        {
            if v.last() == Some(&i) {
                v.pop();
            } else {
                v.retain(|&p| p != i);
            }
        }
    }

    /// The innermost PLACED position displaying exactly `name` (a binder's decided name; not a
    /// pushed one).
    pub fn holder(&self, name: &str) -> Option<usize> {
        self.positions.get(name).and_then(|v| v.last().copied())
    }

    /// Take `name` unless it already is (the fixed names: each once, in first-met order). Not
    /// paired with a [`Names::pop`] — a caller cannot tell whether it pushed.
    pub fn push_new(&mut self, name: Arc<str>) {
        if !self.contains(&name) {
            self.push(name);
        }
    }

    /// Release the innermost name (and undo every reservation and rename made since it was
    /// pushed).
    pub fn pop(&mut self) {
        let mark = *self.marks.last().expect("a mark per name");
        // (renames since this push may concern this very position: undo them first)
        self.rollback(mark);
        let name = self.names.pop().expect("pop of an empty name scope");
        if self.underscore_labels.last() == Some(&self.names.len()) {
            self.underscore_labels.pop();
        }
        self.marks.pop();
        self.untrack(self.names.len(), &name);
        self.release(&name, Some(self.names.len()));
    }

    /// A point to roll reservations and renames back to ([`Names::rollback`]); valid until a
    /// name pushed before it is popped.
    pub fn mark(&self) -> usize {
        self.undo.len()
    }

    /// Make everything logged so far permanent with respect to POPS: every name's mark moves to
    /// now, so popping a name undoes only what came after this point (a scope settled in one
    /// batch keeps its names when binders above are popped). O(names).
    pub fn seal_marks(&mut self) {
        let now = self.undo.len();
        self.marks.fill(now);
    }

    /// Undo every reservation and rename made since `mark`.
    pub fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop().expect("longer than the mark") {
                Undo::Reserved(name) => self.release(&name, None),
                Undo::Renamed(i, old) => {
                    self.track(i, &old);
                    let cur = std::mem::replace(&mut self.names[i], old.clone());
                    self.untrack(i, &cur);
                    self.release(&cur, Some(i));
                    self.take(&old, Some(i));
                }
            }
        }
    }

    /// Release back to `len` names.
    pub fn truncate(&mut self, len: usize) {
        while self.names.len() > len {
            self.pop();
        }
    }

    /// Take `name` without a position and WITHOUT logging it: the caller keeps it in step
    /// itself ([`Names::unreserve_quiet`]); rollbacks and pops leave it alone.
    pub fn reserve_quiet(&mut self, name: &str) {
        self.take(name, None);
    }

    /// Undo [`Names::reserve_quiet`].
    pub fn unreserve_quiet(&mut self, name: &str) {
        self.release(name, None);
    }

    /// Take `name` WITHOUT a position — no variable prints as it, but no binder may take it
    /// either (a global the printed term mentions, say) — until rolled back past this point or
    /// the innermost positional name is popped.
    pub fn reserve(&mut self, name: &str) {
        self.take(name, None);
        self.undo.push(Undo::Reserved(Arc::from(name)));
    }

    /// Re-decide a group of positions together: every position in `clear` gives its name up
    /// first (so none stands in another's way), then each position in `order` takes the name
    /// `decide` gives it against the table as it then stands. Only the positions whose name
    /// CHANGED are logged for undo (and only if `log`) — re-deciding a thousand namesakes of
    /// which two move costs two log entries, not two thousand. Returns the names that moved,
    /// old and new.
    pub fn reassign(
        &mut self,
        clear: &[usize],
        order: &[usize],
        log: bool,
        mut decide: impl FnMut(&Names, usize) -> Arc<str>,
    ) -> Vec<Arc<str>> {
        let mut old: Vec<(usize, Arc<str>)> = Vec::with_capacity(clear.len());
        for &i in clear {
            let o = std::mem::replace(&mut self.names[i], Arc::from("‹hidden›"));
            self.untrack(i, &o);
            self.release(&o, Some(i));
            self.take("‹hidden›", Some(i));
            old.push((i, o));
        }
        for &i in order {
            let new = decide(self, i);
            let cur = std::mem::replace(&mut self.names[i], new.clone());
            self.untrack(i, &cur);
            self.release(&cur, Some(i));
            self.track(i, &new);
            self.take(&new, Some(i));
        }
        // the names that moved, old and new (for the caller to follow where they read)
        let mut moved: Vec<Arc<str>> = Vec::new();
        for (i, o) in old {
            if self.names[i] != o {
                moved.push(o.clone());
                moved.push(self.names[i].clone());
                if log {
                    self.undo.push(Undo::Renamed(i, o));
                }
            }
        }
        moved
    }

    /// Give position `i` (0-based over ALL names, floor included) the name `new` instead of the
    /// one it has, undoably: rolled back — or popped past the innermost name at the time — it
    /// has its old name again. For a binder whose display name an inner binder takes over.
    pub fn rename(&mut self, i: usize, new: Arc<str>) {
        let old = std::mem::replace(&mut self.names[i], new.clone());
        self.untrack(i, &old);
        self.release(&old, Some(i));
        self.track(i, &new);
        self.take(&new, Some(i));
        self.undo.push(Undo::Renamed(i, old));
    }

    /// The base [`Names::fresh`] works from for the hint `base`.
    pub fn base_of(base: Arc<str>) -> Arc<str> {
        if base.is_empty() || &*base == "_" {
            "x".into()
        } else {
            base
        }
    }

    /// `base` with the suffix `next` (1 or more), as [`Names::fresh`] writes it. After a hole the suffix is an atom by itself, and a numeral is no atom of a name:
    /// `x◌3` is no name. So there it is `x◌'3`, and after a number `0'3`.
    pub fn suffixed(base: &str, next: u64) -> Arc<str> {
        match next {
            1 => format!("{base}'").into(),
            2 => format!("{base}''").into(),
            k if wants_a_prime(base) => format!("{base}'{k}").into(),
            k => format!("{base}{k}").into(),
        }
    }

    /// A name for binder hint `base` that nothing taken uses: `base` itself if free, else
    /// `base'`, `base''`, then `base3`, `base4`, … (after a hole `base'3`: [`Names::suffixed`]) — one past the highest suffix that is counted on
    /// that base, so a nest of binders all hinted `x` prints `x x' x'' x3 x4 …`. An empty hint or
    /// `_` becomes `x`.
    pub fn fresh(&self, base: Arc<str>) -> Arc<str> {
        let mut name = Self::base_of(base);
        while let Some(b) = self.base_ids.get(&name).map(|&id| &self.bases[id as usize])
            && b.taken > 0
        {
            let next = b.suffixes.last_key_value().map_or(1, |(&k, _)| k + 1);
            name = Self::suffixed(&name, next);
            if next < COUNTED_BELOW {
                break;
            }
        }
        name
    }

    /// The suffixes of `base` in use, highest first, each with how many taken names carry it.
    pub fn suffixes_of(&self, base: &str) -> impl Iterator<Item = (u64, u32)> + '_ {
        let base = self.base_ids.get(base).map(|&id| &self.bases[id as usize]);
        (base.into_iter()).flat_map(|b| b.suffixes.iter().rev().map(|(&k, &c)| (k, c)))
    }
}

/// How a name is written where no format says: as it is, but for a number, which core text quotes, `"0"`. Bare, it would be read as a numeral.
pub fn as_it_is(name: &str) -> std::borrow::Cow<'_, str> {
    match !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit()) {
        true => format!("\"{name}\"").into(),
        false => name.into(),
    }
}

/// [`as_it_is`] for a field's name: a plain number stands bare.
pub(crate) fn a_label_as_it_is(name: &str) -> std::borrow::Cow<'_, str> {
    match is_a_place(name) {
        true => name.into(),
        false => as_it_is(name),
    }
}

fn is_a_place(name: &str) -> bool {
    name.parse().is_ok_and(|k: u32| k.to_string() == name)
}

/// Whether a decimal suffix has a prime before it behind `base` ([`Names::suffixed`]).
fn wants_a_prime(base: &str) -> bool {
    base.ends_with(HOLE) || base.bytes().all(|b| b.is_ascii_digit())
}

impl std::ops::Index<usize> for Names {
    type Output = Arc<str>;
    fn index(&self, i: usize) -> &Arc<str> {
        &self.names[i]
    }
}

/// Display names for a whole scope, settled once by [`Printer::scope`] and reused by
/// [`Printer::term_in`] for every term printed in that scope (the core text front end's `print`;
/// the surface elaborator keeps its names live instead: `live_scope.rs` in `antt-elab`).
pub struct Scope {
    taken: Names,
    floor: usize,
}

impl Scope {
    /// The display name of the binder at de Bruijn LEVEL `lvl` (`lvl` below the scope's length,
    /// or this panics).
    pub fn name(&self, lvl: usize) -> &str {
        &self.taken[self.floor.saturating_add(lvl)]
    }

    /// How many binders the scope names.
    pub(crate) fn depth(&self) -> usize {
        self.taken.len() - self.floor
    }
}

/// Binding strength of a printed form, for parenthesization (weakest first).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    /// λ, let, →
    Binder,
    /// `A × B`, the positional record type: tighter than `→`, looser than everything else
    Times,
    /// the cofibration connectives, loosest first: ∨, then ∧, then an equation (the text
    /// format's grammar: cof ::= conj (∨ conj)*, conj ::= eqn (∧ eqn)*)
    Or,
    And,
    Eqn,
    /// application, `the`, `Type ℓ`, and `c {ℓ̄}` (which reads like an application)
    App,
    /// projection: binds tighter than application, so `f x.g` is `f (x.g)` and `(f x).g`
    /// needs its parentheses
    Proj,
    /// variables, plain references, bracketed forms
    Atom,
}

/// At which precedence the head of an application, or of `@`, is printed. `Type ℓ` and an extension
/// type would take what follows them for their own, so as a head they get parentheses. (Such a head
/// is ill typed. It can still stand in an accepted item, under a face that cannot hold:
/// `docs/kernel/cubical.md`, "Dead positions".) A point constructor as a head gets its parentheses from [`Printer::in_parentheses`].
fn head_prec(head: Tm) -> Prec {
    match head {
        Tm::Type(_) | Tm::Ext(..) => Prec::Atom,
        _ => Prec::App,
    }
}

impl<'g> Printer<'g> {
    /// A printer that probes `stack`, the budget of the thread that prints. A term too deep for it
    /// unwinds with the resource-limit payload instead of overflowing the stack. Inside a task the
    /// task's catch takes that unwind; a caller outside any task catches it around the print
    /// (`store::catch_resource_limit`). With [`antt_terms::StackBudget::UNLIMITED`] nothing is probed and
    /// nothing unwinds, and a term deeper than the thread's stack overflows it, which aborts the
    /// process. (The used-binder decision on Π codomains, `pi_binder_used` over
    /// [`FreeIndices`], is a worklist and takes no stack.)
    ///
    /// # Panics
    /// In every build, on a budget that was measured on another thread
    /// ([`antt_terms::StackBudget::check_thread`]).
    pub fn new(
        terms: &'g Terms,
        items: antt_terms::published::Items<'g>,
        stack: antt_terms::StackBudget,
    ) -> Printer<'g> {
        stack.check_thread();
        Printer {
            names: items.name_writer(),
            labels: None,
            literals_marked: false,
            terms,
            items,
            level_names: Vec::new(),
            levels_written: false,
            spare_levels: None,
            stack,
            output_cap: None,
            metas: Default::default(),
            longest_text: None,
            cut: std::cell::Cell::new(None),
            pi_uses: Default::default(),
            times_uses: Default::default(),
            free: Default::default(),
            walked: std::cell::Cell::new(0),
        }
    }

    /// How many term nodes this printer's passes over Π spines, tuple chains and labeled record types ([`Self::pi_binder_used`],
    /// [`fields_used`], [`Self::fixed_names`]'s look at each field) have visited in all: the same on any machine, so the tests that hold those passes linear read it.
    #[cfg(test)]
    #[allow(dead_code)] // (the kernel's unit tests call it)
    pub(crate) fn nodes_walked(&self) -> u64 {
        self.walked.get()
    }

    /// Print one term into `out` through `f` under the output cap, if any. The cut state starts
    /// fresh; afterward, if the print stopped or the text outgrew the cap anyway (a run of
    /// binders or arguments is written without re-entering [`Printer::go`]), the text is cut back
    /// to the cap — at most `cap` bytes of it, trailing space trimmed — and ends with
    /// [`CUT_MARKER`]: the bound holds by construction, whatever the unwinding printer appended.
    fn capped(&self, out: &mut String, f: impl FnOnce(&mut String)) {
        self.cut.set(None);
        let start = out.len();
        // (`go` compares the output's whole length with the cap: every print starts empty)
        debug_assert!(start == 0 || self.output_cap.is_none());
        f(out);
        // (a print with no cap stops too, at a literal that is too long to be written: [`literal`])
        let stopped = self.cut.take();
        let most = self.output_cap.map_or(usize::MAX, |cap| start + cap);
        if stopped.is_some() || out.len() > most {
            let mut end = stopped.unwrap_or(usize::MAX).min(most).min(out.len());
            while !out.is_char_boundary(end) {
                end -= 1;
            }
            out.truncate(end);
            let kept = out[start..].trim_end().len();
            out.truncate(start + kept);
            out.push(' ');
            out.push_str(CUT_MARKER);
        }
    }

    /// Stop after `bytes` bytes of output, ending the text with [`CUT_MARKER`] (see the field).
    #[must_use]
    pub fn with_output_cap(mut self, bytes: usize) -> Printer<'g> {
        self.output_cap = Some(bytes);
        self
    }

    /// Whoever shows this printer's texts shows none of more than `bytes` bytes, in any of their displays. So a native literal that is longer than that is not
    /// written out: [`literal`]. It serves a print that has no cap of its own, whose text is cut later. Of this bound and the print's cap the lesser counts.
    #[must_use]
    pub fn for_texts_of_at_most(mut self, bytes: usize) -> Printer<'g> {
        self.longest_text = Some(bytes);
        self
    }

    /// Whether the `Pi` node `t`'s codomain mentions its bound variable. Decided for the whole
    /// spine of Π's starting at `t` the first time any node of it is asked, in one pass: each
    /// domain, and the final codomain, is walked once ([`FreeIndices`]) and every free index
    /// that reaches a binder of the spine marks that binder used — where [`occurs`] per binder
    /// walked the rest of the spine each time. Linear in the spine's size.
    pub(crate) fn pi_binder_used(&self, t: TmId) -> bool {
        if let Some(&u) = self.pi_uses.borrow().get(&t) {
            return u;
        }
        let ts = self.terms;
        if !matches!(ts.get(t), Tm::Pi(..)) {
            return false;
        }
        // the spine: t = Π x₀:A₀. Π x₁:A₁. … . R — Aₖ under k of its binders, R under all n
        let mut spine: Vec<(TmId, TmId)> = Vec::new(); // (node, domain)
        let mut cur = t;
        while let Tm::Pi(_, a, b) = ts.get(cur) {
            spine.push((cur, a));
            cur = b;
        }
        let n = spine.len();
        let mut used = vec![false; n];
        let mut mark = |under: usize, sub: TmId| {
            let (free, visited) = self.free.borrow_mut().of(ts, sub, under as u32);
            self.walked.set(self.walked.get() + visited);
            for k in free {
                // index k under `under` of the spine's binders is binder (under − 1 − k)
                if (k as usize) < under {
                    used[under - 1 - k as usize] = true;
                }
            }
        };
        // (the outermost domain is under none of the spine's binders: nothing in it can mark one,
        // so it is not walked — which keeps a Π nested in DOMAIN position, `((… → C) → C) → C`,
        // linear too: each level is a spine of one whose only domain is the level below)
        for (d, &(_, a)) in spine.iter().enumerate().skip(1) {
            mark(d, a);
        }
        mark(n, cur);
        let mut memo = self.pi_uses.borrow_mut();
        for (d, &(node, _)) in spine.iter().enumerate() {
            memo.insert(node, used[d]);
        }
        used[0]
    }

    /// Write every name (a global's, a binder's, a field's, a level parameter's) through `write`: the
    /// escaping of the format this printer's text is meant to be read back by. The kernel takes
    /// any string for a name; which names a format can spell bare, and how it spells the rest, is
    /// the format's affair (the core text format's: `antt_text::names`).
    #[must_use]
    pub fn writing_names(mut self, write: NameWriter) -> Printer<'g> {
        self.names = Some(write);
        self
    }

    /// Write a field's name through `write` where the field is declared, given or projected, for a format
    /// that spells a name otherwise there. Without this it is written as a name is, but for a number, `0`.
    #[must_use]
    pub fn writing_labels(mut self, write: NameWriter) -> Printer<'g> {
        self.labels = Some(write);
        self
    }

    /// Write a native literal as `\nat 5`: a backslash, its extension's name, and the literal as the extension writes it. For core text, where
    /// the extension's own syntax means something else: `"x"` is the name `x`, and `0` and `1` are the interval's ends. No name and no other term is
    /// written with a bare backslash (`docs/listing.md`, "Names"), so the literal can be taken for nothing else.
    #[must_use]
    pub fn marking_literals(mut self) -> Printer<'g> {
        self.literals_marked = true;
        self
    }

    /// `name` as this printer writes it ([`Printer::writing_names`]).
    fn q<'s>(&self, name: &'s str) -> std::borrow::Cow<'s, str> {
        self.names.unwrap_or(as_it_is)(name)
    }

    /// A field's name as this printer writes it where the field is declared, given or projected.
    fn label<'s>(&self, name: &'s str) -> std::borrow::Cow<'s, str> {
        match self.labels {
            Some(write) => write(name),
            None if is_a_place(name) => name.into(),
            None => self.q(name),
        }
    }

    /// [`Printer::new`] over everything a [`antt_terms::Globals`] has admitted. `stack` is the printing
    /// thread's budget, which need not be `g`'s: what a session admitted may be printed on a thread
    /// other than the one that its tasks ran on.
    pub fn of(g: &'g antt_terms::Globals, stack: antt_terms::StackBudget) -> Printer<'g> {
        Printer::new(g.terms(), g.items(), stack)
    }

    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> String {
        match self
            .items
            .data(s.data)
            .and_then(|d| d.sorts.get(s.sort as usize))
        {
            Some(sd) => sd.name.to_string(),
            None => format!("<data #{}.{}>", s.data.0, s.sort),
        }
    }

    fn record_name(&self, r: antt_terms::syntax::RecordId) -> String {
        match self.items.record(r) {
            Some(rd) => rd.name.to_string(),
            None => format!("<record #{}>", r.0),
        }
    }

    /// How a use of `name` is written. A bare name means the nearest binding of its spelling. Some names cannot be
    /// renamed (a label, a declared field, the `*` of a `λ [φ].`), so one can hide another name, or a global. A
    /// hidden name carries a mark, `c@k`: pass over the `k` ≥ 1 names from position `nearer` on that are spelled
    /// like it (docs/listing.md, "What a name means in core text"). `_` as a rule stands for a binder that is not written,
    /// and hides nothing; a label `_` hides as any label does ([`Names::held_from`]).
    /// `alone` is how often the spelling is taken with nothing hiding it, when each fixed name of the term is
    /// entered once (a global: that entry; a label: that and its own place). Only above that is it asked which
    /// positions hold it. This is safe because whoever began the print has entered the term's fixed names
    /// ([`Printer::collect_fixed_names`]), every label and `*` among them; entered more than once, they cost that search.
    fn marked(&self, names: &Names, nearer: usize, alone: u32, name: &str) -> String {
        let k = match names.count_of(name) > alone {
            true => names.held_from(name, nearer),
            false => 0,
        };
        match k {
            0 => self.q(name).into_owned(),
            k => format!("{}@{k}", self.q(name)),
        }
    }

    /// A constructor's printed name: bare, or by its sort — `X.c` — when another declaration in
    /// view has a constructor so named ([`antt_terms::published::Items::con_name_shared`]), so that the text
    /// denotes this constructor again (`docs/kernel/signatures.md`, "Names").
    fn con_name(&self, c: antt_terms::syntax::ConRef, names: &Names, floor: usize) -> String {
        match self
            .items
            .data(c.data)
            .and_then(|d| Some((d, d.cons.get(c.con as usize)?)))
        {
            Some((d, cd)) if self.items.con_name_shared(c) => {
                format!(
                    "{}.{}",
                    self.marked(names, floor, 1, &d.sorts[cd.sort as usize].name),
                    self.q(&cd.name)
                )
            }
            Some((_, cd)) => self.marked(names, floor, 1, &cd.name),
            None => format!("<con #{}.{}>", c.data.0, c.con),
        }
    }

    /// The names a printed constructor takes from binders: its own and, when it is written by its
    /// sort, the sort's (a binder printed `ℕ` would capture `ℕ.zero`).
    fn con_fixed_names(&self, c: antt_terms::syntax::ConRef, to: &mut Fixed<'_>) {
        if let Some((d, cd)) = self
            .items
            .data(c.data)
            .and_then(|d| Some((d, d.cons.get(c.con as usize)?)))
        {
            to.names.push_new(cd.name.clone());
            if self.items.con_name_shared(c) {
                to.names.push_new(d.sorts[cd.sort as usize].name.clone());
            }
        }
    }

    fn level_args_suffix(&self, args: antt_terms::syntax::LevelArgs, out: &mut String) {
        if !args.is_empty() {
            out.push_str(" {");
            for i in 0..args.len() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&self.level(&self.terms.level_arg(args, i)));
            }
            out.push('}');
        }
    }

    /// Print a metavariable as `metas` shows it ([`crate::copy::Copier::numbering_the_metavariables`]).
    pub fn numbering_the_metavariables(mut self, metas: MetaNumbers) -> Printer<'g> {
        self.metas = metas;
        self
    }

    /// Print level parameters by these names (position `i` ↦ `names[i]`).
    pub fn with_level_names(mut self, names: Vec<Arc<str>>) -> Printer<'g> {
        self.level_names = names;
        self.levels_written = false;
        self
    }

    /// [`Printer::with_level_names`] with texts to be written as they stand, not names to be put
    /// through the name-writer: for a caller not all of whose entries are names (the elaborator
    /// shows a level meta in a parameter's place: `?ℓ3` unsolved, `2` solved). Binders keep off
    /// these texts as they keep off level names, compared as they stand: a binder that spells a
    /// level's name, where the written form differs from the name, gets no prime (looks only:
    /// levels have a namespace of their own).
    #[must_use]
    pub fn with_written_levels(mut self, texts: Vec<Arc<str>>) -> Printer<'g> {
        self.level_names = texts;
        self.levels_written = true;
        self
    }

    /// Name a level parameter past the end of the names as `name` says, which is told how far past it stands: 0 for the first
    /// (`Copier::naming_the_levels_past_those`). Without it such a parameter is `α` and its position.
    #[must_use]
    pub fn naming_the_levels_past_those(mut self, name: fn(u32) -> String) -> Printer<'g> {
        self.spare_levels = Some(name);
        self
    }

    fn level(&self, l: &antt_terms::level::Level) -> String {
        l.show_with(&|a| match self.level_names.get(a.0 as usize) {
            Some(n) if self.levels_written => n.to_string(),
            Some(n) => self.q(n).into_owned(),
            None => match self.spare_levels {
                Some(name) => name(a.0 - self.level_names.len() as u32),
                None => format!("α{}", a.0),
            },
        })
    }

    /// Print `t` in a scope whose variables (outermost first) have the given name hints.
    pub fn term(&self, scope: &[Name], t: TmId) -> String {
        // Names a binder must not take, or a reference to it would read as something else:
        // every definition `t` mentions, every record field name in `t`, and the `*` of a `λ [φ].` (they
        // cannot be renamed, so binders get out of their way). Enclosing binders are avoided as we go.
        // level parameters live in their own namespace, but a binder printed as `x` under
        // `Type x` reads as capture, so they are avoided too
        let mut taken = Names::of_levels(&self.level_names);
        self.collect_fixed_names(t, &mut taken);
        let floor = taken.len();
        for &x in scope {
            let fresh = self.fresh(&taken, x);
            taken.push(fresh);
        }
        let mut out = String::new();
        self.capped(&mut out, |out| {
            self.go(&mut taken, floor, t, Prec::Binder, out)
        });
        out
    }

    /// Display names for `scope` (outermost first), settled once so that several terms over one
    /// context — a goal and the types of its context — name each binder alike: every `Some`
    /// hint made fresh against the names settled before it and against the fixed names
    /// ([`Printer::collect_fixed_names`]) of all of `terms`; a `None` entry is a binder none of `terms`
    /// mentions, which takes no name (a reference to it would print as `‹hidden›`). The
    /// positions in `first` are settled first, in that order (the binders the reader can write,
    /// innermost first, so that THEY keep their names as written and a shadowed or unwritable
    /// binder takes the prime); the rest follow outermost first, and those in `late` after all
    /// of them (binders named only because something mentions them: settling them last keeps
    /// every other binder's name the same whether or not they are). `reserved` are names no
    /// binder may take besides the fixed names of `terms`. Print with [`Printer::term_in`].
    pub fn scope(
        &self,
        scope: &[Option<Name>],
        first: &[usize],
        late: &[usize],
        reserved: &[Arc<str>],
        terms: &[TmId],
    ) -> Scope {
        let mut taken = Names::of_levels(&self.level_names);
        for r in reserved {
            taken.push_new(r.clone());
        }
        for &t in terms {
            self.collect_fixed_names(t, &mut taken);
        }
        let floor = taken.len();
        // decide the names in priority order against a scratch copy (pushed in that order, which
        // `fresh` does not mind), then take them in positional order, which printing needs
        let mut is_first = vec![false; scope.len()];
        for &k in first {
            if let Some(f) = is_first.get_mut(k) {
                *f = true;
            }
        }
        let mut is_late = vec![false; scope.len()];
        for &k in late {
            if let Some(f) = is_late.get_mut(k) {
                *f = true;
            }
        }
        let order = first
            .iter()
            .copied()
            .chain((0..scope.len()).filter(|&k| !is_first[k] && !is_late[k]))
            .chain(late.iter().copied().filter(|&k| !is_first[k]));
        let mut scratch = taken.clone();
        let mut decided: Vec<Option<Arc<str>>> = vec![None; scope.len()];
        for k in order {
            if let Some(Some(x)) = scope.get(k)
                && decided[k].is_none()
            {
                let n = scratch.fresh(self.terms.name_str(*x));
                scratch.push(n.clone());
                decided[k] = Some(n);
            }
        }
        // (no identifier is `‹hidden›`, so the placeholder collides with nothing printed)
        for d in decided {
            taken.push(d.unwrap_or_else(|| Arc::from("‹hidden›")));
        }
        Scope { taken, floor }
    }

    /// Print `t` in a scope settled by [`Printer::scope`]. Copies the scope's names (O(depth));
    /// the surface elaborator, which prints many terms over one deep context, keeps them live.
    pub fn term_in(&self, scope: &Scope, t: TmId) -> String {
        self.term_in_at(scope, scope.depth(), t)
    }

    /// Print `t`, a term over the first `depth` binders of `scope` only (one kept from a
    /// shallower point of the same context), by those binders' settled names.
    ///
    /// # Panics
    /// If `depth` is more than the scope's.
    pub fn term_in_at(&self, scope: &Scope, depth: usize, t: TmId) -> String {
        let binders = scope.depth();
        assert!(
            depth <= binders,
            "a scope of {binders} binder(s) cannot print a term over its first {depth}"
        );
        let mut taken = scope.taken.clone();
        taken.truncate(scope.floor + depth);
        self.term_under(&mut taken, scope.floor, t)
    }

    /// Print `t` under the names `taken`, of which those from position `floor` on are its
    /// variables', by de Bruijn level. The caller has taken `t`'s fixed names too (below `floor`, or
    /// reserved; [`Printer::collect_fixed_names`]): fresh names and marks go by them.
    pub fn term_under(&self, taken: &mut Names, floor: usize, t: TmId) -> String {
        let mut out = String::new();
        self.capped(&mut out, |out| self.go(taken, floor, t, Prec::Binder, out));
        out
    }

    /// Definition names referenced in `t`, field names of record types in `t`, and `*` if `t` holds a
    /// `λ [φ].`, each once. A shared node is gone through once.
    pub fn collect_fixed_names(&self, t: TmId, out: &mut Names) {
        self.fixed_names(t, &mut Fixed::listing(out, true));
    }

    /// [`Printer::collect_fixed_names`] with the labels of record types listed apart, each once. With `heads` unset, without the first segments of the definitions' dotted
    /// names: for the surface language, where a whole name is written behind `package.` under a variable that is spelled like its first segment. A binder of `t` keeps off a label as off the rest. A variable of `t`'s context does not: it has its name already.
    pub(crate) fn collect_fixed_names_and_labels(
        &self,
        t: TmId,
        heads: bool,
        out: &mut Names,
        labels: &mut Names,
    ) {
        let mut to = Fixed::listing(out, heads);
        to.labels = Some(labels);
        self.fixed_names(t, &mut to);
    }

    fn fixed_names(&self, t: TmId, to: &mut Fixed<'_>) {
        self.probe_stack();
        if !to.seen.insert((t, 0)) {
            return;
        }
        let ts = self.terms;
        match ts.get(t) {
            Tm::Var(_) | Tm::Type(_) | Tm::Meta(_) => {}
            Tm::DataTy(s, _) | Tm::Elim(s, _) => to.names.push_new(self.sort_name(s).into()),
            Tm::PathCon(c, _) => self.con_fixed_names(c, to),
            Tm::Lit(_) => {}
            Tm::RecordTy(r, _) => to.names.push_new(self.record_name(r).into()),
            Tm::Con(c, args) => {
                self.con_fixed_names(c, to);
                for k in 0..args.len() {
                    self.fixed_names(ts.arg(args, k), to);
                }
            }
            Tm::Def(d, _) => {
                if let Some(def) = self.items.def(d) {
                    to.names.push_new(def.name.clone());
                    // in the kernel's syntax a dotted name (`Prim.Equiv`, a module's `M.f`) is read back through its head
                    // segment, which a binder so named would capture
                    if to.heads
                        && let Some((head, _)) = def.name.split_once('.')
                    {
                        to.names.push_new(Arc::from(head));
                    }
                }
            }
            Tm::Let(_, a, d, u) => {
                self.fixed_names(a, to);
                self.fixed_names(d, to);
                self.fixed_names(u, to);
            }
            Tm::The(a, u) | Tm::App(a, u) | Tm::Pi(_, a, u) => {
                self.fixed_names(a, to);
                self.fixed_names(u, to);
            }
            Tm::Lam(_, b) | Tm::Proj(b, _) => self.fixed_names(b, to),
            // A label keeps its spelling, and in the later fields' types it hides whatever else is spelled so. That can matter only if one of those types mentions
            // something from outside the record type: else a binder `x` around `{x : ℕ; y : ℕ}` would be respelled for nothing. (Where
            // every label is a number, as in a product, nothing is looked for, and each counts.)
            Tm::RecTy(fs) => {
                let numbered = |i: usize| {
                    let label = ts.name_str(ts.field(fs, i).0);
                    label.bytes().all(|b| b.is_ascii_digit())
                };
                let mut hides = Vec::new();
                if !(0..fs.len()).all(numbered) {
                    hides.resize(fs.len(), false);
                    let mut later = false;
                    for i in (0..fs.len()).rev() {
                        hides[i] = later;
                        // (field i stands under the i fields before it)
                        let (past, visited) = self.free.borrow_mut().past(ts, ts.field(fs, i).1);
                        self.walked.set(self.walked.get() + visited);
                        later |= past > i as u32;
                    }
                }
                for i in 0..fs.len() {
                    let (f, a) = ts.field(fs, i);
                    if hides.get(i).is_none_or(|hides| *hides) {
                        let label = ts.name_str(f);
                        match &mut to.labels {
                            None => to.names.push_new(label),
                            Some(labels) => labels.push_new(label),
                        }
                    }
                    self.fixed_names(a, to);
                }
            }
            Tm::Rec(fs) => {
                for i in 0..fs.len() {
                    self.fixed_names(ts.field(fs, i).1, to);
                }
            }
            // the cubical fragment: uniform shape (`λ [φ].` binds its proof as `*`, which cannot be renamed)
            tm => {
                if matches!(tm, Tm::LamP(..)) {
                    to.names.push_new("*".into());
                }
                for ch in ts.shape(t).expect("stage-2 form").1 {
                    self.fixed_names(ch.tm, to);
                }
            }
        }
    }

    /// `(i. body)` for a `Bind` node (a line of `coe`).
    fn binder(&self, names: &mut Names, floor: usize, b: TmId, out: &mut String) {
        let ts = self.terms;
        match ts.get(b) {
            Tm::Bind(x, body) => {
                let x = self.fresh(names, x);
                out.push_str(&format!("({}. ", self.q(&x)));
                names.push(x);
                self.go(names, floor, body, Prec::Binder, out);
                names.pop();
                out.push(')');
            }
            _ => self.go(names, floor, b, Prec::Atom, out),
        }
    }

    /// `i. body` for an hcom tube (inside the brackets, no parentheses).
    fn tube(&self, names: &mut Names, floor: usize, b: TmId, out: &mut String) {
        let ts = self.terms;
        match ts.get(b) {
            Tm::Bind(x, body) => {
                let x = self.fresh(names, x);
                out.push_str(&format!("{}. ", self.q(&x)));
                names.push(x);
                self.go(names, floor, body, Prec::Binder, out);
                names.pop();
            }
            _ => self.go(names, floor, b, Prec::Binder, out),
        }
    }

    /// A name for binder hint `x` that nothing in `taken` uses ([`Names::fresh`]).
    fn fresh(&self, taken: &Names, x: Name) -> Arc<str> {
        taken.fresh(self.terms.name_str(x))
    }

    /// As `Tables::probe_stack`, for the printer's two term-deep recursions: the per-item
    /// resource-limit unwind below the budget's floor (no store in hand here, hence no byte
    /// figure).
    #[inline(always)]
    fn probe_stack(&self) {
        if self.stack.exhausted() {
            stack_exhausted(self.stack);
        }
    }

    /// What `print` writes, in parentheses if `wanted`. For the two forms whose parentheses the readers of core text go by and no precedence gives: a point
    /// constructor that is applied further, and a sort's name that is projected from (docs/listing.md, "What a name means in core text").
    fn in_parentheses(
        &self,
        wanted: bool,
        out: &mut String,
        print: impl FnOnce(&Self, &mut String),
    ) {
        if wanted {
            out.push('(');
        }
        print(self, out);
        if wanted {
            out.push(')');
        }
    }

    fn go(&self, names: &mut Names, floor: usize, t: TmId, ctx: Prec, out: &mut String) {
        self.probe_stack();
        // a capped display: past the cap nothing more is printed (or visited); `capped` cuts
        // the text where this first happened and appends the marker
        if self.cut.get().is_some() {
            return;
        }
        if let Some(cap) = self.output_cap
            && out.len() >= cap
        {
            self.cut.set(Some(out.len()));
            return;
        }
        let ts = self.terms;
        let tm = ts.get(t);
        let times = matches!(tm, Tm::RecTy(fs) if positional(ts, fs));
        let prec = match tm {
            Tm::RecTy(_) if times => Prec::Times,
            Tm::Var(_) | Tm::RecTy(_) | Tm::Rec(_) | Tm::Meta(_) => Prec::Atom,
            Tm::Def(_, args)
            | Tm::DataTy(_, args)
            | Tm::RecordTy(_, args)
            | Tm::PathCon(_, args)
                if args.is_empty() =>
            {
                Prec::Atom
            }
            Tm::Con(_, args) if args.is_empty() => Prec::Atom,
            Tm::Lit(_) if self.literals_marked => Prec::App,
            Tm::Lit(_) => Prec::Atom,
            Tm::Proj(..) => Prec::Proj,
            Tm::App(..) | Tm::Def(..) | Tm::The(..) | Tm::Type(_) | Tm::CofSym(_) => Prec::App,
            Tm::DataTy(..) | Tm::Con(..) | Tm::Elim(..) | Tm::RecordTy(..) | Tm::PathCon(..) => {
                Prec::App
            }
            Tm::Lam(..) | Tm::Let(..) | Tm::Pi(..) => Prec::Binder,
            Tm::IType
            | Tm::I0
            | Tm::I1
            | Tm::CofType
            | Tm::CofTop
            | Tm::CofBot
            | Tm::Prf
            | Tm::PrfType(_)
            | Tm::Sys(_)
            | Tm::Bind(..) => Prec::Atom,
            Tm::CofOr(..) => Prec::Or,
            Tm::CofAnd(..) => Prec::And,
            Tm::CofEq(..) => Prec::Eqn,
            Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => Prec::Binder,
            Tm::Ext(..)
            | Tm::ExtBody(..)
            | Tm::ExtApp(..)
            | Tm::SubTy(..)
            | Tm::InS(_)
            | Tm::OutS(..)
            | Tm::Coe(..)
            | Tm::FCoe(..)
            | Tm::TCoe(_)
            | Tm::Spec(_)
            | Tm::HCom(_)
            | Tm::V(..)
            | Tm::VIn(..)
            | Tm::VProj(..)
            | Tm::Box(_)
            | Tm::Cap(_) => Prec::App,
        };
        let paren = prec < ctx;
        if paren {
            out.push('(');
        }
        match tm {
            Tm::Var(i) => match names.len().checked_sub(1 + i.0 as usize) {
                // (a label is taken twice with nothing hidden: as a fixed name of the term, and here)
                Some(k) if k >= floor && names.can_be_meant(k) => {
                    out.push_str(&self.marked(names, k + 1, 2, &names[k]));
                }
                // (A binder that was taken for unused and is not written. That should not happen. `_` would mean something else: so `_@0`, which both
                // readers refuse.)
                Some(k) if k >= floor => out.push_str(&format!("{}@0", self.q("_"))),
                _ => out.push_str(&format!("#{}", i.0)), // unbound: show the raw index
            },
            Tm::Def(d, args) => {
                match self.items.def(d) {
                    Some(def) => out.push_str(&self.marked(names, floor, 1, &def.name)),
                    None => out.push_str(&format!("<def #{}>", d.0)),
                }
                if !args.is_empty() {
                    out.push_str(" {");
                    for i in 0..args.len() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&self.level(&ts.level_arg(args, i)));
                    }
                    out.push('}');
                }
            }
            Tm::Let(x, a, d, u) => {
                let x = self.fresh(names, x);
                out.push_str(&format!("let {} : ", self.q(&x)));
                self.go(names, floor, a, Prec::Binder, out);
                out.push_str(" = ");
                self.go(names, floor, d, Prec::Binder, out);
                out.push_str(" in ");
                names.push(x);
                self.go(names, floor, u, Prec::Binder, out);
                names.pop();
            }
            Tm::The(a, u) => {
                out.push_str("the ");
                self.go(names, floor, a, Prec::Proj, out);
                out.push(' ');
                self.go(names, floor, u, Prec::Proj, out);
            }
            Tm::Type(l) => out.push_str(&format!(
                "Type {}",
                level_atom(&self.level(&ts.get_level(l)))
            )),
            Tm::Pi(x, a, b) => {
                // A → B when the codomain does not use the variable, else (x : A) → B
                if !self.pi_binder_used(t) {
                    self.go(names, floor, a, Prec::App, out);
                    out.push_str(" → ");
                    names.push("_".into());
                } else {
                    let x = self.fresh(names, x);
                    out.push_str(&format!("({} : ", self.q(&x)));
                    self.go(names, floor, a, Prec::Binder, out);
                    out.push_str(") → ");
                    names.push(x);
                }
                self.go(names, floor, b, Prec::Binder, out);
                names.pop();
            }
            Tm::Lam(..) => {
                // λx y z. body — collect nested binders
                out.push('λ');
                let mut body = t;
                let mut n = 0;
                while let Tm::Lam(x, b) = ts.get(body) {
                    let x = self.fresh(names, x);
                    out.push(' ');
                    out.push_str(&self.q(&x));
                    names.push(x);
                    body = b;
                    n += 1;
                }
                out.push_str(". ");
                self.go(names, floor, body, Prec::Binder, out);
                names.truncate(names.len() - n);
            }
            Tm::App(f, u) => {
                // (every atom after `@` is a dimension, so an `@` that is applied further stands in parentheses)
                let head = match ts.get(f) {
                    Tm::ExtApp(_) => Prec::Atom,
                    head => head_prec(head),
                };
                // (a point constructor has its fields already: the parentheses end its application, also where it has none, `(zero) a`)
                let at_its_fields = matches!(ts.get(f), Tm::Con(..));
                self.in_parentheses(at_its_fields, out, |p, out| {
                    p.go(names, floor, f, head, out)
                });
                out.push(' ');
                self.go(names, floor, u, Prec::Proj, out);
            }
            Tm::RecTy(fs) if times => {
                // fields 0 … n-1 in order: the text format's `(a : A) × B × …`, a component
                // named (freshly — the kernel keeps no binder name for a field) exactly when a
                // later component mentions it
                let (uses, visited) = fields_used(
                    ts,
                    t,
                    &mut self.times_uses.borrow_mut(),
                    &mut self.free.borrow_mut(),
                );
                self.walked.set(self.walked.get() + visited);
                for k in 0..fs.len() {
                    let a = ts.field(fs, k).1;
                    out.push_str(if k == 0 { "" } else { " × " });
                    let used = self.cut.get().is_none() && uses[k];
                    if used {
                        let x = names.fresh("x".into());
                        out.push_str(&format!("({} : ", self.q(&x)));
                        self.go(names, floor, a, Prec::Binder, out);
                        out.push(')');
                        names.push(x);
                    } else {
                        self.go(names, floor, a, Prec::Or, out);
                        names.push("_".into());
                    }
                }
                names.truncate(names.len() - fs.len());
            }
            Tm::RecTy(fs) => {
                // Later field types refer to earlier fields by the field's own name, which
                // cannot be renamed (it is significant), so it hides whatever else is spelled so:
                // what is then meant past it carries a mark ([`Printer::marked`]).
                out.push('{');
                for i in 0..fs.len() {
                    let (f, a) = ts.field(fs, i);
                    out.push_str(if i == 0 { "" } else { "; " });
                    out.push_str(&format!("{} : ", self.label(&ts.name_str(f))));
                    self.go(names, floor, a, Prec::Binder, out);
                    names.push_label(ts.name_str(f));
                }
                names.truncate(names.len() - fs.len());
                out.push('}');
            }
            Tm::Rec(fs) => {
                out.push_str("record {");
                for i in 0..fs.len() {
                    let (f, v) = ts.field(fs, i);
                    out.push_str(if i == 0 { "" } else { "; " });
                    out.push_str(&format!("{} = ", self.label(&ts.name_str(f))));
                    self.go(names, floor, v, Prec::Binder, out);
                }
                out.push('}');
            }
            Tm::Proj(u, f) => {
                // (a sort's bare name before a dot would be read with the label, as a constructor by its sort)
                let a_sorts_name = matches!(ts.get(u), Tm::DataTy(_, args) if args.is_empty());
                self.in_parentheses(a_sorts_name, out, |p, out| {
                    p.go(names, floor, u, Prec::Proj, out)
                });
                out.push('.');
                out.push_str(&self.label(&ts.name_str(f)));
            }
            Tm::Meta(m) if m == antt_terms::quote::LEFT_OUT => out.push_str(&format!("?{}", m.0)),
            Tm::Meta(m) => out.push_str(&self.metas.shown(m.0)),
            // ---- data types ----
            Tm::DataTy(s, args) => {
                out.push_str(&self.marked(names, floor, 1, &self.sort_name(s)));
                self.level_args_suffix(args, out);
            }
            Tm::RecordTy(r, args) => {
                out.push_str(&self.marked(names, floor, 1, &self.record_name(r)));
                self.level_args_suffix(args, out);
            }
            Tm::PathCon(c, args) => {
                out.push_str(&self.con_name(c, names, floor));
                self.level_args_suffix(args, out);
            }
            Tm::Elim(s, args) => {
                out.push_str("elim ");
                out.push_str(&self.q(&self.sort_name(s)));
                self.level_args_suffix(args, out);
            }
            Tm::Con(c, args) => {
                out.push_str(&self.con_name(c, names, floor));
                for k in 0..args.len() {
                    out.push(' ');
                    self.go(names, floor, ts.arg(args, k), Prec::Proj, out);
                }
            }
            Tm::Lit(l) => ts.with_lit(l, |lit| {
                let longest = [self.longest_text, self.output_cap]
                    .into_iter()
                    .flatten()
                    .min();
                let mut written = literal(self.items.natives(), lit, longest);
                if let (true, Ok(text)) = (self.literals_marked, &mut written) {
                    let extension = self.items.natives().name(lit.ext).unwrap_or("native");
                    *text = format!("\\{extension} {text}");
                }
                let (Ok(text) | Err(text)) = &written;
                // (whole or not at all, the mark too)
                let fits = self
                    .output_cap
                    .is_none_or(|cap| out.len() + text.len() <= cap);
                if fits {
                    out.push_str(text);
                }
                if !fits || written.is_err() {
                    self.cut.set(Some(out.len()));
                }
            }),
            // ---- the cubical forms, in the textual core format's syntax (antt-text) ----
            Tm::IType => out.push('𝕀'),
            Tm::I0 => out.push('0'),
            Tm::I1 => out.push('1'),
            Tm::CofType => out.push('𝔽'),
            Tm::CofTop => out.push('⊤'),
            Tm::CofBot => out.push('⊥'),
            // (only a definition can stand here, so no local binder hides the name: it needs no `@k` mark)
            Tm::CofSym(d) => {
                let lost = || format!("<def #{}>", d.0).into();
                let name = self.items.def(d).map_or_else(lost, |def| def.name.clone());
                out.push_str(&format!("Υ {}", self.q(&name)));
            }
            Tm::Prf => out.push('*'),
            Tm::CofEq(a, b) => {
                self.go(names, floor, a, Prec::Proj, out);
                out.push_str(" = ");
                self.go(names, floor, b, Prec::Proj, out);
            }
            // both connectives parse left-nested: the left operand may be the same connective
            // bare, the right one binds one level tighter
            Tm::CofAnd(a, b) => {
                self.go(names, floor, a, Prec::And, out);
                out.push_str(" ∧ ");
                self.go(names, floor, b, Prec::Eqn, out);
            }
            Tm::CofOr(a, b) => {
                self.go(names, floor, a, Prec::Or, out);
                out.push_str(" ∨ ");
                self.go(names, floor, b, Prec::And, out);
            }
            Tm::PrfType(phi) => {
                out.push('[');
                self.go(names, floor, phi, Prec::Binder, out);
                out.push(']');
            }
            Tm::ILam(..) | Tm::CLam(..) => {
                // λ (i j : 𝕀) (φ : 𝔽). body — group consecutive binders of one sort
                out.push('λ');
                let mut cur = t;
                let mut pushed = 0;
                loop {
                    let (sort, x, body) = match ts.get(cur) {
                        Tm::ILam(x, b) => ("𝕀", x, b),
                        Tm::CLam(x, b) => ("𝔽", x, b),
                        _ => break,
                    };
                    let x = self.fresh(names, x);
                    out.push_str(&format!(" ({} : {sort})", self.q(&x)));
                    names.push(x);
                    pushed += 1;
                    cur = body;
                }
                out.push_str(". ");
                self.go(names, floor, cur, Prec::Binder, out);
                for _ in 0..pushed {
                    names.pop();
                }
            }
            Tm::LamP(phi, body) => {
                out.push_str("λ [");
                self.go(names, floor, phi, Prec::Binder, out);
                out.push_str("]. ");
                names.push("*".into());
                self.go(names, floor, body, Prec::Binder, out);
                names.pop();
            }
            // an extension type: `Path A a₀ a₁` / `PathP (i. A) a₀ a₁` for exactly the path shape
            // (one binder, faces i=0 and i=1 whose components do not mention it), else
            // `Ext (i j. A) [φ ↦ u | …]` (the binders scoping over the faces too)
            // (a malformed chain — only a hand-built term — prints layer by layer)
            Tm::Ext(x, b) if ts.ext_parts(t).is_none() => {
                let x = self.fresh(names, x);
                out.push_str(&format!("Ext {}. ", self.q(&x)));
                names.push(x);
                self.go(names, floor, b, Prec::Binder, out);
                names.pop();
            }
            Tm::Ext(..) => {
                let (binders, a, sys) = ts.ext_parts(t).expect("guarded above");
                let path = (binders.len() == 1)
                    .then(|| ts.as_path_boundary(sys))
                    .flatten()
                    .filter(|&(a0, a1)| !occurs(ts, a0, 0) && !occurs(ts, a1, 0));
                match path {
                    Some((a0, a1)) => {
                        let dependent = occurs(ts, a, 0);
                        let x = if dependent {
                            out.push_str("PathP (");
                            let x = self.fresh(names, binders[0]);
                            out.push_str(&format!("{}. ", self.q(&x)));
                            x
                        } else {
                            out.push_str("Path ");
                            "_".into()
                        };
                        names.push(x);
                        if dependent {
                            self.go(names, floor, a, Prec::Binder, out);
                            out.push(')');
                        } else {
                            self.go(names, floor, a, Prec::Proj, out);
                        }
                        // the endpoints do not mention the binder: printed in its scope unchanged
                        out.push(' ');
                        self.go(names, floor, a0, Prec::Proj, out);
                        out.push(' ');
                        self.go(names, floor, a1, Prec::Proj, out);
                        names.pop();
                    }
                    None => {
                        out.push_str("Ext (");
                        for (k, &x) in binders.iter().enumerate() {
                            let x = self.fresh(names, x);
                            if k > 0 {
                                out.push(' ');
                            }
                            out.push_str(&self.q(&x));
                            names.push(x);
                        }
                        out.push_str(". ");
                        self.go(names, floor, a, Prec::Binder, out);
                        out.push_str(") ");
                        // the binders stay in scope over the faces
                        self.go(names, floor, sys, Prec::Atom, out);
                        for _ in 0..binders.len() {
                            names.pop();
                        }
                    }
                }
            }
            Tm::ExtBody(a, s) => {
                out.push_str("⟪ExtBody ");
                self.go(names, floor, a, Prec::Atom, out);
                out.push(' ');
                self.go(names, floor, s, Prec::Atom, out);
                out.push('⟫');
            }
            Tm::ExtLam(..) => {
                out.push('⟨');
                let mut cur = t;
                let mut pushed = 0;
                while let Tm::ExtLam(x, body) = ts.get(cur) {
                    let x = self.fresh(names, x);
                    if pushed > 0 {
                        out.push(' ');
                    }
                    out.push_str(&self.q(&x));
                    names.push(x);
                    pushed += 1;
                    cur = body;
                }
                out.push_str("⟩ ");
                self.go(names, floor, cur, Prec::Binder, out);
                for _ in 0..pushed {
                    names.pop();
                }
            }
            // an extension application: `e @ r s`
            Tm::ExtApp(args) => {
                let (head, dims) = ts.ext_app_parts(args);
                self.go(names, floor, head, head_prec(ts.get(head)), out);
                out.push_str(" @");
                for r in dims {
                    out.push(' ');
                    self.go(names, floor, r, Prec::Atom, out);
                }
            }
            Tm::SubTy(a, phi, u) => {
                out.push_str("Sub ");
                self.go(names, floor, a, Prec::Proj, out);
                out.push_str(" [");
                self.go(names, floor, phi, Prec::Binder, out);
                out.push_str(" ↦ ");
                self.go(names, floor, u, Prec::Binder, out);
                out.push(']');
            }
            Tm::InS(a) => {
                out.push_str("in_s ");
                self.go(names, floor, a, Prec::Proj, out);
            }
            Tm::OutS(a) => {
                out.push_str("out_s ");
                self.go(names, floor, a, Prec::Proj, out);
            }
            Tm::Sys(args) => {
                let a = ts.arg_vec(args);
                out.push('[');
                for k in (0..a.len()).step_by(2) {
                    out.push_str(if k == 0 { "" } else { " | " });
                    self.go(names, floor, a[k], Prec::Binder, out);
                    out.push_str(" ↦ ");
                    self.go(names, floor, a[k + 1], Prec::Binder, out);
                }
                out.push(']');
            }
            Tm::Coe(r, s, line, u) => {
                out.push_str("coe ");
                self.go(names, floor, r, Prec::Proj, out);
                out.push(' ');
                self.go(names, floor, s, Prec::Proj, out);
                out.push(' ');
                self.binder(names, floor, line, out);
                out.push(' ');
                self.go(names, floor, u, Prec::Proj, out);
            }
            Tm::FCoe(r, s, line, u) => {
                out.push_str("fcoe ");
                self.go(names, floor, r, Prec::Proj, out);
                out.push(' ');
                self.go(names, floor, s, Prec::Proj, out);
                out.push(' ');
                self.binder(names, floor, line, out);
                out.push(' ');
                self.go(names, floor, u, Prec::Proj, out);
            }
            Tm::Spec(args) => {
                for (k, part) in ts.arg_vec(args).into_iter().enumerate() {
                    out.push_str(if k > 0 { " " } else { "" });
                    let at = if k > 0 { Prec::Proj } else { Prec::App };
                    self.go(names, floor, part, at, out);
                }
            }
            // tcoe r s (z. X ps(z)) ⟨ē⟩ t
            Tm::TCoe(args) => {
                let a = ts.arg_vec(args);
                out.push_str("tcoe ");
                self.go(names, floor, a[0], Prec::Proj, out);
                out.push(' ');
                self.go(names, floor, a[1], Prec::Proj, out);
                out.push(' ');
                self.binder(names, floor, a[2], out);
                out.push_str(" ⟨");
                for (k, &e) in a[4..].iter().enumerate() {
                    if k > 0 {
                        out.push_str(", ");
                    }
                    self.go(names, floor, e, Prec::Binder, out);
                }
                out.push_str("⟩ ");
                self.go(names, floor, a[3], Prec::Proj, out);
            }
            Tm::HCom(args) => {
                let a = ts.arg_vec(args);
                out.push_str("hcom ");
                for &x in &a[..3] {
                    self.go(names, floor, x, Prec::Proj, out);
                    out.push(' ');
                }
                out.push('[');
                for k in (4..a.len()).step_by(2) {
                    out.push_str(if k == 4 { "" } else { " | " });
                    self.go(names, floor, a[k], Prec::Binder, out);
                    out.push_str(" ↦ ");
                    self.tube(names, floor, a[k + 1], out);
                }
                out.push_str("] ");
                self.go(names, floor, a[3], Prec::Proj, out);
            }
            // ---- the universe: V r A B e, vin r A B e u v, vproj r A B e t,
            // box r s A [φ ↦ (z. B) u] a, cap r s A [φ ↦ i. B] t — prefix forms like coe/hcom ----
            Tm::V(..) | Tm::VIn(..) | Tm::VProj(..) => {
                let (kw, children) = ts.shape(t).expect("cubical form");
                out.push_str(kw);
                for ch in children {
                    out.push(' ');
                    self.go(names, floor, ch.tm, Prec::Proj, out);
                }
            }
            Tm::Box(args) | Tm::Cap(args) => {
                let a = ts.arg_vec(args);
                out.push_str(if matches!(tm, Tm::Box(_)) {
                    "box "
                } else {
                    "cap "
                });
                let is_box = matches!(tm, Tm::Box(_));
                self.go(names, floor, a[0], Prec::Proj, out);
                out.push(' ');
                self.go(names, floor, a[1], Prec::Proj, out);
                // the cap TYPE, as hcom writes its type here
                out.push(' ');
                self.go(names, floor, a[2], Prec::Proj, out);
                out.push_str(" [");
                let (first, step) = (4, if is_box { 3 } else { 2 });
                for k in (first..a.len()).step_by(step) {
                    out.push_str(if k == first { "" } else { " | " });
                    self.go(names, floor, a[k], Prec::Binder, out);
                    out.push_str(" ↦ ");
                    if is_box {
                        // the tube in parentheses, then the side — as coe writes (z. A) t
                        out.push('(');
                        self.tube(names, floor, a[k + 1], out);
                        out.push_str(") ");
                        self.go(names, floor, a[k + 2], Prec::Proj, out);
                    } else {
                        self.tube(names, floor, a[k + 1], out);
                    }
                }
                out.push_str("] ");
                self.go(names, floor, a[3], Prec::Proj, out);
            }
            // a bare binder outside its forms (not produced by the checker's messages)
            Tm::Bind(..) => self.binder(names, floor, t, out),
        }
        if paren {
            out.push(')');
        }
    }
}

/// A level after `Type` is an atom: `Type 0`, `Type α0`, but `Type (α0 + 1)`, `Type (1 ⊔ α0)`.
fn level_atom(s: &str) -> String {
    if s.contains(' ') {
        format!("({s})")
    } else {
        s.to_string()
    }
}

/// A record type with at least two fields named exactly `0`, `1`, …, in order: what the text
/// format writes as `A × B × …` (one field, or any other naming, keeps the braces form).
pub(crate) fn positional(ts: &Terms, fs: Fields) -> bool {
    // the exact strings: a field named `01` or `+1` (reachable through the API, the latter even
    // from text) is not field `1`, and printing it as × would re-parse to a different name
    fs.len() >= 2 && (0..fs.len()).all(|k| *ts.name_str(ts.field(fs, k).0) == *k.to_string())
}

/// The printer's cold exit below its stack budget (see `Printer::probe_stack`).
#[cold]
#[inline(never)]
fn stack_exhausted(stack: antt_terms::StackBudget) -> ! {
    std::panic::panic_any(antt_terms::store::ResourceLimitExceeded {
        resource: antt_terms::store::Resource::Stack,
        bytes: 0,
        limit: stack.bytes() as u64,
        // the printer has no store in hand; a task's printing follows its own counted steps
        steps: 0,
    })
}

/// Whether de Bruijn index `i` (relative to `t`'s context) occurs in `t`. A worklist, not a
/// recursion: it runs over terms as deep as any the kernel accepts, in constant stack. A shared node
/// is gone through once for each index sought in it.
///
/// # Panics
/// If `i` is `u32::MAX` and the walk comes to a binder of `t` before it finds `i`.
pub fn occurs(ts: &Terms, t: TmId, i: u32) -> bool {
    let mut work: Vec<(TmId, u32)> = vec![(t, i)];
    let mut seen = Walked::default();
    while let Some((t, i)) = work.pop() {
        if ts.get(t) == Tm::Var(antt_terms::syntax::Ix(i)) {
            return true;
        }
        if seen.insert((t, i)) {
            ts.push_children_under(t, i, &mut work);
        }
    }
    false
}

/// [`occurs`] for many questions about parts of one term: where an index was sought in vain, it is not sought again.
#[derive(Default)]
pub struct Occurs {
    absent: Walked,
}

impl Occurs {
    pub fn ask(&mut self, ts: &Terms, t: TmId, i: u32) -> bool {
        let (mut work, mut entered) = (vec![(t, i)], Vec::new());
        while let Some((t, i)) = work.pop() {
            if ts.get(t) == Tm::Var(antt_terms::syntax::Ix(i)) {
                (entered.iter()).for_each(|it| _ = self.absent.remove(it));
                return true;
            }
            if self.absent.insert((t, i)) {
                entered.push((t, i));
                ts.push_children_under(t, i, &mut work);
            }
        }
        false
    }
}

/// The free de Bruijn indices of `t` (relative to `t`'s context), by one worklist pass — the
/// same traversal as [`occurs`], collecting instead of searching — with the number of nodes the
/// pass visited, a shared node once for each number
/// of binders above it.
pub fn free_indices(ts: &Terms, t: TmId) -> (std::collections::BTreeSet<u32>, u64) {
    let mut out = std::collections::BTreeSet::new();
    let mut visited = 0u64;
    let mut work: Vec<(TmId, u32)> = vec![(t, 0)]; // (term, binders passed since t's context)
    let mut seen = Walked::default();
    while let Some((t, under)) = work.pop() {
        if !seen.insert((t, under)) {
            continue;
        }
        visited += 1;
        if let Tm::Var(j) = ts.get(t)
            && j.0 >= under
        {
            out.insert(j.0 - under);
        }
        ts.push_children_under(t, under, &mut work);
    }
    (out, visited)
}

/// [`free_indices`] for the passes that ask about many parts of one print: those behind `pi_uses` and `times_uses`, which binders of a spine each part mentions;
/// `Printer::fixed_names`, whether a field's type mentions something from outside its record type; the copier, which binders a case or a call mentions; antt-elab's `Seen::placed`, what only a kept call mentions. `free_indices` goes through
/// a shared node once for each number of binders above it: a chain of n types, each of which holds the one before it as its domain and as its codomain, is walked as n² pairs or
/// more by each link of the spine. This remembers something of each node (`Free`), so that the walk enters few of them. Look up and fill only.
#[derive(Default)]
pub struct FreeIndices {
    known: HashMap<TmId, Free, antt_terms::store::FixedState>,
    /// what the walks of [`Self::mentions_the_nearest`] have found, the nodes that they entered, and whether one came to such a node again
    nearest: HashMap<TmId, bool, antt_terms::store::FixedState>,
    entered: std::collections::HashSet<TmId, antt_terms::store::FixedState>,
    met_one_again: bool,
}

/// What [`FreeIndices`] remembers of a node. To keep every node's indices would cost the square of a long chain over many variables that shares nothing.
struct Free {
    /// its lowest free indices, ascending: at most [`FreeIndices::MOST`]
    first: Arc<[u32]>,
    /// every free index below this is in `first`; at most `past`
    told: u32,
    /// [`FreeIndices::past`]
    past: u32,
}

impl FreeIndices {
    /// How many free indices are kept for a node. At least one: a variable's own index is read nowhere else.
    const MOST: usize = 32;

    /// Those of `t`'s free de Bruijn indices that are below `wanted` (others may be among them), and how many nodes this call visited.
    pub fn of(
        &mut self,
        ts: &Terms,
        t: TmId,
        wanted: u32,
    ) -> (std::collections::BTreeSet<u32>, u64) {
        let mut visited = self.learn(ts, t);
        let mut out = std::collections::BTreeSet::new();
        let mut work: Vec<(TmId, u32)> = vec![(t, 0)];
        let mut seen = Walked::default();
        while let Some((t, under)) = work.pop() {
            visited += 1;
            let free = &self.known[&t];
            // (an index below `under` is bound by a binder that the walk has passed; one from `under + wanted` on is not wanted)
            let untold = free.told.max(under) < free.past.min(under.saturating_add(wanted));
            if !untold {
                out.extend(free.first.iter().filter_map(|i| i.checked_sub(under)));
            } else if seen.insert((t, under)) {
                ts.push_children_under(t, under, &mut work);
            }
        }
        (out, visited)
    }

    /// Whether index 0 occurs in `t`. Where the kept indices do not tell, one walk answers for `t` and for the binders below it, which are asked about next.
    /// No node is entered twice: once a walk meets one again, what is left is answered by [`occurs`].
    pub(crate) fn mentions_the_nearest(&mut self, ts: &Terms, t: TmId) -> bool {
        self.learn(ts, t);
        let free = &self.known[&t];
        if free.told > 0 || free.past == 0 {
            return free.first.first() == Some(&0);
        }
        if let Some(answer) = self.nearest.get(&t) {
            return *answer;
        }
        // (for each binder that the walk stands under, outermost first: whether its variable has been met)
        let mut met = Vec::new();
        let (mut work, mut children) = (vec![(t, 1, false)], Vec::new());
        while let (Some((node, binders, done)), false) = (work.pop(), self.met_one_again) {
            if done {
                self.nearest.insert(node, met[met.len() - 1]);
                met.truncate(met.len() - binders as usize);
                continue;
            }
            if binders > 0 {
                met.resize(met.len() + binders as usize, false);
                work.push((node, binders, true));
            }
            let (under, free) = (met.len(), &self.known[&node]);
            if free.told >= free.past.min(under as u32) {
                let places = (free.first.iter()).map_while(|i| under.checked_sub(1 + *i as usize));
                places.for_each(|at| met[at] = true);
            } else if self.entered.insert(node) {
                ts.push_children_under(node, 0, &mut children);
                work.extend(children.drain(..).map(|(it, binders)| (it, binders, false)));
            } else {
                self.met_one_again = true;
            }
        }
        (self.nearest.get(&t).copied()).unwrap_or_else(|| occurs(ts, t, 0))
    }

    /// One more than the largest of `t`'s free de Bruijn indices, or 0 if it is closed; and how many nodes this call visited.
    pub(crate) fn past(&mut self, ts: &Terms, t: TmId) -> (u32, u64) {
        let visited = 1 + self.learn(ts, t);
        (self.known[&t].past, visited)
    }

    /// Fills in `known` for `t` and all that it holds. Returns how many nodes had no entry yet.
    fn learn(&mut self, ts: &Terms, t: TmId) -> u64 {
        let (mut new, mut work) = (0u64, vec![t]);
        let (mut children, mut free) = (Vec::new(), Vec::new());
        // (a node is answered once its children are: it stays on the list until then)
        while let Some(&node) = work.last() {
            if self.known.contains_key(&node) {
                work.pop();
                continue;
            }
            children.clear();
            ts.push_children_under(node, 0, &mut children);
            let listed = work.len();
            work.extend((children.iter().map(|c| c.0)).filter(|c| !self.known.contains_key(c)));
            if work.len() > listed {
                continue;
            }
            work.pop();
            new += 1;
            free.clear();
            let (mut told, mut past) = (u32::MAX, 0);
            if let Tm::Var(j) = ts.get(node) {
                free.push(j.0);
                past = j.0.saturating_add(1);
            }
            for &(child, binders) in &children {
                let of_it = &self.known[&child];
                free.extend(of_it.first.iter().filter_map(|i| i.checked_sub(binders)));
                past = past.max(of_it.past.saturating_sub(binders));
                // (what is not told of a child does not matter if the node binds all of it)
                if of_it.told.max(binders) < of_it.past {
                    told = told.min(of_it.told.saturating_sub(binders));
                }
            }
            free.sort_unstable();
            free.dedup();
            told = (told.min(past)).min(free.get(Self::MOST).copied().unwrap_or(u32::MAX));
            let first = free[..free.partition_point(|i| *i < told)].into();
            let found = Free { first, told, past };
            self.known.insert(node, found);
        }
        new
    }
}

/// [`fields_used`]'s answers, by the record type's node. Look up and fill only: Clippy's ban does not see
/// through this alias.
pub(crate) type FieldsUsed = HashMap<TmId, Arc<[bool]>, antt_terms::store::FixedState>;

/// For each field of the positional record type `t` (`(a : A) × B × …`): whether a later field's type mentions it, which is
/// when a print names it. Also how many nodes were visited to find out. `t`, the positional record type that is its last
/// field, if any, and so on down make a chain, each of them a link. All the links' answers go into `known` in one pass,
/// because asking [`occurs`] at each link would walk the rest of the chain each time.
///
/// # Panics
/// If `t` is not a positional record type.
pub(crate) fn fields_used(
    ts: &Terms,
    t: TmId,
    known: &mut FieldsUsed,
    free: &mut FreeIndices,
) -> (Arc<[bool]>, u64) {
    if let Some(used) = known.get(&t) {
        return (used.clone(), 0);
    }
    let (mut chain, mut end) = (Vec::new(), t);
    while let Tm::RecTy(fs) = ts.get(end)
        && positional(ts, fs)
    {
        chain.push((end, fs));
        end = ts.field(fs, fs.len() - 1).1;
    }
    // The chain's binders, numbered from the top: every field of a link but its last, which no field of that link can mention.
    let mut used = vec![false; chain.iter().map(|(_, fs)| fs.len() - 1).sum()];
    let mut visited = 0;
    let mut mark = |under: usize, sub: TmId| {
        let (free, more) = free.of(ts, sub, under as u32);
        visited += more;
        // (index i under `under` of the chain's binders is binder under − 1 − i)
        for i in free.into_iter().take_while(|&i| (i as usize) < under) {
            used[under - 1 - i as usize] = true;
        }
    };
    let mut under = 0;
    for &(_, fs) in &chain {
        for j in 0..fs.len() - 1 {
            // (The first field of all stands under no binder of the chain, so nothing in it can mark one. Not walking it
            // keeps `((… × C) × C) × C` linear: each level is a chain of one link, whose first field is the level below.)
            if under > 0 {
                mark(under, ts.field(fs, j).1);
            }
            under += 1;
        }
    }
    mark(under, end);
    let mut first = 0;
    for &(node, fs) in &chain {
        let mut of_the_link = used[first..first + fs.len() - 1].to_vec();
        of_the_link.push(false);
        first += fs.len() - 1;
        known.insert(node, of_the_link.into());
    }
    (known[&t].clone(), visited)
}

/// Whether `found` says yes of a node of `t`, by the same traversal.
pub fn holds(ts: &Terms, t: TmId, found: &dyn Fn(Tm) -> bool) -> bool {
    let mut work: Vec<(TmId, u32)> = vec![(t, 0)];
    let mut seen = Walked::default();
    while let Some((t, under)) = work.pop() {
        if !seen.insert((t, under)) {
            continue;
        }
        if found(ts.get(t)) {
            return true;
        }
        ts.push_children_under(t, under, &mut work);
    }
    false
}

/// The recursive original of [`occurs`], kept for the test that the worklist agrees with it.
#[cfg(test)]
#[allow(dead_code)] // (the kernel's unit tests call it)
pub(crate) fn occurs_rec(ts: &Terms, t: TmId, i: u32) -> bool {
    let occurs = occurs_rec;
    match ts.get(t) {
        Tm::Var(j) => j.0 == i,
        Tm::Def(..)
        | Tm::Type(_)
        | Tm::Meta(_)
        | Tm::DataTy(..)
        | Tm::Elim(..)
        | Tm::PathCon(..)
        | Tm::RecordTy(..)
        | Tm::Lit(_) => false,
        Tm::Con(_, args) => (0..args.len()).any(|k| occurs(ts, ts.arg(args, k), i)),
        Tm::Let(_, a, d, u) => occurs(ts, a, i) || occurs(ts, d, i) || occurs(ts, u, i + 1),
        Tm::The(a, u) | Tm::App(a, u) => occurs(ts, a, i) || occurs(ts, u, i),
        Tm::Pi(_, a, b) => occurs(ts, a, i) || occurs(ts, b, i + 1),
        Tm::Lam(_, b) => occurs(ts, b, i + 1),
        Tm::RecTy(fs) => (0..fs.len()).any(|k| occurs(ts, ts.field(fs, k).1, i + k as u32)),
        Tm::Rec(fs) => (0..fs.len()).any(|k| occurs(ts, ts.field(fs, k).1, i)),
        Tm::Proj(u, _) => occurs(ts, u, i),
        _ => ts
            .shape(t)
            .expect("stage-2 form")
            .1
            .iter()
            .any(|ch| occurs(ts, ch.tm, i + u32::from(ch.binder.is_some()))),
    }
}

/// The scanning original of [`Names::fresh`] — one pass over every taken name per call — kept
/// for the test that the incremental index answers exactly as it did.
#[cfg(test)]
pub(crate) fn fresh_by_scanning(taken: &[Arc<str>], base: Arc<str>) -> Arc<str> {
    let base = Names::base_of(base);
    let after_a_hole = wants_a_prime(&base);
    let mut next = 1u64;
    let mut base_taken = false;
    for n in taken {
        let Some(rest) = n.strip_prefix(&*base) else {
            continue;
        };
        let k = match rest {
            "" => {
                base_taken = true;
                0
            }
            "'" => 1,
            "''" => 2,
            _ => {
                let digits = (rest.strip_prefix('\'').filter(|_| after_a_hole)).unwrap_or(rest);
                match digits.parse::<u64>() {
                    Ok(k) if k >= 3 && !digits.starts_with(['0', '+']) => k,
                    _ => continue,
                }
            }
        };
        if k < COUNTED_BELOW {
            next = next.max(k + 1);
        }
    }
    if !base_taken {
        return base;
    }
    if next == COUNTED_BELOW {
        return fresh_by_scanning(taken, Names::suffixed(&base, next));
    }
    match next {
        1 => format!("{base}'").into(),
        2 => format!("{base}''").into(),
        k if after_a_hole => format!("{base}'{k}").into(),
        k => format!("{base}{k}").into(),
    }
}

#[cfg(test)]
#[allow(
    clippy::manual_range_patterns,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::needless_range_loop,
    clippy::type_complexity
)]
mod live_names_random {
    //! A randomized check: `Names`' undo discipline against a
    //! scanning oracle. (`LiveScope`'s are with it, in `antt-elab`.)
    use super::*;

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            self.0 >> 33
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % (n as u64)) as usize
        }
        fn coin(&mut self, p_per_8: u64) -> bool {
            self.next() % 8 < p_per_8
        }
    }

    const HINTS: &[&str] = &[
        "x", "x'", "x''", "x3", "y", "n", "n'", "_", "x4", "f", "A", "x30", "x5", "◌+◌", "a_b",
        "a_b", "x◌", "x◌'", "x◌'3", "x_3", "x_",
    ];

    fn all_taken(n: &Names, reserved: &[Arc<str>]) -> Vec<Arc<str>> {
        let mut v: Vec<Arc<str>> = n.names.clone();
        v.extend(reserved.iter().cloned());
        v
    }

    fn check_names(n: &Names, reserved: &[Arc<str>], what: &str) {
        let all = all_taken(n, reserved);
        for b in HINTS.iter().chain(["z", "x6", "‹hidden›"].iter()) {
            let b: Arc<str> = Arc::from(*b);
            assert_eq!(
                n.fresh(b.clone()),
                fresh_by_scanning(&all, b.clone()),
                "fresh({b}) after {what}; names {:?} reserved {:?}",
                n.names,
                reserved
            );
            let exact = all.iter().any(|t| **t == *b);
            assert_eq!(n.contains(&b), exact, "contains({b}) after {what}");
            // (positions alone count, not reservations; past the end there are none)
            for nearer in 0..=n.names.len() + 1 {
                // (these tests push no label, and as a placeholder `_` hides nothing)
                let by_scanning =
                    (n.names.iter().skip(nearer)).filter(|t| ***t == *b && &*b != "_");
                assert_eq!(
                    n.held_from(&b, nearer),
                    by_scanning.count(),
                    "held_from({b}, {nearer}) after {what}; names {:?}",
                    n.names
                );
            }
        }
        for nearer in 0..=n.names.len() + 1 {
            let by_scanning = (n.names.iter().skip(nearer))
                .map(|t| &**t)
                .filter(|t| t.contains('◌'));
            assert_eq!(
                n.holed_from(nearer).collect::<Vec<_>>(),
                by_scanning.collect::<Vec<_>>(),
                "holed_from({nearer}) after {what}; names {:?}",
                n.names
            );
        }
        let mut taken: HashMap<String, u32> = HashMap::new();
        let mut sfx: HashMap<String, Vec<u64>> = HashMap::new();
        for t in &all {
            *taken.entry(t.to_string()).or_default() += 1;
            Names::readings(t, &mut |b, k| {
                if !b.is_empty() && k < COUNTED_BELOW {
                    sfx.entry(b.to_string()).or_default().push(k);
                }
            });
        }
        for (b, &id) in &n.base_ids {
            let base = &n.bases[id as usize];
            assert_eq!(
                base.taken,
                taken.get(&**b).copied().unwrap_or(0),
                "taken count of {b} after {what}"
            );
            let mut want = sfx.get(&**b).cloned().unwrap_or_default();
            want.sort_unstable();
            let mut got: Vec<u64> = Vec::new();
            for (&k, &c) in &base.suffixes {
                assert!(c > 0, "a zero multiplicity kept for {b} after {what}");
                for _ in 0..c {
                    got.push(k);
                }
            }
            assert_eq!(got, want, "suffix multiset of {b} after {what}");
        }
        for (name, ps) in &n.positions {
            for &p in ps {
                assert!(
                    p < n.names.len(),
                    "position {p} of {name} past the end after {what}"
                );
                assert_eq!(
                    &*n.names[p], &**name,
                    "position {p} does not hold {name} after {what}"
                );
            }
        }
        // (pushed names are not tracked; placed ones are: every tracked position is checked above
        // to hold its name, and a holder, where there is one, holds it — the scope checks below
        // add that every binder's decided name IS tracked)
        for nm in n.names.iter() {
            if let Some(h) = n.holder(nm) {
                assert_eq!(&*n.names[h], &**nm, "holder({nm}) after {what}");
            }
        }
        assert_eq!(n.marks.len(), n.names.len(), "a mark per name after {what}");
    }

    /// A label `_` is counted by a mark and can be meant. The placeholder `_`, of a binder that is not written, is neither. A pop forgets the label.
    #[test]
    fn a_label_underscore_is_told_from_the_placeholder() {
        let mut n = Names::default();
        n.push("_".into());
        n.push_label("_".into());
        n.push("_".into());
        n.push_label("x".into());
        n.push_label("_".into());
        let held = |n: &Names| (0..=5).map(|k| n.held_from("_", k)).collect::<Vec<_>>();
        assert_eq!(held(&n), [2, 2, 1, 1, 1, 0]);
        let meant: Vec<bool> = (0..5).map(|k| n.can_be_meant(k)).collect();
        assert_eq!(meant, [false, true, false, true, true]);
        n.pop();
        n.push("_".into());
        assert!(!n.can_be_meant(4));
        assert_eq!(held(&n), [1, 1, 0, 0, 0, 0]);
        n.truncate(1);
        assert_eq!(held(&n), [0; 6]);
    }

    /// A fresh name is free also beside the greatest suffixes.
    #[test]
    fn a_fresh_name_is_free_beside_the_greatest_suffixes() {
        for highest in [COUNTED_BELOW - 1, u64::MAX - 1] {
            let mut n = Names::default();
            n.push("x".into());
            n.push(Names::suffixed("x", highest));
            n.push(Names::suffixed("x", highest + 1));
            for _ in 0..5 {
                let fresh = n.fresh("x".into());
                assert!(!n.contains(&fresh), "{fresh}");
                n.push(fresh);
            }
        }
    }

    #[test]
    fn names_undo_discipline_random() {
        // (the kernel's test binaries compile this file too: once, in its own crate, is enough)
        if env!("CARGO_PKG_NAME") != "antt-text" {
            return;
        }
        for seed in 0..300u64 {
            let mut rng = Lcg(seed * 7919 + 1);
            let mut n = Names::default();
            let mut reserved: Vec<(Arc<str>, usize)> = Vec::new();
            let mut marks: Vec<usize> = Vec::new();
            for step in 0..200 {
                let what = format!("seed {seed} step {step}");
                match rng.below(10) {
                    0 | 1 | 2 => {
                        let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                        let nm = if rng.coin(2) { h } else { n.fresh(h) };
                        n.push(nm);
                    }
                    3 => {
                        if !n.is_empty() {
                            let mark = *n.marks.last().unwrap();
                            n.pop();
                            reserved.retain(|(_, u)| *u <= mark);
                            marks.retain(|&m| m <= n.mark());
                        }
                    }
                    4 => {
                        let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                        n.reserve(&h);
                        reserved.push((h, n.undo.len()));
                    }
                    5 | 6 => {
                        if !n.is_empty() {
                            let i = rng.below(n.len());
                            let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                            let nm = match rng.below(3) {
                                0 => h,
                                1 => n.fresh(h),
                                _ => Arc::from("‹hidden›"),
                            };
                            n.rename(i, nm);
                        }
                    }
                    7 => marks.push(n.mark()),
                    8 => {
                        // (some positions give their names up together, and each takes a new one)
                        let group: Vec<usize> = (0..n.len()).filter(|_| rng.coin(3)).collect();
                        n.reassign(&group, &group, true, |names, _| {
                            names.fresh(Arc::from(HINTS[rng.below(HINTS.len())]))
                        });
                    }
                    _ => {
                        if let Some(m) = marks.pop() {
                            if m <= n.undo.len() && n.marks.last().is_none_or(|&last| last <= m) {
                                n.rollback(m);
                                reserved.retain(|(_, u)| *u <= m);
                            }
                        }
                    }
                }
                let rs: Vec<Arc<str>> = reserved.iter().map(|(r, _)| r.clone()).collect();
                check_names(&n, &rs, &what);
            }
        }
    }
}
