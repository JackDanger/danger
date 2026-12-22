// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session's tables against a model, under random calls: the one-shot calls, `prepare_…`,
//! `abandon_prepared`, loads that check, loads on trust and loads that are dropped unfinished,
//! `begin_group` and `end_group`, these two also where they must panic. After every call: which items are
//! installed, every name, the trust report, and that an id which was spent holds nothing, is refused
//! where a term names it, and is not issued again. The model foretells the id of every candidate, as a
//! caller can: each call that prepares one takes the next id of its kind, a one-shot call that refuses
//! too.
//!
//! Some calls are made to panic. Each takes the candidate's id all the same. A
//! one-shot call whose preparation panics spends it. A `prepare_…` that panics keeps it, and so does a
//! one-shot call made while an item is outstanding: the id is outstanding with no item, what was prepared before it can
//! still be submitted, and `abandon_prepared` or the end of a load spends it. Every second session has the smallest arena and,
//! midway, hands the kernel a record too wide for it. Every third starts inside twelve nested groups.

use crate::common;
use crate::judged::judged;

use antt_terms::data::{DataSig, FieldSig};
use antt_terms::globals::{DataName, ItemRef, PreparedItem, Statement};
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, DataId, DefId, RecordId, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, k: u64, of: u64) -> bool {
        self.next() % of < k
    }
}

fn ty_n(ts: &Terms, n: u32) -> TmId {
    universe(ts, Level::constant(n))
}
fn def_t(ts: &Terms, d: DefId) -> TmId {
    ts.add(Tm::Def(d, levels(ts, &[])))
}
fn rec_t(ts: &Terms, r: RecordId) -> TmId {
    ts.add(Tm::RecordTy(r, levels(ts, &[])))
}

/// What an item is, for the model.
#[derive(Clone, Debug)]
enum Spec {
    /// \`name : Type 1 = Type 0\`, or (bad) \`name : Type 0 = Type 0\`
    Ty1 {
        name: String,
        bad: bool,
    },
    /// \`name : Type 1 = d\` for a Type-1 definition d
    RefDef {
        name: String,
        to: DefId,
    },
    /// \`name : D = c\` (first constructor)
    Point {
        name: String,
        data: DataId,
    },
    /// \`name : Type 0 = R\`
    RecDef {
        name: String,
        rec: RecordId,
    },
    /// \`name : D\`, no body
    Assumed {
        name: String,
        data: DataId,
    },
    Data {
        name: String,
        cons: Vec<String>,
    },
    Record {
        name: String,
    },
}
impl Spec {
    fn name(&self) -> &str {
        match self {
            Spec::Ty1 { name, .. }
            | Spec::RefDef { name, .. }
            | Spec::Point { name, .. }
            | Spec::RecDef { name, .. }
            | Spec::Assumed { name, .. }
            | Spec::Data { name, .. }
            | Spec::Record { name } => name,
        }
    }
    fn is_type1_def(&self) -> bool {
        matches!(self, Spec::Ty1 { bad: false, .. } | Spec::RefDef { .. })
    }
    /// (ty, body) for a definition
    fn terms(&self, ts: &Terms) -> (TmId, Option<TmId>) {
        match self {
            Spec::Ty1 { bad: false, .. } => (ty_n(ts, 1), Some(ty_n(ts, 0))),
            Spec::Ty1 { bad: true, .. } => (ty_n(ts, 0), Some(ty_n(ts, 0))),
            Spec::RefDef { to, .. } => (ty_n(ts, 1), Some(def_t(ts, *to))),
            Spec::Point { data, .. } => (sort(ts, *data, &[], &[]), Some(point(ts, *data, 0, &[]))),
            Spec::RecDef { rec, .. } => (ty_n(ts, 0), Some(rec_t(ts, *rec))),
            Spec::Assumed { data, .. } => (sort(ts, *data, &[], &[]), None),
            _ => unreachable!(),
        }
    }
}

/// The smallest arena that a session can have: `with_nodes` raises 0 to its floor.
fn smallest_arena() -> ArenaCapacity {
    ArenaCapacity::with_nodes(0)
}

/// A candidate as it is handed to the kernel.
enum Handed {
    /// its type, and its body if it has one
    Def(TmId, Option<TmId>),
    Data(DataSig),
    Record(RecordSig),
}

const NAMES: [&str; 12] = [
    "M.A", "M.B", "N.D", "R", "M.R2", "X", "Ö.y", "MM.z", "M-x.q", "Mé.w", ".lead", "tail.",
];
const CONS: [&str; 5] = ["c", "w", "M.c", "N.k", "é.c"];

#[derive(Default, Clone)]
struct Model {
    /// installed items: id -> spec
    live: BTreeMap<ItemRef, Spec>,
    on_trust: BTreeSet<ItemRef>,
}

struct Fuzz {
    g: Globals,
    m: Model,
    prelude_names: Vec<String>,
    issued: HashSet<ItemRef>,
    /// the id that the next definition, data declaration and record gets
    next: [u32; 3],
    /// every id ever issued, with the spec it was issued for
    ever: BTreeMap<ItemRef, Spec>,
    groups: Vec<Model>,
    pending: Vec<(PreparedItem, Spec)>,
    /// prepared after a call that panicked and kept its id: these can be submitted nowhere
    late: Vec<(PreparedItem, Spec)>,
    /// a load was dropped unfinished: its item's id is outstanding
    dropped_outstanding: bool,
    /// a call that panicked keeps an id, which no item has
    kept_by_a_panic: bool,
    log: Vec<String>,
    stats: BTreeMap<&'static str, u64>,
}

impl Fuzz {
    fn new(g: Globals) -> Fuzz {
        let prelude_names: Vec<String> = g
            .defs()
            .iter()
            .flatten()
            .map(|d| d.name.to_string())
            .collect();
        Fuzz {
            g,
            m: Model::default(),
            next: [prelude_names.len() as u32, 0, 0],
            prelude_names,
            issued: HashSet::new(),
            ever: BTreeMap::new(),
            groups: vec![],
            pending: vec![],
            late: vec![],
            dropped_outstanding: false,
            kept_by_a_panic: false,
            log: vec![],
            stats: BTreeMap::new(),
        }
    }

    fn fail(&self, what: String) -> ! {
        panic!("{what}\n--- ops:\n{}", self.log.join("\n"));
    }

    /// Every name a live item bears (the prelude's, definitions', sorts', records', constructors').
    fn live_names(&self, m: &Model) -> Vec<String> {
        let mut out = self.prelude_names.clone();
        for s in m.live.values() {
            out.push(s.name().to_string());
            if let Spec::Data { cons, .. } = s {
                out.extend(cons.iter().cloned());
            }
        }
        out
    }

    /// Whether \`s\` would be admitted given \`m\` (\`trusted\`: scope and names only).
    fn predict(&self, m: &Model, s: &Spec, trusted: bool) -> bool {
        let names = self.live_names(m);
        if names.iter().any(|n| n == s.name()) {
            return false;
        }
        let live = |r: ItemRef| m.live.contains_key(&r);
        match s {
            Spec::Ty1 { bad, .. } => trusted || !bad,
            Spec::RefDef { to, .. } => live(ItemRef::Def(*to)),
            Spec::Point { data, .. } | Spec::Assumed { data, .. } => live(ItemRef::Data(*data)),
            Spec::RecDef { rec, .. } => live(ItemRef::Record(*rec)),
            Spec::Data { .. } | Spec::Record { .. } => true,
        }
    }

    fn pick_spec(
        &self,
        r: &mut Rng,
        extra_type1: &[DefId],
        extra_data: &[DataId],
        extra_rec: &[RecordId],
    ) -> Spec {
        let name = NAMES[r.below(NAMES.len())].to_string();
        let t1: Vec<DefId> = (self.ever.iter())
            .filter_map(|(k, s)| match k {
                ItemRef::Def(d) if s.is_type1_def() => Some(*d),
                _ => None,
            })
            .chain(extra_type1.iter().copied())
            .collect();
        let ds: Vec<DataId> = (self.ever.keys())
            .filter_map(|k| match k {
                ItemRef::Data(d) => Some(*d),
                _ => None,
            })
            .chain(extra_data.iter().copied())
            .collect();
        let rs: Vec<RecordId> = (self.ever.keys())
            .filter_map(|k| match k {
                ItemRef::Record(x) => Some(*x),
                _ => None,
            })
            .chain(extra_rec.iter().copied())
            .collect();
        match r.below(8) {
            0 => Spec::Ty1 {
                name,
                bad: r.chance(1, 4),
            },
            1 if !t1.is_empty() => Spec::RefDef {
                name,
                to: t1[r.below(t1.len())],
            },
            2 if !ds.is_empty() => Spec::Point {
                name,
                data: ds[r.below(ds.len())],
            },
            3 if !rs.is_empty() => Spec::RecDef {
                name,
                rec: rs[r.below(rs.len())],
            },
            4 if !ds.is_empty() => Spec::Assumed {
                name,
                data: ds[r.below(ds.len())],
            },
            5 | 6 => {
                let a = CONS[r.below(CONS.len())].to_string();
                let mut cons = vec![a.clone()];
                if r.chance(1, 2) {
                    let b = CONS[r.below(CONS.len())].to_string();
                    if b != a {
                        cons.push(b);
                    }
                }
                Spec::Data { name, cons }
            }
            7 => Spec::Record { name },
            _ => Spec::Ty1 { name, bad: false },
        }
    }

    /// The id that a candidate `s` gets if it is prepared now, by the caller or inside a one-shot call.
    /// It is issued with that, whatever becomes of the candidate.
    fn foretell(&mut self, s: &Spec) -> ItemRef {
        let (kind, id): (usize, fn(u32) -> ItemRef) = match s {
            Spec::Data { .. } => (1, |n| ItemRef::Data(DataId(n))),
            Spec::Record { .. } => (2, |n| ItemRef::Record(RecordId(n))),
            _ => (0, |n| ItemRef::Def(DefId(n))),
        };
        let foretold = id(self.next[kind]);
        self.next[kind] += 1;
        self.note_issued(foretold, s);
        foretold
    }

    fn note_issued(&mut self, id: ItemRef, s: &Spec) {
        if !self.issued.insert(id) {
            self.fail(format!(
                "id {id:?} issued AGAIN, now for {s:?} (before: {:?})",
                self.ever.get(&id)
            ));
        }
        self.ever.insert(id, s.clone());
    }

    /// The candidate `s`. A `spoiled` one holds a handle of a scratch region that has been dropped, as the
    /// definition's type or as the type of one more field, and every call that prepares it panics.
    fn handed(&self, s: &Spec, spoiled: bool) -> Handed {
        let ts = self.g.terms();
        let dropped = spoiled.then(|| {
            let _region = ts.scratch();
            ty_n(ts, 0)
        });
        match s {
            Spec::Data { name, cons } => {
                let mut sig = plain(name, cons.iter().map(|c| constant(c)).collect());
                let name = "x".to_string();
                sig.cons[0]
                    .fields
                    .extend(dropped.map(|ty| FieldSig::Ext { name, ty }));
                Handed::Data(sig)
            }
            Spec::Record { name } => {
                let mut sig = empty_record(name);
                sig.fields.extend(dropped.map(|ty| ("f".to_string(), ty)));
                Handed::Record(sig)
            }
            _ => {
                let (ty, body) = s.terms(ts);
                Handed::Def(dropped.unwrap_or(ty), body)
            }
        }
    }

    fn prepare(&mut self, s: &Spec, handed: Handed) -> PreparedItem {
        match handed {
            Handed::Data(sig) => PreparedItem::Data(self.g.prepare_data(sig)),
            Handed::Record(sig) => PreparedItem::Record(self.g.prepare_record(&sig)),
            Handed::Def(ty, body) => PreparedItem::Def(match body {
                Some(b) => self.g.prepare_definition(s.name(), &[], ty, b),
                None => self.g.prepare_assumed_definition(s.name(), &[], ty),
            }),
        }
    }

    fn one_shot(&mut self, s: &Spec, handed: Handed) -> Result<ItemRef, antt_terms::Error> {
        match handed {
            Handed::Data(sig) => self.g.add_data(&sig).map(ItemRef::Data),
            Handed::Record(sig) => self.g.add_record(&sig).map(ItemRef::Record),
            Handed::Def(ty, body) => match body {
                Some(b) => self.g.add_definition(s.name(), &[], ty, b),
                None => self.g.add_assumed_definition(s.name(), &[], ty),
            }
            .map(ItemRef::Def),
        }
    }

    /// `call`, which is made for the candidate `s`, has to panic. It is counted under `what`.
    fn panics(&mut self, what: &'static str, s: &Spec, call: impl FnOnce(&mut Fuzz)) {
        self.log.push(format!("{what}: {s:?}"));
        if catch_unwind(AssertUnwindSafe(|| call(self))).is_ok() {
            self.fail(format!("{what}: there was no panic"));
        }
        self.count(what);
    }

    fn abandon(&mut self) {
        self.log.push("abandon".into());
        self.g.abandon_prepared();
        self.pending.clear();
        self.late.clear();
        self.dropped_outstanding = false;
        self.kept_by_a_panic = false;
    }

    fn begin_group(&mut self) {
        self.log.push("begin_group".into());
        self.g.begin_group();
        self.groups.push(self.m.clone());
        let depth = self.groups.len() as u64;
        let deepest = self.stats.entry("deepest group").or_default();
        *deepest = (*deepest).max(depth);
    }

    /// In a session with the smallest arena: abandons what is outstanding (so that a one-shot call is not
    /// refused at its entry), then hands the kernel a record with one field more than the table of fields
    /// holds, by a one-shot call or by `prepare_record`, and requires a panic. The fields are written
    /// after the record's block is closed, so this panics later than a spoiled candidate does.
    fn a_record_too_wide(&mut self, r: &mut Rng) {
        self.abandon();
        let s = Spec::Record {
            name: "Wide".into(),
        };
        let t0 = ty_n(self.g.terms(), 0);
        let wide = RecordSig {
            fields: vec![("f".to_string(), t0); smallest_arena().runs + 1],
            level: Level::constant(1),
            ..empty_record(s.name())
        };
        if r.chance(1, 2) {
            self.foretell(&s);
            self.panics("one-shot, too wide", &s, |f| drop(f.g.add_record(&wide)));
        } else {
            self.foretell(&s);
            self.panics("prepare, too wide", &s, |f| drop(f.g.prepare_record(&wide)));
            self.kept_by_a_panic = true;
        }
        self.check();
    }

    fn count(&mut self, what: &'static str) {
        *self.stats.entry(what).or_default() += 1;
    }

    fn outstanding(&self) -> bool {
        !self.pending.is_empty() || self.dropped_outstanding || self.kept_by_a_panic
    }

    fn step(&mut self, r: &mut Rng) {
        let op = r.below(18);
        match op {
            // one-shot door
            0..=3 if !self.outstanding() => {
                let s = self.pick_spec(r, &[], &[], &[]);
                let want = self.predict(&self.m, &s, false);
                let foretold = self.foretell(&s);
                let got = self.one_shot(&s, self.handed(&s, false));
                self.log.push(format!(
                    "one-shot {s:?} -> {:?}",
                    got.as_ref().map_err(|e| e.kind)
                ));
                match (got, want) {
                    (Ok(id), true) => {
                        assert_eq!(id, foretold);
                        self.m.live.insert(id, s);
                        self.count("one-shot admitted");
                    }
                    // (its id is spent: `check` holds that it names nothing from here on)
                    (Err(_), false) => self.count("one-shot refused"),
                    (got, want) => self.fail(format!(
                        "one-shot {s:?}: got {:?}, model said {want}",
                        got.map_err(|e| e.kind)
                    )),
                }
            }
            // prepare
            4 | 5 if !self.dropped_outstanding => {
                let (t1, ds, rs) = self.pending_ids();
                let s = self.pick_spec(r, &t1, &ds, &rs);
                let foretold = self.foretell(&s);
                let p = self.prepare(&s, self.handed(&s, false));
                self.log.push(format!("prepare {s:?} as {:?}", p.item()));
                assert_eq!(p.item(), foretold);
                match self.kept_by_a_panic {
                    true => self.late.push((p, s)),
                    false => self.pending.push((p, s)),
                }
            }
            // a load of the next item alone. Finished, it spends what else is outstanding; dropped, it installs nothing
            6 | 7 if !self.pending.is_empty() && !self.dropped_outstanding => {
                let (p, s) = self.pending.remove(0);
                let want = self.predict(&self.m, &s, false);
                let id = p.item();
                let checking = self.g.begin_checking(&[&p]);
                let got = checking.worker(StackBudget::UNLIMITED).check(p).verdict;
                self.log.push(format!(
                    "submit {s:?} -> {:?}",
                    got.as_ref().map_err(|e| e.kind)
                ));
                if got.is_ok() != want {
                    self.fail(format!("alone {s:?}: got {got:?}, model said {want}"));
                }
                if op == 6 {
                    drop(checking);
                    self.dropped_outstanding = true;
                    self.count("load dropped");
                } else {
                    assert_eq!(self.g.finish_checking(checking), usize::from(want));
                    if want {
                        self.m.live.insert(id, s);
                    }
                    self.pending.clear();
                    self.late.clear();
                    self.kept_by_a_panic = false;
                }
            }
            8 => self.abandon(),
            // a load of everything pending
            9 if !self.pending.is_empty() && !self.dropped_outstanding => {
                let trusted = r.chance(1, 2);
                let items: Vec<(PreparedItem, Spec)> = std::mem::take(&mut self.pending);
                self.log.push(format!(
                    "load (trusted: {trusted}) of {} items",
                    items.len()
                ));
                let refs: Vec<&PreparedItem> = items.iter().map(|(p, _)| p).collect();
                let checking = self.g.begin_checking(&refs);
                let mut m = self.m.clone();
                let mut admitted = 0;
                {
                    let fresh = || checking.worker(StackBudget::UNLIMITED);
                    for (p, s) in items {
                        let want = self.predict(&m, &s, trusted);
                        let id = p.item();
                        let got = match trusted {
                            true => {
                                fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), p)
                            }
                            false => fresh().check(p).verdict,
                        };
                        self.log.push(format!(
                            "  load item {s:?} -> {:?}",
                            got.as_ref().map_err(|e| e.kind)
                        ));
                        match (got.is_ok(), want) {
                            (true, true) => {
                                m.live.insert(id, s);
                                if trusted {
                                    m.on_trust.insert(id);
                                }
                                admitted += 1;
                            }
                            (false, false) => break,
                            (g_, w) => self.fail(format!("load {s:?}: got {g_}, model said {w}")),
                        }
                    }
                }
                let n = self.g.finish_checking(checking);
                self.count(if trusted {
                    "load on trust"
                } else {
                    "load checked"
                });
                *self.stats.entry("load items installed").or_default() += n as u64;
                if n != admitted {
                    self.fail(format!("finish_checking installed {n}, model {admitted}"));
                }
                // (the end of a load spends every outstanding id)
                self.kept_by_a_panic = false;
                self.late.clear();
                self.m = m;
            }
            10 | 11 => {
                if self.outstanding() {
                    // a driver bug: refused, and nothing changes
                    let before = self.g.item_refs().collect::<Vec<_>>();
                    let r = catch_unwind(AssertUnwindSafe(|| self.g.begin_group()));
                    if r.is_ok() {
                        self.fail("begin_group with an item outstanding was not refused".into());
                    }
                    assert_eq!(self.g.item_refs().collect::<Vec<_>>(), before);
                    self.log.push("begin_group refused (outstanding)".into());
                } else {
                    self.begin_group();
                }
            }
            12 | 13 => {
                let keep = r.chance(1, 2);
                if self.outstanding() || self.groups.is_empty() {
                    let r = catch_unwind(AssertUnwindSafe(|| self.g.end_group(keep)));
                    if r.is_ok() {
                        self.fail("end_group was not refused".into());
                    }
                    self.log.push("end_group refused".into());
                } else {
                    self.log.push(format!("end_group({keep})"));
                    self.g.end_group(keep);
                    let snap = self.groups.pop().unwrap();
                    if !keep {
                        if snap.live.len() < self.m.live.len() {
                            self.count("withdrawals that took items");
                        }
                        self.m = snap;
                    }
                    self.count(if keep {
                        "groups kept"
                    } else {
                        "groups withdrawn"
                    });
                }
            }
            // a one-shot call whose preparation panics before its block is closed: the id is spent, and
            // no table of the arena is shorter after the call than before it
            14 if !self.outstanding() => {
                let s = self.pick_spec(r, &[], &[], &[]);
                self.foretell(&s);
                let handed = self.handed(&s, true);
                let before = self.g.terms().final_lengths();
                self.panics("one-shot, spoiled", &s, |f| drop(f.one_shot(&s, handed)));
                let after = self.g.terms().final_lengths();
                if (0..4).any(|k| after[k] < before[k]) {
                    self.fail(format!(
                        "a one-shot call whose preparation panicked cut one of the arena's \
                         tables (nodes, fields, level arguments, arguments), which only grow: \
                         {before:?} before the call, {after:?} after it"
                    ));
                }
            }
            // a `prepare_…` that panics: it keeps its id, and what is pending stays so
            15 if !self.dropped_outstanding => {
                let (t1, ds, rs) = self.pending_ids();
                let s = self.pick_spec(r, &t1, &ds, &rs);
                self.foretell(&s);
                let handed = self.handed(&s, true);
                self.panics("prepare, spoiled", &s, |f| drop(f.prepare(&s, handed)));
                self.kept_by_a_panic = true;
            }
            // a one-shot call while an item is outstanding: refused at its entry, and it keeps its candidate's id
            16 if self.outstanding() => {
                let s = self.pick_spec(r, &[], &[], &[]);
                self.foretell(&s);
                let handed = self.handed(&s, false);
                self.panics("one-shot at its entry", &s, |f| {
                    drop(f.one_shot(&s, handed))
                });
                self.kept_by_a_panic = true;
            }
            // what was prepared after a call that panicked is refused where a load begins, as out of its place
            17 if !self.late.is_empty() => {
                let (p, s) = self.late.remove(0);
                self.panics("load, after a panic", &s, |f| {
                    drop(f.g.begin_checking(&[&p]))
                });
            }
            _ => {}
        }
        self.check();
    }

    fn pending_ids(&self) -> (Vec<DefId>, Vec<DataId>, Vec<RecordId>) {
        let (mut t1, mut ds, mut rs) = (vec![], vec![], vec![]);
        for (p, s) in &self.pending {
            match p.item() {
                ItemRef::Def(d) if s.is_type1_def() => t1.push(d),
                ItemRef::Data(d) => ds.push(d),
                ItemRef::Record(x) => rs.push(x),
                _ => {}
            }
        }
        (t1, ds, rs)
    }

    fn check(&mut self) {
        let g = &self.g;
        // the ids: what is issued next, and a row for each id that is no longer outstanding
        let rows = [g.defs().len(), g.datas().len(), g.records().len()].map(|n| n as u32);
        if g.next_data_id() != DataId(self.next[1])
            || (!self.outstanding() && rows != self.next)
            || (0..3).any(|k| rows[k] > self.next[k])
        {
            self.fail(format!(
                "ids: the kernel has {rows:?} rows and issues {:?} next, model {:?}",
                g.next_data_id(),
                self.next
            ));
        }
        // the items
        let got: BTreeSet<ItemRef> = g
            .item_refs()
            .filter(|i| !matches!(i, ItemRef::Def(d) if g.is_prelude(*d)))
            .collect();
        let want: BTreeSet<ItemRef> = self.m.live.keys().copied().collect();
        if got != want {
            self.fail(format!("items: kernel {got:?}, model {want:?}"));
        }
        // names
        for (id, s) in &self.m.live {
            match (id, s) {
                (ItemRef::Def(d), _) => {
                    if g.lookup(s.name()) != Some(*d)
                        || g.def(*d).map(|x| x.name.to_string()) != Some(s.name().into())
                    {
                        self.fail(format!("def {d:?} {s:?} not found by its name"));
                    }
                }
                (ItemRef::Data(d), Spec::Data { name, cons }) => {
                    if !matches!(g.lookup_data(name), Some(DataName::Sort(x)) if x.data == *d) {
                        self.fail(format!("data {d:?} {name} not found by its name"));
                    }
                    for c in cons {
                        if !g.cons_named(c).iter().any(|k| k.data == *d) {
                            self.fail(format!("constructor {c} of {d:?} not found"));
                        }
                    }
                }
                (ItemRef::Record(x), _) => {
                    if g.lookup_data(s.name()) != Some(DataName::Record(*x)) {
                        self.fail(format!("record {x:?} not found by its name"));
                    }
                }
                _ => unreachable!(),
            }
        }
        let names = self.live_names(&self.m);
        for n in NAMES.iter().chain(CONS.iter()) {
            let taken = names.iter().any(|x| x.as_str() == *n);
            if g.name_taken(n) != taken {
                self.fail(format!(
                    "name_taken({n}) = {}, model {taken}",
                    g.name_taken(n)
                ));
            }
            let cons_model: usize = (self.m.live.values())
                .filter(|s| matches!(s, Spec::Data { cons, .. } if cons.iter().any(|c| c.as_str() == *n)))
                .count();
            if g.cons_named(n).len() != cons_model {
                self.fail(format!(
                    "cons_named({n}): {} vs model {cons_model}",
                    g.cons_named(n).len()
                ));
            }
        }
        // the heads
        for q in [
            "M", "N", "Ö", "MM", "M-x", "Mé", "tail", "", "lead", "Prim", "Pri", "M.A", "é", "X",
            "R", "Mx",
        ] {
            let model = names
                .iter()
                .any(|n| matches!(n.split_once('.'), Some((h, _)) if !h.is_empty() && h == q));
            if g.name_heads_an_item(q) != model {
                self.fail(format!(
                    "name_heads_an_item({q:?}) = {}, model {model}",
                    g.name_heads_an_item(q)
                ));
            }
        }
        // mentions of what is there are there
        for i in g.item_refs() {
            for m in g.mentions_of(i) {
                let there = match *m {
                    ItemRef::Def(d) => g.def(d).is_some(),
                    ItemRef::Data(x) => g.data(x).is_some(),
                    ItemRef::Record(x) => g.record(x).is_some(),
                };
                if !there {
                    self.fail(format!("{i:?} mentions {m:?}, which is not there"));
                }
            }
        }
        if let Err(e) = g.mentions_cover_traces() {
            self.fail(format!("mentions_cover_traces: {e}"));
        }
        // trust
        let on_trust = self
            .m
            .on_trust
            .iter()
            .filter(|i| self.m.live.contains_key(*i))
            .count();
        if g.admitted_on_trust() != on_trust || g.trust_report().on_trust.len() != on_trust {
            self.fail(format!(
                "on trust: {} / {} vs model {on_trust}",
                g.admitted_on_trust(),
                g.trust_report().on_trust.len()
            ));
        }
        let assumed: BTreeSet<String> = (self.m.live.values())
            .filter(|s| matches!(s, Spec::Assumed { .. }))
            .map(|s| s.name().to_string())
            .collect();
        let got_assumed: BTreeSet<String> = g
            .trust_report()
            .assumed
            .iter()
            .map(|n| n.to_string())
            .collect();
        if got_assumed != assumed {
            self.fail(format!("assumed {got_assumed:?} vs model {assumed:?}"));
        }
        // nothing prepared: the prelude alone iff the model holds nothing
        if !self.outstanding() && g.holds_only_prelude() != self.m.live.is_empty() {
            self.fail(format!(
                "holds_only_prelude {} with {} items",
                g.holds_only_prelude(),
                self.m.live.len()
            ));
        }
        // every spent id names nothing, by judge
        let spent: Vec<ItemRef> = (self.issued.iter())
            .filter(|i| !self.m.live.contains_key(*i))
            .filter(|i| !self.pending.iter().any(|(p, _)| p.item() == **i))
            .copied()
            .collect();
        for i in spent {
            let ts = g.terms();
            let (t, kind) = match i {
                ItemRef::Def(d) => (def_t(ts, d), ErrorKind::UnknownDefinition),
                ItemRef::Data(x) => (sort(ts, x, &[], &[]), ErrorKind::UnknownData),
                ItemRef::Record(x) => (rec_t(ts, x), ErrorKind::UnknownData),
            };
            let there = match i {
                ItemRef::Def(d) => g.def(d).is_some(),
                ItemRef::Data(x) => g.data(x).is_some(),
                ItemRef::Record(x) => g.record(x).is_some(),
            };
            if there {
                self.fail(format!("spent {i:?} holds an item"));
            }
            match g.judge(
                &[],
                Statement::Holds {
                    ty: ty_n(ts, 2),
                    tm: t,
                },
            ) {
                Err(e) if e.kind == kind => *self.stats.entry("spent ids judged").or_default() += 1,
                other => self.fail(format!(
                    "judge of spent {i:?}: {:?}",
                    other.map(|j| j.is_some()).map_err(|e| e.kind)
                )),
            }
        }
    }
}

#[test]
fn groups_and_ids_by_a_model() {
    let mut total = 0;
    let mut stats: BTreeMap<&'static str, u64> = BTreeMap::new();
    for seed in 1..=400u64 {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let small = seed.is_multiple_of(2);
        let mut f = Fuzz::new(match small {
            true => judged(Globals::with_limits(
                Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(smallest_arena()),
            )),
            false => judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        });
        if seed.is_multiple_of(3) {
            (0..12).for_each(|_| f.begin_group());
        }
        for step in 0..70 {
            if small && step == 35 {
                f.a_record_too_wide(&mut r);
            }
            f.step(&mut r);
            total += 1;
        }
        // close everything
        f.abandon();
        while !f.groups.is_empty() {
            let keep = r.chance(1, 2);
            f.g.end_group(keep);
            let snap = f.groups.pop().unwrap();
            if !keep {
                f.m = snap;
            }
            f.check();
        }
        for (k, v) in &f.stats {
            if *k == "deepest group" {
                let e = stats.entry(*k).or_default();
                *e = (*e).max(*v);
            } else {
                *stats.entry(*k).or_default() += *v;
            }
        }
    }
    eprintln!("ZZ steps {total}; {stats:?}");
    for met in [
        "one-shot refused",
        "one-shot admitted",
        "load dropped",
        "spent ids judged",
        "one-shot, spoiled",
        "prepare, spoiled",
        "one-shot at its entry",
        "load, after a panic",
    ] {
        assert!(stats.get(met).is_some_and(|&n| n > 100), "{met}: {stats:?}");
    }
    for met in ["one-shot, too wide", "prepare, too wide"] {
        assert!(stats.get(met).is_some_and(|&n| n > 50), "{met}: {stats:?}");
    }
}

/// name_heads_an_item against the first-segment model, over many names, with withdrawals.
#[test]
fn the_heads_of_names_by_a_model() {
    let alphabet = [
        "A", "B", ".", "é", "-", "/", "ℕ", "a", "0", " ", "\u{7f}", "Z",
    ];
    for seed in 1..=300u64 {
        let mut r = Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut live: Vec<Vec<String>> = vec![
            g.defs()
                .iter()
                .flatten()
                .map(|d| d.name.to_string())
                .collect(),
        ];
        let mut queries: BTreeSet<String> = BTreeSet::new();
        for _ in 0..40 {
            let len = 1 + r.below(5);
            let name: String = (0..len)
                .map(|_| alphabet[r.below(alphabet.len())])
                .collect();
            let mut q = String::new();
            for ch in name.chars() {
                queries.insert(q.clone());
                q.push(ch);
            }
            queries.insert(name.clone());
            match r.below(6) {
                0 => {
                    g.begin_group();
                    live.push(vec![]);
                }
                1 if live.len() > 1 => {
                    let keep = r.chance(1, 2);
                    g.end_group(keep);
                    let top = live.pop().unwrap();
                    if keep {
                        live.last_mut().unwrap().extend(top);
                    }
                }
                _ => {
                    let (t1, t0) = (ty_n(g.terms(), 1), ty_n(g.terms(), 0));
                    let ok = match r.below(3) {
                        0 => g.add_definition(&name, &[], t1, t0).is_ok(),
                        1 => {
                            let con = format!("{name}{}", alphabet[r.below(alphabet.len())]);
                            let ok = g
                                .add_data(&plain(&format!("{name}·s"), vec![constant(&con)]))
                                .is_ok();
                            if ok {
                                live.last_mut().unwrap().push(format!("{name}·s"));
                                live.last_mut().unwrap().push(con.clone());
                            }
                            queries.insert(con);
                            false
                        }
                        _ => g.add_record(&empty_record(&name)).is_ok(),
                    };
                    if ok {
                        live.last_mut().unwrap().push(name.clone());
                    }
                }
            }
            let all: Vec<&String> = live.iter().flatten().collect();
            for q in &queries {
                let model = all.iter().any(|n| matches!(n.split_once('.'), Some((h, _)) if !h.is_empty() && h == q.as_str()));
                assert_eq!(
                    g.name_heads_an_item(q),
                    model,
                    "seed {seed}: {q:?} among {all:?}"
                );
            }
        }
    }
}

/// The public `mentions_of` at a spent id: a panic, not an answer.
#[test]
#[should_panic(expected = "no item is held under id #")]
fn the_mentions_of_a_withdrawn_id_are_a_panic() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    g.begin_group();
    let (t1, t0) = (ty_n(g.terms(), 1), ty_n(g.terms(), 0));
    let a = g.add_definition("A", &[], t1, t0).unwrap();
    g.end_group(false);
    let _ = g.mentions_of(ItemRef::Def(a));
}

/// `holds_only_prelude` does not tell a spent id from one that was never issued: an empty row is no item.
#[test]
fn a_spent_id_is_no_item_beyond_the_prelude() {
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let _ = g.prepare_record(&empty_record("W"));
    g.abandon_prepared();
    assert_eq!(g.records().len(), 1);
    assert!(g.holds_only_prelude());
}
