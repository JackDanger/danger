// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel checks an item (a definition, a data declaration or a record) with only the EARLIER
//! items in view: not its own names, and not a later item's.
//!
//! Nothing else keeps `data Bad = mk (f : Bad → Empty)` out. "There is no positivity check, because
//! there is nothing to check" (`docs/kernel/theory-data.md`, 17.2): asked about `Bad → Empty`, the
//! kernel finds no `Bad`. Each test names the rule that it holds: Δ1 (`docs/kernel/theory.md`,
//! section 8) for a definition, a row of Δ3a's S1 to S8 for a data declaration, Δ4a for a record.
//!
//! Only a caller in Rust can put these cases to the kernel. (An item's own names in a face are the
//! exception: see the last test.) The front end (`crates/antt-text`) resolves names, and refuses an
//! item's own name or a later one before the kernel is asked. So does its reader of binary files. A
//! caller in Rust writes ids, and can write the id that an item is about to get
//! (`Globals::next_data_id` announces it). These tests do that.
//!
//! Every case is submitted by every [`Road`]. Admission on trust is not among them. It types
//! nothing, and its scope pass has a data declaration's own names in view on purpose, so there
//! `data D = c (e : D)` with `e` external is admitted (`PreparedData::admit_trusted`).
//! `api_refusals.rs` asks it about a definition that names itself and about a later item.
//!
//! After every refusal the session holds what it held: the same items under the same ids, and the
//! same names. The refused item's id is spent, by every road ([`assert_ids_after_a_refusal`]). Then a
//! twin is admitted, in the same session, by the same road:
//! the same code writes it, naming an EARLIER item where the case named its own or a later one. So a
//! refusal is about whose name it is, and not about how the case is spelled.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;

// ---- the roads ----

/// A way to have an item checked and installed: the doors called, in order.
#[derive(Clone, Copy, Debug)]
enum Road {
    /// `add_definition`, `add_assumed_definition`, `add_data`, `add_record`.
    OneShot,
    /// `prepare_…`, then a load that is checked in order ([`loaded`]).
    InOrder,
    /// `prepare_…`, `begin_checking`, a check of each item, `finish_checking`.
    Load(By),
}

/// Who checks the items of a load. The two part ways at a load's second item, which a worker meets
/// in the arena that it used for the first, emptied.
#[derive(Clone, Copy, Debug)]
enum By {
    /// A new worker for each item.
    Fresh,
    /// `Worker::check`, with one worker for the whole load.
    Worker,
}

const ROADS: [Road; 4] = [
    Road::OneShot,
    Road::InOrder,
    Road::Load(By::Fresh),
    Road::Load(By::Worker),
];

/// An item as a caller holds it before any call. None has a level parameter.
enum Item {
    Def {
        name: &'static str,
        ty: TmId,
        body: TmId,
    },
    /// `name : ty`, with no body. Its type is checked as a definition's is.
    Assumed {
        name: &'static str,
        ty: TmId,
    },
    Data(DataSig),
    Record(RecordSig),
}

impl Item {
    fn prepare(self, g: &mut Globals) -> PreparedItem {
        match self {
            Item::Def { name, ty, body } => {
                PreparedItem::Def(g.prepare_definition(name, &[], ty, body))
            }
            Item::Assumed { name, ty } => {
                PreparedItem::Def(g.prepare_assumed_definition(name, &[], ty))
            }
            Item::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
            Item::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
        }
    }

    fn kind(&self) -> Kind {
        match self {
            Item::Def { .. } | Item::Assumed { .. } => Kind::Definition,
            Item::Data(_) => Kind::Data,
            Item::Record(_) => Kind::Record,
        }
    }

    fn add(self, g: &mut Globals) -> Result<(), Error> {
        match self {
            Item::Def { name, ty, body } => g.add_definition(name, &[], ty, body).map(drop),
            Item::Assumed { name, ty } => g.add_assumed_definition(name, &[], ty).map(drop),
            Item::Data(sig) => g.add_data(&sig).map(drop),
            Item::Record(sig) => g.add_record(&sig).map(drop),
        }
    }
}

/// The verdicts of a load of `items`, checked in the order `order` (positions in `items`) and
/// listed in that order, and how many items the load's end installed.
fn load<const N: usize>(
    g: &mut Globals,
    by: By,
    items: [PreparedItem; N],
    order: [usize; N],
) -> ([Result<(), Error>; N], usize) {
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let mut items = items.map(Some);
    let mut worker = checking.worker(StackBudget::UNLIMITED);
    let verdicts = order.map(|k| {
        let item = items[k].take().expect("each position once");
        match by {
            By::Fresh => checking.worker(StackBudget::UNLIMITED).check(item).verdict,
            By::Worker => worker.check(item).verdict,
        }
    });
    drop(worker);
    (verdicts, g.finish_checking(checking))
}

/// `item` alone, down `road`.
fn submit(g: &mut Globals, road: Road, item: Item) -> Result<(), Error> {
    match road {
        Road::OneShot => item.add(g),
        Road::InOrder => {
            let prepared = item.prepare(g);
            loaded(g, [prepared])
        }
        Road::Load(by) => {
            let prepared = item.prepare(g);
            let ([verdict], installed) = load(g, by, [prepared], [0]);
            assert_eq!(
                installed,
                usize::from(verdict.is_ok()),
                "a load of one item installs it exactly when it was admitted; {road:?}"
            );
            verdict
        }
    }
}

/// What these tests compare of a session before a case and after its refusal. (The twin that
/// follows asks more: an item left outstanding, or a load left open, would stop it.)
#[derive(PartialEq, Debug)]
struct Held {
    /// The id of every installed item.
    items: Vec<ItemRef>,
    /// Whether each name that a case gives an item is taken: `D`, `F`, `L`.
    names_taken: [bool; 3],
    /// How many constructors bear each name that a case gives a constructor.
    constructors: [usize; 10],
    load_in_flight: bool,
}

fn held(g: &Globals) -> Held {
    let constructors = ["c", "pt", "mk", "lp", "sq", "ap", "cm", "ln", "vl", "fc"];
    Held {
        items: g.item_refs().collect(),
        names_taken: ["D", "F", "L"].map(|name| g.name_taken(name)),
        constructors: constructors.map(|name| g.cons_named(name).len()),
        load_in_flight: g.load_in_flight(),
    }
}

/// Whose name a case writes.
#[derive(Clone, Copy, Debug)]
enum Whose {
    /// The item's own: the id that it is about to get.
    Own,
    /// That of an item installed before.
    Earlier,
}

impl Whose {
    fn of<T>(self, own: T, earlier: T) -> T {
        match self {
            Whose::Own => own,
            Whose::Earlier => earlier,
        }
    }
}

/// Asserts that `verdict` is a refusal of the kind `kind`.
fn assert_refused(verdict: Result<(), Error>, kind: ErrorKind, what: &str) {
    match verdict {
        Ok(()) => panic!("ADMITTED: {what}"),
        Err(e) => assert_eq!(e.kind, kind, "{what}: {}", e.words()),
    }
}

/// The ids that the next definition, data declaration and record get ([`KINDS`]' order), in a
/// session where nothing is prepared.
fn next_ids(g: &Globals) -> [ItemRef; 3] {
    KINDS.map(|kind| kind.next(g))
}

/// What a refusal does to the ids. `before` is [`next_ids`] before the case, and `prepared` the kind
/// of each item that the case submitted. By every road an id is issued once: each item that was
/// prepared and not installed, by the caller or inside a one-shot door, has spent its id, so the next
/// id of its kind lies past it.
fn assert_ids_after_a_refusal(g: &Globals, before: [ItemRef; 3], prepared: &[Kind], what: &str) {
    let mut expected = before;
    for &kind in prepared {
        let next = &mut expected[KINDS.iter().position(|&k| k == kind).expect("a kind")];
        *next = the_one_after(*next);
    }
    assert_eq!(next_ids(g), expected, "{what}: the ids issued next");
}

/// Asserts that the kernel finds nothing at `id`: `Z : Type 0 = id` is refused as a term that names
/// an id never issued is.
fn assert_names_nothing(g: &mut Globals, id: ItemRef, what: &str) {
    let kind = match id {
        ItemRef::Def(_) => Kind::Definition,
        ItemRef::Data(_) => Kind::Data,
        ItemRef::Record(_) => Kind::Record,
    };
    let z = Kind::Definition.holding(g.terms(), "Z", named(g.terms(), id));
    assert_refused(
        z.add(g),
        kind.unknown(),
        &format!("{what}: Z, which holds {id:?}"),
    );
}

/// By each road, in a session that `session` has filled: the item `D` that `write` makes with its
/// own name is refused with `kind`, and the session holds what it held. Then the twin is admitted.
/// It has another id than the case had, and that one names nothing.
fn its_own_name_is_refused<S>(
    what: &str,
    kind: ErrorKind,
    session: impl Fn(&mut Globals) -> S,
    write: impl Fn(&Globals, &S, Whose) -> Item,
) {
    for road in ROADS {
        let what = format!("{what}, by {road:?}");
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let s = session(&mut g);
        let (before, ids) = (held(&g), next_ids(&g));
        let item = write(&g, &s, Whose::Own);
        let of_kind = item.kind();
        let own = of_kind.next(&g);
        assert_refused(submit(&mut g, road, item), kind, &what);
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        assert_ids_after_a_refusal(&g, ids, &[of_kind], &what);
        let twin = write(&g, &s, Whose::Earlier);
        submit(&mut g, road, twin).unwrap_or_else(|e| panic!("{what}: the twin is refused: {e}"));
        assert!(
            g.name_taken("D"),
            "{what}: the twin was admitted, yet no D is installed"
        );
        assert_names_nothing(&mut g, own, &what);
    }
}

// ---- the three kinds of item, each holding one type ----

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Definition,
    Data,
    Record,
}

const KINDS: [Kind; 3] = [Kind::Definition, Kind::Data, Kind::Record];

impl Kind {
    /// The id that the next item of this kind gets, in a session where nothing is prepared.
    fn next(self, g: &Globals) -> ItemRef {
        let id = |items: usize| u32::try_from(items).expect("few items");
        match self {
            Kind::Definition => ItemRef::Def(DefId(id(g.defs().len()))),
            Kind::Data => ItemRef::Data(g.next_data_id()),
            Kind::Record => ItemRef::Record(RecordId(id(g.records().len()))),
        }
    }

    /// An item of this kind that is a type in `Type 0` and holds the closed type `held`:
    /// `name : Type 0 = held`, `data name : Type 0 = c (e : held)`, with `e` an EXTERNAL field, or
    /// `record name : Type 0 {f : held}`.
    fn holding(self, ts: &Terms, name: &'static str, held: TmId) -> Item {
        match self {
            Kind::Definition => Item::Def {
                name,
                ty: universe(ts, zero()),
                body: held,
            },
            Kind::Data => Item::Data(plain(name, vec![taking("c", held)])),
            Kind::Record => Item::Record(RecordSig {
                fields: vec![("f".into(), held)],
                ..empty_record(name)
            }),
        }
    }

    /// How the kernel refuses an id of this kind that names nothing in view. The scope pass answers
    /// first: an id is in view if it was issued before the item was prepared (`published::Bound`)
    /// and holds an item.
    fn unknown(self) -> ErrorKind {
        match self {
            Kind::Definition => ErrorKind::UnknownDefinition,
            Kind::Data | Kind::Record => ErrorKind::UnknownData,
        }
    }
}

/// The id after `item`'s, of the same kind.
fn the_one_after(item: ItemRef) -> ItemRef {
    match item {
        ItemRef::Def(d) => ItemRef::Def(DefId(d.0 + 1)),
        ItemRef::Data(x) => ItemRef::Data(DataId(x.0 + 1)),
        ItemRef::Record(r) => ItemRef::Record(RecordId(r.0 + 1)),
    }
}

/// `item` as a term: a definition, the first sort of a data declaration, or a record.
fn named(ts: &Terms, item: ItemRef) -> TmId {
    let none = levels(ts, &[]);
    ts.add(match item {
        ItemRef::Def(d) => Tm::Def(d, none),
        ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
        ItemRef::Record(r) => Tm::RecordTy(r, none),
    })
}

/// `name (e : ty)`: a constructor of sort #0 with one external field.
fn taking(name: &str, ty: TmId) -> ConSig {
    let e = FieldSig::Ext {
        name: "e".into(),
        ty,
    };
    ConSig {
        fields: vec![e],
        ..constant(name)
    }
}

/// `let _ : its_type = it in then`: a term that mentions `it` and is `then`. All three are closed.
/// With it a constant can be mentioned, well typed, wherever a term or a type stands.
fn mentioning(ts: &Terms, its_type: TmId, it: TmId, then: TmId) -> TmId {
    ts.add(Tm::Let(ts.name("_"), its_type, it, then))
}

/// `from → to`, both closed.
fn arrow(ts: &Terms, from: TmId, to: TmId) -> TmId {
    ts.add(Tm::Pi(ts.name("_"), from, to))
}

/// `Two`, as a type.
fn two_ty(ts: &Terms, two: DataId) -> TmId {
    sort(ts, two, &[], &[])
}

/// What every case here rests on: the id that it writes as the item's own is the id that the item
/// gets.
#[test]
fn the_next_id_is_the_id_given() {
    for kind in KINDS {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let two = two(&mut g);
        let next = kind.next(&g);
        let item = kind.holding(g.terms(), "D", two_ty(g.terms(), two));
        assert_eq!(
            item.prepare(&mut g).item(),
            next,
            "{kind:?}: the item got another id than these tests write as its own"
        );
    }
}

/// Δ1, S3 and Δ4a at their plainest: `D : Type 0 = D`, `data D = c (e : D)` with `e` external, and
/// `record D {f : D}`. The twin holds `E`, an earlier item of the same kind.
#[test]
fn an_item_does_not_hold_itself() {
    for kind in KINDS {
        its_own_name_is_refused(
            &format!("{kind:?}: an item that holds itself"),
            kind.unknown(),
            |g| {
                let two = two(g);
                let earlier = kind.next(g);
                let e = kind.holding(g.terms(), "E", two_ty(g.terms(), two));
                e.add(g).expect("E");
                earlier
            },
            |g, &earlier, whose| {
                let held = named(g.terms(), whose.of(kind.next(g), earlier));
                kind.holding(g.terms(), "D", held)
            },
        );
    }
}

// ---- a later item ----

/// By each road, after `Two`: the item `D`, of the kind `first`, that `write` makes with the name
/// of `L`, the item after it, is refused. `L` is a type in `Type 0`, of the kind `second`. In a
/// load `L` is checked FIRST, so that it is on the load's board when `D` is checked, and the load
/// then installs nothing, because it stops at the first item refused. The twin: the same two items
/// with `L` before `D`. The id that `D` had in the case names nothing afterward. Nor does the id that
/// `L` had, though in a load `L` was admitted. (By the one-shot doors there was no `L` in the case: the id
/// that `D` named had not been issued, and the twin's `L` gets it.)
fn a_later_name_is_refused(
    what: &str,
    (first, second): (Kind, Kind),
    write: impl Fn(&Globals, DataId, ItemRef) -> Item,
) {
    for road in ROADS {
        let what = format!("{what}, by {road:?}");
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let two = two(&mut g);
        let (before, ids) = (held(&g), next_ids(&g));
        let l = |g: &Globals| second.holding(g.terms(), "L", two_ty(g.terms(), two));
        let in_order = |g: &mut Globals, d_first: bool, named: ItemRef| {
            let mut prepare = |is_d: bool| match is_d {
                true => write(g, two, named).prepare(g),
                false => l(g).prepare(g),
            };
            let items = [prepare(d_first), prepare(!d_first)];
            let l_is = items[usize::from(d_first)].item();
            assert_eq!(l_is, named, "{what}: L got another id than D names");
            items
        };
        let twin_refused = |e: Error| panic!("{what}: the twin is refused: {e}");

        let (own, next) = (first.next(&g), second.next(&g));
        let later = if first == second {
            the_one_after(next)
        } else {
            next
        };
        let verdict = match road {
            // (there is no later item yet: the id names nothing at all)
            Road::OneShot => write(&g, two, later).add(&mut g),
            // (`L` is listed, and not checked when `D` is)
            Road::InOrder => {
                let items = in_order(&mut g, true, later);
                loaded(&mut g, items)
            }
            Road::Load(by) => {
                let items = in_order(&mut g, true, later);
                let ([of_l, of_d], installed) = load(&mut g, by, items, [1, 0]);
                of_l.unwrap_or_else(|e| panic!("{what}: L, which names only Two, is refused: {e}"));
                assert_eq!(
                    installed, 0,
                    "{what}: D stands first and is to be refused, so the load is to install nothing"
                );
                of_d
            }
        };
        assert_refused(verdict, second.unknown(), &what);
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        let prepared = match road {
            Road::OneShot => &[first][..],
            Road::InOrder | Road::Load(_) => &[first, second][..],
        };
        assert_ids_after_a_refusal(&g, ids, prepared, &what);

        let next = second.next(&g);
        match road {
            Road::OneShot => {
                l(&g).add(&mut g).unwrap_or_else(twin_refused);
                write(&g, two, next)
                    .add(&mut g)
                    .unwrap_or_else(twin_refused);
            }
            Road::InOrder => {
                let items = in_order(&mut g, false, next);
                loaded(&mut g, items).unwrap_or_else(twin_refused);
            }
            Road::Load(by) => {
                let items = in_order(&mut g, false, next);
                let (verdicts, installed) = load(&mut g, by, items, [0, 1]);
                for verdict in verdicts {
                    verdict.unwrap_or_else(twin_refused);
                }
                assert_eq!(
                    installed, 2,
                    "{what}: the twin: both items were admitted, so the load installs both"
                );
            }
        }
        assert_names_nothing(&mut g, own, &what);
        if !matches!(road, Road::OneShot) {
            assert_names_nothing(&mut g, later, &what);
        }
    }
}

/// "Each admitted over the earlier ones" (`theory.md`, section 8): `D` holds `L`, for each pair of
/// kinds. What is in view for an item is fixed when it is prepared (`published::Bound`), whatever
/// has been checked by then.
#[test]
fn an_item_does_not_hold_a_later_item() {
    for first in KINDS {
        for second in KINDS {
            a_later_name_is_refused(
                &format!("{first:?} that holds a later {second:?}"),
                (first, second),
                |g, _, later| first.holding(g.terms(), "D", named(g.terms(), later)),
            );
        }
    }
}

// ---- a definition ----

/// Δ1: `· ⊢ J form` and `· ⊢ t : J` are over the table before `d`. The definition's own id,
/// mentioned in its type, `D : (let _ : Type 0 = D in Type 0) = Two`; in its body,
/// `D : Type 0 = let _ : Type 0 = D in Two`; and in its type where it has no body. The twin
/// mentions `E : Type 0 = Two`.
#[test]
fn a_definition_is_not_mentioned_in_its_type_or_its_body() {
    /// `D`, from `Type 0`, `Two`, and what puts the mention before a term.
    type Write = fn(TmId, TmId, &dyn Fn(TmId) -> TmId) -> Item;
    let places: [(&str, Write); 3] = [
        ("type", |type0, two, after| Item::Def {
            name: "D",
            ty: after(type0),
            body: two,
        }),
        ("body", |type0, two, after| Item::Def {
            name: "D",
            ty: type0,
            body: after(two),
        }),
        ("type, with no body", |type0, _, after| Item::Assumed {
            name: "D",
            ty: after(type0),
        }),
    ];
    for (place, write) in places {
        its_own_name_is_refused(
            &format!("a definition mentioned in its own {place}"),
            ErrorKind::UnknownDefinition,
            |g| {
                let two = two(g);
                let ts = g.terms();
                let e = g.add_definition("E", &[], universe(ts, zero()), two_ty(ts, two));
                (two, ItemRef::Def(e.expect("E")))
            },
            |g, &(two, earlier), whose| {
                let ts = g.terms();
                let (type0, two_ty) = (universe(ts, zero()), two_ty(ts, two));
                let it = named(ts, whose.of(Kind::Definition.next(g), earlier));
                write(type0, two_ty, &|then| mentioning(ts, type0, it, then))
            },
        );
    }
}

// ---- a record ----

/// Δ4a: `· ⊢_Σ Γ_P tele` and `p̄ : Γ_P ⊢_Σ Θ tele`. The type former `D` of
/// `record D (p : Two) : Type 0 {f : Two}`, mentioned in the parameter's type and in the field's:
/// `let _ : Two → Type 0 = D in Two` for `Two`. (With `D` in view that would be well typed, in the
/// parameter's type too: the type is `Two` by computation.) The twin mentions `E`, the same record
/// declared before.
#[test]
fn a_record_is_not_mentioned_in_its_parameters_or_its_fields() {
    /// `record name (p : parameter) : Type 0 {f : field}`.
    fn record(name: &str, parameter: TmId, field: TmId) -> RecordSig {
        RecordSig {
            params: vec![("p".into(), parameter)],
            fields: vec![("f".into(), field)],
            ..empty_record(name)
        }
    }
    for (place, in_the_parameter) in [("parameter", true), ("field", false)] {
        its_own_name_is_refused(
            &format!("a record mentioned in the type of its own {place}"),
            ErrorKind::UnknownData,
            |g| {
                let two = two(g);
                let two_ty = two_ty(g.terms(), two);
                let e = g.add_record(&record("E", two_ty, two_ty)).expect("E");
                (two, ItemRef::Record(e))
            },
            |g, &(two, earlier), whose| {
                let ts = g.terms();
                let two_ty = two_ty(ts, two);
                let former = arrow(ts, two_ty, universe(ts, zero()));
                let it = named(ts, whose.of(Kind::Record.next(g), earlier));
                let mention = mentioning(ts, former, it, two_ty);
                Item::Record(if in_the_parameter {
                    record("D", mention, two_ty)
                } else {
                    record("D", two_ty, mention)
                })
            },
        );
    }
}

// ---- a data declaration: the cases as one would write them ----

/// What the three tests below have before the declaration: `Two`, and `data Empty : Type 0` with no
/// constructor.
fn two_and_empty(g: &mut Globals) -> (DataId, DataId) {
    (two(g), g.add_data(&plain("Empty", vec![])).expect("Empty"))
}

/// The declaration's own first sort, or `Two`.
fn own_sort_or_two(g: &Globals, two: DataId, whose: Whose) -> TmId {
    sort(g.terms(), whose.of(g.next_data_id(), two), &[], &[])
}

/// S3, and the reason for it. `data D : Type 0 = c (e : D → Empty)`, the field external: the
/// textbook negative occurrence, from which `Empty` has an element. The twin:
/// `c (e : Two → Empty)`.
#[test]
fn a_field_does_not_take_the_sort_as_its_domain() {
    its_own_name_is_refused(
        "data D = c (e : D → Empty)",
        ErrorKind::UnknownData,
        two_and_empty,
        |g, &(two, empty), whose| {
            let ts = g.terms();
            let empty = sort(ts, empty, &[], &[]);
            let to_empty = arrow(ts, own_sort_or_two(g, two, whose), empty);
            Item::Data(plain("D", vec![taking("c", to_empty)]))
        },
    );
}

/// S4's `⊢_Σ Ψ tele`. `data D : Type 0 = c (r : (y : D) → D)`: the field is recursive, as it may
/// be, and its infinitary domain is the sort, which is negative again. The twin:
/// `c (r : (y : Two) → D)`.
#[test]
fn an_infinitary_domain_is_not_the_sort() {
    its_own_name_is_refused(
        "data D = c (r : (y : D) → D)",
        ErrorKind::UnknownData,
        two_and_empty,
        |g, &(two, _), whose| {
            let r = FieldSig::Rec {
                name: "r".into(),
                doms: vec![("y".into(), own_sort_or_two(g, two, whose))],
                sort: 0,
                indices: vec![],
            };
            let c = ConSig {
                fields: vec![r],
                ..constant("c")
            };
            Item::Data(plain("D", vec![c]))
        },
    );
}

/// S2's `⊢_Σ Δ_σ tele`. `data D : Type 0, F : (x : D) → Type 0`: the second sort is indexed over
/// the first ("Not expressible: sorts indexed over sorts […] of the same declaration", 17.2). The
/// twin: `F : (x : Two) → Type 0`.
#[test]
fn a_sort_is_not_indexed_over_a_sort_of_its_declaration() {
    its_own_name_is_refused(
        "data D : Type 0, F : (x : D) → Type 0",
        ErrorKind::UnknownData,
        two_and_empty,
        |g, &(two, _), whose| {
            let named = |name: &str, indices| SortSig {
                name: name.into(),
                indices,
            };
            let over = vec![("x".into(), own_sort_or_two(g, two, whose))];
            Item::Data(data(vec![named("D", vec![]), named("F", over)], vec![]))
        },
    );
}

// ---- a data declaration: each of its constants, at each place ----

/// A place in a data declaration where a term stands that is judged over Σ.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Place {
    Parameter,
    IndexTelescope,
    ExternalField,
    InfinitaryDomain,
    InstanceIndex,
    TargetIndex,
    InAFace(External),
}

/// An external term in a face, by its row in the grammar of boundary terms (17.3).
#[derive(Clone, Copy, PartialEq, Debug)]
enum External {
    /// B1: an argument of a recursive field.
    ArgumentOfAField,
    /// B2: the argument at an external field of an earlier point constructor.
    ArgumentOfAPointConstructor,
    /// B3: the same of an earlier path constructor.
    ArgumentOfAPathConstructor,
    /// B5: an index of the sort at which a face is composed.
    IndexOfAComposite,
    /// B6: an index of the line along which a face is coerced.
    IndexOfACoercion,
}

const OUTSIDE_THE_FACES: [Place; 6] = [
    Place::Parameter,
    Place::IndexTelescope,
    Place::ExternalField,
    Place::InfinitaryDomain,
    Place::InstanceIndex,
    Place::TargetIndex,
];

const IN_THE_FACES: [Place; 5] = [
    Place::InAFace(External::ArgumentOfAField),
    Place::InAFace(External::ArgumentOfAPointConstructor),
    Place::InAFace(External::ArgumentOfAPathConstructor),
    Place::InAFace(External::IndexOfAComposite),
    Place::InAFace(External::IndexOfACoercion),
];

/// A declaration that has every place, and a constant of every kind:
/// ```text
/// data name (p : Two) : (i : Two) → Type 0
///   pt                                      : name p a
///   mk (e : Two) (r : (y : Two) → name p a) : name p a
///   lp [j]                                  : name p a   [j = 0 ↦ pt | j = 1 ↦ pt]
///   sq [j]                                  : name p a   [j = 0 ↦ mk a (λy. pt)]
///   ap (r : (y : Two) → name p a) [j]       : name p a   [j = 0 ↦ r a]
///   cm [j]                                  : name p a   [j = 0 ↦ hcom 0 1 (name p a) [] pt]
///   ln (e : Two) [j]                        : name p a   [j = 0 ↦ pt | j = 1 ↦ pt]
///   vl [j]                                  : name p a   [j = 0 ↦ ln p a j]
///   fc [j]                                  : name p a   [j = 0 ↦ fcoe 0 1 (z. name p a) pt]
/// ```
/// `put` is given each place with what stands there (`Two`, or its constructor `a`), and says what
/// to write instead. The places are the types of `p`, of `i` and of `mk`'s `e` and `y`, the `a` in
/// the type of `mk`'s `r`, the `a` of `mk`'s target, and the last `a` in the face of `sq`, `ap`,
/// `cm`, `vl` and `fc`.
fn family(g: &Globals, name: &str, two: DataId, put: &dyn Fn(Place, TmId) -> TmId) -> DataSig {
    let (ts, own) = (g.terms(), g.next_data_id());
    let (two_ty, a) = (two_ty(ts, two), point(ts, two, 0, &[]));
    let ty = |place| put(place, two_ty);
    let tm = |place| put(place, a);
    let in_a_face = |external| put(Place::InAFace(external), a);
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let at_a = |name: &str| ConSig {
        target_indices: vec![a],
        ..constant(name)
    };
    let on_j = |name: &str, boundary| ConSig {
        dims: vec!["j".into()],
        boundary,
        ..at_a(name)
    };
    let at_j_0 = |name: &str, face| on_j(name, vec![(at_end(ts, 0, Tm::I0), face)]);
    let external_field = |ty| FieldSig::Ext {
        name: "e".into(),
        ty,
    };
    let into_the_sort = |domain, index| FieldSig::Rec {
        name: "r".into(),
        doms: vec![("y".into(), domain)],
        sort: 0,
        indices: vec![index],
    };
    let r = into_the_sort(ty(Place::InfinitaryDomain), tm(Place::InstanceIndex));
    let mk = ConSig {
        fields: vec![external_field(ty(Place::ExternalField)), r],
        target_indices: vec![tm(Place::TargetIndex)],
        ..constant("mk")
    };
    let pt = point(ts, own, 0, &[]);
    let ends = [Tm::I0, Tm::I1].map(|end| (at_end(ts, 0, end), pt));
    let always_pt = ts.add(Tm::Lam(ts.name("y"), pt));
    let mk_a = [in_a_face(External::ArgumentOfAPointConstructor), always_pt];
    // (a face's context is the parameter, the fields and `j`: `p, r, j` in `ap`, else `p, j`)
    let ap = ConSig {
        fields: vec![into_the_sort(two_ty, a)],
        ..at_j_0(
            "ap",
            apps(ts, var(ts, 1), &[in_a_face(External::ArgumentOfAField)]),
        )
    };
    let composed_at = [var(ts, 1), in_a_face(External::IndexOfAComposite)];
    let composed_at = sort(ts, own, &[], &composed_at);
    let composite = ts.add(Tm::HCom(ts.args(&[i0, i1, composed_at, pt])));
    let ln = ConSig {
        fields: vec![external_field(two_ty)],
        ..on_j("ln", ends.to_vec())
    };
    let ln_p = ts.add(Tm::PathCon(ConRef { data: own, con: 6 }, levels(ts, &[])));
    let ln_p_a_j = [
        var(ts, 1),
        in_a_face(External::ArgumentOfAPathConstructor),
        var(ts, 0),
    ];
    // (under the line's `z` the context is `p, j, z`)
    let along = [var(ts, 2), in_a_face(External::IndexOfACoercion)];
    let along = ts.add(Tm::Bind(ts.name("z"), sort(ts, own, &[], &along)));
    let sorts = vec![SortSig {
        name: name.into(),
        indices: vec![("i".into(), ty(Place::IndexTelescope))],
    }];
    let cons = vec![
        at_a("pt"),
        mk,
        on_j("lp", ends.to_vec()),
        at_j_0("sq", point(ts, own, 1, &mk_a)),
        ap,
        at_j_0("cm", composite),
        ln,
        at_j_0("vl", apps(ts, ln_p, &ln_p_a_j)),
        at_j_0("fc", ts.add(Tm::FCoe(i0, i1, along, pt))),
    ];
    DataSig {
        params: vec![("p".into(), ty(Place::Parameter))],
        ..data(sorts, cons)
    }
}

/// [`family`] with `mention` of what stands at `place` written there, and all else as it is.
fn family_with(
    g: &Globals,
    name: &str,
    two: DataId,
    place: Place,
    mention: impl Fn(TmId) -> TmId,
) -> Item {
    Item::Data(family(g, name, two, &|at, as_it_is| match at == place {
        true => mention(as_it_is),
        false => as_it_is,
    }))
}

/// A constant that a [`family`] adds.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Constant {
    Sort,
    PointConstructor,
    PathConstructor,
    Eliminator,
}

const CONSTANTS: [Constant; 4] = [
    Constant::Sort,
    Constant::PointConstructor,
    Constant::PathConstructor,
    Constant::Eliminator,
];

/// `then`, after a mention of the constant `constant` of the family `of`. Where the mention needs
/// another constant of a family too, to be well typed, that one is `beside`'s:
/// ```text
/// let _ : Two → Two → Type 0 = of                                    in then
/// let _ : beside a a         = of.pt                                 in then
/// let _ : beside a a         = of.lp a 0                             in then
/// let _ : Two                = elim_of a (λi x. Two) m̄ a beside.pt   in then
/// ```
/// The methods `m̄` are `a` for `pt`, `λe r h. a` for `mk`, `λr h. ⟨j⟩ h a` for `ap`, `λe. ⟨j⟩ a`
/// for `ln`, and `⟨j⟩ a` for each of the rest.
fn after_a_mention(
    ts: &Terms,
    two: DataId,
    constant: Constant,
    (of, beside): (DataId, DataId),
    then: TmId,
) -> TmId {
    let (two_ty, a) = (two_ty(ts, two), point(ts, two, 0, &[]));
    let lam = |x: &str, body| ts.add(Tm::Lam(ts.name(x), body));
    let (its_type, it) = match constant {
        Constant::Sort => {
            let former = arrow(ts, two_ty, arrow(ts, two_ty, universe(ts, zero())));
            (former, sort(ts, of, &[], &[]))
        }
        Constant::PointConstructor => (sort(ts, beside, &[], &[a, a]), point(ts, of, 0, &[])),
        Constant::PathConstructor => {
            let lp = ts.add(Tm::PathCon(ConRef { data: of, con: 2 }, levels(ts, &[])));
            let at_0 = apps(ts, lp, &[a, ts.add(Tm::I0)]);
            (sort(ts, beside, &[], &[a, a]), at_0)
        }
        Constant::Eliminator => {
            let into_type_0 = levels(ts, &[zero()]);
            let elim = ts.add(Tm::Elim(SortRef { data: of, sort: 0 }, into_type_0));
            let motive = lam("i", lam("x", two_ty));
            let on_j = |body| ts.add(Tm::ExtLam(ts.name("j"), body));
            let line = on_j(a);
            let on_mk = lam("e", lam("r", lam("h", a)));
            let on_ap = lam("r", lam("h", on_j(apps(ts, var(ts, 1), &[a]))));
            let on_ln = lam("e", line);
            let methods = [a, on_mk, line, line, on_ap, line, on_ln, line, line];
            let pt = point(ts, beside, 0, &[]);
            let run = [&[a, motive], &methods[..], &[a, pt]].concat();
            (two_ty, apps(ts, elim, &run))
        }
    };
    mentioning(ts, its_type, it, then)
}

/// Each constant of the family `D`, mentioned at `place` in `D`'s own declaration, is refused with
/// `kind`. Each is tried twice. Once every name in the mention is `D`'s own: that would be well
/// typed if `D` were in view. Once the constant stands alone among the names of `E`, the same
/// family declared before, so that the refusal is of that one constant. (With `D` in view this one
/// would be ill typed, so a fault shows as another kind.) The twin's names are all `E`'s.
///
/// The cases are a product because the kernel's lines are. Each place has its own call in the check
/// of a signature. The scope pass and the typing rules have one arm for a sort or an eliminator,
/// one for a point constructor and one for a path constructor. The one-shot and split calls check
/// under the session's view, a load under its own.
fn no_constant_of_the_declaration_at(place: Place, kind: ErrorKind) {
    for constant in CONSTANTS {
        for (alone, beside) in [(false, "its own other names"), (true, "E's names")] {
            if alone && constant == Constant::Sort {
                continue; // (its mention has no other name)
            }
            its_own_name_is_refused(
                &format!("the declaration's own {constant:?}, beside {beside}, at {place:?}"),
                kind,
                |g| {
                    let two = two(g);
                    let e = family(g, "E", two, &|_, as_it_is| as_it_is);
                    (two, g.add_data(&e).expect("E"))
                },
                |g, &(two, earlier), whose| {
                    let of = whose.of(g.next_data_id(), earlier);
                    let names = (of, if alone { earlier } else { of });
                    family_with(g, "D", two, place, |then| {
                        after_a_mention(g.terms(), two, constant, names, then)
                    })
                },
            );
        }
    }
}

/// S1: `· ⊢_Σ Γ_P tele`.
#[test]
fn no_constant_of_the_declaration_in_a_parameters_type() {
    no_constant_of_the_declaration_at(Place::Parameter, ErrorKind::UnknownData);
}

/// S2: `p̄ : Γ_P ⊢_Σ Δ_σ tele`.
#[test]
fn no_constant_of_the_declaration_in_an_index_telescope() {
    no_constant_of_the_declaration_at(Place::IndexTelescope, ErrorKind::UnknownData);
}

/// S3: `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ A : tp_ν`.
#[test]
fn no_constant_of_the_declaration_in_an_external_fields_type() {
    no_constant_of_the_declaration_at(Place::ExternalField, ErrorKind::UnknownData);
}

/// S4: `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ Ψ tele`.
#[test]
fn no_constant_of_the_declaration_in_an_infinitary_domain() {
    no_constant_of_the_declaration_at(Place::InfinitaryDomain, ErrorKind::UnknownData);
}

/// S4: `p̄ : Γ_P, ext(f_{<k}), v̄ : Ψ ⊢_Σ ē′ : Δ_τ`.
#[test]
fn no_constant_of_the_declaration_in_a_recursive_fields_index() {
    no_constant_of_the_declaration_at(Place::InstanceIndex, ErrorKind::UnknownData);
}

/// S5: `p̄ : Γ_P, ext(Φ) ⊢_Σ ē : Δ_σ`.
#[test]
fn no_constant_of_the_declaration_in_a_target_index() {
    no_constant_of_the_declaration_at(Place::TargetIndex, ErrorKind::UnknownData);
}

/// S1 to S5 and S8: a LATER item, of each kind, mentioned at each place of the family `D`:
/// `let _ : Type 0 = L in …`. The faces are the reason for this test. They are typed under a second
/// view, which has the declaration in it and so a bound of its own (`View::with_own_data`): one id
/// more, and no more than one. The places outside the faces share the view of the tests above. They
/// are here so that the list is whole.
#[test]
fn no_later_item_at_any_place_of_a_data_declaration() {
    for place in OUTSIDE_THE_FACES.into_iter().chain(IN_THE_FACES) {
        for second in KINDS {
            a_later_name_is_refused(
                &format!("a later {second:?} at {place:?}"),
                (Kind::Data, second),
                |g, two, later| {
                    let ts = g.terms();
                    family_with(g, "D", two, place, |then| {
                        mentioning(ts, universe(ts, zero()), named(ts, later), then)
                    })
                },
            );
        }
    }
}

/// S7. A face may name the declaration's sort and its earlier constructors, but only where the
/// grammar of boundary terms has them (17.3). Its other parts are external terms, and "An external
/// term is a term over Σ […]". The test tries each [`External`].
///
/// The kind is another here, for another reason. "The kernel types the faces with the WHOLE
/// declaration provisionally installed" (17.2), so there every one of its constants is found. What
/// refuses is a test on the face's syntax, made before any face is typed: no external term in it
/// names the declaration's id (`BdryScope::mentions`). Nothing stands behind that test.
///
/// A text can get this far, since in a face the front end does resolve the declaration's names. The
/// fixtures `reject/hits/…NotExternal` have the sort there, each time beside a recursive field,
/// which is refused on its own account. Here no field stands beside the constant.
#[test]
fn no_constant_of_the_declaration_in_an_external_term_in_a_face() {
    for place in IN_THE_FACES {
        no_constant_of_the_declaration_at(place, ErrorKind::InvalidSignature);
    }
}
