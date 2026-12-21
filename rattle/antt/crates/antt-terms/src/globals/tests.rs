// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the doors keep to themselves, with a stand-in behind them that says yes to everything.

use super::*;
use crate::behind::{Answer, Copies};
use crate::data::{ConSig, SortSig};
use crate::level::Level;
use crate::syntax::Tm;
use crate::trace::ReadKind;
use std::sync::{Mutex, OnceLock};

type Reads = Arc<Mutex<Vec<ItemRef>>>;

/// It says that it has read what the list holds.
#[derive(Debug, Default)]
struct SaysYes(Reads, OnceLock<Box<dyn std::any::Any + Send + Sync>>);

impl Copies for SaysYes {
    fn part(&self, _: Showing<'_>, _: (ItemRef, bool)) -> Vec<u8> {
        Vec::new()
    }
    fn gift(&self, _: Showing<'_>, _: DefId, _: TmId) -> Vec<u8> {
        Vec::new()
    }
    fn copy(&self) -> &OnceLock<Box<dyn std::any::Any + Send + Sync>> {
        &self.1
    }
    fn bindings(&self, _: usize) -> Vec<(ItemRef, Vec<u8>)> {
        Vec::new()
    }
}

impl Behind for SaysYes {
    fn ask(&self, _: Showing<'_>, _: Limits, _: Asked<'_>) -> Answer {
        let read = self.0.lock().expect("no holder panics");
        let reads = Vec::from_iter(read.iter().map(|&it| (it, ReadKind::Interface)));
        let (said, cost) = (Said::Yes, TaskCost::default());
        Answer { said, reads, cost }
    }
    fn trusts(&self, _: DataId, _: &DataSig) {}
    fn given(&self, _: Showing<'_>, _: DefId) {}
    fn binds(&self, _: Showing<'_>, _: &str, _: Option<usize>, _: ItemRef) -> bool {
        true
    }
}

fn reading(reads: Reads) -> Globals {
    let grant = TrustedAdmission::granted_by_the_user();
    Globals::on(StackBudget::UNLIMITED).before(grant, SaysYes(reads, OnceLock::new()))
}

fn globals() -> Globals {
    reading(Reads::default())
}

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
fn thm(g: &mut Globals) -> crate::globals::PreparedDef {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.prepare_definition("thm", &[], t, b)
}

fn unit_record() -> crate::record::RecordSig {
    crate::record::RecordSig {
        name: "Top".into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

/// `data Unit : Type 0 = tt`
fn unit_data() -> DataSig {
    let (name, indices) = ("Unit".into(), vec![]);
    let tt = ConSig {
        name: "tt".into(),
        fields: vec![],
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig { name, indices }],
        cons: vec![tt],
    }
}

type Maker = fn(&mut Globals) -> PreparedItem;

/// The seven kinds of prepared item, each made by `g`.
const ITEMS: [(&str, Maker); 7] = [
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a definition with no body", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
    }),
    ("a sealed constant", |g| {
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let t = g.terms().add(Tm::SubTy(a, top, u));
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
    }),
    ("a proposition symbol", |g| {
        let top = g.terms().add(Tm::CofTop);
        PreparedItem::Def(g.prepare_symbol("sym", top))
    }),
    ("a definition whose body is withheld", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
    }),
    ("a data declaration", |g| {
        PreparedItem::Data(g.prepare_data(unit_data()))
    }),
    ("a record", |g| {
        PreparedItem::Record(g.prepare_record(&unit_record()))
    }),
];

/// A session's identity is the address of a heap byte, distinct among LIVE sessions only. A prepared
/// item and a load are owned values that can outlive their session. Each holds a share of that byte
/// for as long as it lives, so the allocator cannot hand the address to a later session meanwhile.
/// The shares are counted here. (A test that only opens later sessions and looks at their addresses
/// passes with no share held, whenever the allocator happens not to give the address out again.)
#[test]
fn what_is_made_for_a_session_holds_a_share_of_its_token_for_life() {
    for (kind, make) in ITEMS {
        let mut a = globals();
        let watch = a.token.clone();
        assert_eq!(watch.shares(), 2, "the session's and this test's");
        let item = make(&mut a);
        assert_eq!(watch.shares(), 3, "{kind} takes a share");
        let _ = (item.item(), item.names(), item.mentions());
        drop(a);
        assert_eq!(watch.shares(), 2, "{kind} keeps its share past its session");
        drop(item);
        assert_eq!(watch.shares(), 1, "{kind} gives it back when it goes");
    }
    // a `Judged` and each clone of it
    let a = globals();
    let watch = a.token.clone();
    let asked = crate::globals::Statement::Holds {
        ty: ty(&a, 1),
        tm: ty(&a, 0),
    };
    let judged = a.judge(&[], asked).expect("accepted").expect("a yes");
    assert_eq!(watch.shares(), 3, "a Judged takes a share");
    let second = judged.clone();
    drop((a, judged));
    assert_eq!(watch.shares(), 2, "a clone keeps one past its session");
    drop(second);
    assert_eq!(watch.shares(), 1, "and gives it back when it goes");
    // a term that a refusal shows
    let a = globals();
    let watch = a.token.clone();
    let shown = a.shown(ty(&a, 0), Vec::new(), Vec::new());
    assert_eq!(watch.shares(), 3, "a term shown takes a share");
    drop(a);
    assert_eq!(watch.shares(), 2, "and keeps it past its session");
    drop(shown);
    assert_eq!(watch.shares(), 1, "and gives it back when it goes");
    for state in [
        "begun with nothing",
        "whose item was dropped",
        "whose item was checked",
        "whose item was admitted on trust",
    ] {
        let mut a = globals();
        let watch = a.token.clone();
        let load = if state == "begun with nothing" {
            a.begin_checking(&[])
        } else {
            let item = PreparedItem::Def(thm(&mut a));
            let load = a.begin_checking(&[&item]);
            assert_eq!(watch.shares(), 4, "the item's and the load's");
            let fresh = || load.worker(crate::StackBudget::UNLIMITED);
            match state {
                "whose item was dropped" => drop(item),
                "whose item was checked" => {
                    fresh().check(item).verdict.expect("thm : Type 1 = Type 0");
                }
                _ => fresh()
                    .admit_trusted(crate::trust::TrustedAdmission::granted_by_the_user(), item)
                    .expect("on trust"),
            }
            load
        };
        assert_eq!(
            watch.shares(),
            3,
            "a load {state} holds a share, and the item's has been given back"
        );
        let _ = load.board();
        drop(a);
        assert_eq!(
            watch.shares(),
            2,
            "a load {state} keeps its share past its session"
        );
        drop(load);
        assert_eq!(
            watch.shares(),
            1,
            "a load {state} gives it back when it goes"
        );
    }
}

/// A session's address is not to be had from `Debug`: of two fresh sessions alive at once, what
/// `Debug` prints of the session, an item, a load and a task's state is the same text.
#[test]
fn debug_text_does_not_tell_two_sessions_apart() {
    let texts = [globals(), globals()].map(|mut g| {
        let item = PreparedItem::Def(thm(&mut g));
        let load = g.begin_checking(&[&item]);
        let task = g.in_task(|_, st| format!("{:?}", st.task)).expect("a task");
        format!("{g:?}\n{item:?}\n{load:?}\n{task}")
    });
    assert!(texts[0].contains("SessionId(..)"), "{}", texts[0]);
    assert_eq!(texts[0], texts[1]);
}

/// After a panic under the lock on names no door admits and nothing is judged, on any hand. What is open can still be dropped.
#[test]
fn a_poisoned_session_admits_nothing() {
    type Door = fn(&mut Globals, TmId, TmId);
    let doors: [Door; 5] = [
        |g, ty, tm| _ = g.add_definition("new", &[], ty, tm),
        |g, ty, _| _ = g.add_assumed_definition("new", &[], ty),
        |g, ty, tm| _ = g.judge(&[], Statement::Holds { ty, tm }),
        |g, ty, tm| _ = g.hand().add_definition("new", &[], ty, tm),
        |g, _, _| _ = g.end_group(true),
    ];
    for door in doors {
        let mut g = globals();
        let (ty, tm) = (ty(&g, 1), ty(&g, 0));
        g.begin_group();
        (g.add_definition("open", &[], ty, tm)).expect("not poisoned yet");
        let unwinds = || {
            let _held = g.own.tables.naming(1, false);
            resume_unwind(Box::new(()))
        };
        assert!(catch_unwind(AssertUnwindSafe(unwinds)).is_err());
        let run = AssertUnwindSafe(|| door(&mut g, ty, tm));
        let why = catch_unwind(run).expect_err("refused");
        let why = why.downcast_ref::<String>().expect("words");
        assert!(why.contains("half changed"), "{why}");
    }
}

/// `X` mentions `M`, and `M` mentions `T`. [`Globals::trace_within_mentions`] lets `X` read what is built in and what it mentions, directly
/// or through what it mentions, whether or not it also read the items on the way. It refuses a read of anything else.
#[test]
fn a_read_is_looked_for_through_everything_that_the_item_mentions() {
    let reads = Reads::default();
    let mut g = reading(reads.clone());
    let n = g.add_data(&unit_data()).expect("yes");
    let r = g.add_record(&unit_record()).expect("yes");
    let none = g.terms().level_args(&[]);
    let named = |g: &Globals, d| g.terms().add(Tm::Def(d, none));
    let (type1, type0) = (ty(&g, 1), ty(&g, 0));
    let [t, u] = ["T", "U"].map(|x| g.add_definition(x, &[], type1, type0).expect("yes"));
    let m = g.add_definition("M", &[], type1, named(&g, t));
    let (m, fiber) = (m.expect("yes"), g.lookup("Prim.Fiber").expect("built in"));
    let of_m = named(&g, m);
    let of_both = {
        let ts = g.terms();
        let sort = ts.add(Tm::DataTy(SortRef { data: n, sort: 0 }, none));
        ts.add(Tm::App(sort, ts.add(Tm::RecordTy(r, none))))
    };
    // (`None`: the item itself)
    let mut held = |read: &[Option<ItemRef>], ty| {
        let own = DefId(g.defs().len() as u32);
        let read = read.iter().map(|it| it.unwrap_or(ItemRef::Def(own)));
        *reads.lock().expect("no holder panics") = read.collect();
        // (a debug build asks this itself once the item is in, and panics at a no)
        let add = || g.add_definition(&format!("X{}", own.0), &[], ty, of_m);
        drop(catch_unwind(AssertUnwindSafe(add)));
        g.trace_within_mentions(ItemRef::Def(own))
    };
    let [t, m, u, fiber, unknown] = [t, m, u, fiber, DefId(1000)].map(|d| Some(ItemRef::Def(d)));
    for within in [&[][..], &[m, t], &[t], &[fiber]] {
        assert_eq!(held(within, type1), Ok(()), "{within:?}");
    }
    let escaped = held(&[m, u, t], type1).unwrap_err();
    assert!(
        escaped.contains("\"U\"") && escaped.contains("neither built in nor mentioned"),
        "{escaped}"
    );
    assert!(held(&[None], type1).is_err(), "it does not mention itself");
    let unknown = held(&[m, unknown], type1).unwrap_err();
    assert!(unknown.contains("names no published item"), "{unknown}");
    // the same rule for data declarations and records
    let both = [Some(ItemRef::Data(n)), Some(ItemRef::Record(r))];
    assert!(held(&both[..1], type1).is_err() && held(&both[1..], type1).is_err());
    assert_eq!(held(&both, of_both), Ok(()));
}

/// What a door's walk refuses, it refuses after the block is closed, and the block stays closed as dead nodes. The one-shot door has spent its
/// candidate's id; `prepare_definition` has kept its own, which `abandon_prepared` spends. Then the doors go on.
#[test]
fn an_item_refused_by_its_doors_walk_leaves_its_block_closed() {
    for one_shot in [false, true] {
        let mut g = globals();
        // a node whose run is cut away under it and filled again, so that it names a later node
        let ts = g.terms();
        let older = ts.add(Tm::I0);
        let run = ts.args(&[older, older]);
        let (body, later) = (ts.add(Tm::Sys(run)), ts.add(Tm::I1));
        ts.cut_argument_runs_from(run);
        assert_eq!(ts.args(&[older, later]), run);
        let (type0, next) = (ty(&g, 0), g.defs().len());
        let refused = catch_unwind(AssertUnwindSafe(|| match one_shot {
            true => drop(g.add_definition("A", &[], type0, body)),
            false => drop(g.prepare_definition("A", &[], type0, body)),
        }));
        let refused = refused.expect_err("a node that names a later term was taken");
        let words = refused.downcast_ref::<String>().expect("a message");
        assert!(words.contains("which is not an OLDER term"), "{words}");
        assert_eq!(g.defs().len() - next, usize::from(one_shot));
        g.abandon_prepared();
        let (type1, type0) = (ty(&g, 1), ty(&g, 0));
        let a = g.add_definition("A", &[], type1, type0).expect("yes");
        assert_eq!(a.0 as usize, next + 1, "one_shot = {one_shot}");
        assert!(g.def(a).expect("admitted").block.start > later.index());
    }
}
