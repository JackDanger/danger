// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each tie of an item, where no other tie would refuse first.

use super::by_need::{Library, lends, top};
use super::*;
use crate::carried::{Opened, RestsAndBeneath, read_rests, resealed};

type Met = (Vec<u8>, u32);

/// It also holds the road on which one of them is taken as it is to what joining gives.
fn joined(parts: &[Met]) -> Result<Vec<u8>, String> {
    let parts = Vec::from_iter(parts.iter().map(|(it, at)| (it.clone().into(), *at)));
    let (all, one) = (
        crate::carried::joined(&parts),
        crate::carried::as_one(parts),
    );
    // (damage to a cluster is found when that is read)
    let damaged = all.as_ref().is_err_and(|why| why.starts_with("damaged"));
    assert!(damaged || one.map(|it| it.0.to_vec()) == all);
    all
}

fn rests_at(room: &Room, step: &str) -> PathBuf {
    room.0.join(format!("{step}/carried/{step}.Top.rests"))
}

/// What the step states of its module: the extensions, and the hashes.
fn stated_by(room: &Room, step: &str) -> (String, RestsAndBeneath) {
    let bytes = std::fs::read(rests_at(room, step)).expect("stated");
    let mut r = crate::records::Reader {
        bytes: &bytes,
        pos: 0,
    };
    let (_, natives) = (r.str(), r.str().expect("its extensions").to_string());
    (
        natives,
        read_rests(&mut r, &format!("{step}.Top")).expect("it reads"),
    )
}

/// The step now states another hash for the whole of `item`.
fn forge(room: &Room, step: &str, item: &str) {
    let (_, (rests, _)) = stated_by(room, step);
    let (_, of_it) = rests.iter().find(|it| it.0 == item).expect("stated");
    let mut bytes = std::fs::read(rests_at(room, step)).expect("stated");
    let at = bytes.windows(32).position(|hash| hash == of_it.whole.0);
    bytes[at.expect("it is there")] ^= 1;
    std::fs::write(rests_at(room, step), bytes).expect("written");
}

const B: &str = "pub from Aa.Top use N, z, s, Path\n\nabbrev pub k : N\nk = z\n\nabbrev pub j : N\nj = s z\n\nunfoldable pub u : N\nu = z\n";

/// `Aa`, and `Bb` over it.
fn two(room: &Room, b: &str) -> Library {
    let (_, aa) = top(room, ("Aa", HEAD), &[], (&[], &[]));
    top(room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"])).1
}

fn takes(room: &Room, bb: &Library, c: &str, below: &[&str]) -> bool {
    let c = format!("from Bb.Top use N, z, Path, k, u\n\n{c}");
    top(room, ("Cc", &c), &[("Bb", bb)], (&["Aa"], below))
        .0
        .accepted()
}

const CITES_K: &str = "pub c : N\nc = k\n";

#[test]
fn an_item_of_a_file_is_held_as_it_enters() {
    let opens_u = "pub c : Path N u z\nunfolding u\nc = λ _. z\n";
    let holder = "Bb.Top.u.@unfolding";
    for (forged, c, taken) in [
        ("Bb.Top.j", CITES_K, true),
        ("Bb.Top.k", CITES_K, false),
        ("Bb.Top.j", opens_u, true),
        (holder, opens_u, false),
    ] {
        let room = Room::new("tie-entry");
        let bb = two(&room, B);
        forge(&room, "Bb", forged);
        assert_eq!(takes(&room, &bb, c, &["Bb"]), taken, "{forged} {c}");
    }
}

/// `Bb`'s body names `x`, which comes as another state's part; and the list of what lies beneath is made to agree.
#[test]
fn a_body_is_held_when_it_comes() {
    let room = Room::new("tie-body");
    let part = room.0.join("Bb/carried/Aa.Top.oantt");
    let state = |x: &str| {
        let a = format!("{HEAD}abbrev pub x : N\nx = {x}\n");
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let b = B.replace("u = z", "u = Aa.Top.x");
        let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
        let (_, (_, beneath)) = stated_by(&room, "Bb");
        let x = beneath.into_iter().find(|it| it.1 == "Aa.Top.x");
        (
            bb,
            x.expect("listed").2,
            std::fs::read(&part).expect("carried"),
        )
    };
    let ((_, new, carried), (bb, old, _)) = (state("z"), state("s z"));
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let at = bytes.windows(32).rposition(|hash| hash == old.0);
    bytes[at.expect("it is there")..][..32].copy_from_slice(&new.0);
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    std::fs::write(&part, carried).expect("written");
    let opens_u = "pub c : Path N u z\nunfolding u\nc = λ _. z\n";
    assert!(takes(&room, &bb, CITES_K, &["Bb"]) && !takes(&room, &bb, opens_u, &["Bb"]));
}

#[test]
fn a_file_that_is_loaded_whole_is_held_item_by_item() {
    for forged in [false, true] {
        let room = Room::new("tie-whole");
        let bb = two(&room, B);
        if forged {
            forge(&room, "Bb", "Bb.Top.j");
        }
        let c = format!("from Bb.Top use N, k\n\n{CITES_K}");
        let lib = LIB.to_string();
        assert_eq!(
            super::by_need::admitted_by_itself(&room, lib, bb, c),
            !forged
        );
    }
}

/// Also where nothing enters of which they say another thing.
#[test]
fn hashes_of_another_file_and_two_that_differ_are_refused() {
    let room = Room::new("tie-fits");
    two(&room, &B.replace("j = s z", "j = z"));
    let old = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let bb = two(&room, B);
    assert!(takes(&room, &bb, CITES_K, &["Bb"]));
    let other = room.0.join("Old/carried");
    std::fs::create_dir_all(&other).expect("made");
    let new = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    forge(&room, "Bb", "Bb.Top.j");
    std::fs::copy(rests_at(&room, "Bb"), other.join("Bb.Top.rests")).expect("copied");
    std::fs::write(rests_at(&room, "Bb"), new).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb", "Old"]));
    std::fs::write(rests_at(&room, "Bb"), old).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb"]));
}

/// The hash of a statement moves with the body of what it names, and with the name of an axiom under it. What lies in another module of the step is listed beneath.
#[test]
fn what_a_statements_hash_covers() {
    let stated = |d: &str, ax: &str| {
        let room = Room::new("tie-stated");
        let a = format!(
            "{HEAD}abbrev pub d : N\nd = {d}\n\naxiom pub one : N\n\naxiom pub two : N\n\npub g : N\ng = {ax}\n"
        );
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let uses = "from Aa.Top use N, Path, d, g\n\n";
        let b =
            format!("{uses}pub f : Path N d d → N\nf _ = g\n\nabbrev pub e : N\ne = Bb.Low.x\n");
        let bb = vec![
            ("Bb.Low", format!("{uses}abbrev pub x : N\nx = d\n")),
            ("Bb.Top", b),
        ];
        step(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa), ("Bb", bb)],
            &["Aa"],
        );
        let (_, (rests, beneath)) = stated_by(&room, "Bb");
        assert!(beneath.iter().any(|it| it.1 == "Bb.Low.x"));
        let f = rests.iter().find(|it| it.0 == "Bb.Top.f.@unfolding");
        f.expect("stated").1.stated.expect("a holder")
    };
    let first = stated("z", "one");
    assert_eq!(first, stated("z", "one"));
    assert!(first != stated("s z", "one") && first != stated("z", "two"));
}

/// One step left a body out, and another carries the body of another state; or names an extension that the other does not.
#[test]
fn parts_are_joined_by_their_hashes_and_keep_their_extensions() {
    let room = Room::new("tie-joined");
    let part = |a: &str, step: &'static str, text: &str| {
        let (_, aa) = top(&room, ("Aa", a), &[], (&[], &[]));
        top(&room, (step, text), &[("Aa", &aa)], (&[], &["Aa"]));
        std::fs::read(room.0.join(step).join("carried/Aa.Top.oantt")).expect("carried")
    };
    let a = |u: &str| format!("{HEAD}unfoldable pub u : N\nu = {u}\n");
    let holder_of = |bytes: Vec<u8>| {
        resealed(&bytes, |all| {
            all.retain(|c| c.key == "Aa.Top.u.@unfolding");
            all[0].needs.clear();
        })
    };
    let shut = holder_of(part(&a("z"), "Bb", "pub from Aa.Top use u\n"));
    for (u, agree) in [("z", true), ("s z", false)] {
        let open = holder_of(part(&a(u), "Gg", "unfoldable pub from Aa.Top use u\n"));
        assert_eq!(
            joined(&[(shut.clone(), 0), (open.clone(), 1)]).is_ok(),
            agree
        );
        let again = [(shut.clone(), 0), (open.clone(), 1), (shut.clone(), 2)];
        assert!(joined(&again) == joined(&[(shut.clone(), 2), (open.clone(), 1)]));
        assert_eq!(joined(&[(open, 0), (shut.clone(), 1)]).is_ok(), agree);
    }
    let plain = part(HEAD, "Bb", "pub from Aa.Top use N\n");
    NATIVES.set(Some(lends()));
    let lent =
        format!("from Prim.Native.Lends use Lent\n\n{HEAD}abbrev pub L : Type 0\nL = Lent\n");
    let named = part(&lent, "Gg", "pub from Aa.Top use N\n");
    NATIVES.set(None);
    let both = joined(&[(plain, 0), (named, 1)]).expect("they agree");
    let natives = crate::artifact::Header::parse(&both)
        .expect("a head")
        .stated
        .natives;
    assert_eq!(natives.expect("a line").len(), 1);
}

#[test]
fn a_part_that_cannot_be_read_is_not_passed_over() {
    let room = Room::new("tie-unread");
    let bb = two(&room, B);
    let (_, aa) = top(&room, ("Aa", HEAD), &[], (&[], &[]));
    top(&room, ("Gg", B), &[("Aa", &aa)], (&[], &["Aa"]));
    assert!(takes(&room, &bb, CITES_K, &["Bb", "Gg"]));
    let part = room.0.join("Gg/carried/Aa.Top.oantt");
    std::fs::remove_file(&part).expect("removed");
    std::fs::create_dir(&part).expect("made");
    assert!(!takes(&room, &bb, CITES_K, &["Bb", "Gg"]));
}

/// What a lower step states of extensions is stated again by the step above, though no file that it holds names one.
#[test]
fn a_stated_extension_is_stated_on() {
    let room = Room::new("tie-natives");
    let bb = two(&room, B);
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let name = lends().iter().next().expect("one").1.name();
    // (behind the content hash, with its length: the empty list)
    let at = 1 + usize::from(bytes[0]);
    let named = std::iter::once(name.len() as u8).chain(name.bytes());
    bytes.splice(at..at + 1, named);
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    NATIVES.set(Some(lends()));
    let taken = takes(&room, &bb, CITES_K, &["Bb"]);
    NATIVES.set(None);
    assert!(taken && stated_by(&room, "Cc").0 == name);
    // (and told of where the module is not read again)
    NATIVES.set(Some(lends()));
    let told = [(); 2].map(|()| kept(&room, &bb, &["Bb"]));
    NATIVES.set(None);
    assert!(told[1].0 && told.iter().all(|it| it.1.cached_with_natives == ["Bb.Top"]));
}

/// A lower file for which no step states hashes comes with its bodies, so that a step which carries can make them.
#[test]
fn a_file_with_no_stated_hash_enters_whole() {
    let room = Room::new("tie-unstated");
    let aa = vec![("Aa.Top", format!("{HEAD}pub shut : N\nshut = z\n"))];
    step_as(
        &room,
        "Aa",
        &["Aa.Top"],
        vec![("Aa", aa.clone())],
        &[],
        false,
    );
    let b = "pub from Aa.Top use N, shut\n";
    let (made, _) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    assert!(matches!(made.carried, Some(Ok(_))) && made.first_attempt.is_none());
}

#[test]
fn a_data_types_and_a_records_hash_goes_by_what_they_declare() {
    let stated = |con: &str, field: &str| {
        let room = Room::new("tie-kinds");
        let a = format!(
            "pub data D : Type 0 where\n  {con} : D\n\npub record R : Type 1 where\n  {field} : Type 0\n"
        );
        top(&room, ("Aa", &a), &[], (&[], &[]));
        let (_, (rests, _)) = stated_by(&room, "Aa");
        let of = |name: &str| {
            rests
                .iter()
                .find(|it| it.0 == name)
                .expect("stated")
                .1
                .whole
        };
        (of("Aa.Top.D"), of("Aa.Top.R"))
    };
    let (first, other) = (stated("a", "f"), stated("b", "g"));
    assert!(first.0 != other.0 && first.1 != other.1);
}

/// A file's item of which its step states nothing does not enter.
#[test]
fn an_item_that_is_not_stated_is_refused() {
    let room = Room::new("tie-unlisted");
    let bb = two(&room, B);
    let (_, (rests, _)) = stated_by(&room, "Bb");
    let (_, k) = rests.iter().find(|it| it.0 == "Bb.Top.k").expect("stated");
    let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    let at = bytes.windows(32).position(|hash| hash == k.whole.0);
    // (its name stands before its hash)
    bytes[at.expect("it is there") - 1] = b'l';
    std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
    assert!(!takes(&room, &bb, CITES_K, &["Bb"]));
}

/// Copies that are given once join to what the whole list joins to, also where the later of two decides: the limits that say `alone`, and the entry of an axiom.
#[test]
fn copies_join_as_the_whole_list_does() {
    let room = Room::new("tie-copies");
    let a = format!("{HEAD}axiom pub ax : N\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    let b = ("Bb", "pub from Aa.Top use ax\n");
    top(&room, b, &[("Aa", &aa)], (&[], &["Aa"]));
    let part = std::fs::read(room.0.join("Bb/carried/Aa.Top.oantt")).expect("carried");
    let with = |bytes: &[u8], old: &str, new: &str| {
        let at = (bytes.windows(old.len())).position(|it| it == old.as_bytes());
        let (before, after) = bytes.split_at(at.expect("it is there"));
        [before, new.as_bytes(), &after[old.len()..]].concat()
    };
    let kind = |n: u64| {
        let bytes = with(&part, "--@ axioms [{", &format!("--@ axioms [{{\"a\":{n},"));
        let bytes = with(&bytes, "limits steps ", &format!("limits steps {n}"));
        let bytes = with(
            &bytes,
            " nodes ",
            [" alone nodes ", " nodes "][usize::from(n == 1)],
        );
        crate::artifact::resealed(&bytes).expect("a part")
    };
    for (list, limits_of, axiom_of) in [
        ([1, 2, 3, 2], 2, 2),
        ([2, 3, 1, 2], 2, 2),
        ([3, 2, 3, 1], 3, 1),
        ([1, 2, 1, 1], 2, 1),
        ([1, 1, 1, 1], 1, 1),
    ] {
        let whole = Vec::from_iter(list.into_iter().map(kind).zip(0..));
        let mut once: Vec<Met> = Vec::new();
        for (bytes, at) in &whole {
            match once.iter_mut().find(|it| it.0 == *bytes) {
                Some(met) => met.1 = *at,
                None => once.push((bytes.clone(), *at)),
            }
        }
        let both = joined(&once).expect("they agree");
        assert!(joined(&whole).as_ref() == Ok(&both), "{list:?}");
        let head = crate::artifact::Header::parse(&both).expect("a head");
        let steps = head.made_under[0].steps.to_string();
        assert!(steps.starts_with(&limits_of.to_string()), "{list:?}");
        assert_eq!(
            head.stated.axioms.expect("a line").0[0]["a"],
            axiom_of,
            "{list:?}"
        );
    }
}

/// A part is whole, holds the axioms that it states, and has no row for nothing unless it tells of a refusal.
#[test]
fn what_a_part_is_held_to_by_itself() {
    let room = Room::new("tie-part");
    let a = format!("{HEAD}axiom pub ax : N\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    top(
        &room,
        ("Bb", "pub from Aa.Top use ax\n"),
        &[("Aa", &aa)],
        (&[], &["Aa"]),
    );
    let part = std::fs::read(room.0.join("Bb/carried/Aa.Top.oantt")).expect("carried");
    let opens = |bytes: Vec<u8>| {
        let head = crate::artifact::Header::parse(&bytes).expect("a head");
        Opened::of(((&bytes).into(), &head), head.interface_once()).is_ok()
    };
    assert!(opens(resealed(&part, |_| {})));
    assert!(!opens(
        resealed(&part, |all| all.retain(|c| c.key != "Aa.Top.ax"))
    ));
    let for_nothing = r#"{"globals":[{"kernel":{"unadmitted":true}}]}"#;
    assert!(!opens(resealed(&part, |all| {
        let mut rows = all[0].clone();
        (rows.key, rows.rows) = ("rows of Aa.Top.x".into(), for_nothing.into());
        (rows.rests, rows.items) = Default::default();
        all.push(rows);
    })));
    let head = crate::artifact::Header::parse(&part).expect("a head");
    let index = crate::carried::shelf::Index::of(&part, &head);
    let of_ax = index.states("Aa.Top.ax", &mut 0).expect("carried");
    let mut damaged = part.clone();
    let at = damaged.windows(32).position(|it| it == of_ax.0);
    damaged[at.expect("it is there")] ^= 1;
    assert!(joined(&[(part, 0)]).is_ok() && joined(&[(damaged, 0)]).is_err());
}

/// `Bb`'s list names two items that are not here. With both under one name it says two things of it.
#[test]
fn a_list_agrees_with_itself() {
    for (renamed, taken) in [(b'3', true), (b'1', false)] {
        let room = Room::new("tie-self");
        let a = format!("{HEAD}abbrev pub x1 : N\nx1 = z\n\nabbrev pub x2 : N\nx2 = s z\n");
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let b = format!("{B}\npub p : N\np = Aa.Top.x1\n\npub q : N\nq = Aa.Top.x2\n");
        let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
        let mut bytes = std::fs::read(rests_at(&room, "Bb")).expect("stated");
        let at = bytes.windows(3).rposition(|name| name == b".x2");
        bytes[at.expect("it is listed") + 2] = renamed;
        std::fs::write(rests_at(&room, "Bb"), bytes).expect("written");
        assert_eq!(takes(&room, &bb, CITES_K, &["Bb"]), taken);
        // (and where their module is at hand, its step must state them)
        let c = format!("from Bb.Top use N, k\n\n{CITES_K}");
        let all = [("Aa", &aa), ("Bb", &bb)];
        assert!(
            !top(&room, ("Cc", &c), &all, (&[], &["Aa", "Bb"]))
                .0
                .accepted()
        );
    }
}

/// `Cc` in a directory that is kept: whether it stood as judged, and the check.
fn kept(room: &Room, bb: &Library, below: &[&str]) -> (bool, LibraryChecked) {
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    let cc = vec![("Cc.Top", format!("from Bb.Top use N, k\n\n{CITES_K}"))];
    let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
    let made = step_as(room, "Kept", &["Cc.Top"], handed, below, false);
    let top = &made.module("Cc.Top").expect("reported").checked_file;
    (matches!(top, Held(StandsAsJudged)), made)
}

#[test]
fn a_record_goes_by_what_each_directory_may_hold() {
    let room = Room::new("tie-listing");
    let bb = two(&room, B);
    top(&room, ("Gg", HEAD), &[], (&[], &[]));
    let runs = ["Gg", "Gg", "Gg=Zz"].map(|other| kept(&room, &bb, &["Bb", other]).0);
    assert_eq!(runs, [false, true, false]);
}

/// A step's file goes before a plain directory's; and a plain directory's goes by its reads, which a part cannot answer, though the step states hashes for it.
#[test]
fn a_plain_directorys_file_is_no_steps() {
    let room = Room::new("tie-plain");
    let bb = two(&room, B);
    let file = |dir: &str| crate::session::FileBelow::Checked("Bb.Top").place_in(&room.0.join(dir));
    std::fs::create_dir_all(file("Plain").parent().expect("in a folder")).expect("made");
    std::fs::copy(file("Bb"), file("Plain")).expect("copied");
    let at = || {
        let (_, made) = kept(&room, &bb, &["Plain=Bb", "Bb"]);
        let _ = std::fs::remove_dir_all(room.0.join("Kept"));
        (
            made.accepted(),
            made.module("Bb.Top")
                .expect("reported")
                .checked_file_at
                .clone(),
        )
    };
    assert_eq!(at(), (true, Some(file("Bb"))));
    std::fs::remove_file(file("Bb")).expect("removed");
    assert_eq!(at(), (false, Some(file("Plain"))));
}

#[test]
fn each_sort_of_another_modules_declaration_is_listed() {
    let room = Room::new("tie-sorts");
    let a = "mutual\n  pub data B : Type 0 where\n    b : B\n  pub data A : Type 0 where\n    a : B → A\n";
    let (_, aa) = top(&room, ("Aa", a), &[], (&[], &[]));
    let b = "abbrev pub T : Type 0\nT = Aa.Top.B\n";
    top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let (_, (_, beneath)) = stated_by(&room, "Bb");
    let listed = |sort: &str| beneath.iter().any(|it| it.1 == sort);
    assert!(listed("Aa.Top.A") && listed("Aa.Top.B"));
}

/// A type with a path constructor has no derived definitions, so the axiom under what it names is listed for the type itself.
#[test]
fn an_axiom_under_a_data_type_is_listed() {
    let room = Room::new("tie-data-axiom");
    let a = format!("{HEAD}axiom pub ax : N\n\nabbrev pub a : N\na = ax\n");
    let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
    let b = "from Aa.Top use N, a\n\npub data D : Type 0 where\n  d : N → D\n  p : (i : 𝕀) → D [ i = 0 ↦ d a | i = 1 ↦ d a ]\n";
    let (made, _) = top(&room, ("Bb", b), &[("Aa", &aa)], (&[], &["Aa"]));
    let (_, (_, beneath)) = stated_by(&room, "Bb");
    assert!(
        beneath.iter().any(|it| it.1 == "Aa.Top.ax"),
        "{}",
        brief(&made)
    );
}

/// The text of `Bh.Over` drops its import of `Bb.Low`, and its step is not run again. The list of its old file still names an item there, of which another root has brought in the statement alone.
#[test]
fn the_list_of_a_stale_file_is_not_held() {
    let room = Room::new("stale-list");
    let aa = vec![("Aa.Top", HEAD.to_string())];
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    let face: Library = vec![("Ab.Top", "pub from Aa.Top use N, z\n".into())];
    let both = vec![("Aa", aa), ("Ab", face.clone())];
    step(&room, "Ab", &["Ab.Top"], both, &["Aa"]);
    let text = |of: &str, name: &str, is: &str| {
        format!("from Ab.Top use N, z\n{of}\npub {name} : N\n{name} = {is}\n")
    };
    let handed = |of: &str| {
        let low = text("", "v", "z");
        let sees = text("from Bb.Low use v\n", "m", "v");
        let above = text("from Bh.Over use o\n", "a", "o");
        vec![
            ("Aa", Vec::new()),
            ("Ab", face.clone()),
            ("Bb", vec![("Bb.Low", low.clone()), ("Bb.Two", low)]),
            ("Bh", vec![("Bh.Over", text(of, "o", "v"))]),
            ("Cc", vec![("Cc.Sees", sees), ("Cc.Above", above)]),
        ]
    };
    let (low, two) = ("from Bb.Low use v\n", "from Bb.Two use v\n");
    let roots = ["Bb.Low", "Bb.Two"];
    step_as(&room, "Bb", &roots, handed(low), &["Ab"], false);
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Bb"));
    std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
    std::fs::write(sum, "nothing").expect("written");
    step(&room, "Bh", &["Bh.Over"], handed(low), &["Ab", "Bb"]);
    let (roots, below) = (["Cc.Sees", "Cc.Above"], ["Ab", "Bb", "Bh"]);
    let c = step_as(&room, "Cc", &roots, handed(two), &below, false);
    let stopped = |name| c.module(name).expect("reported").stopped.is_some();
    assert!(stopped("Bh.Over") && !stopped("Cc.Sees"), "{}", brief(&c));
}

/// Several threads hash a load of many items. Each is held all the same: of a part or of a file, with its body or without it, and one of which nothing is stated.
#[test]
fn an_item_of_a_large_load_is_held() {
    let chain = |x: &str, from: &str| {
        let link = |i: usize| format!("\nabbrev pub {x}{i} : N\n{x}{i} = {x}{}\n", i - 1);
        format!("abbrev pub {x}0 : N\n{x}0 = {from}\n") + &String::from_iter((1..150).map(link))
    };
    let room = Room::new("tie-large");
    let part = room.0.join("Bb/carried/Aa.Top.oantt");
    let made = |a0: &str| {
        let a = format!("{HEAD}pub shut : N\nshut = z\n\n{}", chain("a", a0));
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let b = format!("from Aa.Top use N, a149\n\n{}", chain("b", "a149"));
        let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
        (bb, std::fs::read(&part).expect("carried"))
    };
    let ((_, other), (bb, whole)) = (made("s shut"), made("shut"));
    let refused_for = || {
        let c = "pub c : Unit {0}\nc = let x = Bb.Top.b149 in tt\n";
        DRAWS.set(Some(1));
        let (c, _) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
        DRAWS.set(None);
        assert_eq!(c.accepted(), c.first_attempt.is_none());
        c.first_attempt.map(|it| format!("{:?}", it.why))
    };
    assert_eq!(refused_for(), None);
    let mut a0 = None;
    resealed(&other, |all| {
        a0 = all.iter().find(|c| c.key == "Aa.Top.a0").cloned()
    });
    // (the other state's item under this state's hash; another statement for the body that was left out)
    let swapped = resealed(&whole, |all| {
        let (c, a0) = (
            all.iter_mut().find(|c| c.key == "Aa.Top.a0"),
            a0.expect("carried"),
        );
        let c = c.expect("carried");
        *c = crate::carried::Cluster {
            rests: c.rests.clone(),
            ..a0
        };
    });
    let stated_otherwise = resealed(&whole, |all| {
        let c = all.iter_mut().find(|c| c.left_out).expect("left out");
        c.rests
            .iter_mut()
            .flat_map(|it| &mut it.1.stated)
            .for_each(|it| it.0[0] ^= 1);
    });
    for (bytes, name) in [
        (swapped, "Aa.Top.a0 "),
        (stated_otherwise, "Aa.Top.shut.@unfolding "),
    ] {
        std::fs::write(&part, bytes).expect("written");
        assert!(
            refused_for().is_some_and(|why| why.contains(name)),
            "{name}"
        );
    }
    std::fs::write(&part, whole).expect("written");
    let stated = std::fs::read(rests_at(&room, "Bb")).expect("stated");
    forge(&room, "Bb", "Bb.Top.b149");
    assert!(refused_for().is_some_and(|why| why.contains("Bb.Top.b149 ")));
    let at = stated.windows(4).position(|name| name == b"b149");
    let mut unstated = stated;
    unstated[at.expect("it is there")] = b'c';
    std::fs::write(rests_at(&room, "Bb"), unstated).expect("written");
    assert!(refused_for().is_some_and(|why| why.contains("Bb.Top.b149 ")));
}

/// Two clusters of a load have one name, as the index tells or behind its back. Hands or none, the check is refused, and where the index tells it, in the same words.
#[test]
fn one_name_in_two_clusters_is_refused() {
    use std::sync::atomic::Ordering::Relaxed;
    let each = |text: &dyn Fn(usize) -> String| String::from_iter((0..40).map(text));
    let a = each(&|i| format!("\nabbrev pub a{i} : N\na{i} = z\n"));
    let all = each(&|i| format!("let x{i} = Aa.Top.a{i} in "));
    let room = Room::new("tie-one-name");
    let (_, aa) = top(&room, ("Aa", &format!("{HEAD}{a}")), &[], (&[], &[]));
    let b = format!("from Aa.Top use N, z\n\nabbrev pub b : N\nb = {all}z\n");
    let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
    let part = room.0.join("Bb/carried/Aa.Top.oantt");
    let whole = std::fs::read(&part).expect("carried");
    let refused_for = |draws| {
        let c = "pub c : Unit {0}\nc = let x = Bb.Top.b in tt\n";
        DRAWS.set(draws);
        let (c, _) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
        DRAWS.set(None);
        assert_eq!(c.accepted(), c.first_attempt.is_none());
        c.first_attempt.map(|it| format!("{:?}", it.why))
    };
    let by_hands = crate::by_need::BY_HANDS.load(Relaxed);
    assert_eq!(refused_for(Some(1)), None);
    let none = antt_text::Pool::new(1).helpers() == 0;
    assert!(none || crate::by_need::BY_HANDS.load(Relaxed) > by_hands);
    for tells in [true, false] {
        let twice = resealed(&whole, |all| {
            let at = |key: &str| all.iter().position(|c| c.key == key).expect("carried");
            let (one, two) = (at("Aa.Top.a1"), at("Aa.Top.a2"));
            let (from, to) = (one.max(two), one.min(two));
            all[to].items = all[from].items.clone();
            if tells {
                let more = all[from].rests.clone();
                all[to].rests.extend(more);
            }
        });
        std::fs::write(&part, twice).expect("written");
        let alone = refused_for(None);
        for draw in 1..30 {
            let why = refused_for(Some(draw));
            assert!(
                why.is_some() && (!tells || why == alone),
                "{why:?} {alone:?}"
            );
        }
    }
}

/// A hand's cluster is refused with items in the kernel. They are noted, and the words are those of one thread.
#[test]
fn a_cluster_that_is_refused_part_way_is_noted() {
    let names = ["a", "b", "refused_part_way", "x", "y"];
    let a = String::from_iter(names.map(|it| format!("\nabbrev pub {it} : N\n{it} = z\n")));
    let all = String::from_iter(names.map(|it| format!("let {it} = Aa.Top.{it} in ")));
    let room = Room::new("tie-part-way");
    let (_, aa) = top(&room, ("Aa", &format!("{HEAD}{a}")), &[], (&[], &[]));
    let b = format!("from Aa.Top use N, z\n\nabbrev pub b : N\nb = {all}z\n");
    let (_, bb) = top(&room, ("Bb", &b), &[("Aa", &aa)], (&[], &["Aa"]));
    let [alone, by_hands] = [None, Some(1)].map(|draws| {
        let c = "pub c : Unit {0}\nc = let x = Bb.Top.b in tt\n";
        DRAWS.set(draws);
        let (c, _) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
        DRAWS.set(None);
        c.first_attempt.map(|it| format!("{:?}", it.why))
    });
    assert!(
        alone
            .as_ref()
            .is_some_and(|it| it.contains("does not read back")),
        "{alone:?}"
    );
    assert_eq!(alone, by_hands);
}

/// Two states of one module, each carried by another step: a constructor in one has the name of a definition in the other. The words are those of one thread.
#[test]
fn a_name_that_no_index_has_is_refused_as_on_one_thread() {
    let pad = String::from_iter((0..8).map(|i| format!("\nabbrev pub p{i} : N\np{i} = z\n")));
    let all = String::from_iter((0..8).map(|i| format!("let y{i} = Aa.Top.p{i} in ")));
    let room = Room::new("tie-no-index");
    let over = |own, a: &str, term: &str| {
        let (_, aa) = top(&room, ("Aa", &format!("{HEAD}{a}{pad}")), &[], (&[], &[]));
        let text = format!("from Aa.Top use N, z\n\nabbrev pub it : N\nit = {all}{term}\n");
        STATEMENTS_ALONE.set(true);
        SHOWS.set(Some(own));
        top(&room, (own, &text), &[("Aa", &aa)], (&[], &["Aa"]));
        STATEMENTS_ALONE.set(false);
        SHOWS.set(None);
    };
    let data = "pub data T : Type 0 where\n  c : T\n";
    over("Bb", data, "let q : Aa.Top.T = Aa.Top.c in z");
    over("Cc", "abbrev pub c : N\nc = z\n", "Aa.Top.c");
    let refused_for = |draws| {
        let d = "pub d : Unit {0}\nd = let x = Bb.Top.it in let y = Cc.Top.it in tt\n";
        DRAWS.set(draws);
        let (d, _) = top(&room, ("Dd", d), &[], (&["Aa", "Bb", "Cc"], &["Bb", "Cc"]));
        DRAWS.set(None);
        format!("{} {:?}", brief(&d), d.first_attempt.map(|it| it.why))
    };
    let alone = refused_for(None);
    assert!(alone.contains("taken"), "{alone}");
    (1..30).for_each(|draw| assert_eq!(refused_for(Some(draw)), alone));
}

/// Of a list that was looked up ahead, the turn leaves out just what a large part that has had its turn states alike, of a module that is not here.
#[test]
fn a_run_of_a_list_is_left_out_only_where_nothing_is_asked_of_it() {
    let room = Room::new("tie-runs");
    let more = String::from_iter((0..6).map(|i| format!("\nabbrev pub p{i} : N\np{i} = z\n")));
    let low = format!("{HEAD}{more}\npub record q : Type 0 where\n  pub x : N\n");
    let aa = vec![
        ("Aa.Low", low),
        ("Aa.Up", "abbrev pub w : Aa.Low.N\nw = Aa.Low.z\n".into()),
    ];
    STATEMENTS_ALONE.set(true);
    SHOWS.set(Some("Aa"));
    step(&room, "Aa", &["Aa.Up"], vec![("Aa", aa)], &[]);
    STATEMENTS_ALONE.set(false);
    SHOWS.set(None);
    let read = |module: &str| std::fs::read(room.0.join(format!("Aa/carried/{module}.oantt")));
    let part = |bytes: Vec<u8>| {
        let one = crate::carried::as_one(vec![(bytes.into(), 0)]).expect("a part");
        std::sync::Arc::new(one)
    };
    let low = part(read("Aa.Low").expect("carried"));
    let stated = crate::carried::shelf::Index::of(&low.0, &low.1);
    let alike = |name: &str| stated.states(name, &mut 0).expect(name);
    let other = antt_text::hash::Digest([7; 32]);
    let list = [
        ("Aa.Low", "Aa.Low.p0", alike("Aa.Low.p0")),
        ("Aa.Low", "Aa.Low.p1", alike("Aa.Low.p1")),
        ("Aa.Low", "Aa.Low.p2", other),
        ("Aa.Low", "Aa.Low.p3", alike("Aa.Low.p3")),
        ("Aa.Low.q", "Aa.Low.q.x", alike("Aa.Low.q.x")),
        ("Aa.Low.q", "Aa.Low.q.y", other),
    ];
    let up = resealed(&read("Aa.Up").expect("carried"), |all| {
        let outside = list.map(|(of, name, whole)| (of.to_string(), name.to_string(), whole));
        all.iter_mut().for_each(|c| c.outside = outside.to_vec());
    });
    let large = std::sync::Arc::new(vec![low.clone()]);
    let ahead = crate::session::ListAhead::of(part(up), large).expect("one large part");
    for (counts, is_here) in [true, false]
        .into_iter()
        .flat_map(|it| ["Aa.Low", "Aa.Low.q", "none"].map(|module| (it, module)))
    {
        let here = |of: &str| (of == is_here).then_some(1);
        let mut asked = Vec::new();
        ahead.asked(&[counts], here, |(j, (_, name, whole), lies, _)| {
            asked.extend(j.map(|j| (j, name.to_string(), whole, lies)));
        });
        let all = list.map(|(of, name, whole)| {
            let lies = stated.states(name, &mut 0).filter(|_| counts);
            (here(of), name.to_string(), whole, lies)
        });
        let wanted = all
            .into_iter()
            .filter(|it| it.0.is_some() || it.3 != Some(it.2));
        assert_eq!(asked, Vec::from_iter(wanted), "{counts} {is_here}");
    }
}

/// Hands take the shares of files too, each after the files and parts that it needs. One that is refused with items in the kernel reads as on one thread.
#[test]
fn hands_take_the_shares_of_files() {
    use std::sync::atomic::Ordering::Relaxed;
    for (middle, refused) in [("Bb.Middle", false), ("Bb.RefusedPartWay", true)] {
        let room = Room::new("tie-files");
        let a = format!("{HEAD}abbrev pub a : N\na = z\n");
        let (_, aa) = top(&room, ("Aa", &a), &[], (&[], &[]));
        let one = |name: &str, is: &str| {
            format!("from Aa.Top use N\n\nabbrev pub {name} : N\n{name} = {is}\n")
        };
        let bb: Library = vec![
            ("Bb.Low", one("l", "Aa.Top.a")),
            (middle, one("m", "Bb.Low.l")),
            ("Bb.Top", one("b", &format!("{middle}.m"))),
        ];
        step(
            &room,
            "Bb",
            &["Bb.Top"],
            vec![("Aa", aa), ("Bb", bb.clone())],
            &["Aa"],
        );
        let before = crate::by_need::FILES_BY_HANDS.load(Relaxed);
        let [alone, by_hands] = [None, Some(1)].map(|draws| {
            let c = "pub c : Unit {0}\nc = let x = Bb.Top.b in tt\n";
            DRAWS.set(draws);
            let (c, _) = top(&room, ("Cc", c), &[("Bb", &bb)], (&["Aa"], &["Bb"]));
            DRAWS.set(None);
            c.first_attempt.map(|it| format!("{:?}", it.why))
        });
        assert_eq!((alone.is_some(), &alone), (refused, &by_hands));
        let none = antt_text::Pool::new(1).helpers() == 0;
        assert!(none || crate::by_need::FILES_BY_HANDS.load(Relaxed) > before);
    }
}

/// A job looks a part's list up in the large parts. `Aa.Low`'s part is of another state, and nothing enters that rests on what moved: a definition, or a sort that is listed under no module.
#[test]
fn a_list_that_a_job_looked_up_is_held() {
    let two =
        "mutual\n  pub data B : Type 0 where\n    b : B\n  pub data A : Type 0 where\n    a : A\n";
    let (one, x) = (
        "pub data A : Type 0 where\n  a : A\n",
        "abbrev pub A : Type 0\nA = ",
    );
    let more = String::from_iter((0..6).map(|i| format!("\nabbrev pub p{i} : N\np{i} = z\n")));
    let up = "from Aa.Low use N, z, A\n\nabbrev pub u : Type 0\nu = A\n\nabbrev pub w : N\nw = z\n";
    let pairs = [
        (two, two),
        (two, one),
        (&format!("{x}N\n"), &format!("{x}N → N\n")),
    ];
    for ((then, now), draws) in pairs.into_iter().flat_map(|it| [(it, None), (it, Some(1))]) {
        let room = Room::new("tie-ahead");
        let part = room.0.join("Aa/carried/Aa.Low.oantt");
        let made = |a: &str| {
            let aa = vec![("Aa.Low", format!("{HEAD}{a}{more}")), ("Aa.Up", up.into())];
            STATEMENTS_ALONE.set(true);
            SHOWS.set(Some("Aa"));
            step(&room, "Aa", &["Aa.Up"], vec![("Aa", aa)], &[]);
            STATEMENTS_ALONE.set(false);
            SHOWS.set(None);
            std::fs::read(&part).expect("carried")
        };
        let low = made(now);
        made(then);
        std::fs::write(&part, low).expect("written");
        DRAWS.set(draws);
        let c = "from Aa.Up use w\n\npub c : Aa.Low.N\nc = w\n";
        let (c, _) = top(&room, ("Cc", c), &[], (&["Aa"], &["Aa"]));
        DRAWS.set(None);
        assert_eq!(c.accepted(), then == now, "{now} {draws:?}");
    }
}

/// A plug-in's group is not admitted over an item that its load refused.
#[test]
fn a_refused_load_admits_nothing() {
    let room = Room::new("tie-fill");
    let bb = two(&room, B);
    forge(&room, "Bb", "Bb.Top.k");
    let c = ("Cc", "filled: doubts : Bb.Top.N = Bb.Top.k");
    assert!(
        !top(&room, c, &[("Bb", &bb)], (&["Aa"], &["Bb"]))
            .0
            .accepted()
    );
}

/// A job has held the reads of `Bb.Top`'s file, whose plug-in went through the table of `Bb.Low`. That table has a name more now.
#[test]
fn a_file_whose_reads_a_job_held_is_held_to_the_tables() {
    let room = Room::new("tie-tables");
    let (_, aa) = top(&room, ("Aa", HEAD), &[], (&[], &[]));
    let made = |more: &str| -> Library {
        let low =
            "from Bb.Zero use q\n\npub data M : Type 0 where\n  m : M\n\nabbrev pub k : M\nk = m\n";
        let bb = vec![
            ("Bb.Zero", "pub q : Aa.Top.N\nq = Aa.Top.z\n".to_string()),
            ("Bb.Low", format!("{low}{more}")),
            ("Bb.Top", "filled: walks : Bb.Low.M = Bb.Low.k".to_string()),
        ];
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        assert!(step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]).accepted());
        bb
    };
    let taken = |bb: &Library| {
        DRAWS.set(Some(1));
        let (c, _) = top(
            &room,
            ("Cc", "from Bb.Top use walks\n"),
            &[("Bb", bb)],
            (&["Aa"], &["Bb"]),
        );
        DRAWS.set(None);
        let origin = &c.module("Bb.Top").expect("reported").origin;
        origin.taken_from_its_file().is_some()
    };
    assert!(taken(&made("")));
    let its = [room.0.join("Bb/Bb.Top.oantt"), rests_at(&room, "Bb")];
    let old = its.clone().map(|it| std::fs::read(it).expect("written"));
    let bb = made("\nabbrev pub late : M\nlate = m\n");
    (its.iter().zip(old)).for_each(|(at, it)| std::fs::write(at, it).expect("written"));
    assert!(!taken(&bb));
}
