// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two laws of a probe `{! e !}` that stands where a type is expected (docs/elaborator/s4 §4.7):
//! the declaration's status is that of the same text with a bare `?` in the probe's place; and, where that is no rejection, the probe
//! fits if and only if the same text with `e` in the probe's place is not rejected.

use antt_elab::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use antt_text::digest::Hashed as _;

const PRELUDE: &str = "\
pub data B : Type 0 where
  tt ff : B
pub data N : Type 0 where
  ze : N
  su : N → N
abbrev pub T : B → Type 0
T tt = N → N
T ff = N
pub data Q (b : B) : Type 0 where
  mk : Q b
abbrev pub useL : (b : B) → T b → Q b → N
useL b t q = ze
abbrev pub useR : (b : B) → Q b → T b → N
useR b q t = ze
abbrev pub pair : {A : Type 0} → A → A → N
pair a b = ze
abbrev pub app : {C : Type 0} → (C → N) → C → N
app f b = f b
abbrev pub idf : {A : Type 0} → A → A
idf x = x
abbrev pub two : N → N → N
two a b = ze
abbrev pub map2 : {A C : Type 0} → A → (A → C) → C
map2 a f = f a
";

fn check(src: &str) -> Checked {
    let opts = CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
    };
    check_file_with(src, opts)
}

fn named<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    c.decls.iter().find(|d| d.name == name).expect("declared")
}

/// The notes of `d` that say of a probe that it was not judged.
fn not_judged(d: &DeclReport) -> Vec<&str> {
    let is_one = |n: &&str| antt_elab::report::note_kind(n) == Some("probe-not-judged");
    (d.notes.iter().map(|(_, n)| n.as_str()))
        .filter(is_one)
        .collect()
}

/// `signature` and `body`, in which `□` marks the probe's place, three times over: with `{! contents !}` there, with `?`, and with
/// `(contents)`; `NAME` stands for the declaration's own name. Both laws are held, and what the probe was told is handed back: whether it
/// fits.
fn laws(signature: &str, body: &str, contents: &str) -> bool {
    let text = |name: &str, filling: &str| {
        let body = body.replace('□', filling).replace("NAME", name);
        format!("abbrev {name} : {signature}\n{name} {body}\n")
    };
    let src = format!(
        "{PRELUDE}{}{}{}",
        text("probed", &format!("{{! {contents} !}}")),
        text("bare", "?"),
        text("filled", &format!("({contents})")),
    );
    let c = check(&src);
    let (probed, bare, filled) = (named(&c, "probed"), named(&c, "bare"), named(&c, "filled"));
    assert_eq!(probed.status, bare.status, "{body}: {:?}", probed.errors);
    let kinds =
        |d: &DeclReport| -> Vec<String> { d.errors.iter().map(|e| e.kind.name()).collect() };
    assert_eq!(kinds(probed), kinds(bare), "{body}");
    if bare.status == Status::Rejected {
        assert!(probed.goals.iter().all(|g| g.probe.is_none()), "{body}");
        assert_eq!(not_judged(probed).len(), 1, "{body}: {:?}", probed.notes);
        return false;
    }
    assert!(not_judged(probed).is_empty(), "{body}: {:?}", probed.notes);
    let record = (probed.goals.iter()).find_map(|g| g.probe.as_ref());
    let record = record.unwrap_or_else(|| panic!("{body}: no probe's record"));
    assert_eq!(
        record.fits,
        filled.status != Status::Rejected,
        "{body}: {record:?}"
    );
    assert_eq!(record.fits, record.refusal.is_none(), "{body}");
    if let (Some(told), Some(theirs)) = (&record.refusal, filled.errors.first()) {
        assert_eq!(told.kind.name(), theirs.kind.name(), "{body}");
    }
    record.fits
}

/// Five faults of probes that are about elaboration (s4 §4.7), each in both orders of its
/// arguments. They guard against a rejection of the first, third and fifth for what stands in their probe, and against a hole at the fourth
/// though the text around the probe is wrong.
#[test]
fn what_stands_in_a_probe_does_not_move_the_declarations_status() {
    antt_terms::with_large_stack(|_| {
        let g = "(g : N → N) (q : Q ff) → N";
        // a comparison in the contents waits for a `_` and fails later
        assert!(!laws(g, "g q = □", "useL _ g q"));
        assert!(!laws(g, "g q = □", "useR _ q g"));
        // the contents decide an outside implicit argument, and blameless text outside does not fit
        assert!(!laws("N", "= pair □ ze", "tt"));
        assert!(!laws("N", "= pair ze □", "tt"));
        assert!(laws("N", "= pair □ ze", "su ze"));
        // the text around the probe is wrong whatever fills it
        let nb = "((X : Type 1) → X) → N";
        assert!(!laws(
            nb,
            "nb = app (λ x. pair □ (nb (Type 0))) ze",
            "nb (Type 0)"
        ));
        assert!(!laws("N", "= two □ tt", "ze"));
        // the contents are right, and need the application's expected type: the look-ahead of §4.5 sees them in place
        assert!(laws("N → N × N", "n = map2 n □", "λ m. (m, m)"));
        // a hole inside the contents
        assert!(laws("N", "= pair □ ze", "idf ?"));
    })
}

/// Two probes of one declaration are judged each alone, the other a bare hole: here each fits, and the two together would not.
#[test]
fn two_probes_are_judged_each_alone() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev m : N\nm = pair {{! tt !}} {{! ze !}}\n"
        ));
        let m = named(&c, "m");
        assert_eq!(m.status, Status::HasHoles, "{:?}", m.errors);
        let fits: Vec<bool> = (m.goals.iter())
            .map(|g| g.probe.as_ref().expect("judged").fits)
            .collect();
        assert_eq!(fits, [true, true]);
    })
}

/// The goals of the holes inside a probe's contents are listed with the declaration's, in the order of the text.
#[test]
fn a_hole_inside_the_contents_has_its_goal() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev h : N\nh = two {{! pair ? tt !}} ze\n"
        ));
        let h = named(&c, "h");
        assert_eq!(h.status, Status::HasHoles, "{:?}", h.errors);
        let shown: Vec<(bool, Option<&str>)> = (h.goals.iter())
            .map(|g| (g.probe.is_some(), g.goal.as_ref().map(|t| t.glued.as_str())))
            .collect();
        assert_eq!(shown, [(true, Some("N")), (false, Some("B"))]);
    })
}

/// A recursive call inside a probe: nothing of the contents is read in the declaration's own run, not by the clause compiler's scans
/// of the clauses' text either. (Row 5 of the table: a call in a probe reached an induction hypothesis that no finished clause
/// uses, and another clause was refused for it.) And the call is judged like any: the first is structural, the second is not.
#[test]
fn a_recursive_call_in_a_probe_is_read_only_in_the_probes_own_run() {
    antt_terms::with_large_stack(|_| {
        assert!(laws("N → N", "ze = ze\nNAME (su n) = □", "NAME n"));
        assert!(!laws("N → N", "ze = ze\nNAME (su n) = □", "NAME (su n)"));
    })
}

/// The run that judges a probe leaves nothing in the kernel or the session. Here the text with the contents in place is complete, so that run
/// admits `first` and, for the `unfold … in` of the contents, auxiliary definitions, and all of it is
/// withdrawn. Then `first` stands by its signature, as with a bare hole; the kernel holds the same definitions, by name and by hash;
/// and what follows is reported alike.
#[test]
fn what_follows_a_probe_is_as_after_a_bare_hole() {
    antt_terms::with_large_stack(|_| {
        let more = "shut : N\nshut = ze\n";
        let rest = "abbrev after : N\nafter = pair (su ze) first\nabbrev later : N → N\nlater ze = ze\nlater (su n) = later n\n";
        let with = |filling: &str| {
            check(&format!(
                "{PRELUDE}{more}abbrev first : N\nfirst = two {filling} ze\n{rest}"
            ))
        };
        let chain = "unfold shut in pair shut ze";
        let (probed, bare, filled) = (
            with(&format!("{{! {chain} !}}")),
            with("?"),
            with(&format!("({chain})")),
        );
        assert!(
            !named(&filled, "first").auxiliary.is_empty(),
            "the contents bring auxiliary definitions"
        );
        let record = named(&probed, "first").goals[0]
            .probe
            .as_ref()
            .expect("judged");
        assert!(record.fits, "{record:?}");
        // (what the probe's run took, in the kernel too, is counted with the declaration's)
        let steps = |c: &Checked| named(c, "first").steps;
        assert!(steps(&probed).kernel > steps(&bare).kernel + steps(&filled).kernel / 2);
        assert!(steps(&probed).elaboration > steps(&filled).elaboration);
        for name in ["first", "after", "later"] {
            let (p, b) = (named(&probed, name), named(&bare, name));
            assert_eq!(
                (p.status, p.assumed),
                (b.status, b.assumed),
                "{name}: {:?}",
                p.errors
            );
            assert_eq!(p.depends_on_holes, b.depends_on_holes, "{name}");
            if name != "first" {
                assert_eq!(p.steps, b.steps, "{name}");
            }
        }
        let kernel = |c: &Checked| -> Vec<String> {
            (c.globals.defs().iter().flatten())
                .map(|d| (d, c.globals.lookup(&d.name).expect("held")))
                .map(|(d, id)| (&d.name, c.globals.iface_hash(id), c.globals.body_hash(id)))
                .map(|(name, iface_hash, body_hash)| format!("{name} {iface_hash:?} {body_hash:?}"))
                .collect()
        };
        assert_eq!(kernel(&probed), kernel(&bare));
    })
}

/// Where a type is SYNTHESIZED a probe's contents are part of the text, as they were: `{! f !} x` has `f`'s type, and an error in the contents is
/// the declaration's. A bare hole has nothing to go on there.
#[test]
fn where_a_type_is_synthesized_the_contents_are_part_of_the_text() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev s1 : N\ns1 = {{! idf !}} ze\nabbrev s1bare : N\ns1bare = ? ze\nabbrev s1bad : N\ns1bad = {{! tt !}} ze\n\
             abbrev both : N\nboth = two ({{! idf !}} ze) {{! tt !}}\n"
        ));
        assert_eq!(named(&c, "s1").status, Status::HasHoles);
        assert_eq!(named(&c, "s1bare").status, Status::Rejected);
        assert_eq!(named(&c, "s1bad").status, Status::Rejected);
        // (a function that antt compiles only at its second attempt, which alone reaches the probe: the first is refused at the call)
        let c2 = check(&format!(
            "{PRELUDE}abbrev s : N → N → N\ns ze m = ze\ns (su n) ze = ze\ns (su n) (su m) = two (s (su n) m) ({{! idf !}} ze)\n"
        ));
        assert_eq!(
            named(&c2, "s").status,
            Status::HasHoles,
            "{:?}",
            named(&c2, "s").errors
        );
        // (one of each kind in one declaration)
        let both = named(&c, "both");
        assert_eq!(both.status, Status::HasHoles, "{:?}", both.errors);
        let fits: Vec<bool> = (both.goals.iter())
            .map(|g| g.probe.as_ref().expect("a record").fits)
            .collect();
        assert_eq!(fits, [true, false]);
    })
}

/// A `where`-bound function has a syntax tree of its own, and a probe in it is a probe of the declaration: judged by a run of the whole
/// declaration, and unread in the declaration's own run.
#[test]
fn a_probe_in_a_where_bound_function() {
    antt_terms::with_large_stack(|_| {
        let go = "m = go m\n  where\n    go : N → N\n    go ze = ze\n    go (su k) = □";
        assert!(!laws("N → N", go, "tt"));
        assert!(laws("N → N", go, "go k"));
        assert!(!laws("N → N", go, "go (su k)"));
    })
}

/// A probe inside another probe's contents is read as a bare hole in the outer one's run, or, where a type is synthesized, as part of the
/// contents. It is not judged, and a note says so. But where a type is synthesized at the OUTER probe, the contents
/// are part of the text, and the inner one is judged.
#[test]
fn a_probe_inside_a_probes_contents() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev head : N\nhead = two {{! {{! idf !}} ze !}} ze\nabbrev argument : N\nargument = two {{! su {{! tt !}} !}} ze\n\
             abbrev unfit : N\nunfit = two {{! tt {{! ze !}} !}} ze\nabbrev outer : N\nouter = {{! two {{! tt !}} !}} ze\n"
        ));
        for name in ["head", "argument"] {
            let d = named(&c, name);
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            let outer = d.goals[0].probe.as_ref().expect("judged");
            assert!(outer.fits, "{name}: {outer:?}");
            assert_eq!(d.goals.len(), 2, "{name}: the inner one's goal is listed");
        }
        assert!(named(&c, "head").goals[1].probe.is_none());
        assert!(named(&c, "argument").goals[1].probe.is_none());
        // (in `unfit` the outer one's run is refused before it comes to the inner one, which leaves no goal)
        assert_eq!(named(&c, "unfit").goals.len(), 1);
        for name in ["head", "argument", "unfit"] {
            let notes = not_judged(named(&c, name));
            assert_eq!(notes.len(), 1, "{name}: {notes:?}");
            assert!(notes[0].contains("inside another probe"), "{notes:?}");
        }
        let outer = named(&c, "outer");
        let fits = |g: &antt_elab::report::Goal| g.probe.as_ref().map(|p| p.fits);
        let mut told: Vec<_> = outer.goals.iter().map(fits).collect();
        told.sort();
        assert_eq!(told, [Some(false), Some(true)], "{:?}", outer.errors);
        assert!(not_judged(outer).is_empty());
    })
}

/// Nothing is asked about the probes of a declaration, or of a `mutual` block, that is refused with its probes taken for bare holes, and a
/// note at each says so. Where a type is synthesized the probe is tried all the same, since the refusal may be for its hole, and is told if it fits.
#[test]
fn the_probes_of_what_is_refused_are_said_not_to_be_judged() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev alone : N\nalone = two tt (two {{! ze !}} {{! tt !}})\nabbrev synthesized : N\nsynthesized = {{! tt !}} ze\n\
             mutual\n  data Tr : Type 0 where\n    leaf : Tr\n    node : Fo → Tr\n  data Fo : Type 0 where\n    nil : Fo\n    cons : Tr → Fo → Fo\n\
             abbrev mutual\n  sT : Tr → N\n  sT leaf = tt\n  sT (node f) = sF f\n  sF : Fo → N\n  sF nil = {{! ze !}}\n  sF (cons t f) = sT t\n"
        ));
        for (name, count, what) in [
            ("alone", 2, "the declaration has an error"),
            ("sF", 1, "the `mutual` block has an error"),
        ] {
            let d = named(&c, name);
            assert_eq!(d.status, Status::Rejected, "{name}");
            let notes = not_judged(d);
            assert_eq!(notes.len(), count, "{name}: {notes:?}");
            assert!(notes.iter().all(|n| n.contains(what)), "{notes:?}");
        }
        assert_eq!(named(&c, "synthesized").status, Status::Rejected);
        assert_eq!(not_judged(named(&c, "synthesized")).len(), 1);
        let c = check(&format!(
            "{PRELUDE}abbrev m : N\nm = search only {{! ze !}}\n"
        ));
        let m = named(&c, "m");
        let fits = m.goals[0].probe.as_ref().is_some_and(|it| it.fits);
        assert_eq!((m.status, fits), (Status::Rejected, true));
    })
}

/// A scope error in a probe's contents is what the probe is told, and no error of the declaration; what follows the probe in the same
/// declaration is scoped as ever. Where a type is synthesized the contents are part of the text, and the error is the declaration's.
#[test]
fn a_scope_error_in_a_probe_is_the_probes() {
    antt_terms::with_large_stack(|_| {
        assert!(!laws("N", "= two □ ze", "nosuch ze"));
        assert!(!laws("N → N", "n = two □ n", "λ m. two m nosuch"));
        // (contents that bind a name before the error)
        assert!(!laws(
            "N → N",
            "n = two (app (λ m. □) n) n",
            "let k = m in two k nosuch"
        ));
        // (the contents are read as between parentheses: a single name that spells a part of an operator is the identifier)
        let c = check(&format!(
            "{PRELUDE}abbrev then : B\nthen = tt\ninfix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : B → B → B → B\nif tt then a else b = a\nif ff then a else b = b\n\
             abbrev filled : B\nfilled = if tt then tt else (then)\nabbrev probed : B\nprobed = if tt then tt else {{! then !}}\n"
        ));
        assert_eq!(named(&c, "filled").status, Status::Admitted);
        let probed = named(&c, "probed");
        assert_eq!(probed.status, Status::HasHoles, "{:?}", probed.errors);
        let record = probed.goals[0].probe.as_ref();
        assert!(record.is_some_and(|p| p.fits), "{record:?}");
        let c = check(&format!(
            "{PRELUDE}abbrev told : N\ntold = two {{! nosuch !}} ze\nabbrev head : N\nhead = {{! nosuch !}} ze\nabbrev after : N\nafter = told\n"
        ));
        let told = named(&c, "told");
        assert_eq!(told.status, Status::HasHoles, "{:?}", told.errors);
        let refusal = (told.goals[0].probe.as_ref()).and_then(|p| p.refusal.as_ref());
        assert_eq!(refusal.expect("refused").kind.name(), "Scope");
        let head = named(&c, "head");
        assert_eq!(head.status, Status::Rejected);
        assert_eq!(head.errors[0].kind.name(), "Scope", "{:?}", head.errors);
        assert_eq!(named(&c, "after").status, Status::Admitted);
    })
}

/// Contents that are a hole themselves: one goal, and the probe fits.
#[test]
fn contents_that_are_a_hole() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!("{PRELUDE}abbrev h : N\nh = two {{! ?x !}} ze\n"));
        let h = named(&c, "h");
        assert_eq!(
            (h.status, h.goals.len()),
            (Status::HasHoles, 1),
            "{:?}",
            h.goals
        );
        assert!(h.goals[0].probe.as_ref().is_some_and(|p| p.fits));
    })
}

/// Contents that leave something undetermined: the text with them in place is withheld, not rejected, so the probe fits, and is told what
/// stays open.
#[test]
fn contents_that_leave_something_undetermined_fit_and_are_told_so() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}abbrev k : {{A : Type 0}} → N → A → N\nk n a = n\nabbrev w : N\nw = {{! k ze _ !}}\nabbrev filled : N\nfilled = k ze _\n"
        ));
        assert_eq!(named(&c, "filled").status, Status::Unsolved);
        let w = named(&c, "w");
        assert_eq!(w.status, Status::HasHoles, "{:?}", w.errors);
        let record = w.goals[0].probe.as_ref().expect("judged");
        assert!(record.fits && record.error.is_none(), "{record:?}");
        let told = record.unchecked.as_deref().expect("told");
        assert!(
            told.starts_with("with the contents in place ")
                && told.contains(" was not determined\n"),
            "{told}"
        );
        // (what the text leaves open with a bare hole there too is not the contents' doing)
        let c = check(&format!(
            "{PRELUDE}data Vec (A : Type 0) : N → Type 0 where\n  nil : Vec A ze\n  cons : {{n : N}} → A → Vec A n → Vec A (su n)\n\
             abbrev len : {{n : N}} → Vec N n → N\nlen {{n = n}} v = n\nabbrev t : N\nt = two (len {{! cons ze nil !}}) (len ?)\n"
        ));
        let record = (named(&c, "t").goals.iter())
            .find_map(|g| g.probe.as_ref())
            .expect("judged");
        assert!(record.fits && record.unchecked.is_none(), "{record:?}");
    })
}

/// In a `mutual` block of functions too.
#[test]
fn a_probe_in_a_mutual_block() {
    antt_terms::with_large_stack(|_| {
        let block = |filling: &str| {
            format!(
                "{PRELUDE}mutual\n  data Tr : Type 0 where\n    leaf : Tr\n    node : Fo → Tr\n  data Fo : Type 0 where\n    nil : Fo\n    cons : Tr → Fo → Fo\n\
                 abbrev mutual\n  sT : Tr → N\n  sT leaf = ze\n  sT (node f) = sF f\n  sF : Fo → N\n  sF nil = pair {filling} ze\n  sF (cons t f) = sT t\n"
            )
        };
        let told = |filling: &str| {
            let c = check(&block(filling));
            let (st, sf) = (named(&c, "sT"), named(&c, "sF"));
            let record = (st.goals.iter().chain(&sf.goals)).find_map(|g| g.probe.clone());
            (st.status, sf.status, record.map(|p| p.fits))
        };
        assert_eq!(told("?"), (Status::HasHoles, Status::HasHoles, None));
        assert_eq!(
            told("{! su ze !}"),
            (Status::HasHoles, Status::HasHoles, Some(true))
        );
        assert_eq!(
            told("{! tt !}"),
            (Status::HasHoles, Status::HasHoles, Some(false))
        );
        // (a note on a probe is reported where the probe's goal is: on the member that it lies in)
        let c = check(&block("{! su {! ze !} !}").replace("sT leaf = ze", "sT leaf = ?"));
        assert_eq!(named(&c, "sT").goals.len(), 1);
        assert!(not_judged(named(&c, "sT")).is_empty());
        assert_eq!(not_judged(named(&c, "sF")).len(), 1);
    })
}

/// Outside a function's declaration nobody judges a probe: it is read as a bare hole, and a note says so.
#[test]
fn a_probe_in_a_data_declaration_is_read_as_a_bare_hole_and_said_to_be() {
    antt_terms::with_large_stack(|_| {
        let c = check(&format!(
            "{PRELUDE}data D : Type 0 where\n  c : Q {{! tt !}} → D\n"
        ));
        let d = named(&c, "D");
        assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
        assert!(d.goals.iter().all(|g| g.probe.is_none()));
        let notes = not_judged(d);
        assert_eq!(notes.len(), 1, "{:?}", d.notes);
        assert!(notes[0].contains("only in a function's"), "{notes:?}");
    })
}

/// A probe that gives the hole its type is judged like any other, and the holes inside it have one goal each.
#[test]
fn a_probe_where_no_type_is_expected_is_judged() {
    antt_terms::with_large_stack(|_| {
        for (value, fits) in [("tt", true), ("ff", false), ("idf ?", true)] {
            let body =
                format!("let y : B = tt in let z = {{! idf {{A = B}} ({value}) !}} in useQ z");
            let c = check(&format!(
                "{PRELUDE}abbrev useQ : (b : B) → Q b\nuseQ b = mk\nabbrev m : Q tt\nm = {body}\n"
            ));
            let m = named(&c, "m");
            let judged = m.goals.iter().filter_map(|g| g.probe.as_ref());
            assert_eq!(Vec::from_iter(judged.map(|it| it.fits)), [fits], "{value}");
            assert_eq!(m.goals.len(), 1 + value.matches('?').count(), "{value}");
        }
    })
}
