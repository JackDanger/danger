// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A private definition cannot show up in a definition whose body other modules can come to see (`scope/shown.rs`).

use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

/// What every text below begins with: a type, a private abstract definition `p`, a private `abbrev` `a`, and a `pub` abstract definition `q`.
const ABOVE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\np : N\np = z\n\nabbrev a : N\na = z\n\npub q : N\nq = z\n\n";

/// A private `mutual` block of two functions.
const BLOCK: &str = "mutual\n  m1 : N → N\n  m1 z = z\n  m1 (s n) = m2 n\n\n  m2 : N → N\n  m2 z = z\n  m2 (s n) = m1 n\n\n";

fn checked(rest: &str) -> Checked {
    let text = format!("{ABOVE}{rest}");
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(Default::default());
        check_with(&text, "scratch.App", &mut resolve, CheckOptions::on(stack))
    })
}

/// Whether the declaration `name` is admitted, and the words of the errors on it.
fn said(c: &Checked, name: &str) -> (bool, Vec<String>) {
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    (
        d.status == Status::Admitted,
        d.errors.iter().map(|e| e.words().into_owned()).collect(),
    )
}

/// The three findings as data (`crate::matter::scope`): every field of each. (The words, whole: the tests below.)
#[test]
fn the_refusals_are_findings() {
    use crate::matter::scope::{Finding, MarksThatShow, ShownDefinition, ShownItem};
    use crate::matter::{Matter, NamedItem};
    use crate::message::Since;
    /// The finding of the one error on `name`, the text at its place, and its code.
    fn found(rest: &str, name: &str) -> (String, &'static str, Finding) {
        let c = checked(rest);
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let [e] = &d.errors[..] else {
            panic!("{rest}: {:?}", d.errors)
        };
        let Some(matter @ Matter::Scope(finding)) = e.message.matter() else {
            panic!("no matter of the scope checker's: {}", e.words())
        };
        assert_eq!((matter.kind(), e.reclassed()), (e.kind.clone(), false));
        assert_eq!(e.message.since(), Since::Whole, "{rest}");
        let text = format!("{ABOVE}{rest}");
        (
            e.span.text(&text).to_string(),
            matter.code(),
            (**finding).clone(),
        )
    }
    /// (whole, the module that declares it, spelled)
    type Named<'a> = (Option<&'a str>, Option<&'a str>, &'a str);
    fn item(item: &NamedItem) -> Named<'_> {
        (item.whole(), item.module(), item.spelled())
    }
    /// each: (the item, the definition in whose body it stands)
    type Listed<'a> = Vec<(Named<'a>, Option<Named<'a>>)>;
    fn listed(items: &[ShownItem]) -> Listed<'_> {
        (items.iter())
            .map(|it| (item(&it.item), it.through.as_ref().map(item)))
            .collect()
    }
    /// (the name, which is being declared and so is held by its spelling; the marks; in a block)
    fn shown(d: &ShownDefinition) -> (Option<&str>, &str, &MarksThatShow, bool) {
        (d.name.whole(), d.name.spelled(), &d.marks, d.in_a_block)
    }
    let own = |name: &'static str, whole: &'static str| (Some(whole), Some("scratch.App"), name);

    // in a shown body: one name; two, each in the body of another definition; a block; what can be no `abbrev` and go on no line
    const TWO: &str = "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n";
    const IN_A_BLOCK: &str = "unfoldable mutual\n  pub f : N → N\n  f z = p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n";
    const AN_AXIOM: &str = "axiom ax : N\n\nunfoldable abbrev pub x : N\nunfolding q\nx = s ax\n";
    // (a private constructor, which is told as its type; a private field of a `pub` record, whose whole name goes through the record)
    const A_CONSTRUCTOR: &str = "data S : Type 0 where\n  c : S\n\npub f : {A : Type 0} → A → N\nf _ = z\n\nabbrev pub x : N\nx = f c\n";
    const A_FIELD: &str =
        "pub record R : Type 0 where\n  g0 : N\n\nabbrev pub x : R → N\nx r = R.g0 r\n";
    for (rest, name, at, private, is, abbreviations, line) in [
        (
            "unfoldable pub x : N\nx = s p\n",
            "x",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            ("x", MarksThatShow::Unfoldable, false),
            true,
            true,
        ),
        (
            TWO,
            "x",
            "v1",
            vec![
                (own("p", "scratch.App.p"), Some(own("v1", "scratch.App.v1"))),
                (
                    own("p2", "scratch.App.p2"),
                    Some(own("v2", "scratch.App.v2")),
                ),
            ],
            ("x", MarksThatShow::Abbrev, false),
            true,
            false,
        ),
        (
            IN_A_BLOCK,
            "f",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            ("f", MarksThatShow::Unfoldable, true),
            true,
            true,
        ),
        (
            AN_AXIOM,
            "x",
            "ax",
            vec![(own("ax", "scratch.App.ax"), None)],
            ("x", MarksThatShow::Both, false),
            false,
            false,
        ),
        (
            A_CONSTRUCTOR,
            "x",
            "c",
            vec![(own("S", "scratch.App.S"), None)],
            ("x", MarksThatShow::Abbrev, false),
            false,
            false,
        ),
        (
            A_FIELD,
            "x",
            "R.g0",
            vec![(own("g0", "scratch.App.R.g0"), None)],
            ("x", MarksThatShow::Abbrev, false),
            false,
            false,
        ),
    ] {
        let (stands_at, code, finding) = found(rest, name);
        let Finding::PrivateInAShownBody {
            private: p,
            shown: d,
            may_be_abbreviations,
            may_go_on_the_line,
            ..
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (at, "private-name-in-a-body-that-other-modules-can-unfold"),
            "{rest}"
        );
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(shown(d), (None, is.0, &is.1, is.2), "{rest}");
        assert_eq!(
            (*may_be_abbreviations, *may_go_on_the_line),
            (abbreviations, line),
            "{rest}"
        );
    }

    // an `unfold … in`: in the body itself; in that of a private `abbrev`
    for (rest, at, opened, marks) in [
        (
            "abbrev pub x : N\nx = unfold q in s q\n",
            "q",
            vec![(own("q", "scratch.App.q"), None)],
            MarksThatShow::Abbrev,
        ),
        (
            "abbrev via : N\nvia = unfold p in p\n\nunfoldable pub x : N\nx = via\n",
            "via",
            vec![(
                own("p", "scratch.App.p"),
                Some(own("via", "scratch.App.via")),
            )],
            MarksThatShow::Unfoldable,
        ),
    ] {
        let (stands_at, code, finding) = found(rest, "x");
        let Finding::UnfoldInAShownBodyOpensMoreThanTheLine {
            opened: o,
            shown: d,
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (
                at,
                "unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line"
            ),
            "{rest}"
        );
        assert_eq!(listed(o), opened, "{rest}");
        assert_eq!(shown(d), (None, "x", &marks, false), "{rest}");
    }

    // in a `pub` signature: a definition; through a private `abbrev`; a private type of the same `mutual` block, which is no item yet
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const SIBLING: &str = "mutual\n  data A : Type 0 where\n    a0 : A\n\n  pub data B : Type 0 where\n    b0 : A → B\n";
    for (rest, name, at, private, abbreviations) in [
        (
            format!("{VC}pub x : Vc p\nx = vc _\n"),
            "x",
            "p",
            vec![(own("p", "scratch.App.p"), None)],
            true,
        ),
        (
            format!("{VC}abbrev via : N\nvia = s p\n\npub x : Vc via\nx = vc _\n"),
            "x",
            "via",
            vec![(
                own("p", "scratch.App.p"),
                Some(own("via", "scratch.App.via")),
            )],
            true,
        ),
        (
            SIBLING.to_string(),
            "B",
            "A",
            vec![((None, None, "A"), None)],
            false,
        ),
    ] {
        let (stands_at, code, finding) = found(&rest, name);
        let Finding::PrivateInAPublicSignature {
            private: p,
            declared,
            may_be_abbreviations,
            ..
        } = &finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (&*stands_at, code),
            (at, "private-name-in-a-pub-signature"),
            "{rest}"
        );
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(item(declared), (None, None, name), "{rest}");
        assert_eq!(*may_be_abbreviations, abbreviations, "{rest}");
    }
}

/// Three sentences with a plural, a list or a block in them that no other test spells: whole, as `scope/shown.rs` said them before they were made of data.
#[test]
fn the_plurals_and_the_block_of_the_rarer_sentences() {
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const R: &str = "r : N\nr = z\n\n";
    for (rest, name, words) in [
        (
            format!("{VC}{R}abbrev via : N\nvia = s p\n\npub x : Vc r → Vc via\nx _ = vc _\n"),
            "x",
            "`r` and `p` are private and stand in the signature of `x`, which is `pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev` (`p` stands in the body of `via`, which unfolds for them)",
        ),
        (
            format!("{R}abbrev via : N\nvia = unfold r p in p\n\nabbrev pub x : N\nx = via\n"),
            "x",
            "an `unfold … in` opens `r` and `p` and `x` is `abbrev pub`, so other modules would meet a stuck constant that they cannot write: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `r` and `p` on `x`'s `unfolding` line, and `x` unfolds only where those do; or take `abbrev` off `x` (the one for `r` stands in the body of `via`, the one for `p` in that of `via`, and those unfold for them)",
        ),
        (
            "unfoldable mutual\n  pub f : N → N\n  f z = unfold p in p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n".to_string(),
            "f",
            "an `unfold … in` opens `p` and `f` is `pub` in an `unfoldable` `mutual` block, so other modules would meet a stuck constant that they cannot write: name it on the block's `unfolding` line",
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, name), (false, vec![words.to_string()]), "{rest}");
    }
}

/// What is refused, and the refusal's words whole: what is wrong, and the ways out that are open there.
#[test]
fn a_private_definition_in_a_shown_body_is_refused() {
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        (
            "abbrev pub x : N\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        (
            "unfoldable pub x : N\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
        ),
        // (an `abbrev` that has a line already can take the name on it)
        (
            "unfoldable abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` and `abbrev` off `x`"),
        ),
        (
            "abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `abbrev` off `x`"),
        ),
        // (a private definition with a line of its own would not unfold everywhere as an `abbrev`; one in a block takes no mark)
        (
            "r : N\nunfolding q\nr = q\n\nabbrev pub x : N\nx = s r\n".to_string(),
            format!("`r` is private and `x` is `abbrev pub`, {MEET}: mark `r` `pub`, or take `abbrev` off `x`"),
        ),
        (
            format!("{BLOCK}abbrev pub x : N\nx = m2 z\n"),
            format!("`m2` is private and `x` is `abbrev pub`, {MEET}: mark `m2` `pub`, or take `abbrev` off `x`"),
        ),
        // (in a `where` block, which is part of the body: in a function's body, and in its type)
        (
            "abbrev pub x : N\nx = go\n  where\n    go : N\n    go = s p\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        (
            "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\nabbrev pub x : N\nx = z\n  where\n    go : Vc p → N\n    go w = z\n".to_string(),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
        // (in a clause of several)
        (
            "unfoldable pub x : N → N\nx z = z\nx (s n) = p\n".to_string(),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
        ),
        // (by its module's whole path, inside a `mod _` block)
        (
            "mod _ (k : N) where\n  pp : N\n  pp = k\n\n  abbrev pub x : N\n  x = scratch.App.pp z\n".to_string(),
            format!("`pp` is private and `x` is `abbrev pub`, {MEET}: mark `pp` `pub` or `abbrev`, or take `abbrev` off `x`"),
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(!admitted, "{rest}");
        assert_eq!(errors, [words], "{rest}");
        // (the private definition itself stands)
        assert!(said(&c, "p").0, "{rest}");
    }
}

/// What is allowed, and what the rule does not look at.
#[test]
fn what_a_shown_body_may_name() {
    for rest in [
        // (an `abbrev`; a `pub` definition)
        "abbrev pub x : N\nx = s a\n".to_string(),
        "abbrev pub x : N\nx = s q\n".to_string(),
        // (unfolded there: on the line; on the line of what is on the line)
        "unfoldable pub x : N\nunfolding p\nx = s p\n".to_string(),
        "r : N\nunfolding p\nr = p\n\nunfoldable pub x : N\nunfolding r\nx = s p\n".to_string(),
        // (to name one function of a `mutual` block is to unfold them all)
        format!("{BLOCK}unfoldable pub x : N\nunfolding m1\nx = m2 z\n"),
        // (no other module can come to see the body: the definition is abstract, or private)
        "pub x : N\nx = s p\n".to_string(),
        "abbrev x : N\nx = s p\n".to_string(),
        "unfoldable x : N\nx = s p\n".to_string(),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// One refusal lists every private definition that the body names, each once, in the order of the text. It stands at the first.
#[test]
fn one_refusal_lists_them_all() {
    let c = checked(
        "p' : N\np' = z\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : N → N → N\nm ⊕ n = m\n\nunfoldable pub x : N\nx = (p ⊕ p') ⊕ p\n",
    );
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let (admitted, errors) = said(&c, "x");
    assert!(!admitted, "{errors:#?}");
    assert_eq!(
        errors,
        [
            "`p`, `◌⊕◌` and `p'` are private and `x` is `unfoldable pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, name them on `x`'s `unfolding` line, or take `unfoldable` off `x`"
        ]
    );
}

/// What a print unfolds for an outsider is shown with the body: a private `abbrev` that the body names, and a definition that is unfolded there, private or not. Their
/// bodies are held to the rule too, and the refusal says in whose body the name stands.
#[test]
fn what_a_shown_body_unfolds_is_shown_with_it() {
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        // (through a private `abbrev`; through two)
        (
            "abbrev via : N\nvia = s p\n\nabbrev pub x : N\nx = via\n",
            format!(
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `via`, which unfolds for them)"
            ),
        ),
        (
            "abbrev far : N\nfar = s p\n\nabbrev via : N\nvia = far\n\nabbrev pub x : N\nx = via\n",
            format!(
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `far`, which unfolds for them)"
            ),
        ),
        // (through a definition on the line: a private one, and a `pub` one that is abstract)
        (
            "r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            format!(
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
            ),
        ),
        (
            "pub r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            format!(
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
            ),
        ),
    ] {
        let c = checked(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    // (a block that the body reaches by one member: the other member's body is gone through too)
    const PAIR: &str = "mutual\n  f : N → N\n  f z = z\n  f (s n) = g n\n\n  g : N → N\n  g z = p\n  g (s n) = f n\n\n";
    for (rest, words) in [
        (
            format!("abbrev {PAIR}abbrev pub x : N\nx = f (s z)\n"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
        ),
        (
            format!("{PAIR}unfoldable pub x : N\nunfolding f\nx = f (s z)\n"),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
        ),
        // (two names in two bodies)
        (
            "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n".to_string(),
            "`p` and `p2` are private and `x` is `abbrev pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `v1`, `p2` in that of `v2`, and those unfold for them)".to_string(),
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    for rest in [
        // (the private `abbrev` names what is allowed; the line opens what it names; its own line does)
        "abbrev via : N\nvia = s a\n\nabbrev pub x : N\nx = via\n",
        "abbrev via : N\nvia = s p\n\nunfoldable pub x : N\nunfolding p\nx = via\n",
        "r : N\nunfolding p\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
        // (a `pub` abstract definition that is not unfolded there shows nothing)
        "pub r : N\nr = s p\n\nabbrev pub x : N\nx = r\n",
    ] {
        let c = checked(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// The verdict does not turn on the order in which an `abbrev` is met beneath different `unfold … in`s. What a line opens for other modules counts.
#[test]
fn what_a_line_opens_counts_and_the_order_of_names_does_not() {
    const TWO: &str = "r : N\nr = z\n\nabbrev g : N\ng = p\n\nabbrev u : N\nu = unfold p in g\n\nabbrev v : N\nv = unfold r in g\n\n\
                       pub o : N\no = p\n\nabbrev h : N\nh = o\n\nabbrev w : N\nw = unfold o in h\n\n\
                       pub data T : N → N → Type 0 where\n\n";
    for (ty, admitted) in [
        ("T h h", true),
        ("T u u", false),
        ("T u g", false),
        ("T g u", false),
        ("T u v", false),
        ("T v u", false),
        ("T w h", false),
        ("T h w", false),
    ] {
        let c = checked(&format!("{TWO}pub x : {ty} → N\nx _ = z\n"));
        assert_eq!(said(&c, "x").0, admitted, "{ty}");
        let signature = c.decls.last().expect("x").signature;
        assert_eq!(signature == crate::report::Signature::Admitted, admitted);
    }
    // (a shut `pub` definition is held where a line opens it for other modules)
    for (line, admitted) in [("o", false), ("o p", true)] {
        let c = checked(&format!(
            "{TWO}unfoldable pub y : N\nunfolding {line}\ny = z\n"
        ));
        assert_eq!(said(&c, "y").0, admitted, "{line}");
    }
}

/// The refusal names what each way out would ask for next, and behind that.
#[test]
fn what_the_ways_out_ask_for_next_is_told_at_once() {
    let text = "record In : Type 0 where\n  pub it : N\nrecord Out : Type 0 where\n  pub it : In\n\
        c : N\nc = z\nb : N\nb = s c\nof : Out → N\nof _ = b\nk : (Out → N) → N\nk _ = z\n";
    let body = checked(&format!(
        "{text}unfoldable pub x : N\nunfolding k\nx = k of\n"
    ));
    let next = "need it too: `Out`, `In`. If you unfold them, and then these in turn, you'll meet: `b`, `c`";
    assert!(
        said(&body, "x").1[0].ends_with(next),
        "{:?}",
        said(&body, "x")
    );
    let signature = checked(&format!("{text}pub y : Out → N\ny _ = z\n"));
    let said = said(&signature, "y").1;
    assert!(said[0].ends_with("these need it too: `In`"), "{said:?}");
}

/// Other modules see the signature of every `pub` declaration, and it is read with nothing unfolded. So it names nothing private but an `abbrev` with no line.
#[test]
fn a_pub_signature_names_nothing_private_that_stays_shut() {
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, name, words) in [
        (
            "pub x : Vc p\nx = vc _\n",
            "x",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
        // (a name on the line is not unfolded in the signature)
        (
            "unfoldable pub x : Vc p\nunfolding p\nx = vc _\n",
            "x",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
        // (through a private `abbrev`)
        (
            "abbrev via : N\nvia = s p\n\npub x : Vc via\nx = vc _\n",
            "x",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev` (`p` stands in the body of `via`, which unfolds for them)"
            ),
        ),
        // (a data type's constructor; a record's `pub` field; a parameter of the `mod _` block around)
        (
            "pub data D : Type 0 where\n  d : Vc p → D\n",
            "D",
            format!(
                "`p` is private and stands in the signature of `D`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
        (
            "pub record R : Type 0 where\n  pub f : Vc p\n",
            "R",
            format!(
                "`p` is private and stands in the signature of `R`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
        (
            "mod _ (v : Vc p) where\n  pub x : N\n  x = z\n",
            "x",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
    ] {
        let c = checked(&format!("{VC}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, name), (false, vec![words]), "{rest}");
    }
    for (rest, name) in [
        ("pub x : Vc a\nx = vc _\n", "x"),
        ("pub x : Vc q\nx = vc _\n", "x"),
        ("x : Vc p\nx = vc _\n", "x"),
        ("pub record R : Type 0 where\n  f : Vc p\n", "R"),
        ("mod _ (v : Vc p) where\n  x : N\n  x = z\n", "x"),
    ] {
        let c = checked(&format!("{VC}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, name);
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// A private data type, record or constructor has no body, so no print can unfold it: it stands in no shown body and in no `pub` signature.
#[test]
fn what_has_no_body_is_never_allowed() {
    const S: &str = "data S : Type 0 where\n  c : S\n\n";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        (
            "abbrev pub x : Type 0\nx = S\n",
            format!(
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x`"
            ),
        ),
        (
            "pub x : S → N\nx _ = z\n",
            format!(
                "`S` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `S` `pub`"
            ),
        ),
    ] {
        let c = checked(&format!("{S}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    // (a constructor is told as its type; so is an operator that is one; the line is not offered for what has no body)
    const F: &str = "pub f : {A : Type 0} → A → N\nf _ = z\n\n";
    for (rest, words) in [
        (
            "abbrev pub x : N\nx = f c\n",
            format!(
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x`"
            ),
        ),
        (
            "abbrev s0 : S\ns0 = c\n\nabbrev pub x : N\nx = f s0\n",
            format!(
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x` (`S` stands in the body of `s0`, which unfolds for them)"
            ),
        ),
        (
            "unfoldable pub x : Type 0\nx = S\n",
            format!(
                "`S` is private and `x` is `unfoldable pub`, {MEET}: mark `S` `pub`, or take `unfoldable` off `x`"
            ),
        ),
        (
            "record R0 : Type 0 where\n  g0 : N\n\nabbrev pub x : Type 0\nx = R0\n",
            format!(
                "`R0` is private and `x` is `abbrev pub`, {MEET}: mark `R0` `pub`, or take `abbrev` off `x`"
            ),
        ),
    ] {
        let c = checked(&format!("{S}{F}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    // (in a block of types, a private one in a `pub` sibling's constructor)
    let c = checked(
        "mutual\n  pub data A : Type 0 where\n    ca : B → A\n\n  data B : Type 0 where\n    cb : B\n    cb2 : A → B\n",
    );
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        said(&c, "A"),
        (
            false,
            vec![format!(
                "`B` is private and stands in the signature of `A`, which is `pub`, {MEET}: mark `B` `pub`"
            )]
        )
    );
    // (the projection function of a private field)
    let c = checked("pub record R : Type 0 where\n  f : N\n\nabbrev pub x : R → N\nx r = R.f r\n");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let (admitted, errors) = said(&c, "x");
    assert!(
        !admitted
            && errors.len() == 1
            && errors[0].contains(" is private and `x` is `abbrev pub`, "),
        "{errors:#?}"
    );
    // (a definition that antt derives for a private data type is told as the type: by its bare name, and inside the type's block by the module's whole path)
    const F1: &str = "pub f1 : {A : Type 1} → A → N\nf1 _ = z\n\n";
    for rest in [
        "data T : Type 0 where\n  t : T\n\nabbrev pub x : N\nx = f1 (T.NoConfusion {0})\n",
        "mod _ (B : Type 0) where\n  data T : Type 0 where\n    t : T\n\n  abbrev pub x : N\n  x = f1 (scratch.App.T.NoConfusion {0} B)\n",
    ] {
        let c = checked(&format!("{F1}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let words = format!(
            "`T` is private and `x` is `abbrev pub`, {MEET}: mark `T` `pub`, or take `abbrev` off `x`"
        );
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    for rest in [
        "abbrev x : Type 0\nx = S\n",
        "x : S → N\nx _ = z\n",
        "pub x : N\nx = go c\n  where\n    go : S → N\n    go _ = z\n",
    ] {
        let c = checked(&format!("{S}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// A private `axiom` has a type and no body, so it is refused as a private data type is. Naming it on the `unfolding` line does not help, since nothing
/// unfolds it, and the refusal offers neither the line nor `abbrev`. A `pub` axiom's own signature is held to the rule as a definition's is.
#[test]
fn a_private_axiom_is_never_allowed() {
    const AX: &str = "axiom ax : N\n\n";
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        (
            "abbrev pub x : N\nx = s ax\n",
            format!(
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x`"
            ),
        ),
        (
            "unfoldable pub x : N\nx = s ax\n",
            format!(
                "`ax` is private and `x` is `unfoldable pub`, {MEET}: mark `ax` `pub`, or take `unfoldable` off `x`"
            ),
        ),
        // (named on the `unfolding` line, or in an `unfold … in`, which does not help)
        (
            "unfoldable pub x : N\nunfolding ax\nx = s ax\n",
            format!(
                "`ax` is private and `x` is `unfoldable pub`, {MEET}: mark `ax` `pub`, or take `unfoldable` off `x`"
            ),
        ),
        (
            "abbrev pub x : N\nx = unfold ax in s ax\n",
            format!(
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x`"
            ),
        ),
        // (behind a private `abbrev`, which a print unfolds)
        (
            "abbrev via : N\nvia = s ax\n\nabbrev pub x : N\nx = via\n",
            format!(
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x` (`ax` stands in the body of `via`, which unfolds for them)"
            ),
        ),
        // (listed with a definition that has a body: only what helps both is offered)
        (
            "pub g : N → N → N\ng _ n = n\n\nunfoldable pub x : N\nx = g p ax\n",
            "`p` and `ax` are private and `x` is `unfoldable pub`, so other modules would meet names that they cannot write: mark each `pub`, or take `unfoldable` off `x`".to_string(),
        ),
        // (in a `pub` signature: a definition's, and an axiom's)
        (
            "pub x : Vc ax\nx = vc ax\n",
            format!(
                "`ax` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `ax` `pub`"
            ),
        ),
        (
            "axiom pub x : Vc ax\n",
            format!(
                "`ax` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `ax` `pub`"
            ),
        ),
        (
            "axiom pub x : Vc p\n",
            format!(
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
            ),
        ),
    ] {
        let c = checked(&format!("{AX}{VC}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    // What is accepted. A `pub` axiom anywhere. A private one in a body that stays shut, in a private definition, and in a private axiom's signature. A private `abbrev` with
    // no line in a `pub` axiom's signature. And an axiom that is only named on a line or in an `unfold … in`, where it seals nothing: the `abbrev` still unfolds everywhere.
    for (rest, status) in [
        (
            "axiom pub px : N\n\nabbrev pub x : N\nx = s px\n",
            Status::Admitted,
        ),
        ("pub x : N\nx = s ax\n", Status::Admitted),
        ("abbrev x : N\nx = s ax\n", Status::Admitted),
        ("axiom x : Vc ax\n", Status::Axiom),
        ("axiom pub x : Vc a\n", Status::Axiom),
        ("abbrev pub x : N\nx = unfold ax in z\n", Status::Admitted),
        (
            "abbrev via : N\nunfolding ax\nvia = z\n\nabbrev pub x : N\nx = s via\n",
            Status::Admitted,
        ),
    ] {
        let c = checked(&format!("{AX}{VC}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let d = c.decls.iter().find(|d| d.name == "x").expect("declared");
        assert!(
            d.errors.is_empty() && d.status == status,
            "{rest}: {:?} {:#?}",
            d.status,
            d.errors
        );
    }
}

/// An `abbrev` with an `unfolding` line of its own counts as unfolded only where that line's names unfold.
#[test]
fn an_abbrev_with_a_line_unfolds_only_where_its_line_does() {
    const B: &str = "abbrev b : N\nunfolding q\nb = q\n\n";
    let c = checked(&format!("{B}abbrev pub x : N\nx = s b\n"));
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert_eq!(
        said(&c, "x"),
        (
            false,
            vec!["`b` is private and `x` is `abbrev pub`, so other modules would meet a name that they cannot write: mark `b` `pub`, or take `abbrev` off `x`".to_string()]
        )
    );
    for rest in [
        // (the line opens what its line names; the line names it)
        "unfoldable pub x : N\nunfolding q\nx = s b\n",
        "unfoldable pub x : N\nunfolding b\nx = s b\n",
    ] {
        let c = checked(&format!("{B}{rest}"));
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// An `unfold g in e` in a shown body needs `g` on the definition's own line: antt makes a constant of the form, which is shut wherever `g` is.
#[test]
fn an_unfold_in_a_shown_body_needs_its_names_on_the_line() {
    const STUCK: &str = "so other modules would meet a stuck constant that they cannot write";
    for (rest, words) in [
        (
            "unfoldable pub x : N\nx = unfold p in s p\n".to_string(),
            format!(
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
            ),
        ),
        // (a `pub` definition too: the constant is shut wherever that is)
        (
            "abbrev pub x : N\nx = unfold q in s q\n".to_string(),
            format!(
                "an `unfold … in` opens `q` and `x` is `abbrev pub`, {STUCK}: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `q` on `x`'s `unfolding` line, and `x` unfolds only where that does; or take `abbrev` off `x`"
            ),
        ),
        // (in a function of the `where` block; in the body of a private `abbrev` that the body names)
        (
            "unfoldable pub x : N\nx = go\n  where\n    go : N\n    go = unfold p in p\n"
                .to_string(),
            format!(
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
            ),
        ),
        (
            "abbrev via : N\nvia = unfold p in p\n\nunfoldable pub x : N\nx = via\n".to_string(),
            format!(
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line (the one for `p` stands in the body of `via`, which unfolds for them)"
            ),
        ),
        // (in a clause that is read twice)
        (
            "unfoldable pub g : N\ng = z\n\nabbrev pub Row : N → Type 0\nRow z = Unit {0}\nRow (s n) = N × Row n\n\n\
             abbrev pub x : (n : N) → Row n → Row n\nx z _ = tt\nx (s n) v = (unfold g in v.0, x _ v.1)\n"
                .to_string(),
            format!(
                "an `unfold … in` opens `g` and `x` is `abbrev pub`, {STUCK}: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `g` on `x`'s `unfolding` line, and `x` unfolds only where that does; or take `abbrev` off `x`"
            ),
        ),
        (
            format!("{BLOCK}unfoldable pub x : N\nx = unfold m1 in m2 z\n"),
            format!(
                "an `unfold … in` opens `m1` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
            ),
        ),
    ] {
        let c = checked(&rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
    }
    for rest in [
        // (the line names it; it is an `abbrev`, which unfolds anyway; nobody else sees the body)
        "unfoldable pub x : N\nunfolding p\nx = unfold p in s p\n",
        "abbrev pub x : N\nx = unfold a in s a\n",
        "pub x : N\nx = unfold p in s p\n",
        "pub y : N\ny = unfold q in s q\n\nabbrev pub x : N\nx = s y\n",
    ] {
        let c = checked(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// In a `mutual` block the marks and the line stand on the block, and `pub` on each member. The words say so. What follows a refused block is checked.
#[test]
fn a_block_of_functions_is_held_to_it_member_by_member() {
    let block = |marks: &str, line: &str, first: &str, second: &str, names: &str| {
        format!(
            "{marks}mutual\n{line}  {first}f : N → N\n  f z = {names}\n  f (s n) = g n\n\n  {second}g : N → N\n  g z = z\n  g (s n) = f n\n\npub after : N\nafter = z\n"
        )
    };
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (text, refusal) in [
        (
            block("unfoldable ", "", "pub ", "", "p"),
            Some(format!(
                "`p` is private and `f` is `pub` in an `unfoldable` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, name it on the block's `unfolding` line, or take `unfoldable` off the block"
            )),
        ),
        (
            block("abbrev ", "", "pub ", "", "p"),
            Some(format!(
                "`p` is private and `f` is `pub` in an `abbrev` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off the block"
            )),
        ),
        // (the block's line names it; it is an `abbrev`)
        (
            block("unfoldable ", "  unfolding p\n\n", "pub ", "", "p"),
            None,
        ),
        (block("abbrev ", "", "pub ", "", "a"), None),
        // (The member that names it is private. The block unfolds as a whole, so whoever unfolds the `pub` member sees that body too.)
        (
            block("unfoldable ", "", "", "pub ", "p"),
            Some(format!(
                "`p` is private and `g` is `pub` in an `unfoldable` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, name it on the block's `unfolding` line, or take `unfoldable` off the block"
            )),
        ),
        (
            block("unfoldable ", "  unfolding p\n\n", "", "pub ", "p"),
            None,
        ),
        // (no member is `pub`; the block is abstract)
        (block("unfoldable ", "", "", "", "p"), None),
        (block("", "", "pub ", "pub ", "p"), None),
    ] {
        let c = checked(&text);
        assert!(c.stopped.is_none(), "{text}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "f");
        match refusal {
            Some(words) => assert_eq!((admitted, errors), (false, vec![words]), "{text}"),
            None => assert!(admitted, "{text}: {errors:#?}"),
        }
        assert!(said(&c, "after").0, "{text}");
    }
}

/// A module sees the private names of the modules above it. Its shown definitions are held to the rule for those too, by what the module's table says.
#[test]
fn a_private_definition_of_a_module_above_counts() {
    const M: &str = "pub mod C\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\np : N\np = z\n\nabbrev a : N\na = z\n\npub q : N\nq = z\n\n\
        r : N\nunfolding p\nr = p\n\n\
        mutual\n  m1 : N → N\n  m1 z = z\n  m1 (s n) = m2 n\n\n  m2 : N → N\n  m2 z = z\n  m2 (s n) = m1 n\n";
    let check = |rest: &str| {
        let text = format!("from scratch.M use N, z, s, p, a, q, r, m1, m2\n\n{rest}");
        antt_terms::with_large_stack(move |stack| {
            let files = [
                ("scratch.M".to_string(), M.to_string()),
                ("scratch.M.C".to_string(), text.clone()),
            ];
            let mut resolve = MemoryModules(files.into_iter().collect());
            check_with(&text, "scratch.M.C", &mut resolve, CheckOptions::on(stack))
        })
    };
    const MEET: &str = "so other modules would meet a name that they cannot write";
    for (rest, words) in [
        (
            "abbrev pub x : N\nx = s p\n",
            format!(
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub`, or take `abbrev` off `x`"
            ),
        ),
        // (Of a definition of another file only its own name counts. What its line or its block unfolds with it is not known here, so these two are refused though the
        // kernel would unfold the name there. The refusal offers the line, and that way out works.)
        (
            "unfoldable pub x : N\nunfolding r\nx = s p\n",
            format!(
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"
            ),
        ),
        (
            "unfoldable pub x : N\nunfolding m1\nx = m2 z\n",
            format!(
                "`m2` is private and `x` is `unfoldable pub`, {MEET}: mark `m2` `pub`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"
            ),
        ),
    ] {
        let c = check(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        // (as data: the item has the whole name that the module above gives it, and is offered no `abbrev`)
        let x = c.decls.iter().find(|d| d.name == "x").expect("declared");
        let Some(crate::matter::Matter::Scope(finding)) = x.errors[0].message.matter() else {
            panic!("no matter: {}", x.errors[0].words())
        };
        let crate::matter::scope::Finding::PrivateInAShownBody {
            private,
            may_be_abbreviations,
            ..
        } = &**finding
        else {
            panic!("{finding:?}")
        };
        let [one] = &private[..] else {
            panic!("{private:?}")
        };
        let whole = format!("scratch.M.{}", one.item.spelled());
        assert_eq!(
            (one.item.whole(), one.item.module(), *may_be_abbreviations),
            (Some(&*whole), Some("scratch.M"), false),
            "{rest}"
        );
    }
    for rest in [
        "abbrev pub x : N\nx = s a\n",
        "abbrev pub x : N\nx = s q\n",
        "unfoldable pub x : N\nunfolding p\nx = s p\n",
        "unfoldable pub x : N\nunfolding r p\nx = s p\n",
        "unfoldable pub x : N\nunfolding m1 m2\nx = m2 z\n",
        "pub x : N\nx = s p\n",
    ] {
        let c = check(rest);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        let (admitted, errors) = said(&c, "x");
        assert!(admitted, "{rest}: {errors:#?}");
    }
}

/// Where a private name does come before a module that cannot write it, the print marks it, and does not write it bare. (The road that this text takes is a fault, and
/// not the rule: a module below names its parent's abstract definition on a line, and the scope checker does not have that definition's body: it is "not
/// in it". When that is cured this text is refused, and the test wants another road or goes.)
#[test]
fn a_private_name_that_reaches_another_module_is_printed_with_its_mark() {
    const M: &str = "pub mod C\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n\
        p : N\np = z\n\npub r : N\nr = s p\n";
    const C: &str = "from scratch.M use N, r\n\nunfoldable pub x : N\nunfolding r\nx = r\n";
    const APP: &str =
        "from scratch.M use N, Vc\nfrom scratch.M.C use x\n\nt : Vc x\nunfolding x\nt = ?\n";
    let c = antt_terms::with_large_stack(move |stack| {
        let files =
            [("scratch.M", M), ("scratch.M.C", C)].map(|(n, t)| (n.to_string(), t.to_string()));
        let mut resolve = MemoryModules(files.into_iter().collect());
        check_with(APP, "scratch.App", &mut resolve, CheckOptions::on(stack))
    });
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
    let goal = format!("{:?}", t.goals);
    assert!(goal.contains("‹private scratch.M.p›"), "{goal}");
}

/// The value that an `open` line defines counts by what it names.
#[test]
fn an_opened_value_shows_what_it_names() {
    let above = "pub record R : Type 0 where\n  pub x : N\n\nabbrev pub mk : N → R\nmk n = record { x = n }\n\n";
    for (value, user, shows) in [
        ("p", "pub u : Id N x x\nu = refl\n", true),
        ("p", "abbrev pub u : N\nu = x\n", true),
        ("p", "pub u : N\nu = x\n", false),
        ("p", "u : Id N x x\nu = refl\n", false),
        ("q", "pub u : Id N x x\nu = refl\n", false),
        ("a", "abbrev pub u : N\nu = x\n", false),
    ] {
        let c = checked(&format!("{above}open mk {value} use x\n\n{user}"));
        let (admitted, words) = said(&c, "u");
        let told = words.iter().any(|it| it.contains("`p` is private"));
        assert_eq!((admitted, told), (!shows, shows), "{user}{words:?}");
    }
}
