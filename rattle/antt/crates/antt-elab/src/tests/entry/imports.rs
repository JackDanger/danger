// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record packs and an entry's import lines. The lines are in no group's key. So a pack
//! serves an entry opened with other lines than its maker's, as far as its records' reads hold.
//! Every run from packs here ends as a run from nothing does, with `allow_holes` off and on.

use super::*;

/// One unit: its first module's name, its text, and where its other modules begin ([`in_modules`]).
type Unit<'a> = (
    &'static str,
    &'a str,
    &'static [(&'static str, &'static str)],
);

/// A library in memory: each module's name and text.
type Library<'a> = &'a [(&'a str, &'a str)];

/// Run `unit` over `library` from the packs `earlier`. With `lines` left out they are read off the text.
fn run(
    library: Library<'_>,
    lines: Option<&[&str]>,
    (first, text, at): Unit<'_>,
    earlier: &[&[u8]],
    allow_holes: bool,
) -> Finished {
    let mut modules = MemoryModules(
        (library.iter())
            .map(|(name, text)| (name.to_string(), text.to_string()))
            .collect(),
    );
    let lines: Option<Vec<ImportLine>> = lines.map(|lines| {
        (lines.iter())
            .map(|m| ImportLine {
                module: m.to_string(),
                at: Span::at(0),
            })
            .collect()
    });
    let fin = in_modules(at, || {
        driven(
            first,
            text,
            lines.as_deref(),
            &mut modules,
            None,
            None,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            },
            Some(Records { earlier }),
        )
    })
    .expect("the text lexes, lays out, parses and scopes as a whole")
    .0;
    assert!(fin.imported.iter().all(|m| m.stopped.is_none()));
    fin
}

/// Everything that a run reports of each declaration, but for whether it was installed and how long
/// it took by the clock.
fn whole_reports(fin: &Finished) -> Vec<String> {
    (fin.report.decls.iter())
        .map(|d| {
            let d = crate::session::DeclReport {
                reused: false,
                record: crate::session::RecordUse::NotAsked,
                counters: crate::session::DeclCounters {
                    elab_micros: 0,
                    kernel_micros: 0,
                    ..d.counters
                },
                ..d.clone()
            };
            format!("{d:?}")
        })
        .collect()
}

/// One side of a comparison: the library, the lines (or those of the text) and the unit.
type Side<'a> = (Library<'a>, Option<&'a [&'a str]>, Unit<'a>);

/// What `reader`'s run installs from the packs of `maker`'s run. Asserts that it ends as a run from
/// nothing does: the same reports, kernel items, exports and packs, with no record dropped. All of it
/// twice: the first answer is for `allow_holes` off, the second for on.
fn installed_soundly(maker: Side<'_>, reader: Side<'_>) -> [Vec<String>; 2] {
    [false, true].map(|how| {
        let handed = packs(&run(maker.0, maker.1, maker.2, &[], how));
        let warm = run(reader.0, reader.1, reader.2, &slices(&handed), how);
        let scratch = run(reader.0, reader.1, reader.2, &[], how);
        assert_eq!(whole_reports(&warm), whole_reports(&scratch), "{how:?}");
        assert_eq!(kernel_items(&warm), kernel_items(&scratch), "{how:?}");
        assert_eq!(exported(&warm), exported(&scratch), "{how:?}");
        assert!(packs(&warm) == packs(&scratch), "{how:?}: other bytes");
        assert!(warm.records.iter().all(|r| r.dropped == 0), "{how:?}");
        reused(&warm)
            .into_iter()
            .map(str::to_string)
            .collect::<Vec<_>>()
    })
}

/// Two modules that nothing here reads.
const FAR: Library<'static> = &[
    ("Far", "abbrev thing : Type 1\nthing = Type 0\n"),
    ("Farther", "abbrev other : Type 1\nother = Type 0\n"),
];

const STD: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev two : ℕ
two = add (suc zero) (suc zero)
";

/// `STD` as module `Std`, and a module `App` that reads it.
fn app() -> String {
    format!("{STD}\nabbrev four : ℕ\nfour = add two two\n")
}

/// The same answer with `allow_holes` off and on.
fn strings(x: &[&str]) -> [Vec<String>; 2] {
    and_under_holes(x, &[])
}

/// A library is built apart, by an entry with no import line. A unit that holds the library's module
/// and imports something besides installs the library's records. It is so the other way round, and
/// where one entry's lines are the beginning of the other's, and for two lists with one common module, or with
/// none. A line of whose module the unit reads nothing leaves no mark in the packs.
#[test]
fn a_pack_serves_an_entry_opened_with_more_lines_or_fewer() {
    let app = app();
    let library: Unit<'_> = ("Std", STD, &[]);
    let unit: Unit<'_> = ("Std", &app, &[("four", "App")]);
    let under = |lines: &'static [&'static str], unit| (FAR, Some(lines), unit);
    for lines in [&[][..], &["Far"]] as [&'static [&'static str]; 2] {
        assert_eq!(
            installed_soundly(under(&[], library), under(lines, unit)),
            strings(&["ℕ", "add", "two"])
        );
    }
    let all = strings(&["ℕ", "add", "two", "four"]);
    for (made, read) in [
        (&["Far"][..], &[][..]),
        (&["Far"], &["Far"]),
        (&["Far"], &["Far", "Farther"]),
        (&["Far", "Farther"], &["Far"]),
        (&["Far"], &["Farther"]),
        (&["Far"], &["Farther", "Far"]),
    ] as [(&'static [&'static str], &'static [&'static str]); 6]
    {
        assert_eq!(
            installed_soundly(under(made, unit), under(read, unit)),
            all,
            "{made:?} {read:?}"
        );
    }
    let how = false;
    assert_eq!(
        packs(&run(FAR, Some(&[]), unit, &[], how)),
        packs(&run(FAR, Some(&["Far"]), unit, &[], how))
    );
}

/// Two import lines that change places cost no record: conversion takes the imported modules' definitions by the modules'
/// numbers, which no order of lines moves.
#[test]
fn two_import_lines_that_change_places_cost_no_record() {
    let app = app();
    let unit: Unit<'_> = ("Std", &app, &[("four", "App")]);
    let as_they_were = installed_soundly(
        (FAR, Some(&["Far", "Farther"]), unit),
        (FAR, Some(&["Far", "Farther"]), unit),
    );
    assert!(!as_they_were.is_empty());
    assert_eq!(
        installed_soundly(
            (FAR, Some(&["Far", "Farther"]), unit),
            (FAR, Some(&["Farther", "Far"]), unit)
        ),
        as_they_were
    );
}

const N: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const A: &str = "from N use ℕ\n\nabbrev pub a : ℕ → ℕ\na n = n\n";
const B: &str = "from N use ℕ\n\nabbrev pub b : ℕ → ℕ\nb n = n\n";
/// Which of `a` and `b` conversion unfolds first decides how many steps `uses` takes to solve `m`
/// (`two_earlier_modules_that_change_places_cost_what_compared_their_definitions` in `entry.rs` says why). For two definitions of
/// two modules that goes by the modules' numbers and not by the order of admission.
const USES: &str = "abbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n";

/// The order of two import lines does not decide what a group elaborates to, and a record made under the other order is
/// installed.
#[test]
fn a_record_serves_when_the_import_lines_have_changed_places() {
    let library: Library<'_> = &[("N", N), ("A", A), ("B", B)];
    let head = "from N use ℕ, zero\n";
    let a_first = format!("{head}from A use a\nfrom B use b\n\n{USES}");
    let b_first = format!("{head}from B use b\nfrom A use a\n\n{USES}");
    let (a_first, b_first): (Unit<'_>, Unit<'_>) =
        (("Uses", &a_first, &[]), ("Uses", &b_first, &[]));
    assert_eq!(
        installed_soundly((library, None, a_first), (library, None, b_first)),
        strings(&["pick", "uses"])
    );
    // (the two orders cost `uses` the same steps)
    let how = false;
    assert_eq!(
        steps_of_uses(&run(library, None, a_first, &[], how)),
        steps_of_uses(&run(library, None, b_first, &[], how))
    );
}

/// The same where the entry's own lines stay and an IMPORT's lines change places.
#[test]
fn a_record_serves_when_an_imports_own_lines_have_changed_places() {
    let c_a_first = "from A use a\nfrom B use b\n\nabbrev pub c : Type 1\nc = Type 0\n";
    let c_b_first = "from B use b\nfrom A use a\n\nabbrev pub c : Type 1\nc = Type 0\n";
    let before: Library<'_> = &[("N", N), ("A", A), ("B", B), ("C", c_a_first)];
    let after: Library<'_> = &[("N", N), ("A", A), ("B", B), ("C", c_b_first)];
    let text = format!("from C use c\nfrom N use ℕ, zero\nfrom A use a\nfrom B use b\n\n{USES}");
    let unit: Unit<'_> = ("Uses", &text, &[]);
    assert_eq!(
        installed_soundly((before, None, unit), (after, None, unit)),
        strings(&["pick", "uses"])
    );
    let how = false;
    assert_eq!(
        steps_of_uses(&run(before, None, unit, &[], how)),
        steps_of_uses(&run(after, None, unit, &[], how))
    );
}

/// An import added beneath one of the two modules raises it over the other: the order of `a` and `b` turns round with no line
/// of the entry, of `A` or of `B` touched. The record of `uses`, which compared the two, has the order of their numbers as
/// a read: it is found, and says why it is not used. The record of `pick`, which compared nothing, is installed. (Each `use` line here is
/// used: one that nothing uses counts for no module's number.)
#[test]
fn a_record_is_declined_when_an_import_beneath_turns_two_modules_round() {
    const LOW: &str = "from N use ℕ, zero\n\nabbrev pub low : ℕ\nlow = zero\n";
    const MID: &str = "from N use ℕ\nfrom Low use low\n\nabbrev pub mid : ℕ\nmid = low\n";
    const UNDER_A: &str = "from N use ℕ, zero\n\nabbrev pub under : ℕ\nunder = zero\n";
    const UNDER_A_HIGH: &str = "from N use ℕ, zero\nfrom Mid use mid\n\nabbrev pub under : ℕ\nunder = zero\n\nabbrev leans : ℕ\nleans = mid\n";
    const A_OVER: &str = "from N use ℕ\nfrom Under use under\n\nabbrev pub a : ℕ → ℕ\na n = n\n\nabbrev leans : ℕ\nleans = under\n";
    const B_OVER: &str = "from N use ℕ\nfrom Low use low\nfrom Mid use mid\n\nabbrev pub b : ℕ → ℕ\nb n = n\n\nabbrev leans : ℕ\nleans = let it = low in mid\n";
    let with = |under| {
        [
            ("N", N),
            ("Low", LOW),
            ("Mid", MID),
            ("Under", under),
            ("A", A_OVER),
            ("B", B_OVER),
        ]
    };
    let (before, after) = (with(UNDER_A), with(UNDER_A_HIGH));
    let text = format!("from N use ℕ, zero\nfrom A use a\nfrom B use b\n\n{USES}");
    let unit: Unit<'_> = ("Uses", &text, &[]);
    assert_eq!(
        installed_soundly((&before, None, unit), (&after, None, unit)),
        strings(&["pick"])
    );
    assert_eq!(
        installed_soundly((&before, None, unit), (&before, None, unit)),
        strings(&["pick", "uses"])
    );
    // (the example is one: the two graphs do cost `uses` other steps)
    let how = false;
    assert_ne!(
        steps_of_uses(&run(&before, None, unit, &[], how)),
        steps_of_uses(&run(&after, None, unit, &[], how))
    );
    let handed = packs(&run(&before, None, unit, &[], how));
    let warm = run(&after, None, unit, &slices(&handed), how);
    let of_uses = (warm.report.decls.iter().find(|d| d.name == "uses")).expect("uses");
    assert_eq!(
        of_uses.record.word(),
        "stale-standing",
        "{:?}",
        of_uses.record
    );
}

/// A unit of three modules with a constructor, an operator with a fixity, a record's fields by
/// spelling, a named implicit, the prelude's `refl`, and a hole whose goal shows two binders and a
/// constructor.
const MIXED: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

record Pair : Type 0 where
  fst : ℕ
  snd : ℕ

abbrev swap : Pair → Pair
swap p = record { fst = p.snd; snd = p.fst }

abbrev const : {A : Type 0} {B : Type 0} → A → B → A
const x y = x

abbrev named : ℕ
named = const {B = Pair} zero (record { fst = zero; snd = zero })

abbrev three : Id ℕ (suc zero + suc zero + suc zero) (suc (suc (suc zero)))
three = refl

abbrev goal : (Clash : ℕ) (thing : ℕ) → Id ℕ (suc Clash) (suc thing)
goal Clash thing = ?

abbrev after : (n : ℕ) → Id ℕ (suc n) (suc n)
after n = goal n n
";
const MIXED_AT: &[(&str, &str)] = &[("Pair", "Records"), ("three", "Facts")];

/// A module that declares again, otherwise, the names that `MIXED`'s groups mention: other constructors
/// under the same names, the operator with another fixity and meaning, a record with the same fields,
/// the same named implicits, a `refl` of its own, and two constructors spelled like clause variables.
/// Its name is a binder's in `goal`.
const CLASH: &str = "pub data ℕ : Type 0 where
  suc : ℕ
  zero : ℕ → ℕ

infixr 2 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
m + n = m

pub record Pair : Type 0 where
  snd : ℕ
  fst : ℕ → ℕ

abbrev pub const : {B : Type 0} {A : Type 0} → A → B → B
const x y = y

abbrev pub refl : ℕ
refl = suc

abbrev thing : ℕ
thing = suc

abbrev goal : ℕ
goal = suc

pub data Letters : Type 0 where
  n : Letters
  p : Letters
";

const SEVEN: [&str; 7] = ["ℕ", "◌+◌", "Pair", "swap", "const", "named", "three"];

/// `off` for `allow_holes` off, and with `more` after it for on.
fn and_under_holes(off: &[&str], more: &[&str]) -> [Vec<String>; 2] {
    let strings = |x: &[&str]| x.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    [strings(off), strings(&[off, more].concat())]
}

/// An import that is only LOADED, and declares again the names that the unit's groups mention, changes
/// nothing that they elaborate to, nor what they show: `goal`'s binder `Clash` keeps its name beside a module of that name.
#[test]
fn an_import_that_declares_the_units_names_again_is_not_mistaken_for_them() {
    let above = format!("pub mod Deeper\n{CLASH}");
    let library: Library<'_> = &[("Clash", &above), ("Clash.Deeper", CLASH), FAR[0]];
    let unit: Unit<'_> = ("Mixed", MIXED, MIXED_AT);
    let under = |lines: &'static [&'static str]| (library, Some(lines), unit);
    for lines in [&[][..], &["Far"]] as [&'static [&'static str]; 2] {
        assert_eq!(
            installed_soundly(under(&[]), under(lines)),
            and_under_holes(&SEVEN, &["goal", "after"])
        );
    }
    for lines in [
        &["Clash"][..],
        &["Clash.Deeper"],
        &["Clash", "Clash.Deeper"],
    ] as [&'static [&'static str]; 3]
    {
        let all = and_under_holes(&SEVEN, &["goal", "after"]);
        assert_eq!(
            installed_soundly(under(&[]), under(lines)),
            all,
            "{lines:?}"
        );
        assert_eq!(
            installed_soundly(under(lines), under(&[])),
            all,
            "{lines:?}"
        );
    }
}

/// The same import brought INTO SCOPE, one name at a time. A name that the unit leaves to others means
/// the import's now: the prelude's `refl` is hidden, and a clause's variable `n` or `p` is a constructor. Then
/// the scoped tree differs, so the key does, and the groups that write the name are elaborated, with those that
/// read them. Under a name that no group writes the import moves no key. A name that the unit declares itself cannot be brought in beside
/// it; through an entry, not even a constructor's.
#[test]
fn an_import_in_scope_moves_the_keys_of_the_groups_that_see_it() {
    let library: Library<'_> = &[("Clash", CLASH)];
    let plain: Unit<'_> = ("Mixed", MIXED, MIXED_AT);
    for (name, installed) in [
        ("suc as other", and_under_holes(&SEVEN, &["goal", "after"])),
        ("refl", and_under_holes(&SEVEN[..6], &["goal", "after"])),
        (
            "n",
            and_under_holes(&["ℕ", "Pair", "swap", "const", "named"], &["goal"]),
        ),
        (
            "p",
            and_under_holes(
                &["ℕ", "◌+◌", "Pair", "const", "named", "three"],
                &["goal", "after"],
            ),
        ),
    ] {
        let text = format!("from Clash use {name}\n\n{MIXED}");
        let seeing: Unit<'_> = ("Mixed", &text, MIXED_AT);
        let (plain, seeing) = ((library, Some(&[][..]), plain), (library, None, seeing));
        assert_eq!(installed_soundly(plain, seeing), installed, "{name}");
        assert_eq!(installed_soundly(seeing, plain), installed, "{name}");
    }
    for (name, declared_with) in [
        ("◌+◌", "◌+◌"),
        ("Pair", "Pair"),
        ("const", "const"),
        ("suc", "ℕ"),
    ] {
        let text = format!("from Clash use {name}\n\n{MIXED}");
        let fin = run(library, None, ("Mixed", &text, MIXED_AT), &[], false);
        let own = (fin.report.decls.iter().find(|d| d.name == declared_with)).expect("reported");
        assert_eq!(own.status, Status::Rejected, "{name}");
        let said = own.errors[0].message.finding();
        let twice = format!("`{name}` is already a name of this module (a `use` line brings it)");
        assert!(said.contains(&twice), "{said}");
    }
}

/// REJECTED, with records and without: a data type or a record whose kernel name is an imported
/// module's. A data type's derived definitions would take names that the module may hold (here
/// `M.Sub.Below`), and that a group's own names are free is no recorded read. Without the refusal a
/// record made with no line would go in part-way under the line and be dropped, and `x` and `f` would
/// be skipped, where a run from nothing admits them.
#[test]
fn a_type_named_as_an_imported_module_is_refused_from_records_as_from_nothing() {
    let data = "data Sub : Type 0 where\n  c : Sub\n  e : Sub → Sub\n\nabbrev x : Sub\nx = c\n\nabbrev f : Sub → Sub\nf s = s\n";
    let record = "record Sub : Type 2 where\n  c : Type 1\n\nabbrev x : Sub\nx = record { c = Type 0 }\n\nabbrev f : Sub → Sub\nf s = s\n";
    for (text, module) in [(data, "M.Sub"), (data, "M.Sub.Deeper"), (record, "M.Sub")] {
        let unit: Unit<'_> = ("M", text, &[]);
        let library: Library<'_> = &[(module, "abbrev Below : Type 1\nBelow = Type 0\n")];
        let lines: &[&str] = &[module];
        let (without, with) = ((library, Some(&[][..]), unit), (library, Some(lines), unit));
        assert_eq!(
            installed_soundly(without, without),
            strings(&["Sub", "x", "f"])
        );
        assert_eq!(installed_soundly(without, with), strings(&[]));
        assert_eq!(installed_soundly(with, without), strings(&[]));
        let fin = run(library, Some(lines), unit, &[], false);
        let fared: Vec<_> = (fin.report.decls.iter())
            .map(|d| (d.name.as_str(), d.status))
            .collect();
        assert_eq!(
            fared,
            [
                ("Sub", Status::Rejected),
                ("x", Status::Skipped),
                ("f", Status::Skipped)
            ]
        );
        let said = &fin.report.decls[0].errors[0].message.finding();
        assert!(
            said.contains("a module named `M.Sub`, or under it, was begun earlier or imported"),
            "{said}"
        );
    }
}

/// So too a type whose name stands in the marks of an escape, under the characters of an imported module's name, which has none.
#[test]
fn a_type_in_marks_named_as_an_imported_module_is_refused_as_a_plain_one_is() {
    let plain = "data Sub : Type 0 where\n  c : Sub\n\nabbrev x : Sub\nx = c\n";
    let in_marks = "data a_b : Type 0 where\n  c : a_b\n\nabbrev x : a_b\nx = c\n";
    for (text, name, module) in [(plain, "Sub", "M.Sub"), (in_marks, "a_b", "M.a_b")] {
        let unit: Unit<'_> = ("M", text, &[]);
        let library: Library<'_> = &[(module, "abbrev Below : Type 1\nBelow = Type 0\n")];
        let lines: &[&str] = &[module];
        let fin = run(library, Some(lines), unit, &[], false);
        let fared: Vec<_> = (fin.report.decls.iter())
            .map(|d| (d.name.as_str(), d.status))
            .collect();
        assert_eq!(
            fared,
            [(name, Status::Rejected), ("x", Status::Skipped)],
            "{module}"
        );
        let said = &fin.report.decls[0].errors[0].message.finding();
        assert!(
            said.contains("or under it, was begun earlier or imported"),
            "{said}"
        );
    }
}
