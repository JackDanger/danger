// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record packs of several units pooled and handed to another unit, where a unit is one entry of many
//! modules (`Entry::next_module`). In most tests the units' sets of modules differ. In every test but
//! the last a run from the pool ends as a run from nothing does. The last shows a known gap.

use super::*;

/// Reads `FILE_N`: `double` reads `add`'s type, `two` unfolds it.
const FILE_L: &str = "abbrev double : ℕ → ℕ
double n = add n n

abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))
two = refl
";

/// Reads `FILE_B`: `same` reads `not`'s type, `same-tt` unfolds it.
const FILE_K: &str = "abbrev same : 𝔹 → 𝔹
same b = not (not b)

abbrev same-tt : Id 𝔹 (same tt) tt
same-tt = refl
";

/// Reads `FILE_N`, `FILE_B`, `FILE_L` and `FILE_K`.
const TAIL: &str = "abbrev tail-k : 𝔹
tail-k = same (not tt)

abbrev tail-l : ℕ
tail-l = double (suc zero)
";

/// One unit: its first module's name, its text, and where its other modules begin ([`in_modules`]).
type Unit = (
    &'static str,
    String,
    &'static [(&'static str, &'static str)],
);

/// Modules `Nat`, `Bool`, `K` and a tail of its own.
fn unit_with_k() -> Unit {
    let text =
        format!("{FILE_N}\n{FILE_B}\n{FILE_K}\nabbrev tail-a : ℕ\ntail-a = add (suc zero) zero\n");
    (
        "Nat",
        text,
        &[("𝔹", "Bool"), ("same", "K"), ("tail-a", "TailA")],
    )
}

/// Modules `Nat`, `L` and a tail of its own.
fn unit_with_l() -> Unit {
    let text = format!("{FILE_N}\n{FILE_L}\nabbrev tail-b : ℕ\ntail-b = double zero\n");
    ("Nat", text, &[("double", "L"), ("tail-b", "TailB")])
}

/// Modules `Nat`, `Bool`, `L`, `K` and `Tail`: those of both units above but their tails, each pair in
/// the order that the unit which has both gives it.
fn unit_with_both() -> Unit {
    let text = format!("{FILE_N}\n{FILE_B}\n{FILE_L}\n{FILE_K}\n{TAIL}");
    let at = &[
        ("𝔹", "Bool"),
        ("double", "L"),
        ("same", "K"),
        ("tail-k", "Tail"),
    ];
    ("Nat", text, at)
}

/// `unit` with `from` in its text turned into `to`.
fn edited((first, text, at): Unit, from: &str, to: &str) -> Unit {
    let edited = text.replace(from, to);
    assert_ne!(edited, text);
    (first, edited, at)
}

/// `unit` with another second clause of `add`, under which `two` still holds.
fn with_add_edited(unit: Unit) -> Unit {
    edited(
        unit,
        "add (suc m) n = suc (add m n)",
        "add (suc m) n = add m (suc n)",
    )
}

/// Run `unit` from the packs `earlier`. Asserts that its modules were begun and that every declaration
/// is admitted.
fn run((first, text, at): &Unit, earlier: &[&[u8]]) -> Finished {
    let fin = in_modules(at, || recorded(first, text, earlier));
    let begun: Vec<&str> = fin.records.iter().map(|r| r.module.as_str()).collect();
    let asked: Vec<&str> = std::iter::once(*first)
        .chain(at.iter().map(|(_, m)| *m))
        .collect();
    assert_eq!(begun, asked);
    let admitted = |d: &crate::session::DeclReport| d.status == Status::Admitted;
    assert!(fin.report.decls.iter().all(admitted));
    fin
}

/// The packs of the `units`' runs from nothing, in that order.
fn pool(units: &[&Unit]) -> Vec<Vec<u8>> {
    units.iter().flat_map(|u| packs(&run(u, &[]))).collect()
}

/// What `unit`'s run from `pool` installed. Asserts that the run ends as a run from nothing does: the
/// same reports, kernel items, exports and packs, with no record dropped.
fn installed_soundly(unit: &Unit, pool: &[Vec<u8>]) -> Vec<String> {
    let (warm, scratch) = (run(unit, &slices(pool)), run(unit, &[]));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_eq!(kernel_items(&warm), kernel_items(&scratch));
    assert_eq!(exported(&warm), exported(&scratch));
    assert_eq!(packs(&warm), packs(&scratch));
    assert!(warm.records.iter().all(|r| r.dropped == 0));
    reused(&warm).into_iter().map(str::to_string).collect()
}

/// A unit installs from its own packs all that an edit has left as it was.
#[test]
fn a_unit_installs_from_its_own_packs_what_an_edit_left_alone() {
    let own = pool(&[&unit_with_both()]);
    let but = |gone: &[&str]| -> Vec<&str> {
        let all = "ℕ add 𝔹 not double two same same-tt tail-k tail-l".split(' ');
        all.filter(|name| !gone.contains(name)).collect()
    };
    assert_eq!(installed_soundly(&unit_with_both(), &own), but(&[]));
    let commented = edited(
        unit_with_both(),
        "abbrev double :",
        "-- a comment\nabbrev double :",
    );
    assert_eq!(installed_soundly(&commented, &own), but(&[]));
    // `add` is elaborated again in `Nat`, and `two`, which unfolds it, in `L`
    assert_eq!(
        installed_soundly(&with_add_edited(unit_with_both()), &own),
        but(&["add", "two"])
    );
    // `L`'s pack holds a record more than the text has groups, then one fewer
    let two = "abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))\ntwo = refl\n";
    let shorter = edited(unit_with_both(), two, "");
    assert_eq!(installed_soundly(&shorter, &own), but(&["two"]));
    assert_eq!(
        installed_soundly(&unit_with_both(), &pool(&[&shorter])),
        but(&["two"])
    );
    // other units' packs come first: the same bytes come twice
    let library_first = [pool(&[&unit_with_k(), &unit_with_l()]), own].concat();
    assert_eq!(
        installed_soundly(&unit_with_both(), &library_first),
        but(&[])
    );
}

/// A unit that joins the modules of two others installs each module from the unit that had it, in
/// whichever order the two units' packs are handed over, and elaborates only its own tail.
#[test]
fn a_unit_installs_each_module_from_the_pooled_unit_that_had_it() {
    let (k, l, both) = (unit_with_k(), unit_with_l(), unit_with_both());
    let all = ["ℕ", "add", "𝔹", "not", "double", "two", "same", "same-tt"];
    assert_eq!(installed_soundly(&both, &pool(&[&k, &l])), all);
    assert_eq!(installed_soundly(&both, &pool(&[&l, &k])), all);
    // (from one unit's packs alone: that unit's modules)
    assert_eq!(
        installed_soundly(&both, &pool(&[&k])),
        ["ℕ", "add", "𝔹", "not", "same", "same-tt"]
    );
    assert_eq!(
        installed_soundly(&both, &pool(&[&l])),
        ["ℕ", "add", "double", "two"]
    );
}

/// `K` was recorded after `Nat` and `Bool`, and compared no two of their definitions.
#[test]
fn two_modules_that_change_places_cost_nothing_that_did_not_compare_them() {
    let text = format!("{FILE_B}\n{FILE_N}\n{FILE_L}\n{FILE_K}\n{TAIL}");
    let at = &[
        ("ℕ", "Nat"),
        ("double", "L"),
        ("same", "K"),
        ("tail-k", "Tail"),
    ];
    let bool_first: Unit = ("Bool", text, at);
    let (k, l) = (unit_with_k(), unit_with_l());
    let kept = ["𝔹", "not", "ℕ", "add", "double", "two", "same", "same-tt"];
    assert_eq!(installed_soundly(&bool_first, &pool(&[&k, &l])), kept);
    assert_eq!(installed_soundly(&bool_first, &pool(&[&l, &k])), kept);
}

/// An edit in an earlier module costs the edited group and, in a later module, what unfolds it. What
/// reads only its type, and the modules that do not read it, are installed. `add`'s readers came from
/// one pooled unit, `not`'s from the other.
#[test]
fn an_edit_in_an_earlier_module_costs_what_unfolds_it_in_a_later_one() {
    let (k, l) = (unit_with_k(), unit_with_l());
    let add_edited = with_add_edited(unit_with_both());
    // (`not` as the identity, under which `same-tt` still holds)
    let not_edited = edited(
        unit_with_both(),
        "not tt = ff\nnot ff = tt",
        "not tt = tt\nnot ff = ff",
    );
    for pooled in [pool(&[&k, &l]), pool(&[&l, &k])] {
        assert_eq!(
            installed_soundly(&add_edited, &pooled),
            ["ℕ", "𝔹", "not", "double", "same", "same-tt"]
        );
        assert_eq!(
            installed_soundly(&not_edited, &pooled),
            ["ℕ", "add", "𝔹", "double", "two", "same"]
        );
    }
}

/// Two units recorded one module from two texts. A third unit finds the records of the text that it
/// has, whichever unit's packs come first, and a reader recorded over the other text is not
/// installed.
#[test]
fn of_two_pooled_packs_of_one_module_each_text_finds_its_own_records() {
    let (k, l_edited) = (unit_with_k(), with_add_edited(unit_with_l()));
    let (plain, edited) = (unit_with_both(), with_add_edited(unit_with_both()));
    for pooled in [pool(&[&k, &l_edited]), pool(&[&l_edited, &k])] {
        // `add` as edited, and `two` over it, are `l_edited`'s
        assert_eq!(
            installed_soundly(&edited, &pooled),
            ["ℕ", "add", "𝔹", "not", "double", "two", "same", "same-tt"]
        );
        // `add` as it was is `k`'s, and no unit recorded `two` over it
        assert_eq!(
            installed_soundly(&plain, &pooled),
            ["ℕ", "add", "𝔹", "not", "double", "same", "same-tt"]
        );
    }
}

/// Where two of the packs handed over hold a record under one key, only the first is kept and asked.
/// If it does not fit, the group is elaborated again, though the second would have fitted: the order
/// of the pool can cost reuse, and decides nothing else.
#[test]
fn of_two_pooled_records_under_one_key_only_the_first_is_asked() {
    // two units recorded `two` over two bodies of `add`: one key, other reads
    let (l, l_edited) = (unit_with_l(), with_add_edited(unit_with_l()));
    assert_eq!(
        installed_soundly(&l, &pool(&[&l, &l_edited])),
        ["ℕ", "add", "double", "two", "tail-b"]
    );
    assert_eq!(
        installed_soundly(&l, &pool(&[&l_edited, &l])),
        ["ℕ", "add", "double", "tail-b"]
    );
}

const N: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
const A: &str = "abbrev a : ℕ → ℕ\na n = n\n\n";
const B: &str = "abbrev b : ℕ → ℕ\nb n = n\n\n";
/// Which of `a` and `b` was admitted later decides how many steps `uses` takes to solve `m`
/// (`two_earlier_modules_that_change_places_cost_what_compared_their_definitions` in `entry.rs` says why).
const PICK: &str = "abbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\n";
const USES: &str = "abbrev uses : ℕ\nuses = pick refl\n";

/// Each pooled record is held to the order that it read in its OWN unit. Both units have module
/// `Uses`, after `A` and `B` in opposite orders. `pick` stands in both packs, so the first unit's is
/// asked; `uses` stands in the second unit's alone.
#[test]
fn a_pooled_record_is_held_to_the_order_of_its_own_units_modules() {
    let a_first: &'static [_] = &[("a", "A"), ("b", "B"), ("pick", "Uses")];
    let b_first: &'static [_] = &[("b", "B"), ("a", "A"), ("pick", "Uses")];
    let x: Unit = ("N", format!("{N}{A}{B}{PICK}"), a_first);
    let y: Unit = ("N", format!("{N}{B}{A}{PICK}{USES}"), b_first);
    let pooled = pool(&[&x, &y]);
    let in_xs_order: Unit = ("N", format!("{N}{A}{B}{PICK}{USES}"), a_first);
    assert_eq!(
        installed_soundly(&in_xs_order, &pooled),
        ["ℕ", "a", "b", "pick"]
    );
    assert_eq!(
        installed_soundly(&y, &pooled),
        ["ℕ", "b", "a", "pick", "uses"]
    );
}

/// `a` and `b` change places INSIDE an earlier module. The later module's `uses`, which compared the two, has their order as
/// a read: its record is not installed, and the run ends as one from nothing. `pick` compared nothing, and
/// its record is installed. (This was once a known gap.)
#[test]
fn a_swap_inside_an_earlier_module_is_seen_by_a_later_modules_records() {
    let unit = |text: String| -> Unit { ("AB", text, &[("pick", "Uses")]) };
    let first = unit(format!("{N}{A}{B}{PICK}{USES}"));
    let swapped = unit(format!("{N}{B}{A}{PICK}{USES}"));
    assert_eq!(
        installed_soundly(&swapped, &pool(&[&first])),
        ["ℕ", "b", "a", "pick"]
    );
    // (the example is one: the order shows in the steps)
    assert_ne!(
        steps_of_uses(&run(&first, &[])),
        steps_of_uses(&run(&swapped, &[]))
    );
}
