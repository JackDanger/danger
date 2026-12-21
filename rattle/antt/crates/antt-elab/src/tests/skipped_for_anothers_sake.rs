// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A declaration that fails only because something else was not admitted is skipped for that other's sake, whoever asked for the other thing: a
//! term, a tactic, the reading of a recursive call, the clause compiler (spec §5.7, "Skipped for another's sake"). So where a limit stopped
//! the other declaration the file's verdict is the limit's: antt could not tell.

use crate::elab::error::ElabErrorKind as EK;
use crate::report::PROBE_NOT_JUDGED_NOTE;
use crate::session::{Blame, CheckOptions, Checked, DeclReport, Status, Verdict, check_file_with};
use antt_text::digest::Hashed as _;

/// An identity type as a data family, Booleans, unary numbers, and `even big`, which takes the kernel some 50,000 steps to compute and the elaborator six times as many. The check of `slow`
/// computes it, and so does that of `after b refl`.
const PRE: &str = "data Id (A : Type 0) (a : A) : A → Type 0 where\n  refl : Id A a a\n\ndata Bool : Type 0 where\n  false true : Bool\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\nabbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\nabbrev even : ℕ → Bool\neven zero = true\neven (suc zero) = false\neven (suc (suc n)) = even n\n\nabbrev big : ℕ\nbig = mul 180 180\n\nafter : Bool → Id Bool (even big) true → Bool\nafter b p = b\n\nslow : ℕ\nslow = let p : Id Bool (even big) true = refl in zero\n\n";

/// Steps enough for everything here but `even big`.
const FEW: u64 = 10_000;

fn run(text: &str, steps: Option<u64>, allow_holes: bool) -> Checked {
    let text = text.to_string();
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let limits = steps.map_or(limits, |n| limits.with_max_steps(n));
        let opts = CheckOptions {
            allow_holes,
            ..CheckOptions::under(limits)
        };
        check_file_with(&text, opts)
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"))
}

/// `name` was skipped, for the sake of `other` alone.
fn skipped_for(c: &Checked, name: &str, other: &str) {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Skipped, "{name}: {:#?}", d.errors);
    assert_eq!(d.depends_on_unadmitted, [other], "{name}");
    assert_eq!(d.blame(), Blame::Others, "{name}");
}

/// The limit stopped `slow`, and nothing else in the file has a fault of its own.
fn could_not_tell(c: &Checked) {
    assert_eq!(decl(c, "slow").blame(), Blame::Run);
    assert_eq!(c.verdict(), Verdict::StepLimit);
}

/// `omega` asks what each entry of its list stands for, and elaborates none before it has found its kit. Of a name that was not admitted it is told
/// nothing. It said then that the list lacks the kit, which blamed the author. The name may be a definition's, a set's, or that of a constructor (`mk`) whose
/// data type was not admitted. (These lists are no kit at any limit, so each call is wrong, and the test holds which refusal is told: after a tactic's refusal antt does not
/// weigh what the tactic would have made of the name. A kit's own lemma that a limit stopped goes the same road, in a text that is right.)
#[test]
fn a_tactics_list_names_what_a_limit_stopped() {
    let text = format!(
        "{PRE}ruleset S = slow\n\nbySet : Id ℕ zero zero\nbySet = omega S\n\nbyName : Id ℕ zero zero\nbyName = omega slow\n\ndata Dear : Type 0 where\n  mk : (let p : Id Bool (even big) true = refl in ℕ) → Dear\n\nbyConstructor : Id ℕ zero zero\nbyConstructor = omega mk\n"
    );
    let cut = run(&text, Some(FEW), false);
    skipped_for(&cut, "S", "slow");
    skipped_for(&cut, "bySet", "S");
    skipped_for(&cut, "byName", "slow");
    assert_eq!(decl(&cut, "Dear").blame(), Blame::Run);
    skipped_for(&cut, "byConstructor", "Dear");
    could_not_tell(&cut);
    // (with steps enough the list is admitted, and it is no kit: the tactic's own refusal stands)
    let whole = run(&text, None, false);
    for name in ["bySet", "byName", "byConstructor"] {
        assert_eq!(decl(&whole, name).errors[0].kind, EK::TacticRefused);
    }
}

/// The argument of a recursive call is read at the type that the induction hypothesis gives it, and a refusal there leads to the next way of
/// reading the call. The last of them was told, as `NotStructural`.
#[test]
fn a_recursive_calls_argument_names_what_a_limit_stopped() {
    let text = format!(
        "{PRE}abbrev F : ℕ → Type 0\nF zero = ℕ → ℕ\nF (suc n) = ℕ\n\nabbrev sel : ℕ → ℕ → ℕ\nsel zero n = suc n\nsel (suc m) n = zero\n\nabbrev ptsel : (m n : ℕ) → F (sel m n)\nptsel zero n = let p : Id Bool (even big) true = refl in zero\nptsel (suc m) n = λ k. k\n\nabbrev f : (n : ℕ) → F n → ℕ → ℕ\nf zero g k = zero\nf (suc n) zero zero = zero\nf (suc n) zero (suc k) = let m : ℕ = _ in let r : ℕ = f (sel m n) (ptsel m n) k in let e : Id ℕ m zero = refl in r\nf (suc n) (suc y) k = zero\n"
    );
    assert_eq!(run(&text, None, false).verdict(), Verdict::Accepted);
    let cut = run(&text, Some(FEW), false);
    assert_eq!(decl(&cut, "ptsel").blame(), Blame::Run);
    skipped_for(&cut, "f", "ptsel");
    could_not_tell(&cut);
}

/// `text` is right: with steps enough its verdict is `whole`. So no step limit makes it refused, or gives a definition another term. It is run under a ladder of limits read off its own
/// declarations: what the dearest task of each takes, cut into `parts(name)` equal parts, and one step less than the whole. Gives each run that a limit cut short.
fn under_no_step_limit_is_it_refused(
    text: &str,
    allow_holes: bool,
    whole: Verdict,
    parts: &dyn Fn(&str) -> u64,
) -> Vec<Checked> {
    let checked = run(text, None, allow_holes);
    assert_eq!(checked.verdict(), whole);
    let mut ladder: Vec<u64> = (checked.decls.iter())
        .map(|d| (parts(&d.name), d.steps.largest_task))
        .flat_map(|(parts, task)| [(parts, task.elaboration), (parts, task.kernel)])
        .flat_map(|(parts, steps)| {
            (1..=parts)
                .map(move |k| steps * k / parts)
                .chain([steps.saturating_sub(1)])
        })
        .filter(|steps| *steps > 0)
        .collect();
    ladder.sort_unstable();
    ladder.dedup();
    let mut cut = Vec::new();
    for steps in ladder {
        let c = run(text, Some(steps), allow_holes);
        let verdict = c.verdict();
        assert!(
            verdict == Verdict::StepLimit || verdict == whole,
            "at {steps} steps: {verdict:?}"
        );
        let admitted = c.decls.iter().filter(|d| d.status == Status::Admitted);
        for name in admitted.map(|d| c.kernel_name(&d.name)) {
            let hashes = |c: &Checked| {
                let d = c.globals.lookup(&name)?;
                Some((c.globals.iface_hash(d), c.globals.body_hash(d)))
            };
            assert_eq!(hashes(&c), hashes(&checked), "{name} at {steps} steps");
        }
        cut.extend((verdict == Verdict::StepLimit).then_some(c));
    }
    cut
}

const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// Whether `ℕ` stands in `c` with nothing derived for it, and `name` was skipped for that.
fn waits_for_what_is_derived(c: &Checked, name: &str) -> bool {
    let (nat, d) = (decl(c, "ℕ"), decl(c, name));
    nat.signature == crate::report::Signature::Admitted
        && nat.status == Status::Rejected
        && d.status == Status::Skipped
        && d.depends_on_unadmitted == ["ℕ"]
}

/// Where a limit stops a definition that is derived for a data type, the type stands and nothing is derived for it. The clause compiler then lacks
/// the memo for a call two constructors deep, in a function (`half`) and in a block (`a0`), and what tells two constructors apart (`none`). It told the
/// want of them as a fault of the function's.
#[test]
fn the_clause_compiler_wants_what_a_limit_stopped() {
    let text = format!(
        "{NAT}data One : ℕ → Type 0 where\n  one : One zero\n\nhalf : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n\nnone : One (suc zero) → One zero\nnone x = elim x [ ]\n\nmutual\n  a0 : ℕ → ℕ\n  a0 zero = zero\n  a0 (suc zero) = zero\n  a0 (suc (suc n)) = suc (a1 n)\n  a1 : ℕ → ℕ\n  a1 zero = zero\n  a1 (suc n) = a0 n\n"
    );
    let cut = under_no_step_limit_is_it_refused(&text, false, Verdict::Accepted, &|_| 24);
    for name in ["half", "none", "a0"] {
        let drawn = cut.iter().any(|c| waits_for_what_is_derived(c, name));
        assert!(drawn, "no limit drew the case for {name}");
    }
}

/// A block of functions that wants its type's memo rests on what is derived for that type. Nothing is derived for `Big`,
/// which stands at the largest universe level: the block is skipped for `Big`'s sake, and its own fault (`ga b0 = true`) is told once `Big` is mended.
#[test]
fn a_block_on_one_data_type_rests_on_what_is_derived_for_it() {
    let text = format!(
        "{NAT}data Bool : Type 0 where\n  false true : Bool\n\ndata Big : Type 16777216 where\n  b0 : Big\n  b1 : Big → Big\n\nmutual\n  ga : Big → ℕ\n  ga b0 = true\n  ga (b1 x) = gb x\n  gb : Big → ℕ\n  gb b0 = zero\n  gb (b1 b0) = zero\n  gb (b1 (b1 x)) = ga x\n"
    );
    let c = run(&text, None, false);
    assert_eq!(decl(&c, "Big").status, Status::Rejected);
    let ga = decl(&c, "ga");
    assert_eq!(ga.status, Status::Skipped, "{:#?}", ga.errors);
    assert_eq!(ga.errors[0].kind, EK::DependsOnUnadmitted);
    assert!(
        (ga.errors[0].words()).contains("mend first what is told at the declaration of `Big`"),
        "{}",
        ga.errors[0].words()
    );
}

/// Under no step limit is a recursive function refused that is right: `z`, which rests on `ap`, and `cnt`, a helper beside a hole.
#[test]
fn a_limit_in_a_recursive_function_is_no_refusal() {
    let name_alone = format!(
        "{NAT}data Eq : ℕ → ℕ → Type 0 where\n  rfl : (a : ℕ) → Eq a a\n\nabbrev ap : {{a b : ℕ}} → Eq a b → Eq (suc a) (suc b)\nap (rfl a) = rfl (suc a)\n\nabbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\nabbrev z : {{n : ℕ}} → Eq (add n zero) n\nz {{n = zero}} = rfl zero\nz {{n = suc n}} = let q = z {{n = n}} in ap q\n"
    );
    let cut = under_no_step_limit_is_it_refused(&name_alone, false, Verdict::Accepted, &|_| 8);
    let for_ap = |c: &Checked| decl(c, "z").depends_on_unadmitted == ["ap"];
    assert!(cut.iter().any(for_ap), "no limit stopped `ap` alone");
    let beside_a_hole = format!(
        "{NAT}data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = px n\n\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev total : (k : ℕ) → Px k → ℕ\ntotal k q = plus ? (cnt q)\n  where\n    cnt : {{n : ℕ}} → Px n → ℕ\n    cnt {{n = zero}} p = zero\n    cnt {{n = suc n}} p = suc (cnt {{n = n}} (down n p))\n"
    );
    let cut =
        under_no_step_limit_is_it_refused(&beside_a_hole, true, Verdict::AcceptedWithHoles, &|_| 8);
    let stopped = |c: &Checked| decl(c, "total").blame() == Blame::Run;
    assert!(cut.iter().any(stopped), "no limit stopped `total`");
}

/// A sketch one of whose clauses names `down`, which the limit stopped, is skipped for `down`'s sake: as a helper, and as a member of a block.
#[test]
fn a_sketch_that_names_what_a_limit_stopped_is_skipped_for_it() {
    let px = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = let q : Id Bool (even big) true = refl in px n\n\n";
    let cnt = "cnt : {n : ℕ} → Px n → ℕ\ncnt {n = zero} p = zero\ncnt {n = suc n} p = suc (cnt {n = n} (down n p))\n";
    let indented = |by: &str| -> String { cnt.lines().map(|l| format!("{by}{l}\n")).collect() };
    let helper = format!(
        "{PRE}{px}abbrev total : (k : ℕ) → Px k → ℕ\ntotal k q = add ? (cnt q)\n  where\n{}",
        indented("    ")
    );
    let block = format!(
        "{PRE}{px}mutual\n{}  other : ℕ → ℕ\n  other zero = ?\n  other (suc n) = other n\n",
        indented("  ")
    );
    for (text, name) in [(helper, "total"), (block, "cnt")] {
        let whole = run(&text, None, true).verdict();
        assert_eq!(whole, Verdict::AcceptedWithHoles, "{name}");
        let cut = run(&text, Some(FEW), true);
        assert_eq!(decl(&cut, "down").blame(), Blame::Run, "{name}");
        skipped_for(&cut, name, "down");
        could_not_tell(&cut);
    }
}

/// A family over `ℕ`, and `down`, by which the functions below descend.
const PX: &str = "data Px : ℕ → Type 0 where\n  px : (n : ℕ) → Px n\n\nabbrev down : (n : ℕ) → Px (suc n) → Px n\ndown n p = px n\n\n";

/// A sketch that names two things which a limit stopped is skipped for the one that stands in the first constructor's clause, in whatever order the clauses
/// are written: `two` for `slow`, though `slower` is written first. `three` meets the limit itself.
#[test]
fn a_sketch_is_skipped_for_what_the_first_constructors_clause_names() {
    let text = format!(
        "{PRE}{PX}slower : ℕ\nslower = let p : Id Bool (even big) true = refl in zero\n\none : {{n : ℕ}} → Px n → ℕ\none {{n = zero}} p = ?\none {{n = suc n}} p = add (one {{n = n}} (down n p)) slow\n\ntwo : {{n : ℕ}} → Px n → ℕ\ntwo {{n = suc n}} p = add (two {{n = n}} (down n p)) slower\ntwo {{n = zero}} p = add ? slow\n\nthree : {{n : ℕ}} → Px n → ℕ\nthree {{n = zero}} p = ?\nthree {{n = suc n}} p = add (let q : Id Bool (even big) true = refl in zero) (three {{n = n}} (down n p))\n"
    );
    assert_eq!(run(&text, None, true).verdict(), Verdict::AcceptedWithHoles);
    let cut = run(&text, Some(FEW), true);
    for name in ["one", "two"] {
        skipped_for(&cut, name, "slow");
    }
    let three = decl(&cut, "three");
    assert_eq!(three.blame(), Blame::Run, "{:#?}", three.errors);
    could_not_tell(&cut);
}

/// A limit stops a sketch after its hole has been met. The limit's refusal is told, and with it the goal that had been met.
#[test]
fn the_goal_that_was_met_before_a_limit_is_told_with_the_limit() {
    let function = "cnt : {n : ℕ} → Px n → Bool → ℕ\ncnt {n = zero} p b = zero\ncnt {n = suc n} p false = suc (cnt {n = n} (down n p) false)\ncnt {n = suc n} p true = add ? (let q : Id Bool (even big) true = refl in zero)\n";
    let block = "mutual\n  cnt : {n : ℕ} → Px n → ℕ\n  cnt {n = zero} p = zero\n  cnt {n = suc n} p = suc (cnt {n = n} (down n p))\n  other : ℕ → ℕ\n  other zero = add ? (let q : Id Bool (even big) true = refl in zero)\n  other (suc n) = other n\n";
    for (what, declared, holed) in [("a function", function, "cnt"), ("a block", block, "other")] {
        let text = format!("{PRE}{PX}{declared}");
        let whole = run(&text, None, true).verdict();
        assert_eq!(whole, Verdict::AcceptedWithHoles, "{what}");
        let cut = run(&text, Some(FEW), true);
        let cnt = decl(&cut, "cnt");
        assert_eq!(cnt.blame(), Blame::Run, "{what}: {:#?}", cnt.errors);
        assert_eq!(decl(&cut, holed).goals.len(), 1, "{what}");
        could_not_tell(&cut);
    }
}

/// A limit's refusal of a block is reported on the block's first member, at whose name it stands, whichever member the limit was met in: here in `last`.
#[test]
fn a_limit_in_a_block_is_told_of_its_first_member() {
    let text = format!(
        "{PRE}{PX}mutual\n  other : ℕ → ℕ\n  other zero = ?\n  other (suc n) = other n\n  cnt : {{n : ℕ}} → Px n → ℕ\n  cnt {{n = zero}} p = zero\n  cnt {{n = suc n}} p = suc (cnt {{n = n}} (down n p))\n  last : ℕ → ℕ\n  last zero = let q : Id Bool (even big) true = refl in zero\n  last (suc n) = last n\n"
    );
    assert_eq!(run(&text, None, true).verdict(), Verdict::AcceptedWithHoles);
    let cut = run(&text, Some(FEW), true);
    assert_eq!(decl(&cut, "other").blame(), Blame::Run);
    for sibling in ["cnt", "last"] {
        let errors = &decl(&cut, sibling).errors;
        assert!(errors.is_empty(), "{sibling}: {errors:#?}");
    }
    could_not_tell(&cut);
}

/// A function that is refused as `NotStructural` is tried again with its arguments matched in another order. Here the first attempt ends at the call before it
/// comes to `slow`, and the second, which would admit the function, stops at `slow`. That attempt did not count, and the first one's refusal was told. (The
/// `unfold … in` keeps the clauses from being read before they are compiled: that reading would meet `slow` first.)
#[test]
fn a_later_attempt_stops_at_what_a_limit_stopped() {
    let text = format!(
        "{PRE}data K : Type 0 where\n  ks : K → K\n  kz : K\n\ndata P2 : Type 0 where\n  mk2 : ℕ → ℕ → P2\n\nabbrev f : P2 → K → ℕ\nf (mk2 zero y) (ks k) = unfold add in zero\nf (mk2 zero y) kz = zero\nf (mk2 (suc a) y) (ks k) = f (mk2 zero zero) k\nf (mk2 (suc a) y) kz = slow\n"
    );
    assert_eq!(run(&text, None, false).verdict(), Verdict::Accepted);
    let cut = run(&text, Some(FEW), false);
    skipped_for(&cut, "f", "slow");
    could_not_tell(&cut);
}

/// The call writes `h` for the field `g`, so that every attempt ends at it in a failure of antt's own, and only the run that reads such names through admits the
/// function. Where a limit stopped that run, the first failure stood: an internal error, and beside a hole the author's fault.
#[test]
fn the_run_that_reads_names_through_is_stopped() {
    let f = |ends: &str| {
        format!(
            "{PRE}data T : Type 0 where\n  lf : T\n  nd : (ℕ → T) → T\n\ndata D : T → Type 0 where\n  dz : D lf\n  dn : {{g : ℕ → T}} → ((k : ℕ) → D (g k)) → D (nd g)\n\nabbrev f : (t : T) → D t → ℕ → ℕ\nf lf dz = elim [ zero ↦ zero | suc j ↦ {ends} ]\nf (nd g) (dn {{g = h}} d) = elim [ suc j ↦ add (f (h zero) (d zero) j) slow | zero ↦ zero ]\n"
        )
    };
    // (finely under what `f` takes: the runs of one declaration are stopped one after the other)
    let finely = |name: &str| if name == "f" { 64 } else { 0 };
    under_no_step_limit_is_it_refused(&f("?"), true, Verdict::AcceptedWithHoles, &finely);
    under_no_step_limit_is_it_refused(&f("j"), false, Verdict::Accepted, &finely);
}

/// A goal on a skipped declaration is of a hole that was met before the name at which its elaboration ended. Under `--allow-holes` the text is
/// in order, so the goal is no fault of the author's.
#[test]
fn a_hole_before_the_name_that_a_limit_stopped() {
    let text = format!("{PRE}h : ℕ\nh = add ?here slow\n");
    assert_eq!(run(&text, None, true).verdict(), Verdict::AcceptedWithHoles);
    for allow_holes in [true, false] {
        let cut = run(&text, Some(FEW), allow_holes);
        skipped_for(&cut, "h", "slow");
        assert_eq!(decl(&cut, "h").goals.len(), 1);
        could_not_tell(&cut);
    }
}

/// A refusal that was found before the run came to what was not admitted is the text's own.
#[test]
fn a_fault_that_was_found_first_stands() {
    let text = format!(
        "{PRE}record Two : Type 0 where\n  a : ℕ\n  b : ℕ\n\nw : Two\nw = record {{ a = true ; b = slow }}\n"
    );
    let cut = run(&text, Some(FEW), false);
    let w = decl(&cut, "w");
    assert_eq!(w.status, Status::Rejected, "{:#?}", w.errors);
    assert_eq!(w.blame(), Blame::User);
    assert_eq!(cut.verdict(), Verdict::RejectedUser);
}

/// [`PRE`]; `C`, a type of forty constructors; `IsC0`, which holds of `c0 n` alone; and a record with a value of it.
fn with_forty_constructors() -> String {
    let constructors: Vec<String> = (0..40).map(|k| format!("c{k}")).collect();
    format!(
        "{PRE}data C : Type 0 where\n  {} : ℕ → C\n\ndata IsC0 : C → Type 0 where\n  isC0 : (n : ℕ) → IsC0 (c0 n)\n\nrecord Two : Type 0 where\n  a : ℕ\n  b : ℕ\n\ntwo : Two\ntwo = record {{ a = zero ; b = zero }}\n\n",
        constructors.join(" ")
    )
}

/// `text` after [`with_forty_constructors`], which is right, run with steps enough for the type `C` and too few for what tells its forty constructors apart. So `C`
/// stands, and nothing is derived for it.
fn with_nothing_derived_for_c(text: &str) -> Checked {
    let text = format!("{}{text}", with_forty_constructors());
    assert_eq!(run(&text, None, false).verdict(), Verdict::Accepted);
    let mut ladder = std::iter::successors(Some(20_000), |steps| Some(steps * 3 / 4))
        .take(16)
        .map(|steps| run(&text, Some(steps), false));
    let cut = (ladder.find(|c| decl(c, "C").blame() == Blame::Run)).expect("a limit that stops it");
    let c = decl(&cut, "C");
    assert_eq!(c.signature, crate::report::Signature::Admitted);
    assert_eq!(c.blame(), Blame::Run);
    cut
}

/// A refusal that is finished is kept outside the task while the rest of a record value is read, and a limit that is met there leaves it as the
/// declaration's. It gives way like one that the task returns: `a` is refused for want of `C.no_confusion`, which the limit stopped, and `b` meets the limit. The note
/// on what the limit cost "this refusal" goes with it: the reader is shown no such refusal.
#[test]
fn a_limit_after_a_refusal_for_want_of_what_a_limit_stopped() {
    let cut = with_nothing_derived_for_c(
        "w : (n : ℕ) → IsC0 (c1 n) → Two\nw n p = record { a = elim p [ ] ; b = let q : Id Bool (even big) true = refl in zero }\n",
    );
    skipped_for(&cut, "w", "C");
    could_not_tell(&cut);
    let notes = &decl(&cut, "w").notes;
    assert!(
        !notes.iter().any(|(_, said)| said.contains("this refusal")),
        "{notes:#?}"
    );
}

/// The term `x`, under a `let` whose `elim p [ ]` needs no case, since `c1 n` is no `c0 n`. The clause compiler shows that by `C.no_confusion`, and refuses the `elim` for want
/// of it. Such a term can stand in any declaration, and every kind of declaration has a run of its own, whose refusal gives way.
fn wanting_what_is_derived(x: &str) -> String {
    format!("(let g : (n : ℕ) → IsC0 (c1 n) → ℕ = λ n p. elim p [ ] in {x})")
}

#[test]
fn a_records_field_wants_what_a_limit_stopped() {
    let cut = with_nothing_derived_for_c(&format!(
        "record R : Type 0 where\n  f : ℕ\n  e : Id ℕ {} f\n",
        wanting_what_is_derived("f")
    ));
    skipped_for(&cut, "R", "C");
    could_not_tell(&cut);
}

#[test]
fn a_constructors_field_wants_what_a_limit_stopped() {
    let cut = with_nothing_derived_for_c(&format!(
        "data D : Type 0 where\n  d : Id ℕ {} zero → D\n",
        wanting_what_is_derived("zero")
    ));
    skipped_for(&cut, "D", "C");
    could_not_tell(&cut);
}

/// The value of this `open` is more than a name, so it is admitted as a definition, `aa.@generated`.
#[test]
fn an_opened_value_wants_what_a_limit_stopped() {
    let cut = with_nothing_derived_for_c(&format!(
        "open {} use a as aa\n\nuses : ℕ\nuses = aa\n",
        wanting_what_is_derived("two")
    ));
    skipped_for(&cut, "aa.@generated", "C");
    skipped_for(&cut, "uses", "aa.@generated");
    could_not_tell(&cut);
}

/// This `open` admits nothing: its value is a variable. Its run elaborates the header of the block around it, and is reported under the first name that it opens.
#[test]
fn the_header_over_an_open_wants_what_a_limit_stopped() {
    let cut = with_nothing_derived_for_c(&format!(
        "mod _ (x : Id ℕ {} zero) (w : Two) where\n  open w use a as aa\n\n  uses : ℕ\n  uses = aa\n",
        wanting_what_is_derived("zero")
    ));
    skipped_for(&cut, "aa", "C");
    skipped_for(&cut, "uses", "C");
    could_not_tell(&cut);
}

/// A probe is judged in a run of its own. Where a limit stops that run, or the contents name what was not admitted, nothing is known against the
/// contents: the probe was told "does not fit".
#[test]
fn a_probe_whose_run_could_not_tell_is_not_judged() {
    let text = format!(
        "{PRE}dear : Bool\ndear = {{! after true refl !}}\n\nrests : ℕ\nrests = {{! slow !}}\n\nwrong : ℕ\nwrong = {{! true !}}\n"
    );
    let whole = run(&text, None, true);
    for (name, fits) in [("dear", true), ("rests", true), ("wrong", false)] {
        let probe = decl(&whole, name).goals[0].probe.as_ref();
        assert_eq!(probe.map(|p| p.fits), Some(fits), "{name}");
    }
    let cut = run(&text, Some(FEW), true);
    for (name, why) in [("dear", "step limit"), ("rests", "was not admitted")] {
        let d = decl(&cut, name);
        assert_eq!(d.status, Status::HasHoles, "{name}: {:#?}", d.errors);
        assert_eq!(d.goals[0].probe, None, "{name}");
        let at = d.goals[0].span;
        let said = |(s, n): &&(crate::span::Span, String)| {
            *s == at && n.starts_with(PROBE_NOT_JUDGED_NOTE) && n.contains(why)
        };
        assert_eq!(
            d.notes.iter().filter(said).count(),
            1,
            "{name}: {:#?}",
            d.notes
        );
    }
    let probe = decl(&cut, "wrong").goals[0].probe.as_ref();
    assert_eq!(probe.map(|p| p.fits), Some(false));
    could_not_tell(&cut);
}

/// What the note at such a probe says holds for the run's own limit alone. So the declaration gets no record.
#[test]
fn a_probe_that_a_limit_left_unjudged_is_not_saved() {
    let text =
        format!("{PRE}dear : Bool\ndear = {{! after true refl !}}\n\nbare : Bool\nbare = ?\n");
    let name = format!("antt-an-unjudged-probe-{}", std::process::id());
    let dir = std::env::temp_dir().join(name);
    let _ = std::fs::remove_dir_all(&dir);
    let cache = crate::session::Cache {
        dir: dir.clone(),
        threads: 0,
    };
    let felt = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes: true,
            cache: Some(cache),
            ..CheckOptions::under(antt_terms::store::Limits::on(stack).with_max_steps(FEW))
        };
        let modules = &mut crate::session::MemoryModules(Default::default());
        let c = crate::session::check_with(&text, "lib.App", modules, opts);
        ["dear", "bare"].map(|name| {
            let group = c.group_records.iter().find(|g| g.name == name);
            group.expect("it has a key").felt_the_limit
        })
    });
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(felt, [true, false]);
}

/// A function that is admitted only by a further run is not refused at a limit that stops that run.
#[test]
fn a_limit_in_a_further_run_for_a_recursion_is_told_as_a_limit() {
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata V : ℕ → Type 0 where\n  nil : V zero\n  cons : {n : ℕ} → ℕ → V n → V (suc n)\n\n";
    for text in [
        "f : {m : ℕ} → ℕ → V m → ℕ\nf zero acc = zero\nf (suc n) acc = f n (cons zero acc)\n",
        "f : {n : ℕ} → V n → ℕ\nf nil = zero\nf (cons zero t) = f t\nf (cons (suc a) t) = suc (f (cons a t))\n",
    ] {
        let text = format!("{head}{text}");
        assert_eq!(decl(&run(&text, None, false), "f").status, Status::Admitted);
        for steps in (60..3_000).step_by(20) {
            let c = run(&text, Some(steps), false);
            let errors = c.decls.iter().flat_map(|d| &d.errors);
            for e in errors {
                assert!(e.could_not_tell(), "at {steps} steps: {}", e.words());
            }
        }
    }
}

/// A blank that is found through cases inside cases is not told as unsolved where the declaration's own limit stops that search.
#[test]
fn a_limit_in_the_cases_inside_cases_is_told_as_a_limit() {
    let text = include_str!(
        "../../../../fixtures/surface/accept/core/ABlankIsFoundThroughCasesInsideCases.antt"
    );
    let status = |steps| decl(&run(text, Some(steps), false), "in-a-pair").status;
    let limits: Vec<u64> = (100..5_000).collect();
    let least = limits[limits.partition_point(|steps| status(*steps) != Status::Admitted)];
    for steps in least - 20..least {
        assert_ne!(status(steps), Status::Unsolved, "at {steps} steps");
    }
}

/// What a limit leaves standing is read as by default: a record whose projection functions it stopped keeps its fields' implicit arguments, and so for a data type with nothing
/// derived, a block's parameters, an instance and a pattern's definition.
#[test]
fn what_a_limit_leaves_standing_is_read_as_by_default() {
    let text = format!(
        "{NAT}record R (F : Type 0 → Type 0) : Type 1 where\n  g : {{a : F ℕ → F ℕ}} → F ℕ → F ℕ\n\nabbrev v : R (λ X. X)\nv = record {{ g = λ x. x }}\n\n\
         abbrev w : R (λ X. X) → ℕ\nw r = r.g {{a = suc}} zero\n\n\
         data V : ℕ → Type 0 where\n  vn : V zero\n  vc : {{n : ℕ}} → ℕ → V n → V (suc n)\n\nabbrev one : V (suc zero)\none = vc zero vn\n\n\
         record C (A : Type 0) : Type 0 where\n  c : {{n : ℕ}} → V n → A\n\ninstance abbrev i : C ℕ\ni = record {{ c = λ x. zero }}\n\n\
         abbrev get : ⦃k : C ℕ⦄ → ℕ\nget ⦃k⦄ = k.c one\n\nabbrev got : ℕ\ngot = get\n\n\
         mod _ {{n : ℕ}} (x : V n) where\n  abbrev more : V (suc n)\n  more = vc zero x\n\nabbrev two : V (suc (suc zero))\ntwo = more one\n\n\
         pattern abbrev next : ℕ → ℕ\nnext n = suc n\n\nabbrev back : ℕ → ℕ\nback zero = zero\nback (next n) = n\n"
    );
    let cut = under_no_step_limit_is_it_refused(&text, false, Verdict::Accepted, &|_| 24);
    assert!(cut.len() > 50, "{}", cut.len());
}
