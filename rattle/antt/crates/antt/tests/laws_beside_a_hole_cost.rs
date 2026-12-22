// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: beside a hole the blanks that dropped tries of a look-up have split stay listed, and the end of each later clause
//! looks for laws only among those that its own text has split. Nor does it look again at calls that have met over a hole.

use antt_elab::session::{Status, check_file};

fn cases_after_a_long_look_up(cases: usize) -> String {
    let names = Vec::from_iter((0..cases).map(|k| format!("k{k}"))).join(" ");
    let long = "(dbl ".repeat(11) + "(s z)" + &")".repeat(11);
    format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\
         record S : Type 0 where\n  a : N\n  b : N\n\
         record D (a b c : N) : Type 0 where\n  v : N\n\
         instance d0 : D z z z\nd0 = record {{ v = z }}\n\
         instance ds : {{n : N}} ⦃q : D n z z⦄ → D (s n) z z\nds = record {{ v = z }}\n\
         instance dx : {{p : S}} → D p.a (s z) p.b\ndx = record {{ v = z }}\n\
         abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\
         get : (a : N) ⦃d : D a z z⦄ → N\nget a = a\n\
         data K : Type 0 where\n  {names} : K\n\
         f : K → N\nf k0 = ?\nf k1 = get {long}\nf _ = z\n"
    )
}

fn a_hole_in_each_case(cases: usize) -> String {
    let names = Vec::from_iter((0..cases).map(|k| format!("k{k}")));
    let spec = Vec::from_iter((0..40).map(|k| format!("P (g {k} a c)"))).join(" × ");
    let case = |k| format!("f P {k} = with P ? (λ p. p)\n");
    format!(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\
         abbrev g : N → N → N → N\ng k a c = a\n\
         abbrev Spec : (N → Type 0) → N → N → Type 0\nSpec P a c = {spec}\n\
         with : (P : N → Type 0) (c : N) {{x : N}} → (Spec P x c → Spec P 1 c) → N\nwith P c p = z\n\
         data K : Type 0 where\n  {} : K\n\
         f : (P : N → Type 0) → K → N\n{}",
        names.join(" "),
        String::from_iter(names.iter().map(case)),
    )
}

#[test]
fn later_clauses_do_not_pay_for_calls_that_met_over_a_hole() {
    antt_terms::with_large_stack(|_| {
        let steps = [20, 80].map(|cases| {
            let c = check_file(
                &a_hole_in_each_case(cases),
                antt_terms::StackBudget::UNLIMITED,
            );
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
            d.steps.elaboration
        });
        println!("{steps:?} elaboration steps");
        assert!(steps[1] < 6 * steps[0], "{steps:?}");
    });
}

#[test]
fn later_clauses_do_not_pay_for_what_an_earlier_one_has_split() {
    antt_terms::with_large_stack(|_| {
        let steps = [4, 200].map(|cases| {
            let text = cases_after_a_long_look_up(cases);
            let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
            d.steps.elaboration
        });
        println!("{steps:?} elaboration steps");
        assert!(steps[1] < steps[0] + 60_000, "{steps:?}");
    });
}
