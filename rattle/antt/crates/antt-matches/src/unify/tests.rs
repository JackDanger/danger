// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The worked examples of sections 2, 3, 5, 6, 7, 8, 9 and 17, 11.7's equations, Law 2, 7.8's refusals and
//! the stops, on the model: each as the sequence of steps, with what each binds again, and the order of Δ
//! that is left. At the end, three whole functions are compiled through the tree.

use std::rc::Rc;

use super::equations;
use crate::depend;
use crate::deriv::{Outcome, SolvedBy, Step};
use crate::faces;
use crate::judge;
use crate::lower::{self, carry, carry::Family};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, MetaId, SortId, Span, Val, VarId};
use crate::sem::{Asked, Bound, Hint, Premise, Rule, Sem, Side, Typed};
use crate::state::{
    CaseInHand, Entry, Equation, FieldNow, NodeId, NodeKind, NodeRecord, Recursion, Role, State,
    TargetPlace, Variable,
};
use crate::text::{Form, PatPlace};
use crate::why::{Arose, Ended, Near, Stuck, StuckAt, ValueKind, Why};

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

/// A state in the making, as split.rs or rec.rs would hand it over.
struct Bench {
    p: Prelude,
    st: State<M>,
    /// ū, once a case is laid.
    target: Vec<Typed<Val>>,
    /// X at ps, once a case is laid.
    family: Option<Family<M>>,
    /// Δ as it stood when the equations were run, and the steps that were taken.
    start: Vec<Entry<M>>,
    steps: Vec<Step<M>>,
}

impl Bench {
    fn new() -> Bench {
        let p = Prelude::new();
        let st = State::empty(Form::Clauses, p.nat);
        Bench {
            p,
            st,
            target: Vec::new(),
            family: None,
            start: Vec::new(),
            steps: Vec::new(),
        }
    }

    /// A node's record, with nothing in it but its kind.
    fn node(&mut self, kind: NodeKind<M>) -> NodeId {
        self.st.record_node(NodeRecord {
            kind,
            at: Span(7),
            telescope: Vec::new(),
            columns: Vec::new(),
        })
    }

    fn rec_node(&mut self, sort: SortId) -> NodeId {
        self.node(NodeKind::Rec(Recursion {
            sort,
            place: PatPlace::column(0),
            serves: Vec::new(),
            indices: Vec::new(),
            goal: self.st.goal,
            block: None,
            pinned: Vec::new(),
            solved: Vec::new(),
        }))
    }

    fn put(&mut self, bound: Bound<M>, role: Role<M>) -> Val {
        let sort = ok(self.p.m.sort(bound.ty));
        self.st.delta.push(Entry::Variable(Variable {
            bound,
            sort,
            role,
            place: None,
        }));
        bound.value
    }

    /// An entry of Δ, last, under a name. (The model names a binder after another; the primes that
    /// it adds are dropped where a test prints.)
    fn entry(&mut self, name: &str, ty: Val, role: Role<M>) -> Val {
        let (like, _) = self.p.m.generic(name, ty);
        let bound = Bound::fresh(&mut self.p.m, ty, Hint::Like(like));
        self.put(bound, role)
    }

    fn arg(&mut self, name: &str, ty: Val) -> Val {
        self.entry(name, ty, Role::Argument)
    }

    /// 5.2: the fields of the constructor at `position` in `sort`'s declaration, all unsolved; the
    /// case is in hand. The equations follow by [`Bench::against`].
    fn case(&mut self, sort: SortId, position: usize, ps: &[Val]) -> (NodeId, Vec<Val>) {
        let node = self.node(NodeKind::Split);
        let declared = ok(self.p.m.declared(sort, Span(7)));
        let con: ConId = declared.cons[position].con;
        let tele = ok(self.p.m.con_tele(con, &[], ps));
        let (mut values, mut fields) = (Vec::new(), Vec::new());
        for k in 0..tele.fields.len {
            let ty = ok(self.p.m.tele_type(&tele.fields, &values));
            let bound = Bound::fresh(&mut self.p.m, ty, Hint::Field(con, k));
            fields.push(FieldNow::Unsolved(bound.var));
            values.push(self.put(
                bound,
                Role::Field {
                    position: k,
                    path: Vec::new(),
                },
            ));
        }
        self.target = ok(self.p.m.con_target(&tele, &values));
        self.family = Some(Family {
            sort,
            levels: Vec::new(),
            ps: ps.to_vec(),
            level: 0,
            index_levels: vec![0; declared.indices],
            rests_on: declared.rests_on.clone(),
        });
        self.st.case = Some(CaseInHand {
            node,
            declared,
            con: position,
            fields,
            cubes_before: Vec::new(),
            at: Span(7),
        });
        (node, values)
    }

    /// `q̄ : ū ≃ ē` (5.2), with 9.2's carryings where a position is not plain: each q_k has the place (k).
    fn against(&mut self, indices: &[Val]) {
        let node = self.st.case.as_ref().expect("a case is laid").node;
        let family = self.family.take().expect("a case is laid");
        let from: Vec<Val> = self.target.iter().map(|v| v.value).collect();
        let puts = ok(carry::equations(&mut self.p.m, &family, &from, indices));
        for (k, put) in puts.into_iter().enumerate() {
            let equation = Equation {
                ty: put.ty,
                level: 0,
                target: self.target[k],
                scrutinee: Typed {
                    value: indices[k],
                    ty: put.ty,
                },
                place: Some(TargetPlace::index(k)),
                later_fields: Vec::new(),
                index: k,
                put_by: node,
            };
            self.put(put.q, Role::Equation(Box::new(equation)));
        }
    }

    fn equation(
        &mut self,
        put_by: NodeId,
        ty: Val,
        v: Val,
        u: Val,
        place: Option<TargetPlace<M>>,
        index: usize,
    ) {
        let equation = Equation {
            ty,
            level: 0,
            target: Typed { value: v, ty },
            scrutinee: Typed { value: u, ty },
            place,
            later_fields: Vec::new(),
            index,
            put_by,
        };
        let id = self.p.m.id_type(0, ty, v, u);
        let bound = Bound::fresh(&mut self.p.m, id, Hint::Equation);
        self.put(bound, Role::Equation(Box::new(equation)));
    }

    fn show(&self, v: Val) -> String {
        self.p.m.show(v).replace('\'', "")
    }

    fn name(&mut self, x: VarId) -> String {
        let value = self.p.m.var_value(x);
        self.show(value)
    }

    fn names(&mut self, entries: &[Entry<M>]) -> String {
        let names: Vec<String> = entries.iter().map(|e| self.name(e.key())).collect();
        names.join(" ")
    }

    /// A step in a line: its kind, what it solves or opens, and Ξ in brackets.
    fn told(&mut self, step: &Step<M>) -> String {
        match step {
            Step::OneElement(x) => format!("one [{}]", self.names(&x.parts().frame.xi)),
            Step::Record(x) => format!("record [{}]", self.names(&x.parts().frame.xi)),
            Step::Conflict(x) => format!("conflict [{}]", self.names(&x.parts().frame.xi)),
            Step::Cycle(x) => {
                let way: Vec<String> = x
                    .parts()
                    .path
                    .iter()
                    .map(|layer| layer.nth.to_string())
                    .collect();
                let side = x.parts().side;
                let at = self.name(x.parts().x);
                let xi = self.names(&x.parts().frame.xi);
                format!("cycle {at} {side:?} .{} [{xi}]", way.join("."))
            }
            Step::Solution(x) => {
                let x = x.parts();
                let by = match x.by {
                    SolvedBy::Field => "field",
                    SolvedBy::Binder => "binder",
                };
                let j = match x.side {
                    Side::Scrutinee => "J",
                    Side::Target => "J'",
                };
                let (w, a) = (self.name(x.w), self.show(x.witness));
                format!("{by} {w} ≔ {a} by {j} [{}]", self.names(&x.frame.xi))
            }
            Step::Heads(x) => format!("heads [{}]", self.names(&x.parts().frame.xi)),
            Step::Opening(x) => {
                let at = self.name(x.parts().x.var);
                format!("open {at} [{}]", self.names(&x.parts().frame.xi))
            }
        }
    }

    /// Runs the equations. *Yes*: the steps, and Δ with its types. *Refuted*: the steps, and "refuted".
    fn run(&mut self) -> Result<(Vec<String>, String), Box<Stuck<M>>> {
        let st = self.st.clone();
        self.start = st.delta.clone();
        let outcome = match equations(&mut self.p.m, st) {
            Ok(outcome) => outcome,
            Err(Ended::Refused(failed)) => match failed.into_parts().0 {
                Why::Stuck(stuck) => return Err(stuck),
                why => panic!("expected Why::Stuck, but the refusal is {}", why.name()),
            },
            Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
        };
        Ok(match outcome {
            Outcome::Yes { state, steps } => {
                assert!(state.case.is_none() && state.equation_in_hand().is_none());
                let told = steps.iter().map(|step| self.told(step)).collect();
                self.steps = steps;
                let delta: Vec<String> = state
                    .delta
                    .iter()
                    .filter_map(Entry::as_variable)
                    .map(|v| format!("{} : {}", self.show(v.bound.value), self.show(v.bound.ty)))
                    .collect();
                self.st = *state;
                (told, delta.join(" , "))
            }
            Outcome::Refuted { steps } => {
                assert!(steps.last().is_some_and(Step::refutes));
                // the emitting code takes the records as they are
                ok(lower::steps(&mut self.p.m, &steps, None, Span(7)));
                let steps = steps.iter().map(|step| self.told(step)).collect();
                (steps, "refuted".to_owned())
            }
        })
    }

    /// The seam to the emitting code. *rest* is `R`, a variable of Γ, applied to all of the Δ that is
    /// left; the steps' term is wrapped round it and evaluated. Then the unifier is put: `puts`, by the
    /// names that the case's variables had at the start, and `refl` for every equation. Every J and
    /// `no_confusion` computes there, so what is left is `R` at what each entry of Δ has become.
    fn computes(&mut self, puts: &[(&str, Val)]) -> String {
        let (_, mut rest) = self.p.m.outer("R", self.p.nat);
        for entry in &self.st.delta {
            let variable = entry
                .as_variable()
                .expect("the bench puts no cube")
                .bound
                .value;
            rest = ok(self.p.m.apply(rest, variable));
        }
        let rest = ok(self.p.m.quote(rest));
        let steps = std::mem::take(&mut self.steps);
        let term = self.wrapped(&steps, rest);
        let value = ok(self.p.m.eval(&term));
        let mut unifier = Vec::new();
        for entry in &self.start {
            let v = entry.as_variable().expect("the bench puts no cube");
            let name = self.show(v.bound.value);
            if let Role::Equation(e) = &v.role {
                unifier.push((v.bound.var, self.p.m.refl_at(e.ty, e.target.value)));
            } else if let Some((_, value)) = puts.iter().find(|(n, _)| *n == name) {
                unifier.push((v.bound.var, *value));
            }
        }
        let rho = self.p.m.bind(&unifier);
        let value = ok(self.p.m.under(value, &rho));
        self.show_over_the_start(value)
    }

    /// The steps round *rest*, by [`faces::steps`], which with no cube in any Ξ is `lower::steps`.
    fn wrapped(
        &mut self,
        steps: &[Step<M>],
        rest: std::rc::Rc<crate::model::Term>,
    ) -> std::rc::Rc<crate::model::Term> {
        let goal = self.st.goal;
        match faces::steps(
            &mut self.p.m,
            &self.st.label,
            None,
            steps,
            Some((rest, goal)),
            Span(7),
        ) {
            Ok(term) => term,
            Err(_) => panic!("the steps' term was not made"),
        }
    }

    /// The steps' term round `r Δ`, as a value over the Δ of the start.
    fn term(&mut self, r: Val) -> Val {
        let mut rest = r;
        for entry in &self.st.delta {
            let variable = entry
                .as_variable()
                .expect("the bench puts no cube")
                .bound
                .value;
            rest = ok(self.p.m.apply(rest, variable));
        }
        let rest = ok(self.p.m.quote(rest));
        let steps = std::mem::take(&mut self.steps);
        let term = self.wrapped(&steps, rest);
        ok(self.p.m.eval(&term))
    }

    /// Law 2 at a case's equations (1.3, 7.11): the state is run as it stands, and again at σ, which puts
    /// values for variables of Γ. The derivation is to be the same, step for step and Ξ for Ξ, and the
    /// instance's term is to convert with the base's term at σ. It gives back the base's steps, M and M'.
    fn law_2(&mut self, sigma: &[(VarId, Val)]) -> (Vec<String>, Val, Val) {
        let (_, r) = self.p.m.outer("R", self.p.nat);
        let base = self.st.clone();
        let (told, _) = self.admitted();
        let m = self.term(r);
        let m_at_sigma = ok(self.p.m.instance(m, sigma));

        let mut at_sigma = base;
        let rho = Rc::new(self.p.m.bind(sigma));
        ok(at_sigma.through(&mut self.p.m, &rho, 0));
        let goal = at_sigma.goal;
        self.st = at_sigma;
        let (told_at_sigma, _) = self.admitted();
        let m_prime = self.term(r);
        let shape = |steps: &[String]| -> Vec<String> {
            // a step without the solution's value, which is the one thing that σ may change in the print
            let cut = |step: &String| match (step.find('≔'), step.find(" by ")) {
                (Some(from), Some(to)) => format!("{}{}", &step[..from], &step[to..]),
                _ => step.clone(),
            };
            steps.iter().map(cut).collect()
        };
        assert_eq!(shape(&told), shape(&told_at_sigma), "the same derivation");
        assert!(
            ok(judge::converts(&mut self.p.m, m_prime, m_at_sigma, goal)).is_ok(),
            "M' ≡ M[σ]"
        );
        (told, m, m_prime)
    }

    /// A value's print in which only the names that stood in Δ at the start lose their primes. A binder
    /// that a step made differs from the entry that it binds again by a prime alone; left free in the
    /// term, because no λ of the emitted term took it, it keeps its prime here and is seen.
    fn show_over_the_start(&self, v: Val) -> String {
        let start: Vec<String> = self
            .start
            .iter()
            .filter_map(Entry::as_variable)
            .map(|v| self.p.m.show(v.bound.value))
            .collect();
        let (mut out, mut word) = (String::new(), String::new());
        for ch in self.p.m.show(v).chars().chain([' ']) {
            if !" ().".contains(ch) {
                word.push(ch);
                continue;
            }
            if start.contains(&word) {
                word = word.replace('\'', "");
            }
            out.push_str(&word);
            out.push(ch);
            word.clear();
        }
        out.trim_end().to_owned()
    }

    fn admitted(&mut self) -> (Vec<String>, String) {
        self.run().unwrap_or_else(|stuck| {
            panic!("expected no refusal, but got {}", Why::Stuck(stuck).name())
        })
    }

    fn stuck(&mut self) -> Box<Stuck<M>> {
        match self.run() {
            Err(stuck) => stuck,
            Ok((steps, delta)) => panic!("not stuck: {steps:?} ; {delta}"),
        }
    }
}

// ---- section 5's worked example

#[test]
fn tail_nil_is_refuted_by_a_conflict() {
    // k , e₁ : Id ℕ zero (suc k) , b
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let k = b.arg("k", b.p.nat);
    b.case(b.p.vec, 0, &[a]);
    let suc_k = b.p.suc_value(k);
    b.against(&[suc_k]);
    b.arg("b", b.p.nat);
    let (steps, end) = b.admitted();
    assert_eq!(steps, ["conflict [b]"]);
    assert_eq!(end, "refuted");
}

#[test]
fn tail_cons_goes_by_heads_and_field() {
    // k , m , x , xs , e₁ : Id ℕ (suc m) (suc k) , b
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let k = b.arg("k", b.p.nat);
    b.case(b.p.vec, 1, &[a]);
    let suc_k = b.p.suc_value(k);
    b.against(&[suc_k]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["heads [b]", "field m ≔ k by J' [x xs b]"]);
    assert_eq!(delta, "k : ℕ , x : A , xs : (Vec A k) , b : ℕ");
    assert_eq!(b.computes(&[("m", k)]), "((((R k) x) xs) b)");
}

// ---- section 9's worked example

#[test]
fn keep_nil_solves_the_index_and_binds_b_again() {
    // n , b : Fin n , q : Id ℕ zero n ⊢ Fin n
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    b.arg("b", fin_n);
    b.st.goal = fin_n;
    b.case(b.p.vec, 0, &[a]);
    b.against(&[n]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ zero by J [b]"]);
    assert_eq!(delta, "b : (Fin zero)");
    assert_eq!(b.show(b.st.goal), "(Fin zero)");
    let zero = b.p.zero_value();
    assert_eq!(b.computes(&[("n", zero)]), "(R b)");
}

#[test]
fn keep_cons_leaves_the_block_out() {
    // n , b , m , x , xs , q : Id ℕ (suc m) n: the block is m; the other fields are bound again
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    b.arg("b", fin_n);
    b.st.goal = fin_n;
    b.case(b.p.vec, 1, &[a]);
    b.against(&[n]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ (suc m) by J [b x xs]"]);
    assert_eq!(delta, "m : ℕ , b : (Fin (suc m)) , x : A , xs : (Vec A m)");
    assert_eq!(b.computes(&[]), "((((R m) b) x) xs)");
}

// ---- section 3's worked example

#[test]
fn zip_cons_solves_the_copy_and_leaves_fields_and_hypothesis_alone() {
    // m , x , xs , h , n° , q : Id ℕ (suc m) n° , w° : Vec B n°
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let (_, bb) = b.p.m.outer("B", b.p.type0);
    let (node, _) = b.case(b.p.vec, 1, &[a]);
    b.entry("h", b.p.nat, Role::Hypothesis { node, field: 2 });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.against(&[n]);
    let vec_n = b.p.vec_ty(bb, n);
    b.arg("w", vec_n);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ (suc m) by J [w]"]);
    assert_eq!(
        delta,
        "m : ℕ , x : A , xs : (Vec A m) , h : ℕ , w : (Vec B (suc m))"
    );
    assert_eq!(b.computes(&[]), "(((((R m) x) xs) h) w)");
}

// ---- section 7's worked example (the inner split)

#[test]
fn le_trans_inner_split() {
    // M , N , P , hp , c , m , n , p : Le m n , f₁ : Id ℕ (suc m) (suc N) , f₂ : Id ℕ (suc n) c
    let mut b = Bench::new();
    let outer = NodeId(9);
    b.arg("M", b.p.nat);
    let n = b.arg("N", b.p.nat);
    b.arg("P", b.p.nat);
    b.entry(
        "hp",
        b.p.nat,
        Role::Hypothesis {
            node: outer,
            field: 2,
        },
    );
    let c = b.entry("c", b.p.nat, Role::Copy { node: outer });
    b.case(b.p.le, 1, &[]);
    let suc_n = b.p.suc_value(n);
    b.against(&[suc_n, c]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "heads [q]",
            "field m ≔ N by J' [n p q]",
            "binder c ≔ (suc n) by J [p]"
        ]
    );
    assert_eq!(
        delta,
        "M : ℕ , N : ℕ , P : ℕ , hp : ℕ , n : ℕ , p : (Le N n)"
    );
    assert_eq!(b.computes(&[]), "((((((R M) N) P) hp) n) p)");
}

// ---- 7.1: One element

#[test]
fn one_element_discharges_and_solves_nothing() {
    // c : (t : ⊤) → E t, at E s: s , t , q : Id ⊤ t s , b
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.top);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    b.p.m.declare_con(e, "c", vec![(t, false)], vec![t_value]);
    let s = b.arg("s", b.p.top);
    b.case(e, 0, &[]);
    b.against(&[s]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["one [b]"]);
    assert_eq!(delta, "s : ⊤ , t : ⊤ , b : ℕ");
    assert_eq!(b.computes(&[]), "(((R s) t) b)");
}

// ---- 7.4, the cycle

/// `c : (m : ℕ) → E m (wrap m)`, at `E n n`.
fn same_twice(b: &mut Bench, wrap: impl Fn(&mut Bench, Val) -> Val) {
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let second = wrap(b, m_value);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, second]);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, n]);
    b.arg("b", b.p.nat);
}

#[test]
fn a_cycle_at_a_live_variable_refutes() {
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ (suc (suc m)) n , b
    let mut b = Bench::new();
    same_twice(&mut b, |b, m| {
        let one = b.p.suc_value(m);
        b.p.suc_value(one)
    });
    let (steps, end) = b.admitted();
    assert_eq!(
        steps,
        ["field m ≔ n by J' [q b]", "cycle n Scrutinee .0.0 [b]"]
    );
    assert_eq!(end, "refuted");
}

// ---- 17.3's whole match (the witness; section 6's worked example)

#[test]
fn a_solution_that_spells_its_variable_goes_in_as_its_witness() {
    // Γ = f : ℕ → ⊤ , g : ⊤ → ℕ. c : (m : ℕ) → E m m at E n (g (f n)).
    let mut b = Bench::new();
    let (to_top, from_top) = (b.p.m.arrow(b.p.nat, b.p.top), b.p.m.arrow(b.p.top, b.p.nat));
    let (_, f) = b.p.m.outer("f", to_top);
    let (_, g) = b.p.m.outer("g", from_top);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
    let n = b.arg("n", b.p.nat);
    let fn_ = ok(b.p.m.apply(f, n));
    let gfn = ok(b.p.m.apply(g, fn_));
    b.case(e, 0, &[]);
    b.against(&[n, gfn]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        ["field m ≔ n by J' [q]", "binder n ≔ (g ⟨⟩) by J' []"]
    );
    assert_eq!(delta, "");
    assert_eq!(b.computes(&[]), "R");
}

// ---- a field on the scrutinee's side; Field passes to Binder

#[test]
fn a_field_on_the_scrutinees_side_is_a_candidate() {
    // c : (m : ℕ) → E (suc m) (suc zero), at E n n
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let suc_m = b.p.suc_value(m_value);
    let zero = b.p.zero_value();
    let one = b.p.suc_value(zero);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, one]);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, n]);
    b.arg("b", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "binder n ≔ (suc m) by J [q b]",
            "heads [b]",
            "binder m ≔ zero by J [b]"
        ]
    );
    assert_eq!(delta, "b : ℕ");
    assert_eq!(b.computes(&[]), "(R b)");
}

#[test]
fn a_bare_field_against_a_later_variable_passes_to_binder() {
    // c : (m : ℕ) → E (suc m) m, at E n b: n ≔ suc m leaves m in front of b; then b ≔ m
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let suc_m = b.p.suc_value(m_value);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![suc_m, m_value]);
    let n = b.arg("n", b.p.nat);
    let bb = b.arg("b", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[n, bb]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        ["binder n ≔ (suc m) by J [b q]", "binder b ≔ m by J []"]
    );
    assert_eq!(delta, "m : ℕ");
    assert_eq!(b.computes(&[]), "(R m)");
}

// ---- 6.3: Σ°

/// `L : ℕ → Type 0`, `l0 : (n : ℕ) → L n`.
fn declare_l(b: &mut Bench) -> SortId {
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let l = b.p.m.declare_data("L", 0, vec![], vec![i]);
    let (n, n_value) = b.p.m.generic("k", b.p.nat);
    b.p.m.declare_con(l, "l0", vec![(n, false)], vec![n_value]);
    l
}

#[test]
fn a_bare_field_against_a_copy_goes_to_binder_by_position() {
    // k , c° , q : Id ℕ k c°: c° ≔ k by J
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    b.against(&[c]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder c ≔ k by J []"]);
    assert_eq!(delta, "k : ℕ");
    assert_eq!(b.computes(&[]), "(R k)");
}

#[test]
fn a_field_over_a_copy_is_solved_with_the_copies_left_out() {
    // k , c° , q : Id ℕ k (suc c°) , z: k ≔ suc c° by J'; c° keeps its place, z is bound again
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let suc_c = b.p.suc_value(c);
    b.against(&[suc_c]);
    b.arg("z", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (suc c) by J' [z]"]);
    assert_eq!(delta, "c : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "((R c) z)");
}

#[test]
fn a_neutral_over_a_copy_is_a_no() {
    // k , c° , q : Id ℕ k (g (suc c°)), g in Γ: read down, the leaf is neutral
    // over a copy, so the base is stuck
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let l = declare_l(&mut b);
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let suc_c = b.p.suc_value(c);
    let g_suc_c = ok(b.p.m.apply(g, suc_c));
    b.against(&[g_suc_c]);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::Field { .. }));
    assert!(matches!(stuck.arose, Arose::Split));
    let chosen = stuck.chosen.expect("f was chosen").var;
    assert_eq!(b.name(chosen), "k");
    // with no copy in it the same side lives before k
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let l = declare_l(&mut b);
    let a = b.arg("a", b.p.nat);
    let (node, _) = b.case(l, 0, &[]);
    b.entry("c", b.p.nat, Role::Copy { node });
    let ga = ok(b.p.m.apply(g, a));
    b.against(&[ga]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (g a) by J' []"]);
    assert_eq!(delta, "a : ℕ , c : ℕ");
}

// ---- 11.7: a `rec` node's equations

#[test]
fn a_rec_nodes_bare_index_solves_the_copy() {
    // y , y' , H , n° , q : Id ℕ y n°: both are live variables, and the later is solved, by J
    let mut b = Bench::new();
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    b.arg("v", b.p.nat);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.equation(node, b.p.nat, y, n, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ y by J []"]);
    assert_eq!(delta, "y : ℕ , v : ℕ , H : ℕ");
    assert_eq!(b.computes(&[]), "(((R y) v) H)");
}

#[test]
fn a_rec_nodes_constructor_form_solves_the_index_variable_with_the_copies_left_out() {
    // y , y' : Vec A y , H , n° , q : Id ℕ y (suc n°) , z: y ≔ suc n° by J', which binds y' and H again
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", b.p.nat, Role::Index { node, position: 0 });
    let vec_y = b.p.vec_ty(a, y);
    b.arg("v", vec_y);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let suc_n = b.p.suc_value(n);
    b.equation(node, b.p.nat, y, suc_n, None, 0);
    b.arg("z", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder y ≔ (suc n) by J' [v H z]"]);
    assert_eq!(delta, "n : ℕ , v : (Vec A (suc n)) , H : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "((((R n) v) H) z)");
}

// ---- 7.8: the refusals

#[test]
fn heads_at_an_indexed_family_go_if_the_constructor_is_invertible() {
    // Id (Fin (suc k)) (fs k i) (fs k j): 7.3
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let k = b.arg("k", b.p.nat);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k]);
    let (i, j) = (b.arg("i", fin_k), b.arg("j", fin_k));
    let suc_k = b.p.suc_value(k);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![suc_k]);
    let (v, u) = (
        b.p.m.con_value(b.p.fs, vec![k, i]),
        b.p.m.con_value(b.p.fs, vec![k, j]),
    );
    b.equation(node, fin, v, u, None, 0);
    assert_eq!(b.run().ok().expect("two steps").0.len(), 2);
    // Id (Id ℕ k k) refl refl
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let k = b.arg("k", b.p.nat);
    let (id, refl) = (b.p.m.id_type(0, b.p.nat, k, k), b.p.m.refl_at(b.p.nat, k));
    b.equation(node, id, refl, refl, None, 0);
    let stuck = b.stuck();
    let StuckAt::NoStep {
        target_head,
        scrutinee_head,
        near,
        ..
    } = stuck.at
    else {
        panic!("expected StuckAt::NoStep")
    };
    assert!(target_head == ValueKind::Con && scrutinee_head == ValueKind::Con && near.is_none());
    assert!(stuck.chosen.is_none() && stuck.constructor.is_none());
    // what is near is sought in the second run
    b.p.m.second_run = true;
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::NoStep {
            near: Some(Near::HeadsAtAnIndexedFamily),
            ..
        }
    ));
}

#[test]
fn a_crossing_is_stuck() {
    // w , z , q : Id ℕ (g z) w, g in Γ: the solution needs z, which is bound after w, and hangs on it only through a head of Γ
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let gz = ok(b.p.m.apply(g, z));
    b.equation(node, b.p.nat, gz, w, None, 0);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::BinderCrossing { near: None, .. }
    ));
    let chosen = stuck.chosen.expect("w was chosen").var;
    assert_eq!(b.name(chosen), "w");
}

#[test]
fn no_other_direction_is_tried() {
    // 15.5's text: c , n , y : a pretype over n , e : Id ℕ c n. Both sides are live variables, so Binder
    // takes the later, n; its premise fails at y; c, which could be solved, is not tried
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let c = b.arg("c", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let over_n = b.p.m.arrow(fin_n, pre);
    b.arg("y", over_n);
    b.equation(node, b.p.nat, c, n, None, 0);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "y");
    let chosen = stuck.chosen.expect("w was chosen").var;
    assert_eq!(b.name(chosen), "n");
}

#[test]
fn one_variable_on_both_sides_is_deletion_which_is_not_taken() {
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let a = b.arg("a", b.p.nat);
    b.equation(node, b.p.nat, a, a, None, 0);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::BinderCrossing {
            near: Some(Near::TheSidesAreOne),
            ..
        }
    ));
}

#[test]
fn a_blocks_field_typed_over_w_cannot_be_left_out() {
    // D (n : ℕ) : ℕ → Type 0 ; c : (i : Fin n) → D n (g i). At x : D n n: n , i : Fin n , q : Id ℕ (g i) n
    let mut b = Bench::new();
    let (n0, n0_value) = b.p.m.generic("n", b.p.nat);
    let (i0, _) = b.p.m.generic("i", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![n0], vec![i0]);
    let fin_n0 = b.p.m.data_value(b.p.fin, vec![], vec![n0_value]);
    let (f, f_value) = b.p.m.generic("i", fin_n0);
    let to_nat = b.p.m.arrow(fin_n0, b.p.nat);
    let (_, g) = b.p.m.outer("g", to_nat);
    let gi = ok(b.p.m.apply(g, f_value));
    b.p.m.declare_con(d, "c", vec![(f, false)], vec![gi]);
    let n = b.arg("n", b.p.nat);
    b.case(d, 0, &[n]);
    b.against(&[n]);
    let stuck = b.stuck();
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "i");
}

#[test]
fn what_stays_over_the_solved_variable_is_stuck() {
    // n , e : Fin n → Pre , q : Id ℕ zero n
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let partial = b.p.m.arrow(fin_n, pre);
    b.arg("e", partial);
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, n, None, 0);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "e");
}

#[test]
fn what_stays_and_does_not_depend_keeps_its_place() {
    // n , z , e : ℕ → Pre , q : Id ℕ zero n: e stays as it is; z is bound again, and so comes to stand after e
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let n = b.arg("n", b.p.nat);
    b.arg("z", b.p.nat);
    let pre = b.p.m.pretype();
    let partial = b.p.m.arrow(b.p.nat, pre);
    b.arg("e", partial);
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, n, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ zero by J [z]"]);
    assert_eq!(delta, "e : ((_ : ℕ) → Pre) , z : ℕ");
    assert_eq!(b.computes(&[]), "((R e) z)");
}

// ---- 7.2 and 8.2

/// A family with one index, at `index`, and one constructor `c`, whose fields and target `make` gives.
fn family(b: &mut Bench, index: Val, make: impl FnOnce(&mut Bench) -> (Vec<VarId>, Val)) -> SortId {
    let (i, _) = b.p.m.generic("i", index);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i]);
    let (fields, target) = make(b);
    let fields = fields.into_iter().map(|f| (f, false)).collect();
    b.p.m.declare_con(e, "c", fields, vec![target]);
    e
}

#[test]
fn section_8s_worked_example() {
    // c2 : (m : ℕ) → E2 (zero , m) ; r1 p (c2 m) = m. Case: p , m , q : Id (ℕ × ℕ) (zero , m) p
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let e2 = family(&mut b, pair, |b| {
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        let zero = b.p.zero_value();
        (vec![m], b.p.m.tuple_value(vec![zero, m_value]))
    });
    let p = b.arg("p", pair);
    let (_, fields) = b.case(e2, 0, &[]);
    b.against(&[p]);
    let (steps, delta) = b.admitted();
    // Binder at the record type: u IS p; the block, m, is left out; p is solved whole, and is not opened.
    assert_eq!(steps, ["binder p ≔ ⟨zero , m⟩ by J []"]);
    assert_eq!(delta, "m : ℕ");
    // at p := (zero , m) the leaf reads m
    let zero = b.p.zero_value();
    let at = b.p.m.tuple_value(vec![zero, fields[0]]);
    assert_eq!(b.computes(&[("p", at)]), "(R m)");
}

#[test]
fn a_record_of_two_fields_goes_field_by_field() {
    // c : (a d : ℕ) → E (a , d), at E (x , y): x , y , a , d , q , k (Ξ = k)
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let e = family(&mut b, pair, |b| {
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        (vec![a, d], b.p.m.tuple_value(vec![a_value, d_value]))
    });
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    b.case(e, 0, &[]);
    let xy = b.p.m.tuple_value(vec![x, y]);
    b.against(&[xy]);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "record [k]",
            "field a ≔ x by J' [d q k]",
            "field d ≔ y by J' [k]"
        ]
    );
    assert_eq!(delta, "x : ℕ , y : ℕ , k : ℕ");
    assert_eq!(b.computes(&[]), "(((R x) y) k)");
}

#[test]
fn a_record_of_three_fields_takes_one_field_and_the_rest_twice() {
    // c : (a d e : ℕ) → E (a , d , e), at E (x , y , z): the places of the later parts go by the record's own fields
    let mut b = Bench::new();
    let e = three_fields(&mut b);
    let [x, y, z] = ["x", "y", "z"].map(|name| b.arg(name, b.p.nat));
    b.case(e, 0, &[]);
    let xyz = b.p.m.tuple_value(vec![x, y, z]);
    b.against(&[xyz]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "record []",
            "field a ≔ x by J' [d e q]",
            "record []",
            "field d ≔ y by J' [e q]",
            "field e ≔ z by J' []"
        ]
    );
    assert_eq!(delta, "x : ℕ , y : ℕ , z : ℕ");
    assert_eq!(b.computes(&[]), "(((R x) y) z)");
}

/// c : (a d e : ℕ) → E (a , d , e).
fn three_fields(b: &mut Bench) -> SortId {
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    family(b, triple, |b| {
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        let (e, e_value) = b.p.m.generic("e", b.p.nat);
        let target = b.p.m.tuple_value(vec![a_value, d_value, e_value]);
        (vec![a, d, e], target)
    })
}

#[test]
fn a_variable_against_a_tuple_of_three_fields_is_solved_whole() {
    // The same c, at E t: Binder at the record type, with the block a d e left out
    let mut b = Bench::new();
    let e = three_fields(&mut b);
    let triple = b.p.m.sigma_value(vec![b.p.nat, b.p.nat, b.p.nat]);
    let t = b.arg("t", triple);
    let (_, fields) = b.case(e, 0, &[]);
    b.against(&[t]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder t ≔ ⟨a , d , e⟩ by J []"]);
    assert_eq!(delta, "a : ℕ , d : ℕ , e : ℕ");
    let at = b.p.m.tuple_value(fields);
    assert_eq!(b.computes(&[("t", at)]), "(((R a) d) e)");
}

#[test]
fn a_component_of_a_dependent_record_is_solved_once_its_variable_is_opened() {
    // p : (n : ℕ) × Fin n , q : Id ℕ zero (p.0) , k: the later component and k are bound again
    let mut b = Bench::new();
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let (i, _) = b.p.m.generic("i", fin_n);
    let sigma = b.p.m.declare_record("Σ", 0, vec![], vec![n, i]);
    let sigma_ty = b.p.m.record_value(sigma, vec![]);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", sigma_ty);
    let first = b.p.m.field(sigma, 0);
    let p0 = ok(b.p.m.project(p, first));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, p0, None, 0);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open p [q k]", "binder n ≔ zero by J [i k]"]);
    assert_eq!(delta, "i : (Fin zero) , k : ℕ");
    assert_eq!(b.computes(&[]), "((R p.1) k)");
}

#[test]
fn a_field_at_a_record_type_is_opened_where_a_bare_place_holds_its_component() {
    // c : (m : ℕ × ℕ) → E (m.0), at E zero: m , q : Id ℕ (m.0) zero
    let mut b = Bench::new();
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let (m, m_value) = b.p.m.generic("m", pair);
        let first = b.p.m.field(b.p.pair, 0);
        (vec![m], ok(b.p.m.project(m_value, first)))
    });
    b.case(e, 0, &[]);
    let zero = b.p.zero_value();
    b.against(&[zero]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open m [q]", "field c0 ≔ zero by J' [c1]"]);
    assert_eq!(delta, "c1 : ℕ");
    assert_eq!(b.computes(&[]), "(R m.1)");
}

#[test]
fn a_refusal_in_8_2_says_that_it_arose_at_an_opening() {
    // p , z , q : Id ℕ (g z) (p.0), g in Γ: a crossing, told after the opening, with the component's path
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", pair);
    let z = b.arg("z", b.p.nat);
    let first = b.p.m.field(b.p.pair, 0);
    let p0 = ok(b.p.m.project(p, first));
    let gz = ok(b.p.m.apply(g, z));
    b.equation(node, b.p.nat, gz, p0, None, 0);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![first]));
}

// ---- Law 2 (1.3, 7.11): the base and an instance take the same steps, and M' ≡ M[σ]

#[test]
fn field_fires_on_its_bare_place_at_the_base_and_at_the_instance() {
    // Section 2's worked example: `h a n ≗ k`, k a field at a bare place, h and a in Γ. At
    // h := λ _ n. n the scrutinee's side, *other* at the base, IS n.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let binary = b.p.m.arrow(b.p.nat, endo);
    let (h_var, h) = b.p.m.outer("h", binary);
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let l = declare_l(&mut b);
    let n = b.arg("n", b.p.nat);
    b.case(l, 0, &[]);
    let ha = ok(b.p.m.apply(h, a));
    let han = ok(b.p.m.apply(ha, n));
    b.against(&[han]);
    b.arg("z", b.p.nat);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (y, y_value) = b.p.m.generic("y", b.p.nat);
    let inner = b.p.m.lam_value(y, y_value);
    let second = b.p.m.lam_value(x, inner);
    let (base, m, m_prime) = b.law_2(&[(h_var, second)]);
    assert_eq!(base, ["field k ≔ ((h a) n) by J' [z]"]);
    // A control on the check itself: at another σ, h := λ _ _. zero, the base's term is a J' at another
    // solution, stuck on the same equation, and M' does not convert with it.
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let zero = b.p.zero_value();
    let inner = b.p.m.lam_value(y, zero);
    let constant = b.p.m.lam_value(x, inner);
    let elsewhere = ok(b.p.m.instance(m, &[(h_var, constant)]));
    assert!(ok(judge::converts(&mut b.p.m, m_prime, elsewhere, b.p.nat)).is_err());
}

#[test]
fn a_field_on_the_targets_side_is_no_candidate_though_the_side_becomes_it() {
    // `E (g : ℕ → ℕ) : ℕ → Type 0`, `c : (m : ℕ) → E g (g m)`, at `E g n`: as
    // declared, at a generic g, the place is not bare, whatever is put for g. At g := id the target's side
    // IS the field m: Field goes by the declared place, and says no; a field on the target's side is no
    // candidate of Binder's: so n is solved, as at the base.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (g0, g0_value) = b.p.m.generic("g", endo);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![g0], vec![i]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let gm = ok(b.p.m.apply(g0_value, m_value));
    b.p.m.declare_con(e, "c", vec![(m, false)], vec![gm]);
    let (g_var, g) = b.p.m.outer("g", endo);
    let n = b.arg("n", b.p.nat);
    b.arg("z", b.p.nat);
    b.case(e, 0, &[g]);
    b.against(&[n]);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let id = b.p.m.lam_value(x, x_value);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(base, ["binder n ≔ (g m) by J [z]"]);
}

// ---- stops: no rule treats *waits* as *none* (2.11); a limit is no refusal of the text's (18.5)

#[test]
fn a_side_that_waits_on_a_metavariable_makes_the_match_wait() {
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    b.case(l, 0, &[]);
    let meta = b.p.m.meta(MetaId(3));
    b.against(&[meta]);
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("expected a refusal")
    };
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
        panic!("expected Why::WaitsOn")
    };
    // Refute's guard is the first that names a side's head form at ℕ.
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Refute, Premise::ValueHead));
}

#[test]
fn a_limit_is_told_as_a_limit() {
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let n = b.arg("n", b.p.nat);
    b.case(l, 0, &[]);
    b.against(&[n]);
    b.p.m.fuel = 0;
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("the limit is met")
    };
    assert!(matches!(failed.into_parts().0, Why::Limit { .. }));
}

// ---- a position that is not plain; no merging

#[test]
fn an_equation_at_a_dependent_index_is_homogeneous_when_it_comes_in_hand() {
    // P : (n : ℕ) → Fin n → Type 0 ; p : (m : ℕ) (j : Fin m) → P m j, at P n i:
    // n , i , m , j , q₁ : Id ℕ m n , q₂ : Id (Fin n) (J ℕ m (λ k _. Fin k) j n q₁) i
    let mut b = Bench::new();
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let fin_y = b.p.m.data_value(b.p.fin, vec![], vec![y1_value]);
    let (y2, _) = b.p.m.generic("z", fin_y);
    let family = b.p.m.declare_data("P", 0, vec![], vec![y1, y2]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![m_value]);
    let (j, j_value) = b.p.m.generic("j", fin_m);
    b.p.m.declare_con(
        family,
        "p",
        vec![(m, false), (j, false)],
        vec![m_value, j_value],
    );
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let i = b.arg("i", fin_n);
    b.case(family, 0, &[]);
    b.against(&[n, i]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field m ≔ n by J' [j q]", "field j ≔ i by J' []"]);
    assert_eq!(delta, "n : ℕ , i : (Fin n)");
    assert_eq!(b.computes(&[]), "((R n) i)");
}

#[test]
fn a_place_that_held_a_solved_field_holds_a_solved_field() {
    // E (F : ℕ → Type 0) : (y : ℕ) → F y → F y → Type 0 ; c : (f : ℕ) (m : F (suc f)) → E F (suc f) m m,
    // at E (λ _. ℕ) n (h n) y, h in Γ: y , n , f , m , q₁ , q₂ , q₃
    let mut b = Bench::new();
    let to_type = b.p.m.arrow(b.p.nat, b.p.type0);
    let (ff, ff_value) = b.p.m.generic("F", to_type);
    let (y1, y1_value) = b.p.m.generic("y", b.p.nat);
    let f_y = ok(b.p.m.apply(ff_value, y1_value));
    let (y2, _) = b.p.m.generic("z", f_y);
    let (y3, _) = b.p.m.generic("w", f_y);
    let e = b.p.m.declare_data("E", 0, vec![ff], vec![y1, y2, y3]);
    let (f, f_value) = b.p.m.generic("f", b.p.nat);
    let suc_f = b.p.suc_value(f_value);
    let f_suc_f = ok(b.p.m.apply(ff_value, suc_f));
    let (m, m_value) = b.p.m.generic("m", f_suc_f);
    b.p.m.declare_con(
        e,
        "c",
        vec![(f, false), (m, false)],
        vec![suc_f, m_value, m_value],
    );
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, h) = b.p.m.outer("h", endo);
    let (x, _) = b.p.m.generic("_", b.p.nat);
    let constant = b.p.m.lam_value(x, b.p.nat);
    let y = b.arg("y", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let hn = ok(b.p.m.apply(h, n));
    b.case(e, 0, &[constant]);
    b.against(&[n, hn, y]);
    let (steps, delta) = b.admitted();
    // the third equation's place is bare, and its field is solved: Binder at y, with f left out
    assert_eq!(
        steps,
        [
            "binder n ≔ (suc f) by J [m q q]",
            "field m ≔ (h (suc f)) by J' [q]",
            "binder y ≔ (h (suc f)) by J []"
        ]
    );
    assert_eq!(delta, "f : ℕ");
    assert_eq!(b.computes(&[]), "(R f)");
}

// ---- 3.7: a field that One element has left unsolved is out of later blocks

#[test]
fn a_field_that_one_element_has_left_is_bound_again_by_a_later_binder() {
    // c : (t : ⊤) (m : ℕ) → E t (g t m), at E s n: s , n , t , m , q₁ : Id ⊤ t s , q₂ : Id ℕ (g t m) n
    let mut b = Bench::new();
    let from_nat = b.p.m.arrow(b.p.nat, b.p.nat);
    let binary = b.p.m.arrow(b.p.top, from_nat);
    let (_, g) = b.p.m.outer("g", binary);
    let (i, _) = b.p.m.generic("i", b.p.top);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (t, t_value) = b.p.m.generic("t", b.p.top);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    let gt = ok(b.p.m.apply(g, t_value));
    let gtm = ok(b.p.m.apply(gt, m_value));
    b.p.m
        .declare_con(e, "c", vec![(t, false), (m, false)], vec![t_value, gtm]);
    let s = b.arg("s", b.p.top);
    let n = b.arg("n", b.p.nat);
    b.case(e, 0, &[]);
    b.against(&[s, n]);
    let (steps, delta) = b.admitted();
    // the declared target names t and m at the second place; t is out of the block, so the J binds it
    // again, and the solution, which spells it, goes in as its witness
    assert_eq!(steps, ["one [q]", "binder n ≔ ((g ⟨⟩) m) by J [t]"]);
    assert_eq!(delta, "s : ⊤ , m : ℕ , t : ⊤");
    assert_eq!(b.computes(&[]), "(((R s) m) t)");
}

// ---- 7.4's search

#[test]
fn a_cycle_is_refuted_though_an_entry_that_stays_is_typed_over_its_variable() {
    // D : ℕ → ℕ → Type 0 ; c : (m : ℕ) → D m m ; f i n d y = elim d [ ] at d : D n (suc n), y a pretype over n:
    // n , m , q₁ : Id ℕ m n , q₂ : Id ℕ m (suc n) , y. Refute's own premise has q in hand, and y's type lives
    // before q; the search's copy wants no premise
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(d, "c", vec![(m, false)], vec![m_value, m_value]);
    let n = b.arg("n", b.p.nat);
    b.case(d, 0, &[]);
    let suc_n = b.p.suc_value(n);
    b.against(&[n, suc_n]);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let pre = b.p.m.pretype();
    let over_n = b.p.m.arrow(fin_n, pre);
    b.arg("y", over_n);
    let (steps, end) = b.admitted();
    assert_eq!(steps, ["field m ≔ n by J' [q]", "cycle n Target .0 []"]);
    assert_eq!(end, "refuted");
}

/// `data T = lf | nd T T | tg ℕ T`.
fn declare_tree(b: &mut Bench) -> (Val, [ConId; 3]) {
    let sort = b.p.m.declare_data("T", 0, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let lf = b.p.m.declare_con(sort, "lf", vec![], vec![]);
    let (l, _) = b.p.m.generic("l", ty);
    let (r, _) = b.p.m.generic("r", ty);
    let nd =
        b.p.m
            .declare_con(sort, "nd", vec![(l, false), (r, false)], vec![]);
    let (k, _) = b.p.m.generic("k", b.p.nat);
    let (t, _) = b.p.m.generic("t", ty);
    let tg =
        b.p.m
            .declare_con(sort, "tg", vec![(k, false), (t, false)], vec![]);
    (ty, [lf, nd, tg])
}

#[test]
fn the_search_passes_over_what_lives_before_x() {
    // x ≗ nd (g a) x, g and a in Γ: the sibling lives before x
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let into = b.p.m.arrow(b.p.nat, ty);
    let (_, g) = b.p.m.outer("g", into);
    let (_, a) = b.p.m.outer("a", b.p.nat);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let ga = ok(b.p.m.apply(g, a));
    let t = b.p.m.con_value(nd, vec![ga, x]);
    b.equation(node, ty, t, x, None, 0);
    let (steps, _) = b.admitted();
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
}

#[test]
fn a_field_that_is_none_of_the_four_kinds_ends_the_search() {
    // x ≗ nd (g x) x: at g := id the first path would move, so the guard says no; Binder is stuck
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let endo = b.p.m.arrow(ty, ty);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let gx = ok(b.p.m.apply(g, x));
    let t = b.p.m.con_value(nd, vec![gx, x]);
    b.equation(node, ty, t, x, None, 0);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn a_field_that_is_searched_and_holds_nothing_is_followed_by_the_next() {
    // x , z , q : x ≗ nd (tg z lf) x: the first field names z, so it does not live before x; it has a head
    // constructor, and its one recursive field is passed over: nothing found there; the next field IS x
    let mut b = Bench::new();
    let (ty, [lf, nd, tg]) = declare_tree(&mut b);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", ty);
    let z = b.arg("z", b.p.nat);
    let leaf = b.p.m.con_value(lf, vec![]);
    let tagged = b.p.m.con_value(tg, vec![z, leaf]);
    let t = b.p.m.con_value(nd, vec![tagged, x]);
    b.equation(node, ty, t, x, None, 0);
    let (steps, _) = b.admitted();
    assert_eq!(steps, ["cycle x Scrutinee .1 []"]);
}

// ---- 8.2, further

#[test]
fn an_opening_goes_along_a_path_of_two_and_opens_nothing_off_it() {
    // p : (ℕ × ℕ) × ℕ , q : Id ℕ zero (p.0.1) , k
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let outer = b.p.pair_ty(pair, b.p.nat);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", outer);
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let p0 = ok(b.p.m.project(p, first));
    let p01 = ok(b.p.m.project(p0, second));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, p01, None, 0);
    b.arg("k", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "open p [q k]",
            "open c0 [c1 q k]",
            "binder c1 ≔ zero by J [c1 k]"
        ]
    );
    assert_eq!(delta, "c0 : ℕ , c1 : ℕ , k : ℕ");
    assert_eq!(b.computes(&[]), "(((R p.0.0) p.1) k)");
}

/// `D (k : ℕ) : ℕ → Type 0`, `c : (i : Fin k) → D k (g i)`, g in Γ at `Fin k → ℕ`, where k is
/// the declaration's own generic k.
fn a_block_over_the_parameter(b: &mut Bench) -> SortId {
    let (k, k_value) = b.p.m.generic("k", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let d = b.p.m.declare_data("D", 0, vec![k], vec![y]);
    let fin_k = b.p.m.data_value(b.p.fin, vec![], vec![k_value]);
    let (i, i_value) = b.p.m.generic("i", fin_k);
    let to_nat = b.p.m.arrow(fin_k, b.p.nat);
    let (_, g) = b.p.m.outer("g", to_nat);
    let gi = ok(b.p.m.apply(g, i_value));
    b.p.m.declare_con(d, "c", vec![(i, false)], vec![gi]);
    d
}

#[test]
fn binders_premises_on_the_block_are_asked_of_p_before_it_is_opened() {
    // x : D (p.0) (p.1): p , i : Fin (p.0) , q : Id ℕ (g i) (p.1). The component p.1 is the one solved; the
    // block's field is typed over p.0. Asked of p, as 8.2, 1 has it, that is a no; asked of the component
    // after the opening it would be a yes
    let mut b = Bench::new();
    let d = a_block_over_the_parameter(&mut b);
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let p = b.arg("p", pair);
    let (first, second) = (b.p.m.field(b.p.pair, 0), b.p.m.field(b.p.pair, 1));
    let (p0, p1) = (ok(b.p.m.project(p, first)), ok(b.p.m.project(p, second)));
    b.case(d, 0, &[p0]);
    b.against(&[p1]);
    let stuck = b.stuck();
    let StuckAt::LeftOut { entry, .. } = stuck.at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "i");
    assert!(matches!(stuck.arose, Arose::Opening(path) if path == vec![second]));
    let chosen = stuck.chosen.expect("p was chosen").var;
    assert_eq!(b.name(chosen), "p");
}

#[test]
fn the_opening_asks_what_stays_under_the_copy_of_all_that_it_binds_again() {
    // p , m , q : Id ℕ (g m) (p.0) , e : a pretype over m. Binder's premise 1 leaves the block, m, out of its
    // copy, and says yes; the opening binds m again, so e would be typed over m's old binder
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let (m, m_value) = b.p.m.generic("m", b.p.nat);
        (vec![m], ok(b.p.m.apply(g, m_value)))
    });
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let p = b.arg("p", pair);
    let first = b.p.m.field(b.p.pair, 0);
    let p0 = ok(b.p.m.project(p, first));
    let (_, fields) = b.case(e, 0, &[]);
    b.against(&[p0]);
    let fin_m = b.p.m.data_value(b.p.fin, vec![], vec![fields[0]]);
    let pre = b.p.m.pretype();
    let over_m = b.p.m.arrow(fin_m, pre);
    b.arg("e", over_m);
    let stuck = b.stuck();
    let StuckAt::Stays { entry, .. } = stuck.at else {
        panic!("expected StuckAt::Stays")
    };
    assert_eq!(b.name(entry.var), "e");
    assert!(matches!(stuck.arose, Arose::Opening(_)));
}

#[test]
fn at_a_component_of_a_field_that_fields_other_components_are_bound_again() {
    // 3.7: c : (m : ℕ × ℕ) → E (g m); an equation of the case, at that place, whose scrutinee's side IS m.0:
    // the block would hold m; with m opened and its component solved, the other component is bound again
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let into = b.p.m.arrow(pair, b.p.nat);
    let (_, g) = b.p.m.outer("g", into);
    let nat = b.p.nat;
    let e = family(&mut b, nat, |b| {
        let pair = b.p.pair_ty(b.p.nat, b.p.nat);
        let (m, m_value) = b.p.m.generic("m", pair);
        (vec![m], ok(b.p.m.apply(g, m_value)))
    });
    let (node, fields) = b.case(e, 0, &[]);
    let first = b.p.m.field(b.p.pair, 0);
    let m0 = ok(b.p.m.project(fields[0], first));
    let zero = b.p.zero_value();
    b.equation(node, b.p.nat, zero, m0, Some(TargetPlace::index(0)), 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["open m [q]", "binder c0 ≔ zero by J [c1]"]);
    assert_eq!(delta, "c1 : ℕ");
}

#[test]
fn a_rec_nodes_index_at_a_record_type_is_solved_whole() {
    // 11.7: y ≃ (n° , suc m°): y : ℕ × ℕ , v , H , n° , m° , q. Binder at the node's index variable, at the record type, with
    // the node's own Σ° left out: the other side is read down to its leaves, which ARE copies (6.3)
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", pair, Role::Index { node, position: 0 });
    b.arg("v", b.p.nat);
    b.entry("H", b.p.nat, Role::Below { node });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let m = b.entry("m", b.p.nat, Role::Copy { node });
    let suc_m = b.p.suc_value(m);
    let index = b.p.m.tuple_value(vec![n, suc_m]);
    b.equation(node, pair, y, index, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder y ≔ ⟨n , (suc m)⟩ by J' [v H]"]);
    assert_eq!(delta, "n : ℕ , m : ℕ , v : ℕ , H : ℕ");
}

// ---- 6.3's reading down, further

#[test]
fn the_other_side_is_read_down_through_a_constructor_and_a_record() {
    // W = w (ℕ × ℕ) ; l0 at W: k , c° , q : Id W k (w (c° , zero)): the leaves are a copy and a closed value
    let mut b = Bench::new();
    let pair = b.p.pair_ty(b.p.nat, b.p.nat);
    let sort = b.p.m.declare_data("W", 0, vec![], vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let (f, _) = b.p.m.generic("f", pair);
    let w = b.p.m.declare_con(sort, "w", vec![(f, false)], vec![]);
    let l = family(&mut b, ty, |b| {
        let (k, k_value) = b.p.m.generic("k", ty);
        (vec![k], k_value)
    });
    let (node, _) = b.case(l, 0, &[]);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let zero = b.p.zero_value();
    let tuple = b.p.m.tuple_value(vec![c, zero]);
    let side = b.p.m.con_value(w, vec![tuple]);
    b.against(&[side]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ (w ⟨c , zero⟩) by J' []"]);
    assert_eq!(delta, "c : ℕ");
}

#[test]
fn a_whole_side_that_is_a_copy_before_the_field_is_case_2() {
    // c° , k , q : Id ℕ k c°: an earlier step has left the copy in front of the field
    let mut b = Bench::new();
    let l = declare_l(&mut b);
    let node = NodeId(0);
    let c = b.entry("c", b.p.nat, Role::Copy { node });
    let (made, _) = b.case(l, 0, &[]);
    assert!(made == node);
    b.against(&[c]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field k ≔ c by J' []"]);
    assert_eq!(delta, "c : ℕ");
}

#[test]
fn a_field_against_itself_is_deletion_too() {
    // c : (m : ℕ) → E m m, `ind` at y : E n n with n in the reach: m , n° , q₁ : Id ℕ m n° , q₂ : Id ℕ m n°.
    // n° ≔ m by Binder; then m ≗ m at a bare place: Field, case 2, and no refusal says "declare m before m"
    let mut b = Bench::new();
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", b.p.nat);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m_value, m_value]);
    let (node, _) = b.case(e, 0, &[]);
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    b.against(&[n, n]);
    let stuck = b.stuck();
    assert!(matches!(
        stuck.at,
        StuckAt::Field {
            near: Some(Near::TheSidesAreOne),
            ..
        }
    ));
}

#[test]
fn a_cycle_after_a_binder_and_a_field() {
    // X (F : Type 0) (G : Tr → F) : F → Tr → Tr → Type 0 ;
    // c : (m k : Tr) → X F G (G m) k (nd m k), at X F G w x x, F and G in Γ
    let mut b = Bench::new();
    let (ty, [_, nd, _]) = declare_tree(&mut b);
    let (f0, f0_value) = b.p.m.generic("F", b.p.type0);
    let into = b.p.m.arrow(ty, f0_value);
    let (g0, g0_value) = b.p.m.generic("G", into);
    let (y1, _) = b.p.m.generic("y", f0_value);
    let (y2, _) = b.p.m.generic("z", ty);
    let (y3, _) = b.p.m.generic("w", ty);
    let x_sort = b.p.m.declare_data("X", 0, vec![f0, g0], vec![y1, y2, y3]);
    let (m, m_value) = b.p.m.generic("m", ty);
    let (k, k_value) = b.p.m.generic("k", ty);
    let gm = ok(b.p.m.apply(g0_value, m_value));
    let nd_mk = b.p.m.con_value(nd, vec![m_value, k_value]);
    b.p.m.declare_con(
        x_sort,
        "c",
        vec![(m, false), (k, false)],
        vec![gm, k_value, nd_mk],
    );
    let (_, f) = b.p.m.outer("F", b.p.type0);
    let into = b.p.m.arrow(ty, f);
    let (_, g) = b.p.m.outer("G", into);
    let w = b.arg("w", f);
    let x = b.arg("x", ty);
    b.case(x_sort, 0, &[f, g]);
    b.against(&[w, x, x]);
    let (steps, end) = b.admitted();
    assert_eq!(
        steps,
        [
            "binder w ≔ (G m) by J [x k q q]",
            "field k ≔ x by J' [q]",
            "cycle x Scrutinee .1 []"
        ]
    );
    assert_eq!(end, "refuted");
}

// ---- a whole function, through the tree (21.2.30)

/// Compiles the functions of a text, on the model; a refusal by its variant's name. A statement of the text (`s : … → Id T a b` with
/// `s … = refl`) is held by conversion at open arguments: one that does not hold is told by its name.
fn compiled(text: &str) -> Result<(), String> {
    let mut p = crate::model::read::Program::new();
    let serve: crate::model::read::Serve = std::rc::Rc::new(crate::rec::serve);
    let mut compile = |m: &mut crate::model::Model, f: &crate::text::Function<M>| {
        crate::tree::compile(m, f).map_err(|ended| match ended {
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Stopped(_) => "a stop".to_owned(),
        })
    };
    p.read(text, &serve, &mut compile)?;
    match p.statements.iter().find(|(_, holds)| !holds) {
        Some((name, _)) => Err(format!("`{name}` does not hold by refl")),
        None => Ok(()),
    }
}

/// The left-hand sides of an AVL tree's right rotation. The goal and the bodies are cut down to ℕ and zero,
/// which the equations do not read.
const ROT_R: &str = r##"
abbrev pub rotR : {n : ℕ} → Avl (suc (suc n)) → ℕ → Avl n → ℕ
rotR (node lh a x b) y c = zero
rotR (node eq a x b) y c = zero
rotR (node rh a x (node lh b z d)) y c = zero
rotR (node rh a x (node eq b z d)) y c = zero
rotR (node rh a x (node rh b z d)) y c = zero"##;

#[test]
fn a_solved_fields_solution_is_not_in_the_block_and_is_left_alone_all_the_same() {
    // In the fifth clause's inner case rh : {k : ℕ} → Bal k (suc k) (suc k), at Bal l r n: k ≔ l (Field);
    // r ≔ suc l; then suc l ≗ n, n the root's first variable. The block of that place is k, which is solved
    // (3.7), and nothing is merged (7.5): l, a field of the ENCLOSING case, is bound after n: a crossing. The side hangs on
    // l through a constructor, at every instance: l is left alone where it stands (6.3's third left-out).
    let text = r##"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Bal : ℕ → ℕ → ℕ → Type 0 where
  lh : {n : ℕ} → Bal (suc n) n (suc n)
  eq : {n : ℕ} → Bal n n n
  rh : {n : ℕ} → Bal n (suc n) (suc n)
pub data Avl : ℕ → Type 0 where
  leaf : Avl zero
  node : {l r h : ℕ} → Bal l r h → Avl l → ℕ → Avl r → Avl (suc h)"##
        .to_owned()
        + ROT_R;
    assert_eq!(compiled(&text), Ok(()));
}

#[test]
fn with_the_height_first_the_rotation_is_admitted() {
    // With the height as the first index, `Bal h l r`, suc k ≗ n comes first, with k in the block.
    let text = r##"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Bal : ℕ → ℕ → ℕ → Type 0 where
  lh : {n : ℕ} → Bal (suc n) (suc n) n
  eq : {n : ℕ} → Bal n n n
  rh : {n : ℕ} → Bal (suc n) n (suc n)
pub data Avl : ℕ → Type 0 where
  leaf : Avl zero
  node : {l r h : ℕ} → Bal h l r → Avl l → ℕ → Avl r → Avl (suc h)"##
        .to_owned()
        + ROT_R;
    assert_eq!(compiled(&text), Ok(()));
}

#[test]
fn a_neutral_over_a_copy_and_a_field_typed_over_it_is_stuck_at_field() {
    // a ≔ suc c° ; j° ≔ toℕ (suc c°) b ; then, at the third
    // index, d ≗ toℕ (suc c°) b: Field, whose other side names c° and b : Fin (suc c°), which stands between c°
    // and d. 6.3's wider copy takes both: all from c° on. A neutral over a copy is a no (6.3), whatever else it names.
    let text = r##"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
abbrev pub toℕ : (n : ℕ) → Fin n → ℕ
toℕ n (fz m) = zero
toℕ n (fs m i) = suc (toℕ m i)
pub data D : ℕ → ℕ → ℕ → Type 0 where
  d0 : D zero zero zero
  k : (a : ℕ) (b : Fin a) (d : ℕ) → D a (toℕ a b) d → D a (toℕ a b) d
abbrev pub f : (c j : ℕ) → D (suc c) j j → ℕ
f c j (k a b d r) = suc (f c j r)"##;
    let mut p = crate::model::read::Program::new();
    let serve: crate::model::read::Serve = std::rc::Rc::new(crate::rec::serve);
    let mut compile = |m: &mut crate::model::Model, f: &crate::text::Function<M>| {
        crate::tree::compile(m, f).map_err(|ended| match ended {
            Ended::Refused(failed) => match failed.into_parts().0 {
                Why::Stuck(stuck) => {
                    let chosen = stuck.chosen.as_ref().map_or(String::new(), |w| {
                        let value = m.var_value(w.var);
                        m.show(value).replace('\'', "")
                    });
                    let other = m.show(stuck.equation.scrutinee.value).replace('\'', "");
                    let index = stuck.equation.index;
                    let at_field = matches!(stuck.at, StuckAt::Field { .. });
                    // (toℕ is an abbreviation: its value is an eliminator stuck on b, at the index suc c°)
                    let over_both = other.contains("(suc c) b)");
                    format!(
                        "Field: {at_field}; index {index}; {chosen}; over c° and b: {over_both}"
                    )
                }
                why => why.name().to_owned(),
            },
            Ended::Stopped(_) => "a stop".to_owned(),
        })
    };
    assert_eq!(
        p.read(text, &serve, &mut compile),
        Err("Field: true; index 2; d; over c° and b: true".to_owned())
    );
}

/// `f c j (k a b d r) = suc (f c j r)` at `D (suc c) j j`, with the constructor's second index as given.
fn a_repeated_index_against(second_index: &str) -> String {
    r##"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
pub data D : ℕ → ℕ → ℕ → Type 0 where
  d0 : D zero zero zero
  k : (a b d : ℕ) → D a (INDEX) d → D a (INDEX) d
abbrev pub f : (c j : ℕ) → D (suc c) j j → ℕ
f c j (k a b d r) = suc (f c j r)"##
        .replace("(INDEX)", second_index)
}

#[test]
fn a_leaf_that_names_an_entry_between_a_copy_and_the_field_is_stuck_at_field() {
    // a ≔ suc c°, which puts b, d and the rest after the copies; j° ≔ suc b; then d ≗ suc b: Field, with c° live
    // and BEFORE b. 6.3's wider copy is a whole final segment, from c° on, so it takes b too, though b : ℕ is typed
    // over no copy: the leaf b does not live before d under it, and is no copy of Σ°.
    assert_eq!(
        compiled(&a_repeated_index_against("(suc b)")),
        Err("Stuck.Field".to_owned())
    );
}

#[test]
fn a_bare_field_against_a_repeated_index_is_solved_by_the_copy() {
    // a ≔ suc c° ; b ≔ j° and then d ≔ j°: each other side IS a copy of Σ°, which stands before the field.
    assert_eq!(compiled(&a_repeated_index_against("b")), Ok(()));
}

// ---- 6.3's third left-out: what the other side hangs on (2.3a to 2.3d; 7.5; 7.6, 4)

#[test]
fn what_the_other_side_hangs_on_is_left_alone() {
    // w , z , q : Id ℕ (suc z) w: the solution needs z, which is bound after w, and hangs on it through a constructor:
    // D = z, Ξ is empty
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let suc_z = b.p.suc_value(z);
    b.equation(node, b.p.nat, suc_z, w, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder w ≔ (suc z) by J []"]);
    assert_eq!(delta, "z : ℕ");
    assert_eq!(b.computes(&[("w", suc_z)]), "(R z)");
}

#[test]
fn all_the_rest_is_bound_again_and_stands_last() {
    // n , m : Fin n , i , t , q : Id ℕ (suc i) n , u: D = i; Ξ = m t u, in that order, after i (3.9)
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let n = b.arg("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    b.arg("m", fin_n);
    let i = b.arg("i", b.p.nat);
    b.arg("t", b.p.nat);
    let suc_i = b.p.suc_value(i);
    b.equation(node, b.p.nat, suc_i, n, None, 0);
    b.arg("u", b.p.nat);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder n ≔ (suc i) by J [m t u]"]);
    assert_eq!(delta, "i : ℕ , m : (Fin (suc i)) , t : ℕ , u : ℕ");
    assert_eq!(b.computes(&[("n", suc_i)]), "((((R i) m) t) u)");
}

#[test]
fn on_the_targets_side_it_goes_by_the_other_j() {
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let z = b.arg("z", b.p.nat);
    let suc_z = b.p.suc_value(z);
    b.equation(node, b.p.nat, w, suc_z, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder w ≔ (suc z) by J' []"]);
    assert_eq!(delta, "z : ℕ");
}

/// k : ℕ → ℕ → ℕ.
fn binary(b: &mut Bench) -> Val {
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    b.p.m.arrow(b.p.nat, endo)
}

#[test]
fn a_neutral_on_a_variable_of_delta_is_read_head_and_spine() {
    // w , k , y , x , q : Id ℕ (k y zero) w: ne k: the head and the argument; x is bound again
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let binary = binary(&mut b);
    let k = b.arg("k", binary);
    let y = b.arg("y", b.p.nat);
    b.arg("x", b.p.nat);
    let ky = ok(b.p.m.apply(k, y));
    let zero = b.p.zero_value();
    let side = ok(b.p.m.apply(ky, zero));
    b.equation(node, b.p.nat, side, w, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder w ≔ ((k y) zero) by J [x]"]);
    assert_eq!(delta, "k : ((_ : ℕ) → ((_ : ℕ) → ℕ)) , y : ℕ , x : ℕ");
}

#[test]
fn a_side_that_also_names_an_entry_through_a_head_of_gamma_is_stuck() {
    // w , y , x , q : Id ℕ (k y (g x)) w, k before w, g in Γ: D = y; with y left out the side still does not live before w
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let binary = binary(&mut b);
    let k = b.arg("k", binary);
    let w = b.arg("w", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let (ky, gx) = (ok(b.p.m.apply(k, y)), ok(b.p.m.apply(g, x)));
    let side = ok(b.p.m.apply(ky, gx));
    b.equation(node, b.p.nat, side, w, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn a_part_at_a_type_that_is_not_firm_is_not_read() {
    // k : A → ℕ , w , y : A , q : Id ℕ (k y) w. With A in Γ the part y may stop counting at A := ⊤: stuck (2.3a). With A an
    // entry of Δ no instance touches it.
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let node = b.node(NodeKind::Split);
    let into = b.p.m.arrow(a, b.p.nat);
    let k = b.arg("k", into);
    let w = b.arg("w", b.p.nat);
    let y = b.arg("y", a);
    let side = ok(b.p.m.apply(k, y));
    b.equation(node, b.p.nat, side, w, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));

    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let a = b.arg("A", b.p.type0);
    let into = b.p.m.arrow(a, b.p.nat);
    let k = b.arg("k", into);
    let w = b.arg("w", b.p.nat);
    let y = b.arg("y", a);
    let side = ok(b.p.m.apply(k, y));
    b.equation(node, b.p.nat, side, w, None, 0);
    assert_eq!(b.admitted().0, ["binder w ≔ (k y) by J []"]);
}

#[test]
fn at_a_function_type_a_crossing_stays_refused() {
    // w : ℕ → ℕ , k , y , q : Id (ℕ → ℕ) (k y) w: T has η (2.3d)
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let w = b.arg("w", endo);
    let binary = binary(&mut b);
    let k = b.arg("k", binary);
    let y = b.arg("y", b.p.nat);
    let side = ok(b.p.m.apply(k, y));
    b.equation(node, endo, side, w, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
    // w , k : ℕ → ℕ , q : Id (ℕ → ℕ) (λ x. k (g x)) w, g in Γ: at g := λ x. x the side IS k, by η
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", endo);
    let k = b.arg("k", endo);
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    let gx = ok(b.p.m.apply(g, x_value));
    let kgx = ok(b.p.m.apply(k, gx));
    let side = b.p.m.lam_value(x, kgx);
    b.equation(node, endo, side, w, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn at_an_inert_type_the_rule_fires_and_at_an_outer_type_it_does_not() {
    // T = K, a variable of Δ: it has no head form, and no η at any instance. m : ℕ → K stands after w.
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let ty = b.arg("K", b.p.type0);
    let w = b.arg("w", ty);
    let y = b.arg("y", b.p.nat);
    let into = b.p.m.arrow(b.p.nat, ty);
    let m = b.arg("m", into);
    let side = ok(b.p.m.apply(m, y));
    b.equation(node, ty, side, w, None, 0);
    assert_eq!(b.admitted().0, ["binder w ≔ (m y) by J []"]);
    // T = K, a variable of Γ: an instance can make it a record, or give it one element.
    let mut b = Bench::new();
    let (_, ty) = b.p.m.outer("K", b.p.type0);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", ty);
    let y = b.arg("y", b.p.nat);
    let into = b.p.m.arrow(b.p.nat, ty);
    let m = b.arg("m", into);
    let side = ok(b.p.m.apply(m, y));
    b.equation(node, ty, side, w, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

/// (n : ℕ) → Fin n → ℕ.
fn over_fin(b: &mut Bench) -> Val {
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let cod = b.p.m.arrow(fin, b.p.nat);
    b.p.m.pi_value(n, cod)
}

#[test]
fn a_member_whose_type_hangs_on_w_is_a_true_cycle() {
    // k , w , y : Fin w , q : Id ℕ (k w y) w: D = y, and 6.3's premise says no of it
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let over_fin = over_fin(&mut b);
    let k = b.arg("k", over_fin);
    let w = b.arg("w", b.p.nat);
    let fin_w = b.p.m.data_value(b.p.fin, vec![], vec![w]);
    let y = b.arg("y", fin_w);
    let kw = ok(b.p.m.apply(k, w));
    let side = ok(b.p.m.apply(kw, y));
    b.equation(node, b.p.nat, side, w, None, 0);
    let StuckAt::LeftOut { entry, .. } = b.stuck().at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "y");
}

#[test]
fn d_is_closed_under_what_its_members_types_hang_on() {
    // w , n , e , j : Fin n → ℕ , m : Fin n , q : Id ℕ (j m) w: the side names j and m; their types hang on n; e is bound again
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let n = b.arg("n", b.p.nat);
    b.arg("e", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n]);
    let into = b.p.m.arrow(fin_n, b.p.nat);
    let j = b.arg("j", into);
    let m = b.arg("m", fin_n);
    let side = ok(b.p.m.apply(j, m));
    b.equation(node, b.p.nat, side, w, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["binder w ≔ (j m) by J [e]"]);
    assert_eq!(
        delta,
        "n : ℕ , j : ((_ : (Fin n)) → ℕ) , m : (Fin n) , e : ℕ"
    );
}

/// C2 : Type 0 ; c2 : ℕ → ℕ → C2.
fn declare_c2(b: &mut Bench) -> (Val, ConId) {
    let sort = b.p.m.declare_data("C2", 0, vec![], vec![]);
    let (x, _) = b.p.m.generic("x", b.p.nat);
    let (y, _) = b.p.m.generic("y", b.p.nat);
    let c2 =
        b.p.m
            .declare_con(sort, "c2", vec![(x, false), (y, false)], vec![]);
    (b.p.m.data_value(sort, vec![], vec![]), c2)
}

#[test]
fn a_member_typed_over_a_later_find_through_a_head_of_gamma() {
    // w , n , j : Fin (g n) → ℕ , y : Fin (g n) , q : Id C2 (c2 (j y) n) w, g in Γ. j and y are found first, and the reading of
    // their types stops at g: until n is found, the copy without them would be ill typed, and is not made. D = n j y whole
    // meets 6.3's premise.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let (ty, c2) = declare_c2(&mut b);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", ty);
    let n = b.arg("n", b.p.nat);
    let gn = ok(b.p.m.apply(g, n));
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gn]);
    let into = b.p.m.arrow(fin, b.p.nat);
    let j = b.arg("j", into);
    let y = b.arg("y", fin);
    let jy = ok(b.p.m.apply(j, y));
    let side = b.p.m.con_value(c2, vec![jy, n]);
    b.equation(node, ty, side, w, None, 0);
    assert_eq!(b.admitted().0, ["binder w ≔ (c2 (j y) n) by J []"]);
    // Without n in the side, n is not in D, and the members' types do not live before w.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let n = b.arg("n", b.p.nat);
    let gn = ok(b.p.m.apply(g, n));
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gn]);
    let into = b.p.m.arrow(fin, b.p.nat);
    let j = b.arg("j", into);
    let y = b.arg("y", fin);
    let side = ok(b.p.m.apply(j, y));
    b.equation(node, b.p.nat, side, w, None, 0);
    let StuckAt::LeftOut { entry, .. } = b.stuck().at else {
        panic!("expected StuckAt::LeftOut")
    };
    assert_eq!(b.name(entry.var), "j");
}

#[test]
fn beneath_a_binder_whose_type_hangs_on_what_is_copied() {
    // G3 : Type 0 ; g3 : (n : ℕ) → (Fin n → ℕ) → ℕ → G3.
    // w , y , h : Fin (g y) → ℕ , q : Id G3 (g3 (g y) (λ x. h x) y) w, g in Γ. The second field is read at a fresh x : Fin (g y),
    // while y is still copied: x is copied with it.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let sort = b.p.m.declare_data("G3", 0, vec![], vec![]);
    let (n0, n0_value) = b.p.m.generic("n", b.p.nat);
    let fin_n0 = b.p.m.data_value(b.p.fin, vec![], vec![n0_value]);
    let into = b.p.m.arrow(fin_n0, b.p.nat);
    let (f0, _) = b.p.m.generic("f", into);
    let (t0, _) = b.p.m.generic("t", b.p.nat);
    let fields = vec![(n0, false), (f0, false), (t0, false)];
    let g3 = b.p.m.declare_con(sort, "g3", fields, vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", ty);
    let y = b.arg("y", b.p.nat);
    let gy = ok(b.p.m.apply(g, y));
    let fin = b.p.m.data_value(b.p.fin, vec![], vec![gy]);
    let into = b.p.m.arrow(fin, b.p.nat);
    let h = b.arg("h", into);
    let side = b.p.m.con_value(g3, vec![gy, h, y]);
    b.equation(node, ty, side, w, None, 0);
    assert_eq!(b.admitted().0, ["binder w ≔ (g3 (g y) h y) by J []"]);
}

#[test]
fn law_2_at_a_step_that_leaves_d_alone() {
    // x , w , y , t , q : Id C2 (c2 y (g x)) w, g in Γ: the part g x lives before w, and is not read.
    // At g := λ _. zero it is the same derivation, and M' ≡ M[σ].
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (g_var, g) = b.p.m.outer("g", endo);
    let (ty, c2) = declare_c2(&mut b);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", b.p.nat);
    let w = b.arg("w", ty);
    let y = b.arg("y", b.p.nat);
    b.arg("t", b.p.nat);
    let gx = ok(b.p.m.apply(g, x));
    let side = b.p.m.con_value(c2, vec![y, gx]);
    b.equation(node, ty, side, w, None, 0);
    let (blank, _) = b.p.m.generic("_", b.p.nat);
    let zero = b.p.zero_value();
    let constant = b.p.m.lam_value(blank, zero);
    let (base, ..) = b.law_2(&[(g_var, constant)]);
    assert_eq!(base, ["binder w ≔ (c2 y (g x)) by J [t]"]);
}

#[test]
fn law_2_under_an_outer_type_at_one_element() {
    // A in Γ. w , y , v : A , q : Id ℕ (suc y) w: v is bound again at both ends, also at A := ⊤
    let mut b = Bench::new();
    let (a_var, a) = b.p.m.outer("A", b.p.type0);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", b.p.nat);
    let y = b.arg("y", b.p.nat);
    b.arg("v", a);
    let suc_y = b.p.suc_value(y);
    b.equation(node, b.p.nat, suc_y, w, None, 0);
    let top = b.p.top;
    let (base, ..) = b.law_2(&[(a_var, top)]);
    assert_eq!(base, ["binder w ≔ (suc y) by J [v]"]);
}

#[test]
fn a_numeral_costs_one_question_on_either_side_of_the_entry() {
    // c2 N y and c2 y N, N of 400 layers: the part N lives before w, so the reading stops there (2.3c's first row)
    let probes = |first: bool| {
        let mut b = Bench::new();
        let (ty, c2) = declare_c2(&mut b);
        let node = b.node(NodeKind::Split);
        let w = b.arg("w", ty);
        let y = b.arg("y", b.p.nat);
        let mut numeral = b.p.zero_value();
        for _ in 0..400 {
            numeral = b.p.suc_value(numeral);
        }
        let fields = if first {
            vec![numeral, y]
        } else {
            vec![y, numeral]
        };
        let side = b.p.m.con_value(c2, fields);
        b.equation(node, ty, side, w, None, 0);
        let before = b.p.m.probes;
        assert_eq!(b.admitted().0.len(), 1);
        b.p.m.probes - before
    };
    let (first, last) = (probes(true), probes(false));
    assert!(first < 40 && last < 40, "{first} and {last} probes");
}

#[test]
fn a_variable_at_a_nested_record_type_is_found_at_once() {
    // Rₖ (p : ℕ) has two fields at Rₖ₋₁ p; R₀'s stand at Fin p. H : Type 0 ; h : (m : ℕ) → R₉ m → ℕ → H.
    // w , n , y : R₉ (g n) , q : Id H (h (g n) y n) w, g in Γ. y is found while n is not, so the copy cannot shrink yet: were y
    // taken field by field, each of its 1,024 leaves would be gone through.
    let mut b = Bench::new();
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    let (_, g) = b.p.m.outer("g", endo);
    let mut layers: Vec<crate::model::RecId> = Vec::new();
    for k in 0..10 {
        let (p, p_value) = b.p.m.generic("p", b.p.nat);
        let below = match layers.last() {
            None => b.p.m.data_value(b.p.fin, vec![], vec![p_value]),
            Some(r) => b.p.m.record_value(*r, vec![p_value]),
        };
        let (first, _) = b.p.m.generic("a", below);
        let (second, _) = b.p.m.generic("b", below);
        let fields = vec![first, second];
        layers.push(b.p.m.declare_record(&format!("R{k}"), 0, vec![p], fields));
    }
    let top = *layers.last().expect("ten");
    let sort = b.p.m.declare_data("H", 0, vec![], vec![]);
    let (m0, m0_value) = b.p.m.generic("m", b.p.nat);
    let at_m0 = b.p.m.record_value(top, vec![m0_value]);
    let (e0, _) = b.p.m.generic("x", at_m0);
    let (n0, _) = b.p.m.generic("n", b.p.nat);
    let fields = vec![(m0, false), (e0, false), (n0, false)];
    let h = b.p.m.declare_con(sort, "h", fields, vec![]);
    let ty = b.p.m.data_value(sort, vec![], vec![]);
    let node = b.node(NodeKind::Split);
    let w = b.arg("w", ty);
    let n = b.arg("n", b.p.nat);
    let gn = ok(b.p.m.apply(g, n));
    let nested = b.p.m.record_value(top, vec![gn]);
    let y = b.arg("y", nested);
    let side = b.p.m.con_value(h, vec![gn, y, n]);
    b.equation(node, ty, side, w, None, 0);
    let before = b.p.m.probes;
    assert_eq!(b.admitted().0.len(), 1);
    let probes = b.p.m.probes - before;
    assert!(probes < 200, "{probes} probes");
}

#[test]
fn a_part_that_waits_on_a_metavariable_makes_the_match_wait() {
    // k , w , y , x , q : Id ℕ (k y (?3 x)) w: the reading comes to the part ?3 x, which names x: "No rule treats waits as none"
    // (2.11)
    let mut b = Bench::new();
    let node = b.node(NodeKind::Split);
    let binary = binary(&mut b);
    let k = b.arg("k", binary);
    let w = b.arg("w", b.p.nat);
    let y = b.arg("y", b.p.nat);
    let x = b.arg("x", b.p.nat);
    let hole = b.p.m.meta(MetaId(3));
    let (ky, at_x) = (ok(b.p.m.apply(k, y)), ok(b.p.m.apply(hole, x)));
    let side = ok(b.p.m.apply(ky, at_x));
    b.equation(node, b.p.nat, side, w, None, 0);
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("expected a refusal")
    };
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
        panic!("expected Why::WaitsOn")
    };
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Binder, Premise::OtherSide));
}

#[test]
fn which_types_are_firm() {
    let mut b = Bench::new();
    let (nat, top, type0) = (b.p.nat, b.p.top, b.p.type0);
    let firm = |b: &mut Bench, ty: Val| ok(judge::firm(&mut b.p.m, ty)).is_some();
    // a data type, a universe
    assert!(firm(&mut b, nat) && firm(&mut b, type0));
    let bottom = b.p.bottom;
    assert!(
        firm(&mut b, bottom),
        "no η: two fresh variables never convert"
    );
    // Π from a Kan type: by its codomain
    let (endo, to_top) = (b.p.m.arrow(nat, nat), b.p.m.arrow(nat, top));
    assert!(firm(&mut b, endo) && !firm(&mut b, to_top));
    // Π from 𝕀, from a pretype
    let (interval, pretype) = (b.p.m.interval(), b.p.m.pretype());
    let (line, from_pre) = (b.p.m.arrow(interval, nat), b.p.m.arrow(pretype, nat));
    assert!(!firm(&mut b, line) && !firm(&mut b, from_pre) && !firm(&mut b, pretype));
    // a record: by some field
    let (mixed, ones) = (b.p.pair_ty(top, nat), b.p.pair_ty(top, top));
    assert!(!firm(&mut b, top) && firm(&mut b, mixed) && !firm(&mut b, ones));
    // none: by the head
    let (_, outer) = b.p.m.outer("A", type0);
    let ours = b.arg("B", type0);
    assert!(!firm(&mut b, outer) && firm(&mut b, ours));
    let family = b.p.m.arrow(nat, type0);
    let (_, outer_family) = b.p.m.outer("F", family);
    let our_family = b.arg("G", family);
    let zero = b.p.zero_value();
    let (f0, g0) = (
        ok(b.p.m.apply(outer_family, zero)),
        ok(b.p.m.apply(our_family, zero)),
    );
    assert!(!firm(&mut b, f0) && firm(&mut b, g0));
    // a function into, and a record over, an outer type
    let (into_outer, with_outer) = (b.p.m.arrow(nat, outer), b.p.pair_ty(outer, outer));
    assert!(!firm(&mut b, into_outer) && !firm(&mut b, with_outer));
}

/// What the texts of the rule for crossings share (an equality for each type: the
/// model's reader infers no implicit argument).
const CROSSINGS: &str = r##"pub data Nt : Type 0 where
  z : Nt
  s : Nt → Nt
pub data L : Type 0 where
  nil : L
  cons : Nt → L → L
abbrev pub app : L → L → L
app nil m = m
app (cons a l) m = cons a (app l m)
pub data Eq (x : Nt) : Nt → Type 0 where
  rf : Eq x x
pub data EqL (x : L) : L → Type 0 where
  rl : EqL x x
"##;

fn crossing(text: &str) -> Result<(), String> {
    compiled(&(CROSSINGS.to_owned() + text))
}

fn refused_as_a_crossing(text: &str) {
    assert_eq!(
        crossing(text),
        Err("Stuck.BinderCrossing".to_owned()),
        "{text}"
    );
}

#[test]
fn the_three_crossings_cut_down_from_the_lean_cores_text() {
    // C1: the side is an eliminator stuck on As, applied to G
    let c1 = r##"pub data Lift : L → L → Type 0 where
  lz : (G : L) (As : L) → Lift G (app As G)
abbrev pub f : (G : L) → (G' : L) → (As : L) → (x : EqL G' (app As G)) → Lift G G'
f G _ As rl = lz G As
cl : (G As : L) → Id (Lift G (app As G)) (f G (app As G) As rl) (lz G As)
cl G As = refl"##;
    assert_eq!(crossing(c1), Ok(()));
    // C2: m's type names l, and is bound again
    let c2 = r##"pub data Lv : Type 0 where
  param : Nt → Lv
pub data EqV (x : Lv) : Lv → Type 0 where
  rv : EqV x x
pub data Mem : Lv → Type 0 where
  mem : (l : Lv) → Mem l
pub data WF : Lv → Type 0 where
  wf : (i : Nt) → WF (param (s i))
abbrev pub g : (l : Lv) → (m : Mem l) → (i : Nt) → (snd : EqV l (param (s i))) → WF l
g _ m i rv = wf i
cl : (i : Nt) (m : Mem (param (s i))) → Id (WF (param (s i))) (g (param (s i)) m i rv) (wf i)
cl i m = refl"##;
    assert_eq!(crossing(c2), Ok(()));
    // C3: the side is a stuck call over the later argument, which stands in a scrutinee's own spine and in a method
    let c3 = r##"pub data Lv : Type 0 where
  lzero : Lv
  param : Nt → Lv
pub data EqV (x : Lv) : Lv → Type 0 where
  rv : EqV x x
pub data Bl : Type 0 where
  tt : Bl
  ff : Bl
abbrev pub ite : Bl → Lv → Lv → Lv
ite tt a b = a
ite ff a b = b
abbrev pub elem : Nt → L → Bl
elem i nil = ff
elem i (cons a l) = elem i l
pub data WF : Lv → Type 0 where
  wf : (l : Lv) → WF l
abbrev pub h : (Z : L) → (l : Lv) → (i : Nt) → (snd : EqV l (ite (elem i Z) lzero (param i))) → WF l
h Z _ i rv = wf (ite (elem i Z) lzero (param i))"##;
    assert_eq!(crossing(c3), Ok(()));
}

#[test]
fn a_hypothesis_stands_in_what_is_bound_again() {
    // D = u; Ξ = a, l and the hypothesis, whose type names w
    let text = r##"abbrev f : (w : Nt) (v : L) (u : Nt) (q : Eq w (s u)) → Nt
f w nil u rf = z
f w (cons a l) u rf = s (f w l u rf)
cl : (u a : Nt) (l : L) → Id Nt (f (s u) (cons a l) u rf) (s (f (s u) l u rf))
cl u a l = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn a_reachs_copy_can_be_left_alone_at_an_ordinary_step() {
    // the reach's copies w° and y° stand after the fields; a = s y°
    let text = r##"abbrev f : (w y : Nt) (v : L) (q : Eq w (s y)) → Nt
f w y nil rf = y
f w y (cons a l) rf = f (s (s y)) (s y) l rf
cl1 : (y : Nt) → Id Nt (f (s y) y nil rf) y
cl1 y = refl
cl2 : (y a : Nt) (l : L) → Id Nt (f (s y) y (cons a l) rf) (f (s (s y)) (s y) l rf)
cl2 y a l = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn two_equations_whose_ds_overlap() {
    let text = r##"abbrev f : (w₁ w₂ y : Nt) (q₁ : Eq w₁ (s y)) (q₂ : Eq w₂ (s (s y))) → Nt
f _ _ y rf rf = y
cl : (y : Nt) → Id Nt (f (s y) (s (s y)) y rf rf) y
cl y = refl
abbrev g : (w₁ y w₂ u : Nt) (q₁ : Eq w₁ (s u)) (q₂ : Eq w₂ (s y)) → Nt
g _ y _ u rf rf = u
cl2 : (y u : Nt) → Id Nt (g (s u) y (s y) u rf rf) u
cl2 y u = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn one_d_in_two_neighboring_cases_so_the_face_holds() {
    let text = r##"data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
data T : Type 0 where
  c : S¹ → Nt → T
data EqT (x : T) : T → Type 0 where
  rt : EqT x x
abbrev f : (x : S¹) (w : T) (y : Nt) (q : EqT w (c x y)) → Nt
f base _ y rt = y
f (loop i) _ y rt = y"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn an_entry_that_stands_only_in_a_method_is_read_as_a_value() {
    // sel2 splits its second argument, so y is free in the methods of an eliminator that is stuck on n
    let text = r##"abbrev sel2 : Nt → Nt → Nt
sel2 y z = y
sel2 y (s _) = z
abbrev f : (n w y : Nt) (q : Eq w (sel2 y n)) → Nt
f n _ y rf = y
cl : (n y : Nt) → Id Nt (f n (sel2 y n) y rf) y
cl n y = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn a_method_at_an_outer_type_is_not_read() {
    // The eliminator's motive is constantly A, of Γ: its methods stand at a type that is not firm. (T = A too, so 2.3d has said no
    // already; with the value under a constructor of a data type over A it is the reading that stops.)
    let text = r##"pub data W (X : Type 0) : Type 0 where
  wd : X → W X
pub data EqW (X : Type 0) (x : W X) : W X → Type 0 where
  rw : EqW X x x
abbrev selA : (A : Type 0) → Nt → A → A → A
selA A z x y = x
selA A (s _) x y = y
mod _ (A : Type 0) where
  abbrev f : (n : Nt) (w : W A) (y : A) (q : EqW A w (wd (selA A n y y))) → Nt
  f n _ y rw = z"##;
    refused_as_a_crossing(text);
}

#[test]
fn a_side_that_hangs_on_the_entry_through_a_head_of_gamma_is_refused() {
    // at their open ends: no law is owed
    refused_as_a_crossing(
        r##"data P : Nt → Type 0 where
  pp : (n : Nt) → P n
mod _ (g h : Nt → Nt) where
  abbrev f : (w x1 y : Nt) (q : Eq w (g y)) (x2 : P y) (r : Eq y (h x1)) → Nt
  f _ x1 _ rf x2 rf = x1"##,
    );
    refused_as_a_crossing(
        r##"data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
mod _ (k : S¹ → Nt → Nt) where
  abbrev f : (x : S¹) (w y : Nt) (q : Eq w (k x y)) → Nt
  f base _ y rf = y
  f (loop i) _ y rf = y"##,
    );
    refused_as_a_crossing(
        r##"mod _ (h : Nt → Nt) (R : Nt → Nt → Type 0) (r : (y : Nt) → R (h y) y) where
  abbrev fa : (w y : Nt) (q : Eq w (h y)) → R w y
  fa _ y rf = r y"##,
    );
}

const LISTS_OVER_A: &str = r##"data Lst (A : Type 0) : Type 0 where
  ln : Lst A
  lc : A → Lst A → Lst A
data EqA (A : Type 0) (x : Lst A) : Lst A → Type 0 where
  ra : EqA A x x
abbrev apd : (A : Type 0) → Lst A → Lst A → Lst A
apd A ln m = m
apd A (lc a l) m = lc a (apd A l m)
"##;

#[test]
fn under_an_outer_type_the_law_holds_by_refl_at_one_element() {
    // the side hangs on As rigidly, under an outer A: one form at every instance, also at A := Unit
    let text = LISTS_OVER_A.to_owned()
        + r##"mod _ (A : Type 0) where
  abbrev f : (G G' As : Lst A) (x : EqA A G' (apd A As G)) → Nt
  f G _ As ra = z
abbrev i : (G G' As : Lst Unit) (x : EqA Unit G' (apd Unit As G)) → Nt
i G _ As ra = z
law : (G G' As : Lst Unit) (x : EqA Unit G' (apd Unit As G)) → Id Nt (f Unit G G' As x) (i G G' As x)
law G G' As x = refl"##;
    assert_eq!(crossing(&text), Ok(()));
}

#[test]
fn an_entry_at_an_outer_type_is_refused_at_the_open_end() {
    // a = lc y G hangs on y only while A has more than one element
    let text = LISTS_OVER_A.to_owned()
        + r##"mod _ (A : Type 0) where
  abbrev f : (G G' : Lst A) (y : A) (x : EqA A G' (lc y G)) → Nt
  f G _ y ra = z"##;
    refused_as_a_crossing(&text);
}

#[test]
fn field_leaves_d_alone_too() {
    // f ≔ s n by Field, case 2: D = n, Ξ = the later field
    let f1 = r##"data P : Nt → Type 0 where
  p : (n : Nt) → P n
data E (p : Nt) : Nt → Nt → Type 0 where
  ec : (f : Nt) (m : P f) → E p (s f) f
abbrev f : (w n : Nt) (d : E n w (s n)) → Nt
f _ n (ec k m) = n
cl : (n : Nt) (m : P (s n)) → Id Nt (f (s (s n)) n (ec (s n) m)) n
cl n m = refl"##;
    assert_eq!(crossing(f1), Ok(()));
    let t2 = r##"data P : Nt → Type 0 where
  pp : (n : Nt) → P n
data D (g : Nt → Nt → Nt) (p : Nt) : Nt → Nt → Type 0 where
  c : (f : Nt) (e : P f) → D g p (g p f) f
abbrev sn : Nt → Nt → Nt
sn a f = f
abbrev k : (w n : Nt) (d : D sn n w (s n)) → Nt
k _ n (c _ e) = n"##;
    assert_eq!(crossing(t2), Ok(()));
}

#[test]
fn at_a_record_type_a_crossing_passes_on_to_record() {
    // Binder at r passes on (the side hangs on y, and is shut), so the crossing arises again at a component, at ℕ
    let text = r##"data EqR (x : Nt × Nt) : Nt × Nt → Type 0 where
  rr : EqR x x
abbrev f : (r : Nt × Nt) (y : Nt) (q : EqR r (s y , z)) → Nt
f _ y rr = y
cl : (y : Nt) → Id Nt (f (s y , z) y rr) y
cl y = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

#[test]
fn three_members_in_a_chain() {
    let text = r##"data P : Nt → Type 0 where
  p : (u : Nt) → P u
data PQ : (n : Nt) → P n → Type 0 where
  pq : (u : Nt) (v : P u) → PQ u v
data C : Type 0 where
  c : (n : Nt) (m : P n) → PQ n m → C
data EqC (x : C) : C → Type 0 where
  rc : EqC x x
abbrev f : (w : C) (n : Nt) (m : P n) (r : PQ n m) (q : EqC w (c n m r)) → PQ n m
f _ n m r rc = r
cl : (n : Nt) (m : P n) (r : PQ n m) → Id (PQ n m) (f (c n m r) n m r rc) r
cl n m r = refl"##;
    assert_eq!(crossing(text), Ok(()));
}

// ---- an equation at a record type: whole first (7.0; 7.2a, 7.2b; 2.3e; 7.5 and 7.6 at a record type)

/// A function ℕ → ℕ of Γ.
fn outer_endo(b: &mut Bench, name: &str) -> (VarId, Val) {
    let endo = b.p.m.arrow(b.p.nat, b.p.nat);
    b.p.m.outer(name, endo)
}

/// λ x. x at ℕ.
fn identity(b: &mut Bench) -> Val {
    let (x, x_value) = b.p.m.generic("x", b.p.nat);
    b.p.m.lam_value(x, x_value)
}

/// `v .k`, v at a × type.
fn proj(b: &mut Bench, v: Val, k: usize) -> Val {
    let field = b.p.m.field(b.p.pair, k);
    ok(b.p.m.project(v, field))
}

fn nat_pair(b: &mut Bench) -> Val {
    b.p.pair_ty(b.p.nat, b.p.nat)
}

/// Whether t is shut at the state as it stands (2.3e); the no by the variable that t could become.
fn shut(b: &mut Bench, t: Val, ty: Val) -> Result<(), String> {
    match ok(depend::shut(&mut b.p.m, &b.st, Typed { value: t, ty })) {
        Ok(_) => Ok(()),
        Err(no) => Err(b.name(no.could_be)),
    }
}

/// [`shut`] of `(first , second)` at ℕ × ℕ.
fn shut_pair(b: &mut Bench, first: Val, second: Val) -> Result<(), String> {
    let (t, ty) = (b.p.m.tuple_value(vec![first, second]), nat_pair(b));
    shut(b, t, ty)
}

fn could_be(x: &str) -> Result<(), String> {
    Err(x.to_owned())
}

#[test]
fn how_each_part_of_a_side_reads() {
    // 2.3e's table, row by row. Δ = p : ℕ × ℕ , y : ℕ , k : ℕ → ℕ , u : ⊤ ; g and F in Γ. Each side is (part , g (p.0)). Its second
    // part is free, and does not live before p: so the side is shut if and only if the first part is rigid.
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let to_type = b.p.m.arrow(b.p.nat, b.p.type0);
    let (_, ff) = b.p.m.outer("F", to_type);
    let (nat, top, type0, pair) = (b.p.nat, b.p.top, b.p.type0, nat_pair(&mut b));
    let p = b.arg("p", pair);
    let y = b.arg("y", nat);
    let endo = b.p.m.arrow(nat, nat);
    let k = b.arg("k", endo);
    let u = b.arg("u", top);
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let free = ok(b.p.m.apply(g, p0));
    let with = |b: &mut Bench, part: Val, ty: Val| {
        let t = b.p.m.tuple_value(vec![part, free]);
        let at = b.p.pair_ty(ty, nat);
        shut(b, t, at)
    };
    // its type has one element: no part
    assert_eq!(with(&mut b, u, top), could_be("p"));
    // con
    let zero = b.p.zero_value();
    assert_eq!(with(&mut b, zero, nat), Ok(()));
    // var y, at ρ = .0
    assert_eq!(with(&mut b, y, nat), Ok(()));
    // var p, at ρ = ε: it names (p, ε)
    assert_eq!(shut(&mut b, p, pair), could_be("p"));
    // comp p.0 at ρ = .0: π = ερ, so it names (p, ε)
    assert_eq!(with(&mut b, p0, nat), could_be("p"));
    // comp p.1 at ρ = .0: π does not end in ρ
    assert_eq!(with(&mut b, p1, nat), Ok(()));
    // other, at a record type with a field: its fields, each at ρ.f
    let rigid_within = b.p.m.tuple_value(vec![free, zero]);
    assert_eq!(with(&mut b, rigid_within, pair), Ok(()));
    let free_within = b.p.m.tuple_value(vec![free, free]);
    assert_eq!(with(&mut b, free_within, pair), could_be("p"));
    // other, at a universe, with a head form; and with none
    assert_eq!(with(&mut b, nat, type0), Ok(()));
    let f_p0 = ok(b.p.m.apply(ff, p0));
    assert_eq!(with(&mut b, f_p0, type0), could_be("p"));
    // ne k s̄, with an application in s̄
    let k_p0 = ok(b.p.m.apply(k, p0));
    assert_eq!(with(&mut b, k_p0, nat), Ok(()));
    // ne x s̄, x an axiom
    let axiom = ok(b.p.m.eval(&Rc::new(crate::model::Term::Named("ax".into()))));
    assert_eq!(with(&mut b, axiom, nat), Ok(()));
    // any other
    assert_eq!(with(&mut b, free, nat), could_be("p"));
}

#[test]
fn what_rules_a_variable_out() {
    // 2.3e, "t is shut". Δ = x : ℕ , p r : ℕ × ℕ , n : (ℕ × ℕ) × (ℕ × ℕ) ; g in Γ
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let pair = nat_pair(&mut b);
    let x = b.arg("x", b.p.nat);
    let (p, r) = (b.arg("p", pair), b.arg("r", pair));
    let nested = b.p.pair_ty(pair, pair);
    let n = b.arg("n", nested);
    let [p0, p1, r0, r1] = [(p, 0), (p, 1), (r, 0), (r, 1)].map(|(v, k)| proj(&mut b, v, k));
    let [gx, gp0, gr0, gr1] = [x, p0, r0, r1].map(|v| ok(b.p.m.apply(g, v)));
    // two parts name two variables
    assert_eq!(shut_pair(&mut b, p0, r1), Ok(()));
    // two parts name one variable at two paths: (n, .0) and (n, .1)
    let (n0, n1) = (proj(&mut b, n, 0), proj(&mut b, n, 1));
    let [n00, n01, n11] = [(n0, 0), (n0, 1), (n1, 1)].map(|(v, k)| proj(&mut b, v, k));
    assert_eq!(shut_pair(&mut b, n00, n11), Ok(()));
    // at one path: the side IS n.0, by η
    assert_eq!(shut_pair(&mut b, n00, n01), could_be("n"));
    // one part names p, and a free part lives before p; or does not (Z1's shape)
    assert_eq!(shut_pair(&mut b, gx, p1), Ok(()));
    assert_eq!(shut_pair(&mut b, gp0, p1), could_be("p"));
    // one part names r: only r is in question, and g (p.0) lives before r
    assert_eq!(shut_pair(&mut b, gp0, r1), Ok(()));
    // no part names anything. A part that lives before the first variable in question is free of each:
    assert_eq!(shut_pair(&mut b, gr0, gx), Ok(()));
    // else each is asked: p is ruled out by g (r.0), which is free of it; r by g (p.0); n by either
    assert_eq!(shut_pair(&mut b, gp0, gr0), Ok(()));
    // p and n are ruled out; no part is free of r
    assert_eq!(shut_pair(&mut b, gr0, gr1), could_be("r"));
}

#[test]
fn only_a_variable_at_a_record_type_or_at_no_head_form_is_in_question() {
    // Δ = a : A. (h a , h a), h : A → ℕ in Γ, has free parts alone, and neither lives before a.
    let side = |b: &mut Bench, ty: Val| {
        let into = b.p.m.arrow(ty, b.p.nat);
        let (_, h) = b.p.m.outer("h", into);
        let a = b.arg("a", ty);
        let ha = ok(b.p.m.apply(h, a));
        shut_pair(b, ha, ha)
    };
    // A = ℕ: a has no component, and stands at no record type, at any σ (Head)
    let mut b = Bench::new();
    let nat = b.p.nat;
    assert_eq!(side(&mut b, nat), Ok(()));
    // A of Γ: it can become a record type
    let mut b = Bench::new();
    let (_, outer) = b.p.m.outer("A", b.p.type0);
    assert_eq!(side(&mut b, outer), could_be("a"));
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    assert_eq!(side(&mut b, pair), could_be("a"));
    // A = ⊤, or ⊤ × ⊤: a record type with one element: a converts with its copy, so each part is free of it
    let mut b = Bench::new();
    let top = b.p.top;
    assert_eq!(side(&mut b, top), Ok(()));
    let mut b = Bench::new();
    let tops = b.p.pair_ty(b.p.top, b.p.top);
    assert_eq!(side(&mut b, tops), Ok(()));
}

#[test]
fn a_variable_that_no_part_hangs_on_is_ruled_out_wherever_it_stands() {
    // p : ℕ × ℕ , y : ℕ, and c at E (g y , g y), g in Γ. The parts do not live before p, since y stands after
    // it; but y's type owes nothing to p, so C(p) is p alone, and each part is free of p. y is not in question. Law 2 at g := λ x. x.
    let mut b = Bench::new();
    let (g_var, g) = outer_endo(&mut b, "g");
    let e = two_fields(&mut b);
    let pair = nat_pair(&mut b);
    b.arg("p", pair);
    let y = b.arg("y", b.p.nat);
    b.case(e, 0, &[]);
    let gy = ok(b.p.m.apply(g, y));
    let index = b.p.m.tuple_value(vec![gy, gy]);
    b.against(&[index]);
    let id = identity(&mut b);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(
        base,
        [
            "record []",
            "field a ≔ (g y) by J' [d q]",
            "field d ≔ (g y) by J' []"
        ]
    );
}

#[test]
fn two_variables_at_a_record_type_take_one_step_whatever_the_fields() {
    // The toy: K , K' : R , q : Id R K K' , z. R has 32 fields.
    let mut b = Bench::new();
    let wide = b.p.m.sigma_value(vec![b.p.nat; 32]);
    let node = b.node(NodeKind::Split);
    let k = b.arg("K", wide);
    let l = b.arg("L", wide);
    b.equation(node, wide, k, l, None, 0);
    b.arg("z", b.p.nat);
    let before = b.p.m.probes;
    let (steps, _) = b.admitted();
    assert_eq!(steps, ["binder L ≔ K by J [z]"]);
    let probes = b.p.m.probes - before;
    assert!(probes < 40, "{probes} probes");
}

#[test]
fn a_bare_field_at_a_record_type_is_solved_whole() {
    // d1 : (m : ℕ × ℕ) → D m, at D p (section 8's Open 2): one J', and nothing is opened
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let d = family(&mut b, pair, |b| {
        let pair = nat_pair(b);
        let (m, m_value) = b.p.m.generic("m", pair);
        (vec![m], m_value)
    });
    let p = b.arg("p", pair);
    b.case(d, 0, &[]);
    b.against(&[p]);
    let (steps, delta) = b.admitted();
    assert_eq!(steps, ["field m ≔ p by J' []"]);
    assert_eq!(delta, "p : ⟪ℕ × ℕ⟫");
    // against a side of Γ's making, too: Field's guard reads a place, and no side
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let d = family(&mut b, pair, |b| {
        let pair = nat_pair(b);
        let (m, m_value) = b.p.m.generic("m", pair);
        (vec![m], m_value)
    });
    let (_, o) = b.p.m.outer("o", pair);
    b.case(d, 0, &[]);
    b.against(&[o]);
    assert_eq!(b.admitted().0, ["field m ≔ o by J' []"]);
}

#[test]
fn a_side_is_a_variable_up_to_eta() {
    // x , p , q : Id (ℕ × ℕ) (x , zero) (p.0 , p.1): the scrutinee's side IS p (2.3)
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let node = b.node(NodeKind::Split);
    let x = b.arg("x", b.p.nat);
    let p = b.arg("p", pair);
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let spelled = b.p.m.tuple_value(vec![p0, p1]);
    let zero = b.p.zero_value();
    let side = b.p.m.tuple_value(vec![x, zero]);
    b.equation(node, pair, side, spelled, None, 0);
    assert_eq!(b.admitted().0, ["binder p ≔ ⟨x , zero⟩ by J []"]);
}

/// p , z , q : Id (ℕ × ℕ) `side` p, where `side` is made from p and z.
fn against_an_earlier_variable(b: &mut Bench, side: impl FnOnce(&mut Bench, Val, Val) -> Val) {
    let pair = nat_pair(b);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", pair);
    let z = b.arg("z", b.p.nat);
    let side = side(b, p, z);
    b.equation(node, pair, side, p, None, 0);
}

#[test]
fn a_whole_solution_that_hangs_on_what_stands_later_passes_on_to_record() {
    // p , z , q : Id (ℕ × ℕ) (z , zero) p. Binder at p: the other side does not live before p. It hangs on z, and it is shut: so
    // the equation is taken apart. z ≔ p.0 (the later of two candidates); then p is opened, and its second component solved.
    let mut b = Bench::new();
    against_an_earlier_variable(&mut b, |b, _, z| {
        let zero = b.p.zero_value();
        b.p.m.tuple_value(vec![z, zero])
    });
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "record []",
            "binder z ≔ p.0 by J' [q]",
            "open p [q]",
            "binder c1 ≔ zero by J []"
        ]
    );
    assert_eq!(delta, "c0 : ℕ");
}

#[test]
fn the_pass_on_asks_that_the_other_side_hangs_past_w() {
    // (g z , zero), g in Γ: the side names z only beneath a head that σ can change. At g := λ _. zero it lives before p, and p
    // is solved whole: so the base may not go apart.
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    against_an_earlier_variable(&mut b, |b, _, z| {
        let (gz, zero) = (ok(b.p.m.apply(g, z)), b.p.zero_value());
        b.p.m.tuple_value(vec![gz, zero])
    });
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn the_pass_on_asks_that_the_other_side_is_shut() {
    // p , y : ℕ × ℕ , q : Id (ℕ × ℕ) (y.0 , g (y.1)) p, g in Γ: the side hangs on y. At g := λ x. x it IS y, the later candidate, and
    // y is solved, not p: so the base may not go apart.
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let pair = nat_pair(&mut b);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", pair);
    let y = b.arg("y", pair);
    let (y0, y1) = (proj(&mut b, y, 0), proj(&mut b, y, 1));
    let gy1 = ok(b.p.m.apply(g, y1));
    let side = b.p.m.tuple_value(vec![y0, gy1]);
    b.equation(node, pair, side, p, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

#[test]
fn a_part_at_a_type_that_is_not_firm_hangs_too() {
    // A in Γ. p : A × ℕ , v : A , q : Id (A × ℕ) (v , zero) p. R stops at v, whose type is not firm; but the part v IS an entry after p.
    let mut b = Bench::new();
    let (_, a) = b.p.m.outer("A", b.p.type0);
    let ty = b.p.pair_ty(a, b.p.nat);
    let node = b.node(NodeKind::Split);
    let p = b.arg("p", ty);
    let v = b.arg("v", a);
    let zero = b.p.zero_value();
    let side = b.p.m.tuple_value(vec![v, zero]);
    b.equation(node, ty, side, p, None, 0);
    assert_eq!(
        b.admitted().0,
        [
            "record []",
            "binder v ≔ p.0 by J' [q]",
            "open p [q]",
            "binder c1 ≔ zero by J []"
        ]
    );
}

#[test]
fn a_side_that_hangs_on_w_itself_passes_on() {
    // p , z , q : Id (ℕ × ℕ) (suc (p.0) , z) p: R names w. Taken apart, the first part is a crossing at ℕ, which is stuck there.
    let mut b = Bench::new();
    against_an_earlier_variable(&mut b, |b, p, z| {
        let p0 = proj(b, p, 0);
        let suc = b.p.suc_value(p0);
        b.p.m.tuple_value(vec![suc, z])
    });
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::BinderCrossing { .. }));
    assert!(b.show(stuck.equation.ty) == "ℕ" && matches!(stuck.arose, Arose::Opening(_)));
}

#[test]
fn an_opening_that_went_before_the_pass_on_stays() {
    // r : (ℕ × ℕ) × ℕ , z , q : Id (ℕ × ℕ) (z , zero) (r.0): the component r.0 is the candidate, so r is opened (8.2); then the premise
    // on the other side passes on, and Record takes the equation at the new telescope.
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let outer = b.p.pair_ty(pair, b.p.nat);
    let node = b.node(NodeKind::Split);
    let r = b.arg("r", outer);
    let z = b.arg("z", b.p.nat);
    let r0 = proj(&mut b, r, 0);
    let zero = b.p.zero_value();
    let side = b.p.m.tuple_value(vec![z, zero]);
    b.equation(node, pair, side, r0, None, 0);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "open r [z q]",
            "record []",
            "binder z ≔ c0.0 by J' [q]",
            "open c0 [c1 q]",
            "binder c1 ≔ zero by J [c1]"
        ]
    );
    assert_eq!(delta, "c0 : ℕ , c1 : ℕ");
}

#[test]
fn a_blocks_field_typed_over_w_passes_on_too() {
    // Σ = (n : ℕ) × Fin n. E (k : Σ) : Σ → Type 0 ; c : (b : Fin (k.0)) → E k (k.0 , b), at E p p: p , b , q : Id Σ (p.0 , b) p.
    // Binder at p; the block b is left out, and its type, Fin (p.0), hangs on p itself: premise 2's no is a no at every instance. The
    // other side is shut, by b. So Record takes the equation; its first part is p.0 ≗ p.0, which is deletion, and is stuck at ℕ.
    let mut b = Bench::new();
    let (n, n_value) = b.p.m.generic("n", b.p.nat);
    let fin_n = b.p.m.data_value(b.p.fin, vec![], vec![n_value]);
    let (i, _) = b.p.m.generic("i", fin_n);
    let sigma = b.p.m.declare_record("Σ", 0, vec![], vec![n, i]);
    let sigma_ty = b.p.m.record_value(sigma, vec![]);
    let first = b.p.m.field(sigma, 0);
    let (k, k_value) = b.p.m.generic("k", sigma_ty);
    let (j, _) = b.p.m.generic("j", sigma_ty);
    let e = b.p.m.declare_data("E", 0, vec![k], vec![j]);
    let k0 = ok(b.p.m.project(k_value, first));
    let fin_k0 = b.p.m.data_value(b.p.fin, vec![], vec![k0]);
    let (field, field_value) = b.p.m.generic("b", fin_k0);
    let target = b.p.m.tuple_value(vec![k0, field_value]);
    b.p.m
        .declare_con(e, "c", vec![(field, false)], vec![target]);
    let p = b.arg("p", sigma_ty);
    b.case(e, 0, &[p]);
    b.against(&[p]);
    let stuck = b.stuck();
    assert!(!matches!(stuck.at, StuckAt::LeftOut { .. }));
    assert_eq!(b.show(stuck.equation.ty), "ℕ");
}

#[test]
fn the_wall_is_stuck_at_a_record_type_too() {
    // σ keeps the wall, but a face does not: the neighbor's case has no cube, and solves p whole
    let text = r##"data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev f : (p : Nt × Nt) (x : S¹) → E2 p → Nt
f p base (c2 c d) = d
f p (loop i) (c2 c d) = d"##;
    let refused = Err("Stuck.CrossesACube".to_owned());
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + text)), refused);
    // 14.4's remedy
    let remedy = r##"data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev f : (x : S¹) (p : Nt × Nt) → E2 p → Nt
f base p (c2 c d) = d
f (loop i) p (c2 c d) = d"##;
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + remedy)), Ok(()));
}

#[test]
fn where_the_copies_are_left_out_nothing_passes_on() {
    // A rec node's y ≃ (g n° , m°), g in Γ: Σ° is left out, the other side is read down, and a neutral over a copy is a no: stuck (6.3)
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let pair = nat_pair(&mut b);
    let node = b.rec_node(b.p.vec);
    let y = b.entry("y", pair, Role::Index { node, position: 0 });
    let n = b.entry("n", b.p.nat, Role::Copy { node });
    let m = b.entry("m", b.p.nat, Role::Copy { node });
    let gn = ok(b.p.m.apply(g, n));
    let index = b.p.m.tuple_value(vec![gn, m]);
    b.equation(node, pair, y, index, None, 0);
    assert!(matches!(b.stuck().at, StuckAt::BinderCrossing { .. }));
}

/// c : (a d : ℕ) → E (a , d).
fn two_fields(b: &mut Bench) -> SortId {
    let pair = nat_pair(b);
    family(b, pair, |b| {
        let (a, a_value) = b.p.m.generic("a", b.p.nat);
        let (d, d_value) = b.p.m.generic("d", b.p.nat);
        (vec![a, d], b.p.m.tuple_value(vec![a_value, d_value]))
    })
}

#[test]
fn a_refusal_tells_what_the_earlier_equations_solved_whole() {
    // 21.2.72b: ep : (c d : ℕ) → EP (d , c) c, at EP p (g (p.0)), g in Γ. p ≔ (d , c) by one J; then c ≗ g d at a bare place,
    // and d stands after c: Field's last premise says no. The refusal names p, so that its advice can.
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let pair = nat_pair(&mut b);
    let (i, _) = b.p.m.generic("i", pair);
    let (j, _) = b.p.m.generic("j", b.p.nat);
    let e = b.p.m.declare_data("EP", 0, vec![], vec![i, j]);
    let (c, c_value) = b.p.m.generic("c", b.p.nat);
    let (d, d_value) = b.p.m.generic("d", b.p.nat);
    let first = b.p.m.tuple_value(vec![d_value, c_value]);
    b.p.m
        .declare_con(e, "ep", vec![(c, false), (d, false)], vec![first, c_value]);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let p0 = proj(&mut b, p, 0);
    let gp0 = ok(b.p.m.apply(g, p0));
    b.against(&[p, gp0]);
    let stuck = b.stuck();
    assert!(matches!(stuck.at, StuckAt::Field { .. }) && !stuck.at_a_record);
    let whole: Vec<String> = (stuck.solved_whole.iter()).map(|e| b.name(e.var)).collect();
    assert_eq!(whole, ["p"]);
}

#[test]
fn a_side_that_could_be_a_variable_at_an_instance_is_stuck() {
    // Z1: c at E (g (p.0) , p.1), g in Γ. No side is a candidate. At g := λ x. x the scrutinee's side IS p, which Binder solves whole.
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let e = two_fields(&mut b);
    let pair = nat_pair(&mut b);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let gp0 = ok(b.p.m.apply(g, p0));
    let index = b.p.m.tuple_value(vec![gp0, p1]);
    b.against(&[index]);
    let stuck = b.stuck();
    let StuckAt::ASideMayBecomeAVariable {
        side,
        could_be,
        part,
    } = stuck.at
    else {
        panic!("expected ASideMayBecomeAVariable")
    };
    assert!(side == Side::Scrutinee && b.name(could_be.var) == "p");
    assert_eq!(
        part.map(|part| b.show(part.value)),
        Some("(g p.0)".to_owned())
    );
}

#[test]
fn with_the_components_as_arguments_of_their_own_it_goes_apart() {
    // Z1's remedy: x , y , and c at E (g x , y): y, a bare variable beneath the top, is rigid. Law 2 at g := λ x. x.
    let mut b = Bench::new();
    let (g_var, g) = outer_endo(&mut b, "g");
    let e = two_fields(&mut b);
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    b.case(e, 0, &[]);
    let gx = ok(b.p.m.apply(g, x));
    let index = b.p.m.tuple_value(vec![gx, y]);
    b.against(&[index]);
    let id = identity(&mut b);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(
        base,
        [
            "record []",
            "field a ≔ (g x) by J' [d q]",
            "field d ≔ y by J' []"
        ]
    );
}

#[test]
fn the_rest_of_a_longer_record_is_asked_nothing() {
    // c : (a d e : ℕ) → E (a , d , e), at E (zero , g (p.0) , p.1), g in Γ. The whole side is shut, by zero. The rest of it,
    // (g (p.0) , p.1), is Z1's side, and is p at g := λ x. x: it goes by Record all the same, at the base and there: its parent chose.
    let mut b = Bench::new();
    let (g_var, g) = outer_endo(&mut b, "g");
    let e = three_fields(&mut b);
    let pair = nat_pair(&mut b);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let (p0, p1) = (proj(&mut b, p, 0), proj(&mut b, p, 1));
    let (zero, gp0) = (b.p.zero_value(), ok(b.p.m.apply(g, p0)));
    let index = b.p.m.tuple_value(vec![zero, gp0, p1]);
    b.against(&[index]);
    let id = identity(&mut b);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(
        base,
        [
            "record []",
            "field a ≔ zero by J' [d e q]",
            "record []",
            "field d ≔ (g p.0) by J' [e q]",
            "field e ≔ p.1 by J' []"
        ]
    );
}

#[test]
fn an_equation_at_a_bare_place_whose_field_is_opened_goes_by_record() {
    // 7.2a. c : (m : ℕ × ℕ) → E (m.0) m, at E zero p. The first equation opens the field m and solves its first component. The second
    // stands at a bare place that holds m: neither side is read. (Its parts: zero ≗ p.0 opens p; at the last, m's second component
    // has been left in front, as the block, so p's stands after it, and Field passes to Binder.)
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let (i, _) = b.p.m.generic("i", b.p.nat);
    let (j, _) = b.p.m.generic("j", pair);
    let e = b.p.m.declare_data("E", 0, vec![], vec![i, j]);
    let (m, m_value) = b.p.m.generic("m", pair);
    let m0 = proj(&mut b, m_value, 0);
    b.p.m
        .declare_con(e, "c", vec![(m, false)], vec![m0, m_value]);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let zero = b.p.zero_value();
    b.against(&[zero, p]);
    let (steps, delta) = b.admitted();
    assert_eq!(
        steps,
        [
            "open m [q q]",
            "field c0 ≔ zero by J' [c1 q]",
            "record []",
            "open p [c1 q q]",
            "binder c0 ≔ zero by J [c1 q]",
            "binder c1 ≔ c1 by J []"
        ]
    );
    assert_eq!(delta, "c1 : ℕ");
}

#[test]
fn a_field_on_the_targets_side_at_a_place_that_is_not_bare_counts_as_shut() {
    // E (h : ℕ × ℕ → ℕ × ℕ) : ℕ × ℕ → Type 0 ; c : (m : ℕ × ℕ) → E h (h m), at E (λ x. x) (x , y). The target's side IS the field m; its
    // place is not bare, so Field says no; it is no candidate of Binder's (7.6). The scrutinee's side is shut.
    let mut b = Bench::new();
    let pair = nat_pair(&mut b);
    let endo = b.p.m.arrow(pair, pair);
    let (h0, h0_value) = b.p.m.generic("h", endo);
    let (i, _) = b.p.m.generic("i", pair);
    let e = b.p.m.declare_data("E", 0, vec![h0], vec![i]);
    let (m, m_value) = b.p.m.generic("m", pair);
    let hm = ok(b.p.m.apply(h0_value, m_value));
    b.p.m.declare_con(e, "c", vec![(m, false)], vec![hm]);
    let (x, y) = (b.arg("x", b.p.nat), b.arg("y", b.p.nat));
    let (v, v_value) = b.p.m.generic("v", pair);
    let id = b.p.m.lam_value(v, v_value);
    b.case(e, 0, &[id]);
    let xy = b.p.m.tuple_value(vec![x, y]);
    b.against(&[xy]);
    assert_eq!(b.admitted().0[0], "record []");
}

/// An equality at any type, and a family with a bare index at any type.
const AT_ANY_TYPE: &str = r##"data EqT (A : Type 0) (x : A) : A → Type 0 where
  rt : EqT A x x
data DT (A : Type 0) : A → Type 0 where
  dt : (m : A) → DT A m
data E2 : Nt × Nt → Type 0 where
  c2 : (c d : Nt) → E2 (c , d)
abbrev idn : Nt → Nt
idn x = x
"##;

#[test]
fn where_an_outer_type_becomes_a_record_type_the_law_holds_by_refl() {
    // at a type with no head form only Field and Binder can fire, and at A := Nt × Nt they fire again:
    // it is no exception of 1.4's. (The bench's own law_2 cannot show it: the model keeps a variable's type as it was declared.)
    let two_variables = r##"mod _ (A : Type 0) where
  abbrev f : (p p' : A) → EqT A p p' → Nt
  f _ _ rt = z
abbrev fi : (p p' : Nt × Nt) → EqT (Nt × Nt) p p' → Nt
fi _ _ rt = z
law : (p p' : Nt × Nt) (x : EqT (Nt × Nt) p p') → Id Nt (f (Nt × Nt) p p' x) (fi p p' x)
law p p' x = refl"##;
    let against_an_outer_side = r##"mod _ (A : Type 0) (h : Nt → A) where
  abbrev f : (y : Nt) (p : A) → EqT A p (h y) → Nt
  f y _ rt = y
mod _ (h : Nt → Nt × Nt) where
  abbrev fi : (y : Nt) (p : Nt × Nt) → EqT (Nt × Nt) p (h y) → Nt
  fi y _ rt = y
  law : (y : Nt) (p : Nt × Nt) (x : EqT (Nt × Nt) p (h y)) → Id Nt (f (Nt × Nt) h y p x) (fi y p x)
  law y p x = refl"##;
    let a_bare_field = r##"mod _ (A : Type 0) (h : Nt → A) where
  abbrev f : (y : Nt) → DT A (h y) → Nt
  f y (dt m) = y
mod _ (h : Nt → Nt × Nt) where
  abbrev fi : (y : Nt) → DT (Nt × Nt) (h y) → Nt
  fi y (dt m) = y
  law : (y : Nt) (x : DT (Nt × Nt) (h y)) → Id Nt (f (Nt × Nt) h y x) (fi y x)
  law y x = refl"##;
    for text in [two_variables, against_an_outer_side, a_bare_field] {
        assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + text)), Ok(()), "{text}");
    }
}

#[test]
fn whole_functions_at_a_record_type() {
    // refused at the open end, so no law is owed
    let z1 = r##"mod _ (h : Nt → Nt) where
  abbrev f : (p : Nt × Nt) → E2 (h (p.0) , p.1) → Nt
  f p (c2 c d) = c"##;
    let refused = Err("Stuck.ASideMayBecomeAVariable".to_owned());
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + z1)), refused);
    // its instance, where the side IS p
    let at_idn = r##"abbrev fi : (p : Nt × Nt) → E2 (idn (p.0) , p.1) → Nt
fi p (c2 c d) = c
cl : (c d : Nt) → Id Nt (fi (c , d) (c2 c d)) c
cl c d = refl"##;
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + at_idn)), Ok(()));
    // its remedy, with the law at h := idn
    let remedy = r##"mod _ (h : Nt → Nt) where
  abbrev f : (a b : Nt) → E2 (h a , b) → Nt
  f a b (c2 c d) = c
abbrev fi : (a b : Nt) → E2 (idn a , b) → Nt
fi a b (c2 c d) = c
law : (a b : Nt) (x : E2 (a , b)) → Id Nt (f idn a b x) (fi a b x)
law a b x = refl"##;
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + remedy)), Ok(()));
    // a pair of variables at outer types is shut, each being a bare variable beneath the top
    let ab1 = r##"mod _ (A B : Type 0) where
  data E : A × B → Type 0 where
    c : (x : A) (y : B) → E (x , y)
  abbrev f : (a : A) (b : B) → E (a , b) → A
  f a b (c x y) = x"##;
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + ab1)), Ok(()));
    let ab3 = r##"mod _ (A B : Type 0) where
  abbrev f : (p : A × B) (a : A) (b : B) → EqT (A × B) p (a , b) → A
  f p a b rt = a"##;
    assert_eq!(crossing(&(AT_ANY_TYPE.to_owned() + ab3)), Ok(()));
}

#[test]
fn law_2_at_a_pass_on() {
    // x , p , z , q : Id (ℕ × ℕ) (z , g x) p, g in Γ: the part g x lives before p, and z hangs. At g := λ x. x the same steps.
    let mut b = Bench::new();
    let (g_var, g) = outer_endo(&mut b, "g");
    let x = b.arg("x", b.p.nat);
    against_an_earlier_variable(&mut b, |b, _, z| {
        let gx = ok(b.p.m.apply(g, x));
        b.p.m.tuple_value(vec![z, gx])
    });
    let id = identity(&mut b);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(
        base,
        [
            "record []",
            "binder z ≔ p.0 by J' [q]",
            "open p [q]",
            "binder c1 ≔ (g x) by J []"
        ]
    );
}

#[test]
fn law_2_where_a_free_part_lives_before_the_variable_that_is_named() {
    // x , p , and c at E (g x , p.1), g in Γ: the side names p, and g x lives before p: shut. At g := λ x. x the same steps.
    let mut b = Bench::new();
    let (g_var, g) = outer_endo(&mut b, "g");
    let e = two_fields(&mut b);
    let pair = nat_pair(&mut b);
    let x = b.arg("x", b.p.nat);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let (gx, p1) = (ok(b.p.m.apply(g, x)), proj(&mut b, p, 1));
    let index = b.p.m.tuple_value(vec![gx, p1]);
    b.against(&[index]);
    let id = identity(&mut b);
    let (base, ..) = b.law_2(&[(g_var, id)]);
    assert_eq!(
        base,
        [
            "record []",
            "field a ≔ (g x) by J' [d q]",
            "field d ≔ p.1 by J' []"
        ]
    );
}

#[test]
fn a_part_of_a_side_that_waits_on_a_metavariable_makes_the_match_wait() {
    // c at E (g (p.0) , ?3), g in Γ: the side IS no variable, by its first part; whether it is shut hangs on the hole: "No rule
    // treats waits as none" (2.11)
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let e = two_fields(&mut b);
    let pair = nat_pair(&mut b);
    let p = b.arg("p", pair);
    b.case(e, 0, &[]);
    let (hole, p0) = (b.p.m.meta(MetaId(3)), proj(&mut b, p, 0));
    let gp0 = ok(b.p.m.apply(g, p0));
    let index = b.p.m.tuple_value(vec![gp0, hole]);
    b.against(&[index]);
    let st = b.st.clone();
    let Err(Ended::Refused(failed)) = equations(&mut b.p.m, st) else {
        panic!("expected a refusal")
    };
    let Why::WaitsOn { meta, asked, .. } = failed.into_parts().0 else {
        panic!("expected Why::WaitsOn")
    };
    assert!(meta == MetaId(3) && asked == Asked::new(Rule::Record, Premise::Guard));
}

#[test]
fn the_walk_of_the_parts_ends_at_the_first_rigid_one() {
    // (zero , g (p.0) , … , g (p.0)), of 64 fields: the side is shut by its first part, and the other 63 are not walked
    let mut b = Bench::new();
    let (_, g) = outer_endo(&mut b, "g");
    let pair = nat_pair(&mut b);
    let p = b.arg("p", pair);
    let p0 = proj(&mut b, p, 0);
    let (zero, gp0) = (b.p.zero_value(), ok(b.p.m.apply(g, p0)));
    let mut parts = vec![gp0; 64];
    parts[0] = zero;
    let (t, ty) = (
        b.p.m.tuple_value(parts),
        b.p.m.sigma_value(vec![b.p.nat; 64]),
    );
    let before = b.p.m.probes;
    assert_eq!(shut(&mut b, t, ty), Ok(()));
    let probes = b.p.m.probes - before;
    assert!(probes < 8, "{probes} probes");
}
