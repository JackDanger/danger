use super::*;

struct Draw(u64);

impl Draw {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % n
    }

    fn pick(&mut self, all: &[&str]) -> String {
        all[self.below(all.len())].to_owned()
    }

    /// A word of three bits.
    fn word(&mut self, depth: usize) -> String {
        if depth == 0 || self.below(5) == 0 {
            return if self.below(3) == 0 { format!("(_ bv{} 3)", self.below(8)) } else { self.pick(&["a", "b"]) };
        }
        let mut word = || self.word(depth - 1);
        let (x, y) = (word(), word());
        match self.below(16) {
            0 => format!("(ite {} {x} {y})", self.truth(depth - 1)),
            1 => format!("(bvneg {x})"),
            2 => format!("(bvnot {x})"),
            3 => format!("((_ extract 3 1) (concat {x} {y}))"),
            4 => format!("((_ extract 2 0) ((_ zero_extend 2) {x}))"),
            5 | 6 => format!("(select m {x})"),
            7 => format!("(bvadd {x} {y} {})", self.word(depth - 1)),
            n => format!("({} {x} {y})", ["bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvand", "bvor", "bvxor"][n - 8]),
        }
    }

    fn truth(&mut self, depth: usize) -> String {
        if depth == 0 || self.below(6) == 0 {
            return self.pick(&["p", "q", "(not p)", "true"]);
        }
        match self.below(8) {
            0 => format!("(not {})", self.truth(depth - 1)),
            1 => format!("({} {} {})", self.pick(&["and", "or", "=>", "="]), self.truth(depth - 1), self.truth(depth - 1)),
            2 => format!("(ite {} {} {})", self.truth(depth - 1), self.truth(depth - 1), self.truth(depth - 1)),
            _ => format!("({} {} {})", self.pick(&["=", "distinct", "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge"]), self.word(depth - 1), self.word(depth - 1)),
        }
    }
}

const UNKNOWN: &str = "(declare-const a (_ BitVec 3))\n(declare-const b (_ BitVec 3))\n(declare-const p Bool)\n(declare-const q Bool)\n(declare-const m (Array (_ BitVec 3) (_ BitVec 3)))\n";

/// Whether the assertions of `script` hold together for some values, by trying them. The array has
/// one of a few shapes, so that only a `true` is certain where there is one.
fn tried(script: &str) -> bool {
    let mut own = Own::new();
    own.listen(script);
    assert!(own.lost.is_none(), "{script}");
    let asked: Vec<N> = own.scopes.iter().flatten().map(|s| s.0).collect();
    let ArrayExpr::Var { id: array, .. } = own.arrays["m"] else { panic!("expected array var") };
    (0..1u128 << 8).any(|all| {
        (0..12u128).any(|shape| {
            let mut model = Model::default();
            for (name, value) in [("a", all & 7), ("b", (all >> 3) & 7), ("p", (all >> 6) & 1), ("q", all >> 7)] {
                model.words.insert(own.names[name], value);
            }
            model.arrays = (0..8).map(|k| ((array, k), (if shape < 8 { shape } else { k * (shape - 7) + shape }) & 7)).collect();
            own.values(&model, &asked).iter().all(|v| *v == 1)
        })
    })
}

#[test]
fn random_questions_get_the_answer_that_trying_every_value_gives() {
    let mut draw = Draw(11);
    let (mut yes, mut no) = (0, 0);
    for _ in 0..3000 {
        let count = 1 + draw.below(5);
        let script: String = std::iter::once(UNKNOWN.to_owned()).chain((0..count).map(|n| format!("(define-fun t{n} () Bool {})\n(assert t{n})\n", draw.truth(3)))).collect();
        let found = Own::new().check(&script, u64::MAX).expect("every operator is known");
        // A counterexample is tried on the question before it counts.
        if found {
            yes += 1;
        } else {
            no += 1;
            assert!(!tried(&script), "{script}");
        }
    }
    assert!(yes > 500 && no > 300, "{yes} {no}");
}

#[test]
fn z3_agrees_that_random_questions_have_no_answer() {
    let mut draw = Draw(5);
    let mut z3 = super::super::Solver::start(std::time::Instant::now() + super::super::GUARD).unwrap();
    let meter = super::super::Meter::new(u64::MAX / 2, std::time::Instant::now() + super::super::GUARD);
    let mut no = 0;
    for _ in 0..600 {
        let script: String = std::iter::once(UNKNOWN.to_owned()).chain((0..4).map(|_| format!("(assert {})\n", draw.truth(3)))).collect();
        let found = Own::new().check(&script, u64::MAX).expect("every operator is known");
        no += usize::from(!found);
        z3.reset().unwrap();
        z3.send(&script).unwrap();
        assert_eq!(z3.check(&meter).unwrap(), if found { super::super::Verdict::Sat } else { super::super::Verdict::Unsat }, "{script}");
    }
    assert!(no > 100, "{no}");
}

#[test]
fn a_core_has_no_answer_and_needs_each_of_its_parts() {
    let mut draw = Draw(3);
    let mut some = 0;
    for _ in 0..600 {
        let all: Vec<String> = (0..6).map(|_| draw.truth(2)).collect();
        let script = |keep: &dyn Fn(usize) -> bool| -> String {
            let each = all.iter().enumerate().filter(|(n, _)| keep(*n)).map(|(n, t)| if n == 0 { format!("(assert {t})\n") } else { format!("(assert (! {t} :named h{n}))\n") });
            std::iter::once(UNKNOWN.to_owned()).chain(each).collect()
        };
        let mut own = Own::new();
        if own.check(&script(&|_| true), u64::MAX) != Some(false) {
            continue;
        }
        let core = own.core(&script(&|_| true), u64::MAX, u64::MAX).expect("nothing limits it");
        some += usize::from(core.len() > 1);
        assert_eq!(Own::new().check(&script(&|n| n == 0 || core.contains(&n)), u64::MAX), Some(false));
        for gone in &core {
            assert_eq!(Own::new().check(&script(&|n| n == 0 || (n != *gone && core.contains(&n))), u64::MAX), Some(true), "{core:?} without {gone}");
        }
    }
    assert!(some > 50, "{some}");
}

#[test]
fn an_answer_depends_only_on_the_text() {
    let mut draw = Draw(9);
    for _ in 0..200 {
        let [first, second] = [draw.truth(3), draw.truth(3)];
        let start = format!("{UNKNOWN}(push)\n(assert {first})\n");
        let whole = format!("{start}(pop)\n(push)\n(assert {second})\n(assert (bvult a b))\n");
        let terms = ["a", "b", "p", "q", "(bvadd a b)"].map(str::to_owned);
        let (mut own, mut fresh) = (Own::new(), Own::new());
        own.check(&start, u64::MAX);
        assert_eq!(own.check(&whole, u64::MAX), fresh.check(&whole, u64::MAX));
        assert_eq!(own.told(&terms), fresh.told(&terms));
    }
}

#[test]
fn what_cannot_be_read_is_left_to_z3_while_it_is_asserted() {
    let mut own = Own::new();
    let start = "(declare-const a (_ BitVec 8))\n(define-fun f () (Array (_ BitVec 8) Bool) ((as const (Array (_ BitVec 8) Bool)) true))\n(assert (= a (_ bv3 8)))\n";
    assert_eq!(own.check(start, u64::MAX), Some(true));
    assert_eq!(own.told(&["a".to_owned(), "(= a (_ bv4 8))".to_owned()]), Some(vec!["#x03".to_owned(), "false".to_owned()]));
    assert_eq!(own.told(&["(bvadd a #xf0)".to_owned(), "(= #b00000011 a)".to_owned()]), Some(vec!["#xf3".to_owned(), "true".to_owned()]));
    assert_eq!(own.told(&["f".to_owned()]), None);
    let with_select = format!("{start}(assert (select (store f (_ bv3 8) false) a))\n");
    assert_eq!(own.check(&with_select, u64::MAX), Some(false));
    let mut own = Own::new();
    assert_eq!(own.check(start, u64::MAX), Some(true));
    let more = format!("{start}(push)\n(assert (forall ((x (_ BitVec 8))) (= x a)))\n");
    assert_eq!(own.check(&more, u64::MAX), None);
    assert_eq!(own.check(&format!("{more}(pop)\n"), u64::MAX), Some(true));
}

#[test]
fn a_question_deeper_than_a_stack_is_answered() {
    let mut script = "(declare-const a (_ BitVec 8))\n(declare-const p Bool)\n(define-fun t0 () (_ BitVec 8) a)\n".to_owned();
    for n in 0..100_000 {
        script.push_str(&format!("(define-fun t{} () (_ BitVec 8) (ite p (bvxor t{n} a) (bvnot t{n})))\n", n + 1));
    }
    script.push_str("(assert p)\n(assert (distinct t100000 a))\n");
    let small = std::thread::Builder::new().stack_size(256 << 10);
    assert_eq!(small.spawn(move || Own::new().check(&script, u64::MAX)).unwrap().join().unwrap(), Some(false));
}
