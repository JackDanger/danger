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
        match self.below(19) {
            0 => format!("(ite {} {x} {y})", self.truth(depth - 1)),
            1 => format!("(bvneg {x})"),
            2 => format!("(bvnot {x})"),
            3 => format!("((_ extract 3 1) (concat {x} {y}))"),
            4 => format!("((_ extract 2 0) ((_ zero_extend 2) {x}))"),
            5 | 6 => format!("(select m {x})"),
            7 => format!("(bvadd {x} {y} {})", self.word(depth - 1)),
            n => format!("({} {x} {y})", ["bvadd", "bvsub", "bvmul", "bvudiv", "bvurem", "bvand", "bvor", "bvxor", "bvshl", "bvlshr", "bvashr"][n - 8]),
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
fn a_core_has_no_answer_and_needs_each_of_its_parts_once_searched_for() {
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
        let at_once = Own::new().core(&script(&|_| true), 0, 0).is_some();
        let core = own.core(&script(&|_| true), u64::MAX, u64::MAX).expect("nothing limits it");
        some += usize::from(core.len() > 1);
        assert_eq!(Own::new().check(&script(&|n| n == 0 || core.contains(&n)), u64::MAX), Some(false));
        // One that is seen without a search may name more than it needs.
        for gone in core.iter().filter(|_| !at_once) {
            assert_eq!(Own::new().check(&script(&|n| n == 0 || (n != *gone && core.contains(&n))), u64::MAX), Some(true), "{core:?} without {gone}");
        }
    }
    assert!(some > 50, "{some}");
}

/// Two 64-bit factors of a number are a long search, which nobody needs who has seen the answer already.
#[test]
fn a_core_that_was_seen_at_once_is_not_searched_for_another() {
    let mut own = Own::new();
    let script = "(declare-const x (_ BitVec 64))\n(declare-const y (_ BitVec 64))\n\
        (assert (! (= (bvmul x y) #xfffffffb00000005) :named h0))\n(assert (! (bvugt x #x0000000000000001) :named h1))\n\
        (assert (! (= y #x0000000000000007) :named h2))\n(assert (! false :named h3))\n";
    let few = own.core(script, 10_000_000, 10_000_000).unwrap();
    assert_eq!(few, [3]);
    assert!(own.work < 10_000, "{} units", own.work);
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

#[test]
fn bitvector_shifts_handle_constant_and_variable_amounts() {
    // Constant shifts (zero-gate wiring), variable shifts (barrel shifter), and overflow >= width.
    let cases = [
        // 8-bit constant shifts
        ("(declare-const x (_ BitVec 8))\n(assert (= x #x85))\n(assert (distinct (bvshl x (_ bv2 8)) #x14))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (= x #x85))\n(assert (distinct (bvlshr x (_ bv2 8)) #x21))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (= x #x85))\n(assert (distinct (bvashr x (_ bv2 8)) #xe1))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (= x #x45))\n(assert (distinct (bvashr x (_ bv2 8)) #x11))\n", false),
        // Constant shift >= width
        ("(declare-const x (_ BitVec 8))\n(assert (distinct (bvshl x (_ bv8 8)) (_ bv0 8)))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (distinct (bvlshr x (_ bv9 8)) (_ bv0 8)))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (bvslt x (_ bv0 8)))\n(assert (distinct (bvashr x (_ bv8 8)) #xff))\n", false),
        ("(declare-const x (_ BitVec 8))\n(assert (bvsge x (_ bv0 8)))\n(assert (distinct (bvashr x (_ bv12 8)) #x00))\n", false),
        // Variable shifts: find shift amount s such that (bvshl #x03 s) == #x30 -> s = 4
        ("(declare-const s (_ BitVec 8))\n(assert (= (bvshl #x03 s) #x30))\n(assert (distinct s (_ bv4 8)))\n", false),
        ("(declare-const s (_ BitVec 8))\n(assert (= (bvshl #x03 s) #x30))\n", true),
        // Variable bvashr on negative value: s >= 8 forces #xff
        ("(declare-const s (_ BitVec 8))\n(assert (bvuge s (_ bv8 8)))\n(assert (distinct (bvashr #x80 s) #xff))\n", false),
        // 1-bit width edge case
        ("(declare-const x (_ BitVec 1))\n(declare-const s (_ BitVec 1))\n(assert (distinct (bvashr x s) x))\n", false),
        // 64-bit constant shift
        ("(declare-const x (_ BitVec 64))\n(assert (= (bvshl x (_ bv1 64)) (bvadd x x)))\n", true),
        ("(declare-const x (_ BitVec 64))\n(assert (distinct (bvshl x (_ bv1 64)) (bvadd x x)))\n", false),
        // 128-bit constant shift
        ("(declare-const x (_ BitVec 128))\n(assert (= x (_ bv1 128)))\n(assert (distinct (bvlshr (bvshl x (_ bv127 128)) (_ bv127 128)) (_ bv1 128)))\n", false),
    ];
    for (script, expected) in cases {
        assert_eq!(Own::new().check(script, u64::MAX), Some(expected), "{script}");
    }
}

#[test]
fn array_equality_and_distinct_are_exact() {
    // Small index domain (3-bit) extensionality
    let script = "(declare-const m1 (Array (_ BitVec 3) (_ BitVec 4)))\n\
        (declare-const m2 (Array (_ BitVec 3) (_ BitVec 4)))\n\
        (assert (= m1 m2))\n\
        (assert (distinct (select m1 (_ bv5 3)) (select m2 (_ bv5 3))))\n";
    assert_eq!(Own::new().check(script, u64::MAX), Some(false));

    // Store-over-base equality on large index domain (64-bit)
    let large = "(declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n\
        (declare-const i (_ BitVec 64))\n\
        (declare-const v (_ BitVec 8))\n\
        (assert (= (store m i v) m))\n\
        (assert (distinct (select m i) v))\n";
    assert_eq!(Own::new().check(large, u64::MAX), Some(false));

    // Const array equality on large index domain
    let const_eq = "(declare-const v (_ BitVec 8))\n\
        (assert (= ((as const (Array (_ BitVec 64) (_ BitVec 8))) v) ((as const (Array (_ BitVec 64) (_ BitVec 8))) (_ bv7 8))))\n\
        (assert (distinct v (_ bv7 8)))\n";
    assert_eq!(Own::new().check(const_eq, u64::MAX), Some(false));

    // Distinct two unconstrained 64-bit arrays falls back to Z3 (None)
    let fallback = "(declare-const a (Array (_ BitVec 64) (_ BitVec 8)))\n\
        (declare-const b (Array (_ BitVec 64) (_ BitVec 8)))\n\
        (assert (distinct a b))\n";
    assert_eq!(Own::new().check(fallback, u64::MAX), None);
}

/// Each read of an array may have to agree with every other. Few of them do have to.
#[test]
fn a_question_with_many_reads_is_not_written_out() {
    let mut script = String::from("(declare-const m (Array (_ BitVec 64) (_ BitVec 64)))\n");
    for k in 0..300 {
        script += &format!("(declare-const i{k} (_ BitVec 64))\n(assert (bvult (select m i{k}) (_ bv{} 64)))\n", 1000 + k);
    }
    let mut own = Own::new();
    let long = format!("(push)\n{script}");
    // All pairs at once are too long, and are given up before the search.
    assert_eq!(own.core(&long, 10_000, 10_000), None);
    assert!(own.sat.literals() < literals(10_000) + 10_000, "{}", own.sat.literals());
    // Nothing of it is left for the next question.
    let next = format!("{long}(pop)\n(declare-const p Bool)\n(assert p)\n");
    assert_eq!(own.check(&next, 10_000), Some(true));
    assert_eq!(own.check(&format!("{next}(assert (not p))\n"), 10_000), Some(false));
}

/// All pairs of these reads take a million literals.
#[test]
fn many_reads_are_answered_without_all_their_pairs() {
    let mut script = String::from("(declare-const m (Array (_ BitVec 64) (_ BitVec 64)))\n");
    for k in 0..64 {
        script += &format!("(declare-const i{k} (_ BitVec 64))\n(assert (bvult (_ bv{k} 64) (select m i{k})))\n(assert (bvult i{k} (_ bv{} 64)))\n", k + 1);
    }
    let mut own = Own::new();
    assert_eq!(own.check(&script, 10_000_000), Some(true));
    assert!(own.sat.literals() < 500_000, "{}", own.sat.literals());
    let none = format!("{script}(assert (not (= (select m i0) (select m (bvand i0 i1)))))\n");
    assert_eq!(own.check(&none, 10_000_000), Some(false));
}

/// Saying that reads agree only where the values found have them differ comes to the same as saying it of all.
#[test]
fn reads_agree_as_needed_or_all_at_once() {
    let mut said = [0, 0];
    for seed in 0..1500 {
        let mut some = Draw(seed);
        let mut script = String::from("(declare-const m (Array (_ BitVec 4) (_ BitVec 4)))\n(declare-const n (Array (_ BitVec 4) (_ BitVec 4)))\n");
        for k in 0..5 {
            script += &format!("(declare-const i{k} (_ BitVec 4))\n");
        }
        for _ in 0..6 + some.below(16) {
            let mut read = |deep: bool| {
                let at = if some.below(4) == 0 { format!("#x{}", some.below(4)) } else { format!("i{}", some.below(5)) };
                let at = if deep && some.below(3) == 0 { format!("(select n {at})") } else { at };
                format!("(select {} {at})", ["m", "n"][some.below(2)])
            };
            let (a, b) = (read(true), read(false));
            let claim = match some.below(5) {
                0 => format!("(= {a} {b})"),
                1 => format!("(not (= {a} {b}))"),
                2 => format!("(or (= i{} i{}) (bvult {a} {b}))", some.below(5), some.below(5)),
                3 => format!("(= i{} i{})", some.below(5), some.below(5)),
                _ => format!("(bvult {a} {b})"),
            };
            script += &format!("(assert {claim})\n");
        }
        let mut own = Own::new();
        own.listen(&script);
        let asked: Vec<N> = own.scopes.iter().flatten().map(|(n, _)| *n).collect();
        let mut put = Vec::new();
        let left = settled(&mut own.dag, asked.clone(), &mut put);
        let answers = [false, true].map(|needed| {
            let mut bits = Bits::new(&own.dag, Sat::default());
            left.iter().for_each(|n| bits.assert(*n));
            let answer = if needed {
                bits.agreeing(1 << 24, 1 << 24)
            } else {
                assert!(bits.agree(1 << 24));
                bits.sat.solve(&[], 1 << 24)
            };
            let sat = answer.expect("a small question").is_ok();
            if sat {
                assert!(own.values(&own.read(&bits, &put), &asked).iter().all(|v| *v == 1), "{script}");
            } else {
                assert!(bits.sat.verify_unsat(), "{script}");
            }
            sat
        });
        assert_eq!(answers[0], answers[1], "{script}");
        said[usize::from(answers[0])] += 1;
    }
    assert!(said.iter().all(|n| *n > 200), "{said:?}");
}

#[test]
fn bvsdiv_and_bvsrem_match_z3_on_signed_edge_cases() {
    let mut z3 = super::super::Solver::start(std::time::Instant::now() + super::super::GUARD).unwrap();
    let meter = super::super::Meter::new(u64::MAX / 2, std::time::Instant::now() + super::super::GUARD);
    let vals = [0u8, 1, 2, 3, 7, 127, 128, 129, 250, 253, 254, 255];
    for &a in &vals {
        for &b in &vals {
            let script_div = format!(
                "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n(assert (= x (bvsdiv (_ bv{a} 8) (_ bv{b} 8))))\n"
            );
            let mut own = Own::new();
            assert_eq!(own.check(&script_div, 1_000_000), Some(true));
            let own_div = own.told(&["x".into()]).unwrap()[0].clone();
            let script_check = format!(
                "(set-logic QF_BV)\n(assert (not (= (bvsdiv (_ bv{a} 8) (_ bv{b} 8)) {own_div})))\n"
            );
            z3.reset().unwrap();
            z3.send(&script_check).unwrap();
            assert_eq!(z3.check(&meter).unwrap(), super::super::Verdict::Unsat, "bvsdiv({a}, {b}) -> {own_div}");

            let script_rem = format!(
                "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n(assert (= x (bvsrem (_ bv{a} 8) (_ bv{b} 8))))\n"
            );
            let mut own = Own::new();
            assert_eq!(own.check(&script_rem, 1_000_000), Some(true));
            let own_rem = own.told(&["x".into()]).unwrap()[0].clone();
            let script_check = format!(
                "(set-logic QF_BV)\n(assert (not (= (bvsrem (_ bv{a} 8) (_ bv{b} 8)) {own_rem})))\n"
            );
            z3.reset().unwrap();
            z3.send(&script_check).unwrap();
            assert_eq!(z3.check(&meter).unwrap(), super::super::Verdict::Unsat, "bvsrem({a}, {b}) -> {own_rem}");
        }
    }
}

#[test]
fn export_and_replay_rup_cover_bv_arrays_and_reject_tampering() {
    let parse_cert = |s: &str| -> (Option<String>, String, usize, String, Vec<Vec<u32>>) {
        let mut r = Reader { text: s, at: 0 };
        r.expect("(").ok().unwrap();
        r.expect("danger-rup-v1").ok().unwrap();
        let mut ob = None;
        let mut tok = r.next().unwrap();
        if tok == ":obligation" {
            ob = Some(r.next().unwrap().to_owned());
            tok = r.next().unwrap();
        }
        assert_eq!(tok, ":query-sha256");
        let qsha = r.next().unwrap().to_owned();
        assert_eq!(r.next().unwrap(), ":vars");
        let vars: usize = r.next().unwrap().parse().unwrap();
        assert_eq!(r.next().unwrap(), ":orig-sha256");
        let osha = r.next().unwrap().to_owned();
        assert_eq!(r.next().unwrap(), ":proof");
        r.expect("(").ok().unwrap();
        let mut clauses = Vec::new();
        loop {
            let t = r.next().unwrap();
            if t == ")" {
                break;
            }
            assert_eq!(t, "(");
            let mut cl = Vec::new();
            loop {
                let l = r.next().unwrap();
                if l == ")" {
                    break;
                }
                cl.push(l.parse().unwrap());
            }
            clauses.push(cl);
        }
        r.expect(")").ok().unwrap();
        assert!(r.next().is_none());
        (ob, qsha, vars, osha, clauses)
    };

    // Bitvector XOR cancellation (produces non-empty CDCL proof).
    let bv = "(set-logic QF_BV)\n; comment allowed\n(declare-const a (_ BitVec 32))\n(declare-const b (_ BitVec 32))\n(assert (not (= (bvxor (bvxor a b) b) a)))\n(check-sat)\n";
    let cert = export_rup(Some("xor::ok"), bv).unwrap();
    let (ob, qsha, vars, osha, clauses) = parse_cert(&cert);
    replay_rup_parts(Some("xor::ok"), bv, ob.as_deref(), &qsha, vars, &osha, &clauses).unwrap();
    // Reject wrong obligation, tampered query, tampered vars/orig hash, extra clause.
    assert!(replay_rup_parts(Some("xor::other"), bv, ob.as_deref(), &qsha, vars, &osha, &clauses).is_err());
    assert!(replay_rup_parts(Some("xor::ok"), &format!("{bv} "), ob.as_deref(), &qsha, vars, &osha, &clauses).is_err());
    assert!(replay_rup_parts(Some("xor::ok"), bv, ob.as_deref(), &qsha, vars + 1, &osha, &clauses).is_err());
    assert!(replay_rup_parts(Some("xor::ok"), bv, ob.as_deref(), &qsha, vars, &"0".repeat(64), &clauses).is_err());
    let mut extra = clauses.clone();
    extra.push(vec![0]);
    assert!(replay_rup_parts(Some("xor::ok"), bv, ob.as_deref(), &qsha, vars, &osha, &extra).is_err());
    if !clauses.is_empty() {
        let mut dropped = clauses.clone();
        dropped.pop();
        assert!(replay_rup_parts(Some("xor::ok"), bv, ob.as_deref(), &qsha, vars, &osha, &dropped).is_err());
    }

    // 64-bit array read-over-write.
    let arr = "(set-logic QF_ABV)\n(declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n(declare-const i (_ BitVec 64))\n(declare-const j (_ BitVec 64))\n(declare-const v (_ BitVec 8))\n(assert (not (= (select (store m i v) i) v)))\n(check-sat)\n";
    let cert_arr = export_rup(None, arr).unwrap();
    let (ob, qsha, vars, osha, clauses) = parse_cert(&cert_arr);
    replay_rup_parts(None, arr, ob.as_deref(), &qsha, vars, &osha, &clauses).unwrap();

    // Trivial UNSAT.
    let trivial = "(set-logic QF_ABV)\n(assert false)\n(check-sat)\n";
    let cert_t = export_rup(Some("triv"), trivial).unwrap();
    let (ob, qsha, vars, osha, clauses) = parse_cert(&cert_t);
    replay_rup_parts(Some("triv"), trivial, ob.as_deref(), &qsha, vars, &osha, &clauses).unwrap();

    // SAT, unsupported command, sort mismatch, trailing token, wide symbolic div all fail.
    assert!(export_rup(None, "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n(assert (= x #x01))\n(check-sat)\n").is_err());
    assert!(export_rup(None, "(set-logic QF_BV)\n(reset)\n(check-sat)\n").is_err());
    assert!(export_rup(None, "(set-logic QF_BV)\n(define-fun f () (_ BitVec 8) (_ bv1 16))\n(assert false)\n(check-sat)\n").is_err());
    assert!(export_rup(None, "(set-logic QF_BV)\n(assert false)\n(check-sat)\n(assert true)\n").is_err());
    assert!(export_rup(None, "(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n(declare-const y (_ BitVec 32))\n(assert (= (bvudiv x y) x))\n(check-sat)\n").is_err());
}
