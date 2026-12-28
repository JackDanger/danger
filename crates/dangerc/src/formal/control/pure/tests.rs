use super::super::super::{live_z3, Severity};
use super::super::{prove, Job, BUDGET};
use crate::ast::Only;
use crate::{lexer, parser};

/// An expression over two bytes, as the source writes it and as this test reads it.
#[derive(Clone)]
enum Byte {
    A,
    B,
    Number(u8),
    Method(&'static str, Box<Byte>, Box<Byte>),
    Bits(&'static str, Box<Byte>, Box<Byte>),
    Shift(&'static str, Box<Byte>, u8),
    If(Box<Truth>, Box<Byte>, Box<Byte>),
}

#[derive(Clone)]
enum Truth {
    Compare(&'static str, Byte, Byte),
    Not(Box<Truth>),
    Both(Box<Truth>, Box<Truth>),
    Either(Box<Truth>, Box<Truth>),
}

struct Dice(u64);

impl Dice {
    fn roll(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    fn of(&mut self, all: &[&'static str]) -> &'static str {
        all[self.roll(all.len() as u64) as usize]
    }

    fn byte(&mut self, deep: u32) -> Byte {
        if deep == 0 {
            return match self.roll(5) {
                0 => Byte::Number([0, 1, 2, 127, 128, 255, 15, 60][self.roll(8) as usize]),
                n if n % 2 == 0 => Byte::A,
                _ => Byte::B,
            };
        }
        let mut part = || Box::new(self.byte(deep - 1));
        let (x, y) = (part(), part());
        match self.roll(4) {
            0 => Byte::Method(self.of(&["wrapping_add", "wrapping_sub", "wrapping_mul"]), x, y),
            1 => Byte::Bits(self.of(&["&", "|", "^"]), x, y),
            2 => Byte::Shift(self.of(&["<<", ">>"]), x, self.roll(8) as u8),
            _ => Byte::If(Box::new(self.truth(deep - 1)), x, y),
        }
    }

    fn truth(&mut self, deep: u32) -> Truth {
        let kind = if deep == 0 { 9 } else { self.roll(8) };
        let mut part = || Box::new(self.truth(deep - 1));
        match kind {
            0 => Truth::Not(part()),
            1 => Truth::Both(part(), part()),
            2 => Truth::Either(part(), part()),
            _ => Truth::Compare(self.of(&["==", "!=", "<", "<=", ">", ">="]), self.byte(deep), self.byte(deep)),
        }
    }
}

impl Byte {
    fn text(&self) -> String {
        match self {
            Byte::A => "a".into(),
            Byte::B => "b".into(),
            Byte::Number(n) => format!("{n}u8"),
            Byte::Method(op, x, y) => format!("({}).{op}({})", x.text(), y.text()),
            Byte::Bits(op, x, y) => format!("({} {op} {})", x.text(), y.text()),
            Byte::Shift(op, x, n) => format!("({} {op} {n})", x.text()),
            Byte::If(c, x, y) => format!("(if {} {{ {} }} else {{ {} }})", c.text(), x.text(), y.text()),
        }
    }

    fn value(&self, a: u8, b: u8) -> u8 {
        let of = |x: &Byte| x.value(a, b);
        match self {
            Byte::A => a,
            Byte::B => b,
            Byte::Number(n) => *n,
            Byte::Method("wrapping_add", x, y) => of(x).wrapping_add(of(y)),
            Byte::Method("wrapping_sub", x, y) => of(x).wrapping_sub(of(y)),
            Byte::Method(_, x, y) => of(x).wrapping_mul(of(y)),
            Byte::Bits("&", x, y) => of(x) & of(y),
            Byte::Bits("|", x, y) => of(x) | of(y),
            Byte::Bits(_, x, y) => of(x) ^ of(y),
            Byte::Shift("<<", x, n) => of(x) << n,
            Byte::Shift(_, x, n) => of(x) >> n,
            Byte::If(c, x, y) => if c.holds(a, b) { of(x) } else { of(y) },
        }
    }
}

impl Truth {
    fn text(&self) -> String {
        match self {
            Truth::Compare(op, x, y) => format!("({} {op} {})", x.text(), y.text()),
            Truth::Not(x) => format!("(!{})", x.text()),
            Truth::Both(x, y) => format!("({} && {})", x.text(), y.text()),
            Truth::Either(x, y) => format!("({} || {})", x.text(), y.text()),
        }
    }

    fn holds(&self, a: u8, b: u8) -> bool {
        match self {
            Truth::Compare(op, x, y) => {
                let (x, y) = (x.value(a, b), y.value(a, b));
                match *op {
                    "==" => x == y,
                    "!=" => x != y,
                    "<" => x < y,
                    "<=" => x <= y,
                    ">" => x > y,
                    _ => x >= y,
                }
            }
            Truth::Not(x) => !x.holds(a, b),
            Truth::Both(x, y) => x.holds(a, b) && y.holds(a, b),
            Truth::Either(x, y) => x.holds(a, b) || y.holds(a, b),
        }
    }
}

/// `DANGER_SOUNDNESS_SEED` tries other claims.
#[test]
fn random_pure_claims_get_the_answer_that_every_input_gives() {
    if !live_z3() {
        return;
    }
    let seed = std::env::var("DANGER_SOUNDNESS_SEED").map_or(7, |v| v.parse().unwrap());
    let mut dice = Dice(0x9e37_79b9_7f4a_7c15_u64.wrapping_mul(2 * seed + 1));
    let mut claims: Vec<Truth> = (0..160).map(|k| dice.truth(1 + k % 3)).collect();
    claims.extend((0..80).map(|k| {
        let (one, other) = (dice.byte(1 + k % 3), dice.byte(1));
        let (low, high) = if k % 2 == 0 { ("<=", ">=") } else { ("==", "!=") };
        let again = |op, x: &Byte, y: &Byte| Truth::Compare(op, Byte::Method("wrapping_add", Box::new(x.clone()), Box::new(Byte::Number(0))), y.clone());
        Truth::Either(Box::new(again(low, &one, &other)), Box::new(again(high, &one, &other)))
    }));
    let mut source = "param A: u8 = 3; param B: u8 = 5; shared t: u8 = 0; proc idle { store t = 1; }\n".to_owned();
    for (k, claim) in claims.iter().enumerate() {
        source.push_str(&format!("fn f{k}(a: u8, b: u8) -> bool {{ {} }}\ninvariant c{k}: f{k}(A, B);\n", claim.text()));
    }
    let program = parser::parse(lexer::lex(&source).unwrap()).unwrap().for_build(Only::Model);
    let report = prove(&Job::new("test", &program, &[], BUDGET)).map_err(|halt| halt.to_string()).unwrap();
    let (mut valid, mut broken) = (0, 0);
    for (k, claim) in claims.iter().enumerate() {
        let counter = (0..=255u8).flat_map(|a| (0..=255u8).map(move |b| (a, b))).find(|(a, b)| !claim.holds(*a, *b));
        let name = format!("c{k}");
        let proved = report.findings.iter().any(|f| f.severity == Severity::Pass && f.certificate.as_ref().is_some_and(|c| c.invariant == name));
        assert_eq!(proved, counter.is_none(), "seed {seed}: {} at {counter:?}", claim.text());
        if proved {
            valid += 1;
            continue;
        }
        broken += 1;
        let about = report.findings.iter().filter_map(|f| f.subject.as_ref()).find(|s| s.id == name).unwrap();
        let values = about.run.as_ref().unwrap_or_else(|| panic!("no counterexample: {}", claim.text()));
        let of = |name: &str| values.iter().find(|(n, _)| n == name).unwrap().1 as u8;
        assert!(!claim.holds(of("A"), of("B")), "{values:?} does not break {}", claim.text());
    }
    assert!(valid >= 40 && broken >= 40, "too few to mean anything: {valid} hold, {broken} do not");
}

/// A step function over long fixed arrays, read at a param: z3 gave up on such a read of the array
/// terms, which danger now expands to words.
#[test]
fn a_read_at_a_param_of_a_long_array_that_a_function_builds_is_decided() {
    if !live_z3() {
        return;
    }
    let mut source = String::from("param S0: u64 = 0;\nparam S2: u64 = 0;\nparam J: u64 = 0;\nshared t: bool = false;\nproc p { store t = true; }\n");
    source.push_str("fn sta() -> [u64; 128] {\n    let mut s: [u64; 128] = [0; 128];\n    s[0] = S0;\n    s[2] = S2;\n    s\n}\n");
    source.push_str(
        "fn step(s: [u64; 128]) -> [u64; 529] {
    let mut o: [u64; 529] = [0; 529];
    if s[0] == 1 {
        o[0] = 2;
        for i in 0..128u64 { o[(1 + i) as usize] = s[i as usize]; }
        for j in 0..100u64 { if j < s[2] { o[(129 + 4 * j) as usize] = 7; o[(130 + 4 * j) as usize] = j; } }
    } else {
        o[1] = 15;
    }
    o
}
fn w(o: [u64; 529], j: u64) -> u64 { o[(129 + 4 * j) as usize] }
fn rf(o: [u64; 529], j: u64) -> u64 { o[(130 + 4 * j) as usize] }
fn every(wide: bool) -> bool {
    if J >= 100 || S0 != 1 || S2 > 100 { return true; }
    let o: [u64; 529] = step(sta());
    if J < S2 || (wide && J == S2) { w(o, J) == 7 && rf(o, J) == J && o[3] == S2 } else { w(o, J) == 0 }
}
invariant every_slot: every(false);
invariant one_too_many: every(true);
",
    );
    let program = parser::parse(lexer::lex(&source).unwrap()).unwrap().for_build(Only::Model);
    let report = prove(&Job::new("test", &program, &[], BUDGET)).map_err(|halt| halt.to_string()).unwrap();
    let proved = |name: &str| report.findings.iter().any(|f| f.severity == Severity::Pass && f.certificate.as_ref().is_some_and(|c| c.invariant == name));
    assert!(proved("every_slot"), "{:?}", report.findings);
    assert!(!proved("one_too_many"));
    let about = report.findings.iter().filter_map(|f| f.subject.as_ref()).find(|s| s.id == "one_too_many").unwrap();
    let values = about.run.as_ref().unwrap_or_else(|| panic!("no counterexample: {:?}", report.findings));
    let of = |name: &str| values.iter().find(|(n, _)| n == name).unwrap().1;
    assert!(of("J") == of("S2") && of("J") < 100 && of("S0") == 1, "{values:?}");
}

/// Whether a product of params below some limits can be a number, or reach it, which a count of the
/// factors tells this test. The largest are near what 64 bits hold.
#[test]
fn claims_about_products_get_the_answer_that_the_factors_give() {
    if !live_z3() {
        return;
    }
    let seed = std::env::var("DANGER_SOUNDNESS_SEED").map_or(7, |v| v.parse().unwrap());
    let mut dice = Dice(0x9e37_79b9_7f4a_7c15_u64.wrapping_mul(2 * seed + 1));
    let mut claims: Vec<(String, bool)> = Vec::new();
    for _ in 0..40 {
        let (a, b) = (2 + dice.roll(3000), 2 + dice.roll(3000));
        let near = (1 + dice.roll(a)) * (1 + dice.roll(b));
        let c = if dice.roll(3) == 0 { near } else { 1 + dice.roll(a * b) };
        let some = |holds: &dyn Fn(u64) -> bool| (0..a).any(holds);
        let (op, broken) = match dice.roll(3) {
            0 | 1 => ("!=", some(&|x| x > 0 && c % x == 0 && c / x < b)),
            _ => ("<=", (a - 1) * (b - 1) > c),
        };
        claims.push((format!("!(A < {a} && B < {b}) || A.wrapping_mul(B) {op} {c}"), !broken));
    }
    let whole = "A < 4294967296 && B < 4294967296";
    for (says, holds) in [
        ("A.wrapping_mul(B) != 9223372036854775783", true),
        ("A.wrapping_mul(B) != 18446743979220271189", false),
        ("A.wrapping_mul(B) <= 18446744065119617025", true),
        ("A.wrapping_mul(B) <= 18446744065119617024", false),
    ] {
        claims.push((format!("!({whole}) || {says}"), holds));
    }
    claims.push(("A < 2 || B < 2 || A.wrapping_mul(B) != 9223372036854775783".into(), false));
    let mut source = "param A: u64 = 1; param B: u64 = 1; shared t: u8 = 0; proc idle { store t = 1; }\n".to_owned();
    for (k, (claim, _)) in claims.iter().enumerate() {
        source.push_str(&format!("invariant c{k}: {claim};\n"));
    }
    let program = parser::parse(lexer::lex(&source).unwrap()).unwrap().for_build(Only::Model);
    let report = prove(&Job::new("test", &program, &[], BUDGET)).map_err(|halt| halt.to_string()).unwrap();
    for (k, (claim, holds)) in claims.iter().enumerate() {
        let name = format!("c{k}");
        let proved = report.findings.iter().any(|f| f.severity == Severity::Pass && f.certificate.as_ref().is_some_and(|c| c.invariant == name));
        assert_eq!(proved, *holds, "seed {seed}: {claim}");
        let run = report.findings.iter().filter_map(|f| f.subject.as_ref()).find(|s| s.id == name).and_then(|s| s.run.as_ref());
        assert_eq!(run.is_some(), !holds, "seed {seed}: {claim}");
    }
    let held = claims.iter().filter(|c| c.1).count();
    assert!((10..claims.len() - 10).contains(&held), "too few to mean anything: {held}");
}
