// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every operation that the extensions list, through the kernel that decides: at the edges of machine words and at wide
//! numerals against `big::Big`, and at texts against the modules' clauses, written out here. The kernel knows an operation
//! by its number in the list alone, so an operation that is listed and has no claim here fails the test.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use big::Big;
use std::cmp::Ordering;

#[path = "../../antt-native/tests/nat_second_oracle/big.rs"]
mod big;

/// A call, its type, the right answer and a wrong one.
struct Claim(String, &'static str, String, String);

fn number(call: String, answer: &Big) -> Claim {
    let wrong = answer.add(&Big::from_u128(1));
    Claim(call, "ℕ", answer.to_decimal(), wrong.to_decimal())
}

fn count(call: String, answer: usize) -> Claim {
    number(call, &Big::from_u128(answer as u128))
}

fn order(call: String, answer: Ordering) -> Claim {
    let (right, wrong) = match answer {
        Ordering::Less => ("Ordering.lt", "Ordering.eq"),
        Ordering::Equal => ("Ordering.eq", "Ordering.gt"),
        Ordering::Greater => ("Ordering.gt", "Ordering.lt"),
    };
    Claim(call, "Ordering", right.into(), wrong.into())
}

fn two_to(k: u64) -> Big {
    Big::from_u128(2).pow(k)
}

fn numbers() -> Vec<Big> {
    let one = Big::from_u128(1);
    let around = |k| [two_to(k).monus(&one), two_to(k), two_to(k).add(&one)];
    let edges = [32, 59, 62, 63, 64, 127, 128, 1024].into_iter();
    let small = [0, 1, 2, 10, 64].map(Big::from_u128);
    let wide = [(3, 300), (7, 500), (10, 40)].map(|(b, e)| Big::from_u128(b).pow(e));
    (small.into_iter().chain(edges.flat_map(around)).chain(wide)).collect()
}

/// The claims of `nat`'s operation at x, and at y if it takes any second number.
fn of_nat(op: &str, x: &Big, y: &Big) -> Vec<Claim> {
    let (a, b, less) = (x.to_decimal(), y.to_decimal(), x.compare(y).is_lt());
    let by = y.to_u128().filter(|&k| k <= 64).map(|k| k as u64);
    let counts = || by.into_iter().flat_map(|k| [k, k + 63, k + 127]);
    let infix = |sign: &str, answer: Big| vec![number(format!("{a} {sign} {b}"), &answer)];
    let named = |answer: &Big| vec![number(format!("{op} {a} {b}"), answer)];
    match op {
        "◌+◌" => infix("+", x.add(y)),
        "◌*◌" => infix("*", x.mul(y)),
        "◌-◌" => infix("-", x.monus(y)),
        "◌/◌" => infix("/", x.div_rem(y).0),
        "◌%◌" => infix("%", x.div_rem(y).1),
        "compare" => vec![order(format!("compare_ℕ {a} {b}"), x.compare(y))],
        "◌^◌" if x.bits() <= 1 && !y.is_zero() => infix("^", x.clone()),
        "◌^◌" if x.bits() > 130 => vec![],
        "◌^◌" => Vec::from_iter(counts().map(|k| number(format!("{a} ^ {k}"), &x.pow(k)))),
        "min" => named(if less { x } else { y }),
        "max" => named(if less { y } else { x }),
        "bit_and" => named(&x.bytewise(y, |a, b| a & b)),
        "bit_or" => named(&x.bytewise(y, |a, b| a | b)),
        "bit_xor" => named(&x.bytewise(y, |a, b| a ^ b)),
        "shift_left" if x.is_zero() => named(x),
        "shift_left" => {
            let one = |k| number(format!("{op} {a} {k}"), &x.mul(&two_to(k)));
            counts().map(one).collect()
        }
        "shift_right" if by.is_none() => named(&Big::from_u128(0)),
        "shift_right" => {
            let one = |k| number(format!("{op} {a} {k}"), &x.div_rem(&two_to(k)).0);
            counts().map(one).collect()
        }
        "log2" if y.is_zero() => vec![count(format!("log2 {a}"), x.bits().max(1) as usize - 1)],
        "log2" => vec![],
        _ => panic!("no claim for nat's {op}"),
    }
}

/// One to four bytes a character; lengths about the words in which a kernel may hold a text; a beginning that repeats.
const TEXTS: [&str; 13] = [
    "",
    "a",
    "aab",
    "aλb",
    "→𝕀",
    "a\0",
    "abcdefg",
    "abcdefgh",
    "abcdefgh\0",
    "abcdefgλh",
    "abcdefghabcdefghab",
    "\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}",
    "\u{d7ff}\u{e000}\u{10ffff}",
];

fn width(c: char) -> usize {
    1 + [0x80, 0x800, 0x10000]
        .iter()
        .filter(|&&n| c as u32 >= n)
        .count()
}

fn len(s: &[char]) -> usize {
    s.iter().map(|&c| width(c)).sum()
}

fn char_at(s: &[char], i: usize) -> char {
    match s {
        [c, ..] if i == 0 => *c,
        [c, rest @ ..] if i >= width(*c) => char_at(rest, i - width(*c)),
        _ => '\0',
    }
}

fn slice(s: &[char], a: usize, b: usize) -> Vec<char> {
    let [c, rest @ ..] = s else { return vec![] };
    let after = slice(
        rest,
        a.saturating_sub(width(*c)),
        b.saturating_sub(width(*c)),
    );
    match a {
        0 if width(*c) <= b => [&[*c][..], &after].concat(),
        0 => vec![],
        _ => after,
    }
}

fn find(s: &[char], t: &[char]) -> usize {
    match s {
        _ if s.starts_with(t) => 0,
        [] => 1,
        [c, rest @ ..] => width(*c) + find(rest, t),
    }
}

fn of_texts(op: &str, s: &str, t: &str) -> Vec<Claim> {
    let quoted = antt_text::quoted::write;
    let (x, y) = (Vec::from_iter(s.chars()), Vec::from_iter(t.chars()));
    let (a, b, once) = (quoted(s), quoted(t), t.is_empty());
    let text = |call, answer: &[char]| {
        let answer = String::from_iter(answer);
        Claim(call, "String", quoted(&answer), quoted(&(answer + "!")))
    };
    let far = "18446744073709551616".to_string();
    let places = || {
        (0..len(&x) + 2)
            .map(|i| (i.to_string(), i))
            .chain([(far.clone(), usize::MAX)])
    };
    match op {
        "len_utf8" | "len" | "count" | "char_at" | "slice" if !once => vec![],
        "len_utf8" => {
            let one = |&c: &char| count(format!("{op} {}", quoted(&c.to_string())), width(c));
            x.iter().map(one).collect()
        }
        "◌++◌" => vec![text(format!("{a} ++ {b}"), &[x, y].concat())],
        "len" => vec![count(format!("len {a}"), len(&x))],
        "count" => vec![count(format!("count {a}"), x.len())],
        "compare" => vec![order(format!("compare {a} {b}"), x.cmp(&y))],
        "char_at" => Vec::from_iter(places().map(|(written, i)| {
            let answer = quoted(&char_at(&x, i).to_string());
            Claim(format!("{op} {a} {written}"), "Char", answer, quoted("!"))
        })),
        "slice" => Vec::from_iter(places().flat_map(|from| {
            let to = places().step_by(3);
            let one = |to: (String, usize)| {
                let call = format!("{op} {a} {} {}", from.0, to.0);
                text(call, &slice(&x, from.1, to.1))
            };
            Vec::from_iter(to.map(one))
        })),
        "find" => vec![count(format!("find {a} {b}"), find(&x, &y))],
        _ => panic!("no claim for the texts' {op}"),
    }
}

#[test]
fn every_listed_operation_gives_the_oracles_answer_and_no_other() {
    let bare = |op: &'static str| op.rsplit_once('.').expect("a module").1;
    let nat = antt_native::nat::OPS.map(bare);
    let texts = antt_native::char::OPS
        .into_iter()
        .chain(antt_native::string::OPS);
    let mut by_op: Vec<Vec<Claim>> = Vec::new();
    let all = numbers();
    for op in nat {
        let pairs = all.iter().flat_map(|x| all.iter().map(move |y| (x, y)));
        by_op.push(pairs.flat_map(|(x, y)| of_nat(op, x, y)).collect());
    }
    for op in texts.map(bare) {
        let pairs = TEXTS.iter().flat_map(|s| TEXTS.iter().map(move |t| (s, t)));
        by_op.push(pairs.flat_map(|(s, t)| of_texts(op, s, t)).collect());
    }
    let mut src = String::from(
        "from Prim.Native.Nat use ℕ, Ordering, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, compare as compare_ℕ, min, max, bit_and, bit_or, \
         bit_xor, shift_left, shift_right, log2\n\
         from Prim.Native.Char use Char, len_utf8\n\
         from Prim.Native.String use String, ◌++◌, len, count, compare, char_at, slice, find\n\n",
    );
    let mut expected = Vec::new();
    // Sixteen claims to a declaration; in one declaration of eight's twin the last answer is wrong.
    for (k, claims) in by_op.iter().enumerate() {
        assert!(claims.len() >= 13, "operation {k} has few claims");
        for (n, some) in claims.chunks(16).enumerate() {
            let join =
                |part: fn(&Claim) -> &str, by| Vec::from_iter(some.iter().map(part)).join(by);
            let (types, calls) = (join(|c| c.1, " × "), join(|c| &c.0, ", "));
            let right = join(|c| &c.2, ", ");
            let last = &some[some.len() - 1];
            let wrong = format!("{}{}", &right[..right.len() - last.2.len()], last.3);
            let twin = (n % 8 == 0).then_some(("wrong", Status::Rejected, wrong));
            for (verdict, status, answers) in
                [("right", Status::Admitted, right)].into_iter().chain(twin)
            {
                let name = format!("{verdict}-{k}-{n}");
                src += &format!(
                    "abbrev {name} : (i : 𝕀) → ({types}) [ i = 0 ↦ ({calls}) | i = 1 ↦ ({answers}) ]\n{name} i = ({answers})\n\n"
                );
                expected.push((name, status, calls.clone()));
            }
        }
    }
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat,char,string")
            .expect("they are offered");
        let options = CheckOptions {
            natives,
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(&src, options);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let caught = checked.all_caught();
        assert!(caught.is_empty(), "antt caught a panic: {caught:?}");
        let status = |name: &str| Some(&checked.decls.iter().find(|d| d.name == name)?.status);
        let amiss = expected.iter().filter(|it| status(&it.0) != Some(&it.1));
        let amiss = Vec::from_iter(amiss.take(3));
        assert!(amiss.is_empty(), "not as the oracle has it: {amiss:?}");
    });
}
