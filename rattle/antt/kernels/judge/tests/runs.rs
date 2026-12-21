// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs that are long enough to be lowered: what they must not take for equal, and what they must share.

mod common;

const YES: u8 = 0;
const NO: u8 = 2;
const LIMIT: u8 = 3;

const BELOW: &str = "data B : Type 0 where
  t : B
  f : B

data N : Type 0 where
  z : N
  s : (n : N) → N

data L : Type 0 where
  nil : L
  cons : (b : B) → (l : L) → L

data W : Type 0 where
  leaf : W
  sup : (g : B → W) → W

not : B → B
not = λ b. elim B {0} (λ _. B) f t b

add : N → N → N
add = λ a b. elim N {0} (λ _. N) b (λ _ h. s h) a

dbl : N → N
dbl = λ a. add a a

spin : N → B → B
spin = λ n b. elim N {0} (λ _. B) b (λ _ h. h) n

bomb : N → B
bomb = λ n. spin (elim N {0} (λ _. N) (s z) (λ _ h. dbl h) (add n (dbl (dbl (dbl (dbl (dbl (dbl (s z))))))))) t

Fn : N → Type 0
Fn = λ n. elim N {1} (λ _. Type 0) B (λ _ r. B → r) n

";

fn num(n: usize) -> String {
    match n {
        0 => "z".into(),
        _ if n % 2 == 1 => format!("(s {})", num(n - 1)),
        _ => format!("(dbl {})", num(n / 2)),
    }
}

/// Each pair is equal. They are compared in order, after a run that is long enough.
fn claim(name: &str, pairs: &[(&str, &str)]) -> String {
    let side = |k: usize| String::from_iter(pairs.iter().map(|p| format!(" ({})", [p.0, p.1][k])));
    let (arrows, warm) = ("B → ".repeat(pairs.len()), num(20_000));
    format!(
        "{name} : (P : B → {arrows}Type 0) → P (spin {warm} t){} → P t{}\n{name} = λ P p. p\n\n",
        side(0),
        side(1)
    )
}

/// Definitions d0 to d40 of this type, each made of the one before.
#[cfg(not(antt_plain_way))]
fn tower(ty: &str, first: &str, next: &str) -> String {
    let one = |k: usize, body: &str| format!("d{k} : {ty}\nd{k} = {body}\n\n");
    let rest = (1..=40).map(|k| one(k, &next.replace('#', &format!("d{}", k - 1))));
    one(0, first) + &String::from_iter(rest)
}

/// The answers to the items whose names begin with "claim". All others are admitted.
fn answers(text: &str, bytes: u64) -> Vec<u8> {
    let text = format!("{BELOW}{}", text.trim());
    let ask = move || common::answers(&text, 1 << 23, bytes);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    let (claims, others): (Vec<_>, _) = all.into_iter().partition(|it| it.0.starts_with("claim"));
    others
        .iter()
        .for_each(|(name, answer)| assert_eq!(*answer, YES, "{name}"));
    claims.into_iter().map(|it| it.1).collect()
}

/// The function is the identity, and is called often enough.
#[cfg(not(antt_plain_way))]
fn is_identity(defined: &str, f: &str) {
    let calls = ["t", "f", "(spin (s z) t)", "(spin (s (s z)) t)"].map(|x| format!("{f} {x}"));
    let pairs = Vec::from_iter(calls.iter().map(|it| &it[..]).zip(["t", "f", "t", "t"]));
    let text = format!("{defined}\n\n{}", claim("claim", &pairs));
    assert_eq!(answers(&text, 1 << 28), [YES]);
}

fn holds(defined: &str, a: &str, b: &str) {
    let text = format!("{defined}\n\n{}", claim("claim", &[(a, b)]));
    assert_eq!(answers(text.trim_start(), 1 << 28), [YES]);
}

#[test]
fn each_long_run_has_its_two_answers() {
    each_unit_of(include_str!("long_runs.core.antt"));
}

#[test]
fn the_operations_answer_at_literals_alone() {
    each_unit_of(include_str!("natives.core.antt"));
}

#[test]
fn a_logarithm_is_not_charged_the_width_of_its_argument() {
    let below = include_str!("natives.core.antt").split("\n\n-- ").next();
    let text = format!(
        "{}\n\nf : N → N → N\n\
         f = λ x n. elim N {{0}} (λ _. N) zero (λ i r. plus r (log2 (elim N {{0}} (λ _. N) x (λ _ _. x) i))) n\n\n\
         yes : Path N (f (pow (\\nat 2) (\\nat 1000000)) (\\nat 1000)) (\\nat 1000000000)\n\
         yes = ⟨_⟩ \\nat 1000000000",
        below.expect("the items below")
    );
    let ask = move || common::answers(&text, 1 << 17, 1 << 30);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!(all.last().expect("an item").1, YES);
}

fn each_unit_of(file: &'static str) {
    let ask = move || {
        let mut units = file.split("\n\n-- ");
        let below = units.next().expect("the items below");
        for unit in units {
            let all = common::answers(&format!("{below}\n\n-- {unit}"), 1 << 25, 1 << 30);
            let wanted = |name: &str| if name == "no" { NO } else { YES };
            let head = unit.lines().next();
            (all.iter())
                .for_each(|(name, answer)| assert_eq!(*answer, wanted(name), "{name}: {head:?}"));
        }
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    thread.expect("a thread").join().expect("answers");
}

#[test]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
fn the_length_of_each_tail_of_a_long_list_is_found_once() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    // (so many cells, successors for each, and successors above each length)
    for (cells, each, above) in [(300_000, 1, 0), (100_000, 2, 1), (100_000, 4, 3)] {
        let claim = |name: &str, sum: usize| {
            let half = cells / 2;
            format!(
                "{name} : Path N (all (two (\\nat {half}))) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
            )
        };
        let sum = each * cells * (cells - 1) / 2 + above * cells;
        let text = format!(
            "{}\n\n-- Tails.\n\ntwo : N → L\ntwo = λ n. elim N {{0}} (λ _. L) nil (λ _ r. cons (cons r)) n\n\n\
             len : L → N\nlen = λ l. elim L {{0}} (λ _. N) zero (λ _ r. {}) l\n\n\
             all : L → N\nall = λ l. elim L {{0}} (λ _. N) zero (λ t r. plus {} r) l\n\n{}{}",
            below.expect("the items below"),
            sucs(each, "r"),
            sucs(above, "(len t)"),
            claim("yes", sum),
            claim("no", sum + 1),
        );
        each_unit_of(text.trim_end().to_string().leak());
    }
}

/// Recursions that call themselves twice at an argument made of a link of a long run.
#[test]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
fn a_link_of_a_long_run_takes_nothing_from_dear_calls() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let sucs = |n, x: &str| format!("{}{x}{}", "(suc ".repeat(n), ")".repeat(n));
    let yes =
        |f: &str, sum: u64| format!("yes : Path N ({f}) (\\nat {sum})\nyes = ⟨_⟩ \\nat {sum}");
    let (seven, next) = (sucs(7, "a"), "r (suc (g (pr a zero)))");
    let eight = format!(
        "let p : N = {} in let p : N = {} in",
        sucs(4, "a"),
        sucs(4, "p")
    );
    let (old, again) = (sucs(7, "first"), "r (suc (g q)) old");
    let text = format!(
        "{}\n\ndata P : Type 0 where\n  pr : N → N → P\n\ndata Q : Type 0 where\n  bq : P → Q\n\n\
         none : N → N\nnone = λ a. elim N {{0}} (λ _. N) zero (λ _ _. zero) a\n\n\
         up : N → N → N\nup = λ a n. elim N {{0}} (λ _. N) (none a) (λ _ r. suc r) n\n\n\
         g : P → N\ng = λ p. elim P {{0}} (λ _. N) (λ a _. up a (\\nat 1100)) p\n\n\
         h : N → N → N → N\nh = λ a i n. elim N {{0}} (λ _. N) (none a) (λ _ r. plus r zero) n\n\n\
         dear : N → N → N\ndear = λ a n. elim N {{0}} (λ _. N) zero (λ i r. plus (h a i (\\nat 12)) r) n\n\n\
         -- It is still kept with its parts.\n\n\
         f : N → N → N\nf = λ k. elim N {{0}} (λ _. N → N) (λ a. plus (plus {seven} zero) (dear a (\\nat 60000))) \
         (λ _ r a. plus (plus {seven} zero) (plus ({next}) ({next}))) k\n\n{}\n\n\
         -- It does not hide one that was made in its place.\n\n\
         held : N → Q → N\nheld = λ n w. elim N {{0}} (λ _. Q → N) (λ _. zero) (λ _ r w. plus (r w) zero) n w\n\n\
         walk : N → N → N\nwalk = λ n o. elim N {{0}} (λ _. N → N) (λ _. zero) (λ _ r o. elim N {{0}} (λ _. N) zero (λ a _. r a) o) n o\n\n\
         f : N → N → N → N\nf = λ k a o. elim N {{0}} (λ _. N → N → N) (λ a o. plus (plus o zero) ({eight} dear p (\\nat 300))) \
         (λ _ r a o. plus (plus o zero) (let q : P = pr a (\\nat 5) in let first : N = suc (g q) in let old : N = {old} in {eight} \
         plus (held (\\nat 3) (bq q)) (plus (walk (\\nat 8) old) (plus (dear p (\\nat 30000)) \
         (plus ({again}) (plus (dear (suc p) (\\nat 1000)) ({again}))))))) k a o\n\n{}",
        below.expect("the items below"),
        yes(
            "f (\\nat 40) (suc (g (pr zero zero)))",
            1108 * ((1 << 41) - 1)
        ),
        yes("f (\\nat 50) (\\nat 1) zero", 1108 * ((1 << 51) - 2)),
    );
    each_unit_of(text.leak());
}

#[test]
fn what_is_derived_is_typed_within_a_bound() {
    let face = |k: usize| {
        format!(
            "  q{} : (x : D) → (i : 𝕀) → D [i = 0 ↦ q{k} (q{k} x 0) 0]\n",
            k + 1
        )
    };
    let first =
        "data D : Type 0 where\n  n : (x : D) → D\n  q0 : (x : D) → (i : 𝕀) → D [i = 0 ↦ n x]\n";
    let tower = first.to_string() + &String::from_iter((0..40).map(face));
    let ask = move || common::answers(&tower, u64::MAX, 1 << 40);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!(all[0].1, YES);
}

#[test]
fn code_for_few_arguments_is_not_run_at_many() {
    let many = format!("last {} {}", num(16_385), "t ".repeat(16_385));
    let few = ["t t", "t f", "f t", "f f"].map(|args| format!("last (s z) {args}"));
    for pad in 0..4 {
        let mut pairs = Vec::from_iter(few.iter().map(|it| (&it[..], &it[it.len() - 1..])));
        let (ends_t, ends_f) = (format!("{many}t"), format!("{many}f"));
        pairs.push((&ends_t, &ends_f));
        let text = format!(
            "pad : {}B\npad = {}t\n\nlast : (n : N) → B → Fn n\nlast = λ n. elim N {{0}} (λ n. B → Fn n) (λ b. b) (λ _ h b c. h c) n\n\n{}",
            "B → ".repeat(pad),
            "λ _. ".repeat(pad),
            claim("claim", &pairs),
        );
        assert_eq!(answers(&text, 1 << 30), [NO]);
    }
}

/// At the end of the stack as well: the depths go past it.
#[test]
fn a_wide_frame_stays_in_its_room() {
    let wide = num(9_500);
    let mut text = format!(
        "same : (n : N) → B → Fn n\nsame = λ n b. elim N {{0}} Fn b (λ _ r _. r) n\n\ndeep : Fn {wide} → B → N → B\ndeep = λ g v n. elim N {{0}} (λ _. B) (g {}) (λ _ r. not (not r)) n\n\n",
        "v ".repeat(9_500)
    );
    let depths = (1..40).map(|k| k * k * 200);
    for (k, depth) in depths.enumerate() {
        let run = format!("deep (same {wide} t) f {}", num(depth));
        text += &claim(&format!("claim{k}"), &[(&run, ["t", "f"][k % 2])]);
    }
    let all = answers(&text, (1 << 25) - 2048);
    assert_eq!((&all[..2], all.last()), (&[YES, NO][..], Some(&LIMIT)));
    (all.iter().zip([YES, NO].iter().cycle())).for_each(|(a, b)| assert!(a == b || *a == LIMIT));
}

/// A face leaves a substitution that waits in the cell of `T 0`. Were it taken for the type, the function would be
/// its own domain, and the arguments would be compared at a type that has no field q.
#[test]
fn what_a_call_came_to_under_a_face_is_forced() {
    let lets =
        String::from_iter((1..=60).map(|k| format!("let y{k} : Type 0 = K i y{} in ", k - 1)));
    let uses = ["i", "i", "j i", "i"].into_iter().zip(0..).map(|(is, k)| {
        let n = (0..k).fold("z".to_string(), |n, _| format!("(s {n})"));
        format!("let k{k} : ({is} : 𝕀) → U {n} i → R = λ ({is} : 𝕀) x. x a in\n  ")
    });
    let text = format!(
        "K : (i : 𝕀) → Type 0 → Type 0\nK = λ (i : 𝕀) X. X

D : Type 0\nD = {{p : B; q : B}}

A : Type 0\nA = B → D

R : Type 0\nR = {{p : B}}

T : (i : 𝕀) → Type 0
T = λ (i : 𝕀). let y0 : Type 0 = A in {lets}elim N {{1}} (λ _. Type 0) (K i A → R) (λ _ r. r) {}

U : N → (i : 𝕀) → Type 0\nU = λ n (i : 𝕀). T i

a : A\na = λ _. record {{p = t; q = t}}

ap : (n : N) → (i : 𝕀) → U n i → A → R\nap = λ n (i : 𝕀) g x. g x

claim : (g : U {five} 0) → (r : D) → Path R (ap {five} 0 g (λ _. r)) (ap {five} 0 g (λ _. record {{p = r.p; q = f}}))
claim = λ g r. let w : Path B (spin {} t) t = ⟨_⟩ t in {}let h : (i : 𝕀) → (x : T i) → Path R (x a) (x a) → [i = 0] → Path R (x a) (x a) = λ (i : 𝕀) x e. λ [i = 0]. e in
  ⟨_⟩ ap {five} 0 g (λ _. r)",
        num(80),
        num(20_000),
        String::from_iter(uses),
        five = "(s (s (s (s (s z)))))",
    );
    assert_eq!(answers(&text, 1 << 28), [NO]);
}

/// The second text lies where the first lay, which was refused; only the first needs its argument.
#[test]
fn what_a_task_learned_of_a_text_ends_with_it() {
    let text = |name: &str, on: &str, step: &str, end: &str| {
        let base = format!("λ a. elim B {{0}} (λ _. B) f f {on}");
        let run = format!(
            "elim N {{0}} (λ _. B → B) ({base}) (λ _ h a. h ({step} a)) (s (s (s (s (s z))))) y"
        );
        format!(
            "{name} : (P : B → Type 0) → let y : B = t in P ({run}) → P {end}\n{name} = λ P p. p\n\n"
        )
    };
    let slow = "slow : B → B\nslow = λ a. bomb z\n\n";
    let both =
        slow.to_string() + &text("claim0", "a", "not", "t") + &text("claim1", "y", "slow", "f");
    assert_eq!(answers(&both, 1 << 28), [NO, YES]);
}

/// The same of what was found again among old objects: the second text makes its objects at the same places.
#[test]
fn what_a_task_found_again_ends_with_it() {
    let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
    let list = "data M : Type 0 where\n  mn : M\n  mc : N → M → M

sum : M → N\nsum = λ l. elim M {0} (λ _. N) (\\nat 0) (λ x _ r. plus x r) l\n\n";
    let text = |name: &str, by: u64, sum: u64| {
        let each = format!("let q : N = p in times q (\\nat {by})");
        let make =
            format!("λ k. elim N {{0}} (λ _. M) (mc k mn) (λ p r. mc ({each}) r) (\\nat 20000)");
        let both = "plus (sum (make (\\nat 0))) (sum (make (\\nat 1)))";
        format!(
            "{name} : let make : N → M = {make} in Path N ({both}) (\\nat {sum})\n{name} = ⟨_⟩ \\nat {sum}\n\n"
        )
    };
    let sum = |by: u64| by * 20_000 * 19_999 + 1;
    let text = [
        below.expect("items"),
        "\n\n",
        list,
        &text("a", 2, sum(3)),
        &text("b", 3, sum(2)),
        &text("c", 5, sum(5)),
    ]
    .concat();
    let ask = move || common::answers(&text, 1 << 23, 1 << 28);
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!(
        Vec::from_iter(all.iter().rev().take(3).map(|it| it.1)),
        [YES, NO, NO]
    );
}

#[test]
fn an_object_of_very_many_parts_keeps_them_all() {
    let n = 16_500;
    let names = String::from_iter((0..n).map(|k| format!("x{k} ")));
    fn all(from: usize, to: usize) -> String {
        match (from + to) / 2 {
            half if half == from => format!("x{from}"),
            half => format!("(and {} {})", all(from, half), all(half, to)),
        }
    }
    let all = all(0, n);
    let defined = format!(
        "and : B → B → B\nand = λ a b. elim B {{0}} (λ _. B) b f a

later : B → B → B\nlater = λ a b. elim N {{0}} (λ _. B) b (λ _ h. and h h) (elim B {{0}} (λ _. N) (s z) (s (s z)) a)

wide : {}B → B\nwide = λ {names}. elim B {{0}} (λ _. B → B) (λ y. later y {all}) not t\n\n",
        "B → ".repeat(n)
    );
    let claims = [0, n - 1, n].map(|at| {
        let args = String::from_iter((0..n).map(|k| if k == at { "f " } else { "t " }));
        let uses = "(c t) (c f) (c (spin (s z) t)) (c (spin (s z) f))";
        let warm = num(20_000);
        format!("claim{at} : let c : B → B = wide {args}in (P : B → B → B → B → B → Type 0) → P (spin {warm} t) {uses} → P t t t t t\nclaim{at} = λ P p. p\n\n")
    });
    assert_eq!(
        answers(&(defined + &claims.concat()), 1 << 30),
        [NO, NO, YES]
    );
}

#[test]
fn an_argument_that_nothing_needs_is_not_forced() {
    let names = String::from_iter((0..34).map(|k| format!("x{k} ")));
    let body = (0..40).fold("x1".to_string(), |t, _| format!("(spin z {t})"));
    let wide = format!(
        "wide : {}B\nwide = λ {names}. elim B {{0}} (λ _. B → B) (λ _. t) (λ _. t) t {body}",
        "B → ".repeat(34)
    );
    let turn = format!("wide {}(bomb k) h", "h ".repeat(32));
    let defined = format!(
        "{wide}\n\nloop : N → B\nloop = λ n. elim N {{0}} (λ _. B) t (λ k h. elim B {{0}} (λ _. B) ({turn}) f h) n"
    );
    holds(&defined, &format!("loop {}", num(50)), "t");
}

/// Each of these takes 2⁴⁰ steps if a call that is met again is run again.
#[cfg(not(antt_plain_way))]
mod shared {
    use super::*;

    const THRICE: &str = "elim B {0} (λ _. B) (# x) (# x) (# x)";

    #[test]
    fn functions_bound_by_lets() {
        let next = |k: usize| THRICE.replace('#', &format!("g{}", k - 1));
        let lets = (1..=40).map(|k| format!("let g{k} : B → B = λ x. {} in ", next(k)));
        let all = format!("let g0 : B → B = λ x. x in {}g40", String::from_iter(lets));
        let text = format!(
            "w : B → B\nw = λ y. {all} y\n\nclaim : (P : B → Type 0) → P (w t) → P t\nclaim = λ P p. p"
        );
        assert_eq!(answers(&text, 1 << 28), [YES]);
        holds(&format!("w : B → B\nw = λ y. {all} y"), "w f", "f");
    }

    #[test]
    fn hypotheses_of_a_field_with_a_domain() {
        let defined = "mk : N → W\nmk = λ n. elim N {0} (λ _. W) leaf (λ _ h. sup (λ _. h)) n

F : W → B\nF = λ w. elim W {0} (λ _. B) t (λ g h. elim B {0} (λ _. B) (h t) (h t) (h t)) w";
        holds(defined, &format!("F (mk {})", num(60)), "t");
    }

    #[test]
    fn small_definitions() {
        is_identity(&tower("B → B", "λ x. x", &format!("λ x. {THRICE}")), "d40");
    }

    #[test]
    fn the_base_case_of_a_recursion() {
        let defined = tower(
            "N → N",
            "λ x. x",
            "λ x. elim N {0} (λ _. N) (# x) (λ _ h. h) (# x)",
        ) + "loop : N → N\nloop = λ n. elim N {0} (λ _. N) z (λ _ h. d40 h) n";
        holds(&defined, &format!("spin (loop {}) t", num(5)), "t");
    }

    #[test]
    fn a_method_that_is_a_name() {
        let next = "λ x. elim N {0} (λ _. N → N) # (λ _ h. h) (# x) x";
        let defined = tower("N → N", "λ x. x", next)
            + "loop : N → N\nloop = λ n. elim N {0} (λ _. N) z (λ _ h. d40 h) n";
        holds(&defined, &format!("spin (loop {}) t", num(5)), "t");
    }

    #[test]
    fn arguments_that_apply_the_hypothesis() {
        let defined = "U : N → B → B → B
U = λ n. elim N {0} (λ _. B → B → B) (λ a b. elim B {0} (λ _. B) b b a) (λ _ h a b. h (h a b) (h b a)) n";
        holds(
            defined,
            &format!(
                "U {} t t",
                (0..40).fold("z".to_string(), |n, _| format!("(s {n})"))
            ),
            "t",
        );
    }

    #[test]
    fn an_argument_that_the_last_case_forces_through_a_call() {
        let defined = "tw : N → B → B
tw = λ n. elim N {0} (λ _. B → B) (λ a. not a) (λ _ h a. h (h a)) n";
        let long = (0..23).fold("z".to_string(), |n, _| format!("(s {n})"));
        holds(defined, &format!("tw {long} t"), "t");
    }

    #[test]
    fn an_argument_before_and_after_it_is_forced() {
        let defined = "F : N → B → B
F = λ n. elim N {0} (λ _. B → B) (λ _. t) (λ _ h x. let y : B = not x in elim B {0} (λ _. B) (elim B {0} (λ _. B) (h y) (h y) y) f (h y)) n";
        holds(defined, &format!("F {} t", num(5_000)), "t");
    }

    /// Each level is met twice, and between the two lies the comparison of long lists.
    #[test]
    fn a_yes_over_long_lists() {
        let long = format!("(rep {} x)", num(60_000));
        let first = format!("λ w x. elim B {{0}} (λ _. T) (lst {long}) (lst (map {long})) w");
        let text = format!(
            "data T : Type 0 where\n  lst : (l : L) → T\n  node : (a : T) → (g : B → T) → T

rep : N → B → L\nrep = λ n x. elim N {{0}} (λ _. L) nil (λ _ h. cons x h) n

map : L → L\nmap = λ l. elim L {{0}} (λ _. L) nil (λ a _ h. cons a h) l

{}claim : (x : B) → (P : T → Type 0) → P (d40 t x) → P (d40 f x)\nclaim = λ x P p. p",
            tower("B → B → T", &first, "λ w x. node (# w x) (λ _. # w x)")
        );
        assert_eq!(answers(&text, 1 << 28), [YES]);
    }

    /// Each use drops one of two arguments on which an attempt was given up.
    #[test]
    fn many_uses_of_arguments_that_are_dear() {
        let side = |k: usize, b: &str, dropped: &str| format!("K (spin {} {b}) {dropped}", num(k));
        let dear = |k: usize| format!("(bomb {})", num(k % 2));
        let one = |k: usize| [side(k, "t", &dear(k)), side(k, "(not f)", "t")];
        let all = Vec::from_iter((1..300).map(one));
        let pairs = Vec::from_iter(all.iter().map(|[a, b]| (&a[..], &b[..])));
        let text = format!("K : B → B → B\nK = λ a b. a\n\n{}", claim("claim", &pairs));
        assert_eq!(answers(&text, 1 << 30), [YES]);
    }

    /// Over numerals, with short limits: each pair is equal.
    fn dropped(defined: &str, pairs: impl Iterator<Item = [String; 2]>) {
        let below = include_str!("long_runs.core.antt").split("\n\n-- ").next();
        let lets = pairs.map(|[a, b]| format!("let p : Q ({a}) → Q ({b}) = λ z. z in "));
        let text = format!(
            "{}\n\nK : N → N → N\nK = λ a b. a\n\nD : (N → N) → N → N\nD = λ h a. h a

spin : N → N → N\nspin = λ n x. elim N {{0}} (λ _. N) x (λ _ r. r) n

lp : N → N\nlp = elim N {{0}} (λ _. N → N) (λ a. a) (λ _ r a. r a) (\\nat 1000000000000)

U : Type 0\nU = elim N {{1}} (λ _. Type 0) {{}} (λ _ r. r) (\\nat 85000)\n\n{defined}

q : (x y : N) (h : N → N) (k : N → U) (s : U → N) (Q : N → Type 0) → N\nq = λ x y h k s Q. {}x",
            below.expect("items"),
            String::from_iter(lets)
        );
        let ask = move || common::answers(&text, 1 << 22, 1 << 28);
        let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
        let all = thread.expect("a thread").join().expect("answers");
        (all.iter()).for_each(|(name, answer)| assert_eq!(*answer, YES, "{name}"));
    }

    /// Both sides of the argument that each use drops recur; the same after a pair that is dropped, and then needed.
    #[test]
    fn many_uses_of_one_pair_of_recursions() {
        let side =
            |k: usize, f: &str, n: usize| format!("K ({f} (\\nat {k})) (spin (\\nat {n}) x)");
        let one = |k: usize| [side(k, "h", 3_000_000), side(k, "D h", 3_000_001)];
        dropped("", (0..20).map(one));
        let at = |f: &str| [format!("{f} (spin (\\nat 200000) y)"), format!("{f} y")];
        dropped(
            "",
            [at("K x"), at("lp")].into_iter().chain((0..20).map(one)),
        );
    }

    /// Fields of instances that are not equal as functions, each met twice.
    #[test]
    fn many_fields_compared_in_vain() {
        let defined = "mk : N → {0 : N → N → N}\nmk = λ v. record {0 = λ x y. elim N {0} (λ _. N) x (λ _ r. plus v r) y}";
        let side = |k: usize, f: &str| {
            let at = ["x", "y"][k % 2];
            format!("(mk ({f} (\\nat {}))).0 {at} (\\nat 0)", k / 2)
        };
        let one = |k: usize| [side(k, "spin (\\nat 100000)"), side(k, "h")];
        dropped(defined, (0..600).map(one));
    }

    /// Each use drops another pair of recursions.
    #[test]
    fn many_pairs_of_recursions() {
        let side = |k: usize, n: usize| format!("K x (spin (\\nat {}) (h (\\nat {k})))", n + 2 * k);
        dropped("", (0..8).map(|k| [side(k, 3_000_000), side(k, 3_000_001)]));
    }

    /// Fields that are equal as functions, at long arguments that they drop.
    #[test]
    fn many_arguments_of_fields_compared_in_vain() {
        let list =
            |end: &str| (0..100).fold(end.to_string(), |l, k| format!("mc (h (\\nat {k})) ({l})"));
        let defined = format!(
            "data M : Type 0 where\n  mn : M\n  mc : N → M → M

la : (N → N) → M\nla = λ h. {}\n\nlb : (N → N) → M\nlb = λ h. {}

up : N → M\nup = λ a. elim N {{0}} (λ _. N → M) (λ _. mn) (λ _ r k. mc (K a k) (r (suc k))) (\\nat 3000) zero

app : M → M → M\napp = λ l m. elim M {{0}} (λ _. M) m (λ x _ r. mc x r) l

mk : N → M → {{0 : N → M → N; 1 : M}}\nmk = λ v p. record {{0 = λ a b. plus v a; 1 = p}}",
            list("mn"),
            list("mc zero mn")
        );
        let side = |k: usize, l: &str, at: [&str; 2]| {
            let at = at[k / 300].replace('#', &format!("(up (h (\\nat {k})))"));
            format!("(mk (\\nat {}) ({l} h)).0 x ({at})", k % 300)
        };
        for longer in ["app # (mc y mn)", "app # mn"] {
            let left = |k: usize| side(k, "la", ["mc x mn", longer]);
            let one = |k: usize| [left(k), side(k, "lb", ["mc y mn", "#"])];
            dropped(&defined, (0..600).map(one));
        }
    }

    /// A call on small data runs until the tables have forgotten it, and makes it again.
    #[test]
    fn a_call_that_makes_its_argument_again() {
        let defined = "data P : Type 0 where\n  mk : N → N → P\n  mq : N → P

turn : N → P → P → P\nturn = λ n. elim N {0} (λ _. P → P → P) (λ p _. elim P {0} (λ _. P) (λ a b. mk a b) (λ _. p) p) (λ j r p _. r p (mq j)) n

f : N → P → P\nf = λ n. elim N {0} (λ _. P → P) (λ p. elim P {0} (λ _. P) (λ a b. turn b p (mq a)) (λ _. p) p) (λ i r p. elim P {0} (λ _. P) (λ a b. elim P {0} (λ _. P) (λ _ _. elim P {0} (λ _. P) (λ _ _. mk a b) (λ _. p) (r (mk i b))) (λ _. p) (r (mk i b))) (λ _. p) p) n

fst : P → N\nfst = λ p. elim P {0} (λ _. N) (λ a _. a) (λ a. a) p";
        let one = |[n, b]: [usize; 2]| {
            let call = format!("fst (f (\\nat {n}) (mk (\\nat {n}) (\\nat {b})))");
            [call, format!("\\nat {n}")]
        };
        dropped(defined, [[3_000, 40], [40, 20_000]].into_iter().map(one));
    }

    /// A tube that was compared with the cap, a numeral, is computed when the composition is.
    #[test]
    #[cfg_attr(antt_lower_at_once, ignore = "this build meets the limit")]
    fn a_tube_that_comes_to_a_numeral() {
        let defined = "mk : N → N\nmk = λ n. elim N {0} (λ _. N) (\\nat 0) (λ _ r. suc r) n

it : (φ : 𝔽) → Path N (plus (hcom 0 1 N [φ ↦ j. mk (\\nat 200000)] (\\nat 200000)) (\\nat 0)) (\\nat 200000)
it = λ (φ : 𝔽). ⟨_⟩ \\nat 200000";
        dropped(defined, [["x", "x"].map(String::from)].into_iter());
    }

    /// Both roads come to an endless pair, above which waits a type of one element that takes long to compute; another
    /// such pair has been refused before.
    #[test]
    fn a_pair_that_both_roads_come_to_in_vain() {
        let defined = "d : N → (N → U) → (U → N) → N\nd = λ a k s. s (k a)";
        let all = [["K x (lp y)", "K x y"], ["d (lp x) k s", "d x k s"]];
        dropped(defined, all.into_iter().map(|it| it.map(String::from)));
    }

    /// What follows a case is not lowered anew for each of its paths without end.
    #[test]
    fn many_paths_take_little_room() {
        let next = "λ l a. elim B {0} (λ _. B) (# (tail l) (not a)) (# (tail l) a) (head l)";
        let defined = format!(
            "head : L → B\nhead = λ l. elim L {{0}} (λ _. B) f (λ b _ _. b) l

tail : L → L\ntail = λ l. elim L {{0}} (λ _. L) nil (λ _ r _. r) l

inc : L → L\ninc = λ l. elim L {{0}} (λ _. L) (cons t nil) (λ b r h. elim B {{0}} (λ _. L) (cons f h) (cons t r) b) l

{}loop : N → L → B\nloop = λ n. elim N {{0}} (λ _. L → B) (λ _. t) (λ _ h l. elim B {{0}} (λ _. B) (h (inc l)) (h (inc l)) (d40 l t)) n",
            tower("L → B → B", "λ _ a. a", next)
        );
        let text = format!(
            "{defined}\n\n{}",
            claim("claim", &[(&format!("loop {} nil", num(8_000)), "t")])
        );
        assert_eq!(answers(&text, 1 << 25), [YES]);
    }
}

/// The attempt on `second` is taken up again and ends; to unfold is shorter; another comparison follows.
#[test]
#[cfg_attr(antt_plain_way, ignore = "the plain way is too slow for it")]
fn what_passes_within_a_limit_passes_within_a_greater_one() {
    let spin = |n: usize| format!("(spin {} t)", num(n));
    let text = format!(
        "{BELOW}second : {{0 : B; 1 : B}} → B\nsecond = λ x. x.1\n\nclaim : (P : B → Type 0) → P (second (record {{0 = {}; 1 = {}}})) → P {} → {{0 : P (second (record {{0 = t; 1 = t}})); 1 : P t}}\nclaim = λ P p q. record {{0 = p; 1 = q}}\n",
        spin(200_000),
        spin(120_001),
        spin(120_002),
    );
    let within = move |steps: u64| {
        common::answers(&text, steps, 1 << 30)
            .last()
            .expect("the claim")
            .1
    };
    let ask = move || Vec::from_iter((1..=16).map(|k| within(k * 30_000)));
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(ask);
    let all = thread.expect("a thread").join().expect("answers");
    assert_eq!((all[0], all[15]), (LIMIT, YES), "{all:?}");
    assert!(all.is_sorted_by(|a, b| a >= b), "{all:?}");
}
