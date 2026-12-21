// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two recursive calls at closed data are compared as calls: what that buys, what it must not accept, and where it must not look.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L : Type 0 where
  nil : L
  cons : ℕ → L → L

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ _. a

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

abbrev drop : ℕ → L → L
drop zero xs = xs
drop (suc n) nil = nil
drop (suc n) (cons x xs) = drop n xs

abbrev twice : ℕ → ℕ → ℕ
twice zero m = m
twice (suc n) zero = zero
twice (suc n) (suc m) = twice n m + twice n m

abbrev mutual
  ev : ℕ → L → L
  ev zero xs = xs
  ev (suc n) nil = nil
  ev (suc n) (cons x xs) = od n xs
  od : ℕ → L → L
  od zero xs = xs
  od (suc n) nil = nil
  od (suc n) (cons x xs) = ev n xs

abbrev drop-to : (ℕ → ℕ) → ℕ → L → L
drop-to f zero xs = xs
drop-to f (suc n) nil = cons (f 0) nil
drop-to f (suc n) (cons x xs) = drop-to f n xs

abbrev both : ℕ → L → L × L
both zero xs = (xs, nil)
both (suc n) nil = (nil, nil)
both (suc n) (cons x xs) = ((both n xs).1, (both n xs).0)

abbrev past : ℕ → ℕ → L → L
past zero a xs = xs
past (suc n) a nil = nil
past (suc n) a (cons x xs) = past n a xs

data T : Type 0 where
  mk : ℕ → ℕ → T

abbrev staged : ℕ → T → (L → L)
staged zero a = λ b. b
staged (suc n) a = elim a as (λ _. L → L) [ mk d e ↦ λ b. elim b as (λ _. L) [ nil ↦ cons d nil | cons c r ↦ staged n a r ] ]

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev down : ℕ → ℕ → ℕ
down zero a = a
down (suc n) zero = zero
down (suc n) (suc a) = down n (pred (suc (suc a)))

abbrev copies : ℕ → ℕ → L
copies a zero = nil
copies a (suc n) = cons a (copies a n)

data Act : Type 0 where
  goto : ℕ → Act
  fork : Act → Act → Act

abbrev Ok : (ℕ → Act) → ℕ → Act → Type 0
Ok f zero x = L
Ok f (suc k) (goto n) = Ok f k (f n)
Ok f (suc k) (fork x y) = Ok f k x × Ok f k y

";

/// The verdict on `w`, which meets no limit and no internal error, and its steps.
fn checked(text: &'static str) -> (Status, u64) {
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions::on(stack);
        let checked = check_file_with(&format!("{HEAD}{text}"), opts);
        let w = checked.decls.iter().find(|d| d.name == "w").expect("w");
        let said = format!("{:?}", w.errors);
        assert!(
            w.errors.iter().all(|e| e.limit.is_none()) && !said.contains("Internal"),
            "{said}"
        );
        (w.status, w.steps.elaboration + w.steps.kernel)
    })
}

/// By cases, the first two double with each unit of the number, and the others take its square, or some 60 steps a unit. The last two
/// need a note that a projection inherits, and a note on a folded answer.
#[test]
fn a_call_against_its_clause_is_cheap() {
    for (text, most) in [
        (
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = refl\n",
            10_000,
        ),
        (
            "w : (k : ℕ) → twice 41 (suc k) ≡ twice 40 k + twice 40 k\nw k = λ _. twice 40 k + twice 40 k\n",
            10_000,
        ),
        (
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 400 (cons x m)) → P (od 399 m)\nw P x m h = h\n",
            20_000,
        ),
        (
            "w : (x : ℕ) (m : L) → drop 400 (cons x m) ≡ drop 399 m\nw x m = refl\n",
            25_000,
        ),
        (
            "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 400 (cons x m) ≡ drop 399 o\nw x m o p = λ i. drop 399 (p i)\n",
            30_000,
        ),
        (
            "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 400 (cons x m)).0 → P (both 399 m).1\nw P x m h = h\n",
            20_000,
        ),
        (
            "w : (x : ℕ) → down 400 (suc x) ≡ down 399 (pred (suc (suc x)))\nw x = refl\n",
            25_000,
        ),
    ] {
        let (status, steps) = checked(text);
        assert!(
            status == Status::Admitted && steps < most,
            "{status:?} in {steps} steps: {text}"
        );
    }
}

/// The number, an argument, what the function holds, a projection of the answer, the function of a block, a point of a path, a hypothesis's code,
/// an argument that an earlier closure took.
#[test]
fn calls_that_differ_are_told_apart() {
    for text in [
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (drop 9 (cons x m)) → P (drop 7 m)\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m o : L) → P (drop 9 (cons x m)) → P (drop 8 o)\nw P x m o h = h\n",
        "w : (P : L → Type 0) (f g : ℕ → ℕ) (x : ℕ) (m : L) → P (drop-to f 9 (cons x m)) → P (drop-to g 8 m)\nw P f g x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (both 9 (cons x m)).0 → P (both 8 m).0\nw P x m h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (m : L) → P (ev 9 (cons x m)) → P (od 7 m)\nw P x m h = h\n",
        "w : (x : ℕ) (m o : L) (p : m ≡ o) → drop 9 (cons x m) ≡ drop 8 m\nw x m o p = λ i. drop 8 (p i)\n",
        "w : (P : L → Type 0) (a b : ℕ) → P (copies a 4) → P (cons a (copies b 3))\nw P a b h = h\n",
        "w : (P : L → Type 0) (x : ℕ) (y : L) → P (staged 3 (mk 1 0) (cons x y)) → P (staged 3 (mk 0 0) (cons x y))\nw P x y h = h\n",
    ] {
        assert_eq!(checked(text).0, Status::Rejected, "{text}");
    }
}

/// The calls are types. By cases they double with each unit of the number.
#[test]
fn two_types_are_compared_as_calls() {
    let with = |g, n| {
        format!(
            "w : (f g : ℕ → Act) → Ok f 12 (fork (goto 0) (goto 1)) → Ok f 11 (goto 0) × Ok {g} 11 (goto {n})\nw f g p = p\n"
        )
        .leak()
    };
    let (status, steps) = checked(with("f", 1).replace("12", "60").replace("11", "59").leak());
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
    assert_eq!(checked(with("g", 1)).0, Status::Rejected);
    assert_eq!(checked(with("f", 0)).0, Status::Rejected);
}

/// The two types differ in an argument that is never read, so their attempt fails. Their cases are functions, and two calls in those are still compared as calls.
#[test]
fn a_failure_at_types_leaves_terms_their_attempt() {
    let text = "\
data Step : Type 0 where
  pass : ℕ → Step → Step
  to : ℕ → Step
  split : Step → Step → Step

abbrev H : (ℕ → Step) → ℕ → ℕ → Step → (ℕ → Type 0)
H f zero b x = λ m. m ≡ 0
H f (suc k) b (pass c x) = H f k c x
H f (suc k) b (to n) = H f k 0 (f n)
H f (suc k) b (split x y) = λ m. H f k 0 x m × H f k 0 y m

w : (f : ℕ → Step) (s : Step) → H f 20 9 (pass 1 s) 3 → H f 20 9 (pass 2 s) 3
w f s p = p
";
    let (status, steps) = checked(text);
    assert!(status == Status::Admitted && steps < 5_000, "{steps}");
}

/// The two calls agree, and the cases of the match that waits on their answers hold `a` and `b`.
#[test]
fn frames_on_two_equal_calls_are_compared() {
    let text = "\
abbrev g : ℕ → ℕ → L → L
g zero p xs = xs
g (suc n) p nil = nil
g (suc n) p (cons x xs) = elim (g n zero xs) as (λ _. L) [ nil ↦ cons p nil | cons c r ↦ r ]

w : (P : L → Type 0) (a b x y : ℕ) (m : L) → P (g 5 a (cons x (cons y m))) → P (g 5 b (cons x (cons y m)))
w P a b x y m h = h
";
    assert_eq!(checked(text).0, Status::Rejected);
}

/// The arguments differ, and are never read.
#[test]
fn a_failed_attempt_is_not_the_answer() {
    let text = "w : (P : L → Type 0) (a b x : ℕ) (m : L) → P (past 5 a (cons x m)) → P (past 5 b (cons x m))\nw P a b x m h = h\n";
    assert_eq!(checked(text).0, Status::Admitted);
}

/// Two functions differ in a case that never runs, where their values are equal by 2¹⁴ steps of computing.
#[test]
fn cases_with_other_code_are_not_compared() {
    let text = "\
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pw : ℕ → ℕ
pw zero = suc zero
pw (suc n) = dbl (pw n)

abbrev pw2 : ℕ → ℕ
pw2 zero = suc zero
pw2 (suc n) = let t : ℕ = pw2 n in t + t

data C : Type 0 where
  stop : C
  next : C → C
  never : C → C

abbrev one : C → L → ℕ
one stop xs = zero
one (next c) nil = zero
one (next c) (cons x r) = one c r
one (never c) xs = pw 14

abbrev two : C → L → ℕ
two stop xs = zero
two (next c) nil = zero
two (next c) (cons x r) = two c r
two (never c) xs = pw2 14

w : (P : ℕ → Type 0) (m : L) → P (one (next (next (next stop))) m) → P (two (next (next (next stop))) m)
w P m h = h
";
    // (the kernel does compare them; elaboration does not)
    antt_terms::with_large_stack(move |stack| {
        let c = check_file_with(&format!("{HEAD}{text}"), CheckOptions::on(stack));
        let w = c.decls.last().expect("w");
        assert!(
            w.status == Status::Admitted && w.steps.elaboration < 5_000,
            "{w:?}"
        );
    });
}

/// A log that nothing reads differs in its oldest entry, so the comparison as calls fails late, inside an attempt on two calls of `+` or of `idn`.
/// Made again at each level, or remembered as a refusal (the third text), it would spend the attempts, and `cnt 16` would be unfolded on both sides: some 6,000,000 steps.
#[test]
fn a_late_failure_is_the_last_on_its_path() {
    for text in [
        "\
abbrev cnt : ℕ → ℕ → ℕ
cnt zero x = x
cnt (suc n) x = cnt n x + cnt n (suc x)

abbrev len : L → ℕ
len nil = zero
len (cons x r) = suc (len r)

abbrev idn : ℕ → ℕ
idn x = x

abbrev go : ℕ → L → ℕ → L → ℕ
go zero st q xs = cnt 16 q
go (suc n) st q nil = zero
go (suc n) st q (cons x r) = x + go n (cons x st) q r

w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P (go DEEP (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons a nil))))))))))))))))) (len m) m) → P (go DEEP (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons b nil))))))))))))))))) (idn (len m)) m)
w P a b m h = h
",
        "\
abbrev cnt : ℕ → ℕ → ℕ
cnt zero x = x
cnt (suc n) x = cnt n x + cnt n (suc x)

abbrev len : L → ℕ
len nil = zero
len (cons x r) = suc (len r)

abbrev idn : ℕ → ℕ
idn x = x

abbrev go : ℕ → L → ℕ → L → ℕ
go zero st q xs = cnt 16 q
go (suc n) st q nil = zero
go (suc n) st q (cons x r) = x + go n (cons x st) q r

w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P OPEN(go 3 (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons a nil))))))))))))))))) (len m) m)CLOSE → P OPEN(go 3 (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons b nil))))))))))))))))) (idn (len m)) m)CLOSE
w P a b m h = h
",
        "\
abbrev cnt : ℕ → ℕ → ℕ
cnt zero x = x
cnt (suc n) x = cnt n x + cnt n (suc x)

abbrev len : L → ℕ
len nil = zero
len (cons x r) = suc (len r)

abbrev idn : ℕ → ℕ
idn x = x

abbrev pad : L → L
pad t = cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (cons zero (t))))))))))))))))))))))))))))))))))))))))

abbrev go : ℕ → L → ℕ → L → ℕ
go zero st q xs = q
go (suc n) st q nil = zero
go (suc n) st q (cons x r) = x + go n (pad st) q r

abbrev kk : ℕ → ℕ → ℕ
kk a b = b

abbrev tower : ℕ → ℕ → ℕ → ℕ
tower zero a b = b
tower (suc n) a b = kk a (tower n a b)

w : (P : ℕ → Type 0) (a b : ℕ) (m : L) → P (tower DEEP (go 3 (cons a nil) (len m) m) (cnt 16 (len m))) → P (tower DEEP (go 3 (cons b nil) (idn (len m)) m) (cnt 16 (idn (len m))))
w P a b m h = h
",
    ] {
        let attempts = 64;
        let text = (text.replace("DEEP", &(attempts + 4).to_string()))
            .replace("OPEN", &"(idn ".repeat(attempts))
            .replace("CLOSE", &")".repeat(attempts));
        let (status, steps) = checked(text.leak());
        assert!(status == Status::Admitted && steps < 60_000, "{status:?} in {steps} steps");
    }
}

/// Under a face a call hands back `x` or `y`, which are older than it. That says nothing of them elsewhere.
#[test]
fn a_call_is_not_noted_on_a_value_older_than_itself() {
    for text in [
        "\
record R : Type 0 where
  fst : ℕ

abbrev g : ℕ → R → ℕ
g zero a = a.fst
g (suc n) a = g n a

abbrev k : (i : 𝕀) (a : R) → ℕ [ i = 0 ↦ g 2 a | i = 1 ↦ g 2 a ]
k i a = g 2 a

w : (m : ℕ) (P : ℕ → Type 0) → P (elim m [ zero ↦ zero | suc n ↦ zero ]) → P (elim m [ zero ↦ suc zero | suc n ↦ zero ])
w m P =
  let x : ℕ = elim m [ zero ↦ zero | suc n ↦ zero ] in
  let y : ℕ = elim m [ zero ↦ suc zero | suc n ↦ zero ] in
  let q1 : x ≡ x = λ _. x in
  let q2 : y ≡ y = λ _. y in
  let rx : R = record { fst = x } in
  let ry : R = record { fst = y } in
  let d : rx ≡ ry → x ≡ y = λ p. λ i. let a : R = p i in k i a in
  let e : P x → P y = λ h. h in
  e
",
        "\
record R : Type 0 where
  fst : ℕ

abbrev g : ℕ → (ℕ → R) → ℕ
g zero a = (a zero).fst
g (suc n) a = g n a

abbrev k : (i : 𝕀) (a : ℕ → R) → ℕ [ i = 0 ↦ g 2 a | i = 1 ↦ g 2 a ]
k i a = g 2 a

w : (m : ℕ) (P : ℕ → Type 0) → P (elim m [ zero ↦ zero | suc n ↦ zero ]) → P (elim m [ zero ↦ suc zero | suc n ↦ zero ])
w m P =
  let x : ℕ = elim m [ zero ↦ zero | suc n ↦ zero ] in
  let y : ℕ = elim m [ zero ↦ suc zero | suc n ↦ zero ] in
  let q1 : x ≡ x = λ _. x in
  let q2 : y ≡ y = λ _. y in
  let rx : R = record { fst = x } in
  let ry : R = record { fst = y } in
  let d : rx ≡ ry → x ≡ y = λ p. λ i. let a : ℕ → R = λ _. p i in k i a in
  let e : P x → P y = λ h. h in
  e
",
    ] {
        assert_eq!(checked(text).0, Status::Rejected, "{text}");
    }
}

/// A remembered call carries a computed hypothesis out of the scope of `y`, which its eliminator holds.
#[test]
fn a_hypothesis_that_a_key_has_met_is_not_read() {
    let text = "\
mod _ (snd : L → (L → L) → L → L) (g0 : (L → L) → L) (g k2 : (L → L) → L → L) (k0 : L → L) (y : ℕ) where
  abbrev F : ℕ → L → L
  F zero = k0
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ snd (g0 (F n)) (g (F n)) | suc q ↦ elim q as (λ _. L → L) [ zero ↦ snd (g0 (F n)) (k2 (F n)) | suc t ↦ λ x. cons y x ] ]

w : (P : L → Type 0) (Q : (ℕ → L → L) → (ℕ → L → L) → Type 0) (m : L) → ℕ
w P Q m =
  let k0 : L → L = λ x. nil in
  let k1 : L → L = λ x. nil in
  let g0 : (L → L) → L = λ k. nil in
  let g : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] | cons a r ↦ λ x. x ] in
  let k2 : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. k x | cons a r ↦ λ x. k x ] in
  let sn : L → (L → L) → L → L = λ a b. b in
  let e0 : P (k2 (λ x. x) m) → P m = λ h. h in
  let e00 : P (g (λ x. x) nil) → P nil = λ h. h in
  let e1 : Q (λ y. F sn g0 g k2 k0 y 2) (λ y. F sn g0 g k2 k1 y 2) → Q (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) = λ h. h in
  let e3 : P (k2 (g k0) m) → P (k2 (g k1) m) = λ h. h in
  zero
";
    assert_eq!(checked(text).0, Status::Admitted);
}

/// The same, where a projection hands the hypothesis on once it is computed.
#[test]
fn nor_one_that_a_key_met_computed() {
    let text = "\
mod _ (snd : L → (L → L) → L → L) (g0 : (L → L) → L) (g k2 : (L → L) → L → L) (k0 : L → L) (y : ℕ) where
  abbrev F : ℕ → L → L
  F zero = k0
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ let p : (L → L) × ℕ = (F n, zero) in snd (elim (p.0 nil) as (λ _. L) [ nil ↦ g0 p.0 | cons a r ↦ g0 p.0 ]) (g p.0) | suc q ↦ elim q as (λ _. L → L) [ zero ↦ let p : (L → L) × ℕ = (F n, zero) in snd (elim (p.0 nil) as (λ _. L) [ nil ↦ g0 p.0 | cons a r ↦ g0 p.0 ]) (k2 p.0) | suc t ↦ λ x. cons y x ] ]

w : (P : L → Type 0) (Q : (ℕ → L → L) → (ℕ → L → L) → Type 0) (m : L) → ℕ
w P Q m =
  let k0 : L → L = λ x. nil in
  let k1 : L → L = λ x. nil in
  let g0 : (L → L) → L = λ k. nil in
  let g : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] | cons a r ↦ λ x. x ] in
  let k2 : (L → L) → L → L = λ k. elim (k nil) as (λ _. L → L) [ nil ↦ λ x. k x | cons a r ↦ λ x. k x ] in
  let sn : L → (L → L) → L → L = λ a b. b in
  let e0 : P (k2 (λ x. x) m) → P m = λ h. h in
  let e00 : P (g (λ x. x) nil) → P nil = λ h. h in
  let e1 : Q (λ y. F sn g0 g k2 k0 y 2) (λ y. F sn g0 g k2 k1 y 2) → Q (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) (λ y. λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ]) = λ h. h in
  let e3 : P (k2 (g k0) m) → P (k2 (g k1) m) = λ h. h in
  zero
";
    assert_eq!(checked(text).0, Status::Admitted);
}

/// The hypothesis is `k0`, which is older than its eliminator: the answer is remembered under `k0`, and is met again where `y` is out of scope.
#[test]
fn a_call_of_an_older_closure_is_not_noted() {
    let text = "\
mod _ (sn : L → L → L) (k0 : L → L) (m : L) (y : ℕ) where
  abbrev F : ℕ → L → L
  F zero = k0
  F (suc n) = elim n as (λ _. L → L) [ zero ↦ λ x. sn (F n m) (sn (F n m) nil) | suc q ↦ λ x. cons y x ]

w : (P : L → Type 0) (Q : (ℕ → L) → (ℕ → L) → Type 0) (m : L) → ℕ
w P Q m =
  let k0 : L → L = λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] in
  let k1 : L → L = λ x. elim x as (λ _. L) [ nil ↦ nil | cons a r ↦ r ] in
  let sn : L → L → L = λ a b. b in
  let e1 : Q (λ y. F sn k0 m y 1 nil) (λ y. F sn k1 m y 1 nil) → Q (λ y. nil) (λ y. nil) = λ h. h in
  let e3 : P (k0 m) → P (k1 m) = λ h. h in
  zero
";
    assert_eq!(checked(text).0, Status::Admitted);
}
