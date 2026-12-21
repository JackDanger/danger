// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chains and nests as proofs and programs have them. Four times the length takes less than the listed multiple of the steps and bytes: six, where the cost goes in line
//! with the length; twenty, where it is known to go by the square.

use super::growth::grows_less_than;
use crate::session::Status::{self, *};

/// `«…»` stands once for each number from 1 to `n`, which it names as `#`; `~` is the number before it, and `$` is `n`.
fn at_length(text: &str, n: usize) -> String {
    let mut all = String::new();
    for (k, part) in text
        .replace('$', &n.to_string())
        .split(['«', '»'])
        .enumerate()
    {
        let one = |i: usize| (part.replace('#', &i.to_string())).replace('~', &(i - 1).to_string());
        match k % 2 {
            0 => all += part,
            _ => all.extend((1..=n).map(one)),
        }
    }
    all
}

macro_rules! chains {
    ($($name:ident: $small:literal, $times:literal, $want:ident, $more:expr, $text:literal;)*) => {
        $(#[test]
        fn $name() {
            let text = |n| format!("{FIRST}{}{}", $more, at_length($text, n));
            grows_less_than($times, [$small, 4 * $small], $want as Status, text);
        })*
    };
}

chains! {
    do_state: 250, 6, Admitted, ST, "t : State ℕ\nt = do\n«  x# ← tick\n»  pure x1\n";
    do_lets: 250, 6, Admitted, ST, "t : State (L ℕ)\nt = do\n  let y0 : L ℕ = nil\n«  x# ← tick\n  let y# = id (cons x# y~)\n»  pure y$\n";
    do_pure: 250, 6, Admitted, ST, "t : State ℕ\nt = do\n  x0 ← tick\n«  x# ← pure (suc x~)\n»  pure x$\n";
    do_grows: 250, 6, Admitted, ST, "t : State ℕ\nt = do\n  x0 ← tick\n«  x# ← pure (w x~)\n»  pure (drop x$)\n";
    do_wp: 100, 20, Admitted, WP, "abbrev p : W ℕ\np = do\n«  x# ← rd\n»  pure x1\n\nt : (s : S) → p (λ n u. Ok u) s\nt s = λ «x# ». ok _\n";
    lets_implicit: 1000, 6, Admitted, "", "t : ℕ → ℕ\nt y0 =\n«  let y# = id y~ in\n»  y$\n";
    lets_grow: 500, 6, Admitted, "", "t : ℕ → ℕ\nt y0 =\n«  let y# = w y~ in\n»  drop y$\n";
    lets_pairs: 500, 6, Admitted, "", "t : (ℕ → ℕ × ℕ) → ℕ → ℕ\nt f a0 =\n«  let (a#, b#) = f a~ in\n»  a$\n";
    lets_proofs: 500, 6, Admitted, "", "t : (s0 : S) (n : ℕ) → ℕ\nt s0 n =\n«  let s# = step n s~ in\n  let p# : Ok s# = ok _ in\n»  n\n";
    lets_functions: 500, 6, Admitted, "", "t : ℕ → ℕ\nt n =\n  let f0 : ℕ → ℕ = λ x. suc x in\n«  let f# : ℕ → ℕ = λ x. id (f~ x) in\n»  f$ n\n";
    lets_late: 500, 6, Admitted, "", "t : ℕ → ℕ\nt n =\n  let T : Type 0 = _ in\n  let f : T → ℕ = λ y0.\n«    let y# = w y~ in\n»    drop y$ in\n  f n\n";
    blanks_under: 500, 6, Admitted, "", "t : (g : (ℕ → ℕ) → ℕ) → ℕ → ℕ\nt g n =\n«  let c# : ℕ = _ in let z# = g (λ x. let e : c# ≡ n = refl in x) in\n»  n\n";
    nest_id: 1000, 6, Admitted, "", "t : ℕ → ℕ\nt n = «id (»n«)»\n";
    nest_w: 1000, 6, Admitted, "", "t : ℕ → ℕ\nt n = drop («w (»n«)»)\n";
    nest_late: 1000, 6, Admitted, "", "t : ℕ → ℕ\nt n = let T : Type 0 = _ in let f : T → ℕ = λ b. drop («w (»b«)») in f n\n";
    nest_nil: 500, 6, Admitted, APP, "t : ℕ → ℕ\nt n = drop («app nil (»w n«)»)\n";
    nest_left: 500, 6, Admitted, APP, "t : ℕ → L ℕ\nt n = let u = «app (»app nil nil«) nil» in app u (w n)\n";
    vec_literal: 500, 6, Admitted, "", "t : ℕ → ℕ\nt n = let v : Vec ℕ _ = «vcons n (»vnil«)» in drop v\n";
    trans_chain: 250, 6, Admitted, "", "t : (x0 : ℕ) «(x# : ℕ) (p# : x~ ≡ x#) »→ x0 ≡ x$\nt x0 «x# p# »= «trans p# (»refl«)»\n";
    ap_chain: 100, 20, Admitted, "", "t : (f : ℕ → ℕ) (x y : ℕ) → x ≡ y → ℕ\nt f x y p0 =\n«  let p# = ap f p~ in\n»  drop p$\n";
    binders_lets: 500, 6, Admitted, BIND, "t : S → ℕ\nt y0 =\n«  bind y~ (λ x# p#. let y# : S = step x# y~ in\n»  zero«)»\n";
    statement: 500, 6, Admitted, "", "t : (s0 : S)«\n  → (x# : ℕ) → let s# : S = step x# s~ in Ok s#»\n  → ℕ\nt = λ s0 «x# p# ». zero\n";
    telescope: 250, 6, Admitted, "", "t : (P : ℕ → Type 0) (x0 : ℕ) «(x# : ℕ) (p# : P (x~ + x#)) »→ ℕ\nt P x0 «x# p# »= «drop p# + (»zero«)»\n";
    implicits_many: 250, 20, Admitted, "", "f : {«a# »: ℕ} → «Vec ℕ a# → »ℕ\nf «_ »= zero\n\nt : ℕ\nt = f «vnil »\n";
    record_sum: 200, 20, Admitted, "", "record Rc : Type 0 where\n  f0 : ℕ\n«  f# : ℕ\n»\nsum : Rc → ℕ\nsum r = r.f0« + r.f#»\n";
    record_dep: 100, 6, Admitted, "", "record Rc : Type 0 where\n  s0 : S\n«  s# : S\n  p# : s# ≡ step zero s~\n»\nmk : S → Rc\nmk s = record { s0 = s«; s# = _; p# = refl» }\n";
    record_updates: 500, 6, Admitted, "", "t : S → ℕ → S\nt r0 n =\n«  let r# : S = record r~ { a = r~.b + n } in\n»  r$\n";
    match_long: 200, 6, Admitted, "", "data E : Type 0 where\n«  c# : ℕ → E\n»\nf : E → L ℕ\n«f (c# n) = id (w n)\n»\ng : (e : E) → f e ≡ f e\n«g (c# n) = refl\n»";
    elim_nested: 100, 6, Admitted, "", "t : (ℕ → B) → ℕ → ℕ\nt f x0 =\n«  elim x~ [ zero ↦ id zero | suc x# ↦\n»  x$« ]»\n";
    elim_lets: 100, 6, Admitted, "", "t : (S → B) → S → ℕ → S\nt f s0 n =\n«  let s# : S = elim (f s~) [ tt ↦ step n s~ | ff ↦ id s~ ] in\n»  s$\n";
    elim_states: 100, 6, Admitted, "", "t : (S → B) → S → ℕ → S\nt f s0 n =\n«  let s# = step n s~ in elim (f s#) [ tt ↦ id s# | ff ↦\n»  s$« ]»\n";
    faces_at_a_call: 2, 100, Admitted, "", "data V : ℕ → Type 0 where\n  mk : (n : ℕ) → V n\n\ng : «(i# : 𝕀) → »(«[ i# = 0 ∨ i# = 1 ] → »ℕ) → ℕ\ng «i# »u = zero\n\nf : {n : ℕ} → V n → «(i# : 𝕀) → »ℕ\nf {n = zero} v «i# »= zero\nf {n = suc n} v «i# »= g «i# »(«[ i# = 0 ∨ i# = 1 ↦ »f (mk n) «i# »« ]»)\n";
    vec_match: 100, 20, Admitted, "", "f : Vec ℕ («suc (»zero«)») → ℕ\nf («vcons x# (»vnil«)») = id x1\n";
    where_chain: 100, 6, Admitted, "", "t : ℕ → S → S\nt n s = h$ n\n  where\n    h0 : ℕ → S\n    h0 m = s\n«    h# : ℕ → S\n    h# zero = id (h~ n)\n    h# (suc m) = step m (h~ m)\n»";
    where_proofs: 100, 6, Admitted, "", "t : (n : ℕ) (s : S) → ℕ\nt n s = drop p$\n  where\n    s0 : S\n    s0 = s\n«    s# : S\n    s# = step n s~\n    p# : Ok s#\n    p# = ok _\n»";
    section: 50, 6, Admitted, "", "mod _ (a0 : ℕ) «(a# : ℕ) »where\n  d0 : ℕ\n  d0 = a0\n«\n  d# : ℕ\n  d# = id (d~ + a#)\n»";
    instances: 25, 20, Admitted, "", "record D (A : Type 0) : Type 0 where\n  v : A\n\ninstance abbrev dn : D ℕ\ndn = record { v = zero }\n\ninstance abbrev dl : {A : Type 0} ⦃a : D A⦄ → D (L A)\ndl ⦃a⦄ = record { v = w a.v }\n\nabbrev get : {A : Type 0} ⦃d : D A⦄ → A → A\nget ⦃d⦄ x = d.v\n\nt : ℕ → ℕ\nt y0 =\n«  let y# = w (get y~) in\n»  drop y$\n";
    rw_chain: 50, 20, Admitted, "", "t : (P : ℕ → Type 0) (x0 : ℕ) «(x# : ℕ) (p# : x~ ≡ x#) »→ P x$ → P x0\nt P x0 «x# p# »h = «rw p# (»h«)»\n";
    tactic_after_lets: 50, 20, Admitted, BIND, "z : (n : ℕ) → n + zero ≡ n\nz zero = refl\nz (suc n) = ap suc (z n)\n\nt : S → ℕ\nt y0 =\n«  bind y~ (λ x# p#. let y# : S = step x# y~ in let e# : x# + zero ≡ x# = simp z refl in\n»  zero«)»\n";
    refused_late: 250, 6, Rejected, ST, "t : State ℕ\nt = do\n  x0 ← tick\n«  x# ← pure (w x~)\n»  pure x$\n";
    unsolved_late: 250, 6, Unsolved, "", "t : ℕ\nt = drop («w (»nil«)»)\n";
    paths_nested: 100, 6, Admitted, "", "t : (x : ℕ) (p : x ≡ x) → x ≡ x\nt x p0 =\n«  let p# : x ≡ x = λ i. hcom 0 1 (p~ i) [ i = 0 ↦ j. x | i = 1 ↦ j. id (p~ j) ] in\n»  p$\n";
    dims_nested: 100, 6, Admitted, "", "abbrev lamI : (𝕀 → ℕ) → ℕ\nlamI f = zero\n\nt : (u : 𝕀 → ℕ → ℕ) → ℕ → ℕ\nt u y0 =\n«  lamI (λ i#. let y# = id (u i# y~) in\n»  y$«)»\n";
    levels_chain: 250, 6, Admitted, "", "abbrev k {ℓ κ} : {A : Type ℓ} {C : Type κ} → A → C → A\nk a c = a\n\nt : ℕ → ℕ\nt y0 =\n«  let y# = k y~ (k ℕ y~) in\n»  y$\n";
    long_under_binders: 60, 6, Admitted, WIND, "t : (W : ℕ → Type 0) (on : ℕ → (s : ℕ) → W s → ℕ) (h : ℕ → ℕ) (c : ℕ) → ℕ\nt W on h c =\n  let all : (s0 : ℕ) →\n«      (w# : W s~) → let s# : ℕ = on (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h c)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) s~ w# in\n»      s$ ≡ wind far s$ =\n    λ s0.\n«      λ w#. let s# : ℕ = on (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h (h c)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) s~ w# in\n»      refl {a = s$} in c\n";
    implicits_handed_down: 160, 20, Admitted, SEEN, "abbrev listed : ℕ → L C\nlisted x = «cons (plain x #) (»nil«)»\n\nt : (x : ℕ) → Seen (listed x) (each (listed x))\nt x = «both (own ~ refl) (»none«)»\n";
}

/// What is inferred in the statement of a definition that may have a twin is computed: here the types of lets, which hold nests of lets and the lets before.
/// The text goes by the square, and the kernel's work by more.
#[test]
fn types_of_lets_computed_for_a_twin() {
    let text = |n| {
        let mut nest = String::from("node (λ x. t) (λ x y. t)");
        let mut lets = format!("let u = {nest} in\n");
        for _ in 0..n {
            nest = format!("let a = ({nest}) in node (λ x. a.one x) (λ x y. a.two x y)");
            lets += &format!("      let u = left ({nest}) u in let m = of u in\n");
        }
        format!(
            "{FIRST}{NODE}module _ (t : ℕ) where\n  abbrev f :\n      {lets}      ℕ\n  f = zero\n"
        )
    };
    grows_less_than(40, [12, 48], Admitted, text);
}

/// What is inferred in a helper is computed too: here records whose fields hold one long sum, and were first read at different depths. They are read
/// by rows and then by columns, as often as there are fields.
#[test]
fn fields_that_were_read_at_different_depths() {
    let text = |n: usize| {
        let each = |f: &dyn Fn(usize) -> String, sep| Vec::from_iter((0..n).map(f)).join(sep);
        let seen = |f: &dyn Fn(usize) -> String| {
            format!(
                "      let e = see (yes record {{ {} }}) in\n",
                each(f, "; ")
            )
        };
        let fields = each(&|j| format!("  f{j} : ℕ\n"), "");
        let sums = at_length(
            "«      let b# = b~ + b~ + b~ + b~ + b~ + b~ + b~ + b~ in\n»",
            200,
        );
        let cell = |i, j| format!("      let c{i}x{j} = b200 + s.f{i} + s.f{j} in\n");
        let cells = each(&|i| each(&|j| cell(i, j), ""), "");
        let rows = each(&|i| seen(&|j| format!("f{j} = c{i}x{j}")), "");
        let columns = each(&|i| seen(&|j| format!("f{j} = c{j}x{i}")), "");
        format!(
            "{FIRST}record R : Type 0 where\n{fields}\ndata Yes : R → Type 0 where\n  yes : (r : R) → Yes r\n\nsee : {{r : R}} → Yes r → ℕ\nsee y = zero\n\nt : R → ℕ\nt s = h zero\n  where\n    h : ℕ → ℕ\n    h y =\n      let b0 = s.f0 in\n{sums}{cells}{rows}{columns}      y\n"
        )
    };
    grows_less_than(6, [4, 16], Admitted, text);
}

/// A value that names more variables than a term lists, under more and more binders, is read at each of these depths and then again.
#[test]
fn a_value_of_many_variables_under_many_binders() {
    let text = |n: usize| {
        let [vars, sum] = ["«x# »", "«x# ⊕ »zero"].map(|it| at_length(it, 130));
        let doubled = at_length("«d (»id«)»", 10);
        let lets = at_length("«      let r# : ℕ = under (λ z. r~) in\n»", n);
        let again = (1..=n).fold("y".into(), |it, k| format!("r{k} ⊕ under (λ w. {it})"));
        format!(
            "{FIRST}infixr 5 ◌⊕◌\n◌⊕◌ : ℕ → ℕ → ℕ\na ⊕ b = a\n\nunder : (ℕ → ℕ) → ℕ\nunder f = zero\n\nl : ℕ → ℕ\nl n = n\n\nr : ℕ → ℕ\nr n = n\n\ndata Yes : ℕ → Type 0 where\n  yes : (n : ℕ) → Yes n\n\nsee : {{n : ℕ}} → Yes n → ℕ\nsee y = zero\n\nt : ({vars}: ℕ) → ℕ\nt {vars}= h zero\n  where\n    h : ℕ → ℕ\n    h y =\n      let d : (ℕ → ℕ) → ℕ → ℕ = λ f z. f (l z) ⊕ f (r z) in\n      let r0 : ℕ = {doubled} ({sum}) in\n{lets}      let v : ℕ = r{n} ⊕ under (λ w. {again}) in\n      see (yes v)\n"
        )
    };
    grows_less_than(6, [60, 240], Admitted, text);
}

const FIRST: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data B : Type 0 where
  tt ff : B

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

ap {ℓ ℓ'} : {A : Type ℓ} {C : Type ℓ'} (f : A → C) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

trans {ℓ} : {A : Type ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans {x = x} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. x | i = 1 ↦ j. q j ]

abbrev id : {A : Type 0} → A → A
id a = a

abbrev w : {A : Type 0} → A → L A
w a = cons a nil

abbrev drop : {A : Type 0} → A → ℕ
drop a = zero

record S : Type 0 where
  a : ℕ
  b : ℕ

step : ℕ → S → S
step n s = record { a = n; b = s.a }

data Ok : S → Type 0 where
  ok : (s : S) → Ok s

";

const ST: &str = "\
abbrev State : Type 0 → Type 0
State A = ℕ → A × ℕ

infixl 1 ◌>>=◌ ◌>>◌
◌>>=◌ : {A C : Type 0} → State A → (A → State C) → State C
◌>>=◌ m f = λ s. let (a, s') = m s in f a s'

◌>>◌ : {A C : Type 0} → State A → State C → State C
◌>>◌ m n = m >>= (λ _. n)

pure : {A : Type 0} → A → State A
pure a = λ s. (a, s)

tick : State ℕ
tick = λ s. (s, suc s)

";

const WP: &str = "\
abbrev W : Type 0 → Type 1
W A = (A → S → Type 0) → S → Type 0

infixl 1 ◌>>=◌
abbrev ◌>>=◌ : {A C : Type 0} → W A → (A → W C) → W C
m >>= f = λ k s. m (λ a t. f a k t) s

abbrev pure : {A : Type 0} → A → W A
pure a = λ k s. k a s

abbrev rd : W ℕ
rd = λ k s. (n : ℕ) → k n (step n s)

";

const APP: &str =
    "app : {A : Type 0} → L A → L A → L A\napp nil y = y\napp (cons a x) y = cons a (app x y)\n\n";

const BIND: &str = "abbrev bind : (s : S) → (ℕ → Ok s → ℕ) → ℕ\nbind s f = zero\n\n";

/// `wind far a` is long to compute: it is asked of the kernel.
const WIND: &str = "abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n\nabbrev far : ℕ\nfar = twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (suc zero)))))))))))))))))\n\nabbrev wind : ℕ → ℕ → ℕ\nwind zero a = a\nwind (suc k) a = wind k a\n\n";

const SEEN: &str = "\
data C : Type 0 where
  plain : ℕ → ℕ → C
  loose : C → C

abbrev tight : C → C
tight (loose c) = tight c
tight c = c

abbrev nth : L C → ℕ → C
nth nil _ = plain zero zero
nth (cons c _) zero = c
nth (cons _ r) (suc i) = nth r i

abbrev each : L C → L C
each nil = nil
each (cons c r) = cons (loose c) (each r)

record Seen (given all : L C) : Type 0 where
  height : ℕ

abbrev none : {given : L C} → Seen given nil
none = record { height = zero }

abbrev both : {given : L C} {c : C} {r : L C} → Seen given (cons c nil) → Seen given r → Seen given (cons c r)
both one _ = record { height = one.height }

abbrev own : {given : L C} {c : C} (i : ℕ) → tight (nth given i) ≡ tight c → Seen given (cons c nil)
own _ _ = record { height = zero }

";

const NODE: &str = "\
record Node : Type 0 where
  one : ℕ → ℕ
  two : ℕ → ℕ → ℕ

abbrev node : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → Node
node one two = record { one = one; two = two }

abbrev left : Node → Node → Node
left a b = a

record Of (a : Node) : Type 0 where
  it : ℕ

abbrev of : (a : Node) → Of a
of a = record { it = zero }

";
