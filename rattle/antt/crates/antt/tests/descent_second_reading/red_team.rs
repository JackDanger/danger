// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Texts on descent (less a closed term at the end of some). Beside each function stands what this reading must say of it. Each `Descends` was
//! checked by hand to end on every argument; of the others the test asks only that the reading does
//! not justify them. In the texts marked `NotScoped` a function of a `where` block calls the function
//! that the block belongs to, or one declared with it, which the scope checker refuses: they never
//! reach this reading.

use antt_elab::session::NoModules;

use crate::descent::{Verdict, Why, groups};
use crate::read::Reader;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Expect {
    Loops,
    Descends,
    Undecided(Why),
    NotScoped,
    /// (expected of none: every function named below calls itself or another)
    NoCalls,
}

struct Text {
    name: &'static str,
    /// whether [`LISTS`] stands between [`PRELUDE`] and the text
    lists: bool,
    text: &'static str,
    expect: &'static [(&'static str, Expect)],
}

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data ⊥ : Type 0 where
abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
abbrev isZero : ℕ → Bool
isZero zero = true
isZero (suc n) = false
";

const LISTS: &str = "\
data L : Type 0 where
  nil : L
  cons : ℕ → L → L
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
";

const TEXTS: &[Text] = &[
    Text {
        name: "a30-trivial-helper-loop",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f n = go n where
  go : ℕ → ℕ
  go zero = zero
  go (suc m) = f m
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a31-helper-larger-arg",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go n where
  go : ℕ → ℕ
  go m = f (suc n)
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a32-helper-param-call",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go n where
  go : ℕ → ℕ
  go zero = zero
  go (suc m) = f m
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a33-helper-returns-f",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go true (suc n) where
  go : Bool → ℕ → ℕ
  go true = f
  go false = λ x. x
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a34-helper-f-under-lambda",
        lists: false,
        text: "\
abbrev app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go true where
  go : Bool → ℕ
  go true = app (λ x. f x) (suc n)
  go false = zero
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a35-helper-f-as-value",
        lists: false,
        text: "\
abbrev app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go true where
  go : Bool → ℕ
  go true = app f (suc n)
  go false = zero
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a36-helper-second-arg-decreases",
        lists: false,
        text: "\
-- f recurses on its first argument in clause 2's own body, the helper calls on the second
abbrev f : ℕ → ℕ → ℕ
f zero m = m
f (suc n) zero = f n (suc zero)
f (suc n) (suc m) = go true where
  go : Bool → ℕ
  go true = f (suc (suc n)) m
  go false = f n (suc (suc m))
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "a37-mutual-helpers-pingpong",
        lists: false,
        text: "\
abbrev mutual
  a : ℕ → ℕ
  a zero = zero
  a (suc n) = ga true where
    ga : Bool → ℕ
    ga true = b (suc n)
    ga false = zero
  b : ℕ → ℕ
  b zero = zero
  b (suc n) = gb true where
    gb : Bool → ℕ
    gb true = a (suc n)
    gb false = zero
",
        expect: &[("a", Expect::NotScoped)],
    },
    Text {
        name: "a38-mutual-same-size",
        lists: false,
        text: "\
abbrev mutual
  a : ℕ → ℕ
  a zero = zero
  a (suc n) = b (suc n)
  b : ℕ → ℕ
  b zero = zero
  b (suc n) = a n
",
        expect: &[("a", Expect::Descends), ("b", Expect::Descends)],
    },
    Text {
        name: "c01-helper-shadows-field-name",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go (suc (suc n)) where
  go : ℕ → ℕ
  go zero = zero
  go (suc n) = f n
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c02-helper-var-shadows",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go (suc n) where
  go : ℕ → ℕ
  go n = f n
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c03-lambda-shadows",
        lists: false,
        text: "\
abbrev app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = app (λ n. f n) (suc n)
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "c04-let-shadows",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = let n = suc n in f n
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "c05-let-alias-ok",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = let m = n in suc (f m)
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "c06-helper-let-shadow",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go true where
  go : Bool → ℕ
  go true = let n = suc n in f n
  go false = zero
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c07-elim-case-shadows",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = elim (suc (suc n)) [ zero ↦ zero | suc n ↦ f n ]
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "c08-helper-elim-case-shadows",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = go true where
  go : Bool → ℕ
  go true = elim (suc (suc n)) [ zero ↦ zero | suc n ↦ f n ]
  go false = zero
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c09-call-on-defined-equal",
        lists: false,
        text: "\
abbrev idn : ℕ → ℕ
idn x = x
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = suc (f (idn n))
",
        expect: &[("f", Expect::Undecided(Why::Conversion))],
    },
    Text {
        name: "c10-call-whole-pattern-via-pred",
        lists: false,
        text: "\
abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc x) = x
abbrev f : ℕ → ℕ
f zero = zero
f (suc n) = f (pred (suc (suc n)))
",
        expect: &[("f", Expect::Undecided(Why::Conversion))],
    },
    Text {
        name: "c11-helper-own-rec-and-f",
        lists: false,
        text: "\
-- the helper recurses on its own argument and calls f on the clause's field; then on its own
abbrev f : ℕ → ℕ → ℕ
f zero k = k
f (suc n) k = go k where
  go : ℕ → ℕ
  go zero = f n (suc zero)
  go (suc j) = suc (f n (go j))
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c12-nested-helper-shadow-two-deep",
        lists: false,
        text: "\
abbrev f : ℕ → ℕ
f zero = zero
f (suc zero) = zero
f (suc (suc n)) = go (suc (suc (suc n))) where
  go : ℕ → ℕ
  go zero = zero
  go (suc n) = f (suc n)
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "c13-tree-swap-names",
        lists: false,
        text: "\
data T : Type 0 where
  leaf : T
  node : T → T → T
abbrev size : T → ℕ
size leaf = suc zero
size (node l r) = go (node l r) r where
  go : T → T → ℕ
  go l r = plus (size l) (size r)
",
        expect: &[("size", Expect::NotScoped)],
    },
    Text {
        name: "c14-helper-implicit-shadow",
        lists: false,
        text: "\
data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
abbrev len : {n : ℕ} → Vec ℕ n → ℕ
len vnil = zero
len (vcons x xs) = go (vcons x (vcons x xs)) where
  go : {k : ℕ} → Vec ℕ (suc k) → ℕ
  go (vcons y xs) = suc (len xs)
",
        expect: &[("len", Expect::NotScoped)],
    },
    Text {
        name: "v01-swap-two-deep",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a nil) = a
f (cons c (cons a m)) = f (cons a (cons c m))
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v02-vary-one-deep",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a nil) = a
f (cons c (cons a m)) = suc (f (cons (plus c a) m))
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "v03-vary-whole-size",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a nil) = a
f (cons c (cons a m)) = f (cons zero (cons zero m))
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v04-elim-bound-subterm",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a m) = elim m [ nil ↦ a | cons d y ↦ f y ]
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "v05-vary-in-helper",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a nil) = a
f (cons c (cons a m)) = go (plus c a)
  where
  go : ℕ → ℕ
  go zero = f m
  go (suc k) = suc (f (cons k m))
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "v06-vary-helper-own-var-whole",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a nil) = a
f (cons c (cons a m)) = go c
  where
  go : ℕ → ℕ
  go zero = zero
  go (suc k) = f (cons k (cons a m))
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "v07-one-deep-vary-same-level",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a m) = f (cons zero m)
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v08-one-deep-vary-same-level-helper",
        lists: true,
        text: "\
abbrev f : L → ℕ
f nil = zero
f (cons a m) = go a
  where
  go : ℕ → ℕ
  go zero = zero
  go (suc k) = f (cons k m)
",
        expect: &[("f", Expect::NotScoped)],
    },
    Text {
        name: "v09-nat-pair-lex",
        lists: true,
        text: "\
abbrev g : ℕ → ℕ → ℕ
g zero m = m
g (suc n) zero = g n (suc zero)
g (suc n) (suc m) = g (suc n) m
",
        expect: &[("g", Expect::Descends)],
    },
    Text {
        name: "v10-nat-pair-lex-helper",
        lists: true,
        text: "\
abbrev g : ℕ → ℕ → ℕ
g zero m = m
g (suc n) zero = g n (suc zero)
g (suc n) (suc m) = go true
  where
  go : Bool → ℕ
  go true = g (suc n) m
  go false = g n (suc (suc m))
",
        expect: &[("g", Expect::NotScoped)],
    },
    Text {
        name: "v11-lex-both-ways",
        lists: true,
        text: "\
abbrev g : ℕ → ℕ → ℕ
g zero m = m
g (suc n) zero = n
g (suc n) (suc m) = plus (g (suc n) m) (g n (suc (suc m)))
",
        expect: &[("g", Expect::Descends)],
    },
    Text {
        name: "v12-lex-cycle",
        lists: true,
        text: "\
abbrev g : ℕ → ℕ → ℕ
g zero m = m
g (suc n) zero = n
g (suc n) (suc m) = plus (g (suc (suc n)) m) (g n (suc (suc m)))
",
        expect: &[("g", Expect::Loops)],
    },
    Text {
        name: "v13-vec-vary",
        lists: true,
        text: "\
abbrev f : {l : ℕ} → Vec ℕ l → ℕ
f vnil = zero
f (vcons a vnil) = a
f (vcons c (vcons a m)) = suc (f (vcons (plus c a) m))
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "v14-tree-rotate",
        lists: true,
        text: "\
data T : Type 0 where
  leaf : T
  node : T → T → T
abbrev f : T → ℕ
f leaf = zero
f (node leaf r) = suc (f r)
f (node (node a b) r) = f (node a (node b r))
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v15-tree-rebuild-smaller",
        lists: true,
        text: "\
data T : Type 0 where
  leaf : T
  node : T → T → T
abbrev f : T → ℕ
f leaf = zero
f (node leaf r) = suc (f r)
f (node (node a b) r) = plus (f (node a b)) (f (node b a))
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "v20-tuple-lex-cycle",
        lists: false,
        text: "\
abbrev f : ℕ × ℕ → ℕ
f (zero , zero) = zero
f (zero , suc b) = f (suc b , b)
f (suc a , b) = f (a , suc b)
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v21-tuple-whole-variable",
        lists: false,
        text: "\
abbrev f : ℕ × ℕ → ℕ → ℕ
f p zero = zero
f p (suc n) = f p n
abbrev g : (ℕ × ℕ) × ℕ → ℕ
g (p , zero) = zero
g (p , suc n) = g (p , suc n)
",
        expect: &[("f", Expect::Descends), ("g", Expect::Loops)],
    },
    Text {
        name: "v22-tuple-swap",
        lists: false,
        text: "\
abbrev f : ℕ × ℕ → ℕ
f (zero , b) = b
f (suc a , zero) = a
f (suc a , suc b) = f (suc b , suc a)
",
        expect: &[("f", Expect::Loops)],
    },
    Text {
        name: "v23-tuple-swap-descending-sum",
        lists: false,
        text: "\
abbrev f : ℕ × ℕ → ℕ
f (zero , b) = b
f (suc a , zero) = a
f (suc a , suc b) = f (b , suc a)
",
        expect: &[("f", Expect::Descends)],
    },
    Text {
        name: "v24-projection-call",
        lists: false,
        text: "\
abbrev f : ℕ × ℕ → ℕ
f (zero , b) = b
f (suc a , b) = f ((a , b).0 , b)
",
        expect: &[("f", Expect::Undecided(Why::OtherTerm))],
    },
];

#[test]
fn the_red_teams_texts() {
    for t in TEXTS {
        let lists = if t.lists { LISTS } else { "" };
        let mut reader = Reader::new();
        let (module, _) = reader.text("", format!("{PRELUDE}{lists}{}", t.text), &mut NoModules);
        assert!(module.stopped.is_none(), "{}: {:?}", t.name, module.stopped);
        let mut said: Vec<(String, Expect)> = (module.unscoped.iter())
            .map(|(name, ..)| (name.clone(), Expect::NotScoped))
            .collect();
        for group in groups(&reader.prog, &module.functions) {
            for (f, verdict) in group.decide(&module.functions, &group.calls) {
                let verdict = match verdict {
                    Verdict::Loops(_) => Expect::Loops,
                    Verdict::Undecided(why) => Expect::Undecided(why),
                    Verdict::Descends => Expect::Descends,
                    Verdict::NoCalls => Expect::NoCalls,
                };
                said.push((f.of(&module.functions).spelled().to_string(), verdict));
            }
        }
        for (name, expected) in t.expect {
            let found = said.iter().find(|(n, _)| n == name).map(|(_, v)| *v);
            assert_eq!(found, Some(*expected), "{}: {name}", t.name);
        }
    }
}
