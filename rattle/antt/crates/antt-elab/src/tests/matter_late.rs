// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The comparisons that had to wait for a metavariable and have failed since (`Elab::horizon`), each on a real text: what a Rust caller gets, field by field. A boundary's comparison that its maker
//! described has the finding that it has where it fails at once, with `waited` filled; the others have a finding of their own over the pair as the solver recorded it.

use super::matter_term::{NUMBERS, check, short};

/// Each row: a text, which stands after the natural numbers and declares `t` last; the matter of `t`'s first error, every field ([`short`]; a `reason` is the number of its clauses).
const ROWS: &[(&str, &str)] = &[
    // (the bare pair, of values)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nabbrev app2 : {F : ℕ → Type 0} → F zero → ((n : ℕ) → F n) → ℕ\napp2 t f = zero\n\nabbrev allNil : {A : Type 0} → (n : ℕ) → List A\nallNil n = nil\n\nabbrev t : ℕ\nt = app2 zero allNil\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"values","left":"List ?0","right":"ℕ"}},"reason":0,"waited":{"holed":[],"shown":[{"decided":[],"form":"what-is-shown","shown":[{"at":"allNil","form":"introduced","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"allNil"}}}]}]}}"#,
    ),
    // (beneath a binder that conversion went under)
    (
        "abbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\ndata Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\ntake : {c : ℕ} → Box (λ x. plus c x) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\nt : Box (λ x. x) → ℕ\nt b = take b refl\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":[{"dimension":false,"name":"x"}],"sides":{"form":"values","left":"suc x","right":"x"}},"reason":0,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (of levels, which the reason names over again: said once)
    (
        "data Big : Type 2 where\n  big : Big\n\ndata List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Listℓ {ℓ} (A : Type ℓ) : Type ℓ where\n  nilℓ : Listℓ A\n  consℓ : A → Listℓ A → Listℓ A\n\nabbrev mk {ℓ} : {A : Type ℓ} → ℕ → Listℓ A\nmk n = nilℓ\n\ndata Prod {ℓ m} (A : Type ℓ) (B : Type m) : Type (ℓ ⊔ m) where\n  pair : A → B → Prod A B\n\nabbrev need1 : (T : Type 1) → T → ℕ\nneed1 T t = zero\n\nabbrev lenL : {X : Type 0} → List X → ℕ\nlenL l = zero\n\nabbrev appU2 {ℓ} : {A : Type (ℓ + 1)} → (A → ℕ) → A → ℕ\nappU2 f a = zero\n\nabbrev t : ℕ\nt = need1 (Prod _ (Listℓ _)) (pair big (mk zero))\n",
        r#"{"code":"comparison-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"levels","left":"2 ⊔ ?ℓ0","right":"1"}},"reason":1,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (a boundary's comparison of which its maker left no description: a level equation met under it)
    (
        "data Bool : Type 0 where\n  true false : Bool\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ndata W {ℓ} : Type 0 where\n  mk : W\n\nabbrev K4 {ℓ1 ℓ2} : Path {1} (Type 0) (W {ℓ1 ⊔ ℓ2}) (W {ℓ1 ⊔ ℓ2}) → (A : Type ℓ1) → (B : Type ℓ2) → Bool\nK4 p A B = true\n\nabbrev t : Bool\nt = K4 (λ i. W {1}) (Type 1) Bool\n",
        r#"{"code":"boundary-condition-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"levels","left":"1","right":"2"}},"reason":1,"waited":{"holed":[],"shown":[]}}"#,
    ),
    // (a tube against the cap)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev t : 𝕀 → Tag\nt = λ i. let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. ta nil ]) c refl\n",
        r#"{"code":"tube-does-not-start-at-the-cap","face":"i = 0","former":{"form":"hcom"},"got":"ta {A = ?1 0 0} nil","reason":0,"start":"j = 0","unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"tb"}"#,
    ),
    // (two tubes)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev t : (Tag → Path {1} Tag tb tb) → (i k : 𝕀) → Tag\nt q i k = let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. c | k = 0 ↦ j. q (ta nil) j ]) c refl\n",
        r#"{"code":"parts-disagree","earlier":"i = 0","face":"k = 0 ∧ i = 0","former":{"form":"hcom"},"got":"q (ta {A = ?1 q 0 0 j} nil) j","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"tb"}"#,
    ),
    // (a face of a cubical subtype)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ninfix 5 ◌⊠◌\nabbrev ◌⊠◌ : (i : 𝕀) → (Tag [ i = 0 ↦ tb ]) → Tag\n◌⊠◌ = λ i n. n\n\nabbrev KA : {A : Type 0} → Tag → (c : Tag) → Id {1} Tag c (ta {A = A} nil) → Tag\nKA x c e = x\n\nabbrev t : (i : 𝕀) → Tag\nt = λ i. let c : Tag = _ in KA (i ⊠ c) c refl\n",
        r#"{"code":"differs-from-the-faces-of-its-subtype","face":"i = 0","got":"ta {A = ?1 0} nil","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[{"at":"KA (i ⊠ c","form":"introduced","shown_as":"?1","stands_for":{"a_part":false,"of":{"binder":"A","form":"implicit","head":"KA"}}}]}]},"want":"tb"}"#,
    ),
    // (a face of a path type)
    (
        "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata Tag : Type 1 where\n  ta : {A : Type 0} → List A → Tag\n  tb : Tag\n\nabbrev K : Tag → (c : Tag) → Id {1} Tag c tb → Tag\nK x c e = x\n\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev f : Tag → Tag\nf tb = tb\nf (ta xs) = tb\n\nabbrev K2 : {c : Tag} → Path {1} Tag (f c) (f c) → Id {1} Tag c tb → Tag\nK2 p e = tb\n\nabbrev t : Tag\nt = K2 (λ i. ta nil) refl\n",
        r#"{"beneath":null,"code":"differs-from-the-boundary-of-its-extension-type","face":"i = 0","got":"ta {A = ?0 0} nil","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[],"form":"what-is-shown","shown":[{"at":"ta nil","form":"introduced","shown_as":"?0","stands_for":{"a_part":false,"of":{"constructor":"ta","field":"A","form":"field"}}}]}]},"want":"f tb","what":{"not_yet_data":"what-meets-a-boundary"}}"#,
    ),
    // (a text at `[φ ∨ ψ] → A`, between two alternatives: fixtures/surface/reject/cubical/PartsOfAPartialElementDisagreeOnceABlankIsDecided.antt)
    (
        "abbrev sel : {A : Type 0} → ℕ → A → A → A\nsel zero a b = a\nsel (suc n) a b = b\n\nt : (G : 𝕀 → 𝕀 → Type 0) (l1 l3 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) → ℕ\nt G l1 l3 l2 i j = let x : ℕ = _ in let r : [ 0 = i ∨ 0 = j ] → G i j = sel x (search only (l1 j, l2 i)) (search only (l3 j, l2 i)) in let e : Id {0} ℕ x (suc zero) = refl in zero\n",
        r#"{"code":"text-differs-between-alternatives","earlier":"i = 0","face":"j = 0 ∧ i = 0","got":"sel {A = G 0 0} 1 (l2 0) (l2 0)","reason":0,"unnamed":[],"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[]}]},"want":"sel {A = G 0 0} 1 (l1 0) (l3 0)"}"#,
    ),
    // (a boundary's comparison of which its maker's description does not speak, of values: the second component of a `vin`)
    (
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev Fib : (A C : Type 0) (f : A → C) (c : C) → Type 0\nFib A C f c = (a : A) × Path C (f a) c\n\nabbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Path C x c)\n\nabbrev Eqv : (A C : Type 0) → Type 0\nEqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))\n\nabbrev f : ℕ → ℕ\nf zero = zero\nf (suc n) = suc n\n\nabbrev t : (e : Eqv ℕ ℕ) (a : ℕ) (i : 𝕀) → V i ℕ ℕ e\nt e a i = let c : ℕ = _ in let r : V i ℕ ℕ e = vin i a (f c) in let q : Id ℕ c zero = refl in r\n",
        r#"{"code":"boundary-condition-failed-after-waiting","pair":{"beneath":null,"sides":{"form":"values","left":"0","right":"e.0 a"}},"reason":0,"waited":{"holed":[],"shown":[{"decided":[{"blank":"_","when":{"end":"","whole":"refl"}}],"form":"what-is-shown","shown":[]}]}}"#,
    ),
];

/// What each row's error says, whole, in the rows' order. Only a test that spells a finding's sentence keeps its wording from changing unnoticed.
const SAYS: &[&str] = &[
    "`List ?0` ≟ `ℕ`: does not hold (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them) — here `?0` is the implicit argument {A} of `allNil` (introduced at 16:15)",
    "beneath `x`, `suc x` ≟ `x`: does not hold (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them)",
    "`2 ⊔ ?ℓ0` ≟ `1`: these universe levels cannot be made equal, where `?ℓ0` is the level argument {m} of `Prod` (introduced at 32:12) (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration)",
    "a boundary condition checked at this position does not hold once a metavariable it depended on was solved: `1` ≟ `2` — these universe levels cannot be made equal (the two sides as the solver recorded them, either way round)",
    "where `i = 0` this tube starts with `ta {A = ?1 0 0} nil` (at `j = 0`), but the cap is `tb` there — an `hcom`'s tubes must start at the cap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at 20:56); the `_` at 20:24 was given its value when the text at 20:68–20:72 was checked",
    "where `k = 0 ∧ i = 0` this tube is `q (ta {A = ?1 q 0 0 j} nil) j`, but the earlier tube on `i = 0` is `tb` there — an `hcom`'s tubes must agree where they overlap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at 20:75); the `_` at 20:25 was given its value when the text at 20:90–20:94 was checked",
    "on the face `i = 0` this term is `ta {A = ?1 0} nil`, but its type `… [ i = 0 ↦ … ]` requires `tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit argument {A} of `KA` (introduced at 27:29); the `_` at 27:24 was given its value when the text at 27:42–27:46 was checked",
    "on the face `i = 0` this λ's body is `ta {A = ?0 0} nil`, but the extension (path) type requires `f tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?0` is the implicit field {A} of constructor `ta` (introduced at 27:14)",
    "where `j = 0 ∧ i = 0` this text is `sel {A = G 0 0} 1 (l2 0) (l2 0)`, but as elaborated under `i = 0` it is `sel {A = G 0 0} 1 (l1 0) (l3 0)` there — text at `[φ ∨ ψ] → A` is elaborated once under each alternative, and the results must agree where the alternatives overlap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — the `_` at 10:32 was given its value when the text at 10:168–10:172 was checked",
    "a boundary condition checked at this position does not hold once a metavariable it depended on was solved: `0` ≟ `e.0 a` (the two sides as the solver recorded them, either way round) — the `_` at 22:23 was given its value when the text at 22:87–22:91 was checked",
];

#[test]
fn each_finding_has_its_fields() {
    assert_eq!(SAYS.len(), ROWS.len());
    let mut wrong = Vec::new();
    for (k, (text, matter)) in ROWS.iter().enumerate() {
        let src = format!("{NUMBERS}{text}");
        let c = check(src.clone());
        let t = (c.decls.iter().find(|d| d.name == "t")).expect("declared");
        let Some(e) = t.errors.first() else {
            wrong.push(format!("ROW {k} IS NOT REFUSED"));
            continue;
        };
        let Some(found) = e.message.matter() else {
            wrong.push(format!("ROW {k} HAS NO MATTER: {}", e.words()));
            continue;
        };
        assert_eq!(found.kind(), e.kind, "{text}");
        let wanted: serde_json::Value = serde_json::from_str(matter).expect(matter);
        let found = short(e, &src);
        if found != wanted {
            wrong.push(format!("ROW {k} FOUND {found}\nROW {k} SAYS {}", e.words()));
        }
        if SAYS.get(k).copied() != Some(&*e.words()) {
            wrong.push(format!(
                "ROW {k} SAYS {:?}\nROW {k} WANTED {:?}",
                e.words(),
                SAYS[k]
            ));
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// The two sides of a described comparison can both take too many steps to write out at first, so that they read alike, and be written out when they are read back once more: the first reading
/// has forced what took the steps. Then they are shown, and the finding has them as terms. (The words are those of the build before these refusals were findings. Old beside new cannot hold this:
/// the parts are made before either.)
#[test]
fn sides_that_can_be_written_out_only_at_a_second_reading_are_shown() {
    let doubled: String = (1..=16)
        .map(|k| format!("  let d{k} : T → T = λ x. d{0} (d{0} x) in\n", k - 1))
        .collect();
    let src = format!(
        "data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\ndata F : Type 0 where\n  mk : T → T → T → F\n\n\
         abbrev sel : T → F → F → F\nsel leaf a b = a\nsel (node x y) a b = b\n\n\
         abbrev K : F → (c : T) → Id T c (node leaf leaf) → F\nK x c e = x\n\n\
         abbrev t : 𝕀 → F\nt = λ i. let c : T = _ in K (\n  let d0 : T → T = λ x. x in\n{doubled}\
         \x20 let s0 : T = d16 (node leaf leaf) in\n  let s1 : T = d16 (node leaf (node leaf leaf)) in\n\
         \x20 let u0 : T = d16 (node (node leaf leaf) leaf) in\n  let u1 : T = d16 (node (node leaf leaf) (node leaf leaf)) in\n\
         \x20 hcom 0 1 (sel c (mk leaf leaf leaf) (mk (node leaf leaf) s0 s1)) [ i = 0 ↦ j. mk leaf u0 u1 ]) c refl\n"
    );
    let c = check(src.clone());
    let t = (c.decls.iter().find(|d| d.name == "t")).expect("declared");
    let e = t.errors.first().expect("refused");
    let (got, want) = (
        "mk leaf (node (node leaf leaf) leaf) (node (node leaf leaf) (node leaf leaf))",
        "sel (node leaf leaf) (mk leaf leaf leaf) (mk (node leaf leaf) (node leaf leaf) (node leaf (node leaf leaf)))",
    );
    let said = e.message.finding();
    assert!(
        said.starts_with("as printed, the two values first differ where one has `mk` (found), at the start, and the other has `sel` (required)")
            && said.contains(&format!(
                "where `i = 0` this tube starts with `{got}` (at `j = 0`), but the cap is `{want}` there — an `hcom`'s tubes must start at the cap (decided only once"
            )),
        "{said}"
    );
    let matter = short(e, &src);
    assert_eq!(
        (&matter["code"], &matter["got"], &matter["want"]),
        (
            &serde_json::json!("tube-does-not-start-at-the-cap"),
            &serde_json::json!(got),
            &serde_json::json!(want)
        ),
        "{matter}"
    );
}

/// The refusal of a term that the kernel is to be asked about while it mentions something open, in each of its forms: the place, the matter, and the whole message as the
/// program said it before the place was converted.
#[test]
fn a_term_for_the_kernel_that_mentions_something_open_is_data() {
    use super::matter_decl::{first_error, hold};
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata LU {ℓ} : Type ℓ where\n  lu : LU\n\nabbrev size {ℓ} : LU {ℓ} → ℕ\nsize x = zero\n\nabbrev len : {A : Type 0} → List A → ℕ\nlen xs = zero\n\nabbrev id {ℓ} : {A : Type ℓ} → A → A\nid x = x\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = List ℕ\n\nabbrev mk : (n : ℕ) → T n\nmk zero = zero\nmk (suc k) = nil\n\nsee : ℕ → Type 0\nsee n = ℕ\n\nrecord C {ℓ} (A : Type ℓ) : Type 0 where\n  tag : ℕ\n\ninstance c0 : C ℕ\nc0 = record { tag = zero }\n\nby {ℓ} : {A : Type ℓ} ⦃c : C A⦄ → A → ℕ\nby x = zero\n\nat {ℓ} : (A : Type ℓ) ⦃c : C A⦄ → ℕ\nat A = zero\n\n";
    let rows = [
        (
            "t : ℕ\nt = let x = lu in by x",
            "by x",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"a_part_of":null,"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"form":"a-level","which":{"form":"level","introduced_at":"lu","shown_as":"?ℓ0","stands_for":{"not_yet_data":"what-a-metavariable-stands-for"}}},"what":{"not_yet_data":"what-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?ℓ0 (the universe level `ℓ` of `LU` in the type that constructor `lu` states for itself); put `lu …` where its data type is known (a signature, an argument of known type, a typed `let`)",
        ),
        (
            "data LW {ℓ} : Type 0 where\n  lw : LW\n\nt : ℕ\nt = let x = id lw in by x",
            "by x",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"a_part_of":{"introduced_at":"id lw","shown_as":"?0","stands_for":{"a_part":false,"of":{"binder":{"spelled":"A"},"form":"implicit","head":{"spelled":"id"}}}},"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"form":"a-level","which":{"form":"level","introduced_at":"lw","shown_as":"?ℓ1","stands_for":{"not_yet_data":"what-a-metavariable-stands-for"}}},"what":{"not_yet_data":"what-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?ℓ1 (the universe level of the `LW` that the implicit argument {A} of `id` was refined to, at its level parameter `ℓ`), a part of ?0 (the implicit argument {A} of `id`); give that argument as `id {A = …}`",
        ),
        (
            "t : ℕ\nt = let xs = id {0} nil in by xs",
            "by xs",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"form":"a-metavariable","which":{"introduced_at":"nil","shown_as":"?1","stands_for":{"a_part":false,"of":{"form":"in-words","said":{"not_yet_data":"what-a-metavariable-stands-for"}}}}},"what":{"not_yet_data":"what-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `by` is not yet determined — it mentions ?1 (the argument `A` of `List` in the implicit argument {A} of `id` (a `List`, since constructor `nil` is checked against it)); give the implicit argument {A} of `id` in full, as `id {A = …}`",
        ),
        (
            "t : ℕ\nt = at (see (mk _))",
            "at (see (mk _",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"form":"a-term-that-waits","undetermined":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"waits_for":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}},"which":{"introduced_at":"mk _","shown_as":"?1","stands_for":{"a_part":false,"of":{"form":"term-that-waits","written":"mk _"}}}}},"what":{"not_yet_data":"what-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `at` is not yet determined — it mentions ?1 (the term `mk _`, whose type antt has not confirmed), which waits for ?0 (`_`); replace that `_` with the term it stands for",
        ),
        (
            "t : ℕ\nt = at (List _)",
            "at (List _",
            r#"{"code":"term-for-the-kernel-mentions-something-open","mentions":{"decided_by":{"not_yet_data":"what-decides-a-metavariable"},"form":"a-metavariable","which":{"introduced_at":"_","shown_as":"?0","stands_for":{"a_part":false,"of":{"form":"blank"}}}},"what":{"not_yet_data":"what-is-to-be-determined"}}"#,
            "the type of `⦃c⦄` of `at` is not yet determined — it mentions ?0 (`_`); replace that `_` with the term it stands for",
        ),
    ];
    let texts: Vec<String> = (rows.iter())
        .map(|(text, ..)| format!("{PRE}{text}\n"))
        .collect();
    let held: Vec<(&str, &str, serde_json::Value)> = (texts.iter().zip(&rows))
        .map(|(text, (_, at, matter, _))| {
            let matter = serde_json::from_str(matter).expect("JSON");
            (text.as_str(), *at, matter)
        })
        .collect();
    hold(&held);
    for (text, (.., said)) in texts.iter().zip(&rows) {
        let e = first_error(text).expect("refused");
        assert_eq!(super::without_the_place(&e.message), *said, "{text}");
    }
}
