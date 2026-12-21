// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck eliminator is DISPLAYED as the call of the function that it was compiled from (`elab/shown_calls.rs`): what a goal and a refusal then
//! read, where no call is shown, and that nothing but the text moves.

use crate::session::{
    CheckOptions, Checked, DeclReport, Fault, FaultAt, MemoryModules, Status, check_with,
    check_with_fault,
};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ i. a

abbrev ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f p = λ i. f (p i)

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

app : {A : Type 0} → L A → L A → L A
app nil ys = ys
app (cons x xs) ys = cons x (app xs ys)

rev : {A : Type 0} → L A → L A
unfolding app
rev nil = nil
rev (cons x xs) = app (rev xs) (cons x nil)

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

";

/// `PRE` and then `text`, checked as the module `lib.App` with holes allowed. (A text with no module's name is shown no call: so are antt's
/// built-in texts.)
fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

#[test]
fn the_index_is_the_same_where_a_functions_definitions_are_read_apart() {
    use crate::elab::shown_calls::Index;
    use antt_terms::syntax::DefId;
    let c = check(
        "half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

len : {A : Type 0} {n : ℕ} → Vec A n → ℕ
len vnil = zero
len (vcons x xs) = go (len xs)
  where
    go : ℕ → ℕ
    go zero = suc zero
    go (suc m) = suc (suc m)
",
    );
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
    let g = &c.globals;
    let (rows, none) = (g.defs().len(), std::iter::empty);
    let mut in_order = Index::default();
    in_order.extend(g, none());
    let mut the_order_told = false;
    for f in ["plus", "rev", "half", "len"] {
        let named = |name: String| g.lookup(&name).unwrap_or_else(|| panic!("{name}"));
        let promised = [format!("lib.App.{f}.@unfolding"), format!("lib.App.{f}")].map(named);
        let under = format!("lib.App.{f}.");
        let its = |d: &DefId| g.def(*d).is_some_and(|d| d.name.starts_with(&under));
        let tail = Vec::from_iter((0..rows as u32).map(DefId).filter(its));
        for a_hand_asked in [false, true] {
            let mut apart = Index::default();
            if a_hand_asked {
                apart.extend(g, tail.iter().copied());
            }
            apart.installed(rows, &tail, &promised);
            apart.extend(g, none());
            assert_eq!(apart.census(), in_order.census(), "{f} {a_hand_asked}");
        }
        let mut too_late = Index::default();
        too_late.installed(rows, &[], &promised);
        too_late.installed(rows, &tail, &[]);
        too_late.extend(g, none());
        the_order_told |= too_late.census() != in_order.census();
    }
    assert!(the_order_told);
}

/// [`check`], with no eliminator shown as a call.
fn check_with_no_call_shown(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let none = Fault {
            declaration: String::new(),
            at: FaultAt::NoCallShown,
        };
        check_with_fault(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
            none,
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The goals of `name`: each one's type, and its normal form or the note in its place.
fn goals(c: &Checked, name: &str) -> Vec<(String, String)> {
    (decl(c, name).goals.iter())
        .map(|g| {
            let shown = g.goal.as_ref().expect("a type");
            let normal = shown.normal.clone().or_else(|| g.normal_note.clone());
            (shown.glued.clone(), normal.unwrap_or_default())
        })
        .collect()
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

/// A λ among a shown call's arguments takes its variables' types from the function's declared type, so a field's implicit argument is known as one, and left out.
#[test]
fn a_lambda_in_a_shown_call_is_read_by_the_type_of_its_place() {
    let c = check(
        "record R : Type 0 where
  at : {n : ℕ} → Vec ℕ n → ℕ

abbrev fold : {A : Type 0} → (A → ℕ → ℕ) → L A → ℕ
fold f nil = zero
fold f (cons x xs) = f x (fold f xs)

abbrev sum : L R → ℕ
sum l = fold (λ r k. r.at {n = zero} vnil) l

g : (l : L R) → sum l ≡ zero
g l = ?
",
    );
    let unfolded = &goals(&c, "g")[0].1;
    assert!(unfolded.contains("(λ x hxs. x.at vnil)"), "{unfolded}");
}

/// A function by clauses into a type of paths, stuck on a variable and applied to a dimension. It is shown as its call, applied as one writes it:
/// `turns a i`.
#[test]
fn a_shown_call_that_is_a_path_is_applied_to_a_dimension_as_one_writes_it() {
    let c = check(
        "data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

turns : ℕ → base ≡ base
turns zero = λ i. base
turns (suc n) = λ i. loop i

abbrev pad : base ≡ base → base ≡ base
pad p = λ i. hcom 0 1 (p i) [ i = 0 ↦ k. base | i = 1 ↦ k. base ]

t : (a : ℕ) → pad (turns a) ≡ turns a
unfolding turns
t a = ?

-- a path of paths, applied to two dimensions in turn
still : ℕ → turns zero ≡ turns zero
unfolding turns
still zero = λ j. λ i. base
still (suc n) = λ j. λ i. base

diag : turns zero ≡ turns zero → base ≡ base
unfolding turns
diag s = λ i. hcom 0 1 (s i i) [ i = 0 ↦ k. base | i = 1 ↦ k. base ]

u : (a : ℕ) → diag (still a) ≡ turns zero
unfolding turns still diag
u a = ?
",
    );
    for (name, short) in [
        ("t", "hcom 0 1 (turns a i) ["),
        ("u", "hcom 0 1 (still a i i) ["),
    ] {
        assert_eq!(refusal(decl(&c, name)), "");
        let normal = &goals(&c, name)[0].1;
        assert!(normal.contains(short), "{name}: {normal}");
    }
}

/// The block's motive is a definition that takes the type's parameter. `f` has fired once and is stuck inside its case.
#[test]
fn a_call_that_is_stuck_inside_a_case_of_a_block_with_a_parameter_is_shown() {
    let c = check(
        "abbrev mutual
  f : (A : Type 0) → L A → ℕ
  f A nil = zero
  f A (cons a nil) = zero
  f A (cons a (cons b l)) = g A (cons b l)
  g : (A : Type 0) → L A → ℕ
  g A nil = zero
  g A (cons a l) = f A l

h : (x : ℕ) (xs : L ℕ) → f ℕ (cons x xs) ≡ zero
h x xs = ?
",
    );
    assert_eq!(goals(&c, "h")[0].0, "f ℕ (cons x xs) ≡ 0");
    assert!(decl(&c, "h").goals[0].computed.is_none());
}

/// Functions of a `mutual` block. Where several match on one type, each is a component of one elimination (matches §11, "Several functions on one
/// sort"), and the component, stuck, is shown as that function's call. One function's unfolding leaves another's call behind, so a function is
/// shown once the task has unfolded any function of its block: `ev`'s goal mentions `even` alone, so the task reads no body of `odd`. (An abstract
/// block has one seal, so a line that names one of its functions unfolds them all.) The last block has a nested pattern and no call that
/// needs the course-of-values memo, so it binds none.
#[test]
fn a_stuck_call_of_a_function_of_a_mutual_block_is_shown() {
    let c = check(
        "data Bool : Type 0 where
  true false : Bool

mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n

ev : (n : ℕ) → even (suc n) ≡ true
unfolding even
ev n = ?

mutual
  sum : ℕ → ℕ → ℕ
  sum zero a = a
  sum (suc n) a = suc (mus a n)
  mus : ℕ → ℕ → ℕ
  mus a zero = a
  mus a (suc n) = sum n (suc a)

sm : (n a : ℕ) → sum (suc n) a ≡ mus a (suc n)
unfolding sum mus
sm n a = ?

mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest

mutual
  size : Tree → ℕ
  size (node f) = suc (sizes f)
  sizes : Forest → ℕ
  sizes fnil = zero
  sizes (fcons t f) = plus (size t) (sizes f)

sz : (f : Forest) → size (node f) ≡ zero
unfolding size sizes
sz f = ?

mutual
  up : ℕ → ℕ
  up zero = zero
  up (suc zero) = suc zero
  up (suc (suc n)) = suc (up (suc n))
  down : ℕ → ℕ
  down zero = zero
  down (suc n) = up n

dn : (n : ℕ) → down (suc n) ≡ zero
unfolding down
dn n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("ev"), ["Path Bool (odd n) true"]);
    assert_eq!(normal("sm"), ["Path ℕ (suc (mus a n)) (sum n (suc a))"]);
    assert_eq!(normal("sz"), ["Path ℕ (suc (sizes f)) 0"]);
    // (patterns two constructors deep, but no call that needs the course-of-values memo, under which a stuck call is shown raw)
    assert_eq!(normal("dn"), ["Path ℕ (up n) 0"]);
}

/// A function with a call two constructors down goes through its type's course-of-values memo (matches §11.7): it is `Y.rec_below ps P F`, and its stuck call
/// is the eliminator `F` applied to what is matched on AND to the memo. That is shown as the call: with arguments after the matched one and
/// before it, at a type with a parameter, at an indexed family, at two recursive fields, and for the functions of a `mutual` block.
#[test]
fn a_stuck_call_through_the_course_of_values_memo_is_shown() {
    let c = check(
        "half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

hf : (n : ℕ) → half (suc (suc n)) ≡ zero
unfolding half
hf n = ?

add2 : ℕ → ℕ → ℕ → ℕ
add2 k zero m = m
add2 k (suc zero) m = suc m
add2 k (suc (suc n)) m = suc (add2 (suc k) n m)

ad : (k n m : ℕ) → add2 k (suc (suc n)) m ≡ zero
unfolding add2
ad k n m = ?

every2 : {A : Type 0} → L A → L A
every2 nil = nil
every2 (cons x nil) = cons x nil
every2 (cons x (cons y ys)) = cons x (every2 ys)

ev2 : (x y : ℕ) (ys : L ℕ) → every2 (cons x (cons y ys)) ≡ nil
unfolding every2
ev2 x y ys = ?

vlen2 : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen2 vnil = zero
vlen2 (vcons x vnil) = suc zero
vlen2 (vcons x (vcons y ys)) = suc (suc (vlen2 ys))

vl2 : {n : ℕ} (x y : ℕ) (ys : Vec ℕ n) → vlen2 (vcons x (vcons y ys)) ≡ zero
unfolding vlen2
vl2 x y ys = ?

data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

left2 : Tree → ℕ
left2 leaf = zero
left2 (node leaf r) = left2 r
left2 (node (node a b) r) = plus (left2 a) (left2 r)

lf : (a b r : Tree) → left2 (node (node a b) r) ≡ zero
unfolding left2
lf a b r = ?

mutual
  a0 : ℕ → ℕ
  a0 zero = zero
  a0 (suc zero) = zero
  a0 (suc (suc n)) = suc (a1 n)
  a1 : ℕ → ℕ
  a1 zero = zero
  a1 (suc n) = a0 n

b0 : (n : ℕ) → a0 (suc (suc n)) ≡ zero
unfolding a0
b0 n = ?

b1 : (n : ℕ) → a1 (suc n) ≡ zero
unfolding a0
b1 n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("hf"), ["Path ℕ (suc (half n)) 0"]);
    assert_eq!(normal("ad"), ["Path ℕ (suc (add2 (suc k) n m)) 0"]);
    assert_eq!(normal("ev2"), ["Path (L ℕ) (cons x (every2 ys)) nil"]);
    assert_eq!(normal("vl2"), ["Path ℕ (suc (suc (vlen2 ys))) 0"]);
    assert_eq!(normal("lf"), ["Path ℕ (plus (left2 a) (left2 r)) 0"]);
    assert_eq!(normal("b0"), ["Path ℕ (suc (a1 n)) 0"]);
    assert_eq!(normal("b1"), ["Path ℕ (a0 n) 0"]);
}

/// The eliminator of such a function is its call only at the memo that the eliminator itself builds. Here `hh`'s eliminator is written out by hand, `f`,
/// and applied to `n` and to a memo. (Each lemma's right side unfolds `hh`: a function that the task has not unfolded is never shown.)
#[test]
fn an_eliminator_at_another_memo_than_its_own_is_no_call() {
    let by_hand = |memo: &str| {
        "(let f : (n : ℕ) → ℕ.Below {0} (λ _. ℕ) n → ℕ = elim [ zero ↦ λ H. zero | suc k ↦ λ H. let r : ℕ.Below {0} (λ _. ℕ) (suc k) → ℕ = elim k as (λ y. ℕ.Below {0} (λ _. ℕ) (suc y) → ℕ) [ zero ↦ λ H'. zero | suc j ↦ λ H'. suc H'.1.0 ] in r H ] in f n MEMO)".replace("MEMO", memo)
    };
    let lemma = |name: &str, more: &str, memo: &str| {
        format!(
            "{name} : (n : ℕ) {more}→ {} ≡ hh (suc (suc n))\nunfolding hh\n{name} = ?\n\n",
            by_hand(memo)
        )
    };
    let c = check(&format!(
        "hh : ℕ → ℕ
hh zero = zero
hh (suc zero) = zero
hh (suc (suc n)) = suc (hh n)

abbrev Q : ℕ → Type 0
Q x = ℕ

{}{}{}{}{}",
        lemma("own", "", "(ℕ.below {0} (λ _. ℕ) f n)"),
        lemma("other-step", "", "(ℕ.below {0} (λ _. ℕ) (λ m _. m) n)"),
        lemma(
            "step-and-more",
            "",
            "(ℕ.below {0} (λ _. ℕ) (λ m H. suc (f m H)) n)"
        ),
        lemma("a-variable", "(m : ℕ.Below {0} (λ _. ℕ) n) ", "m"),
        lemma("motive-by-a-name", "", "(ℕ.below {0} Q f n)"),
    ));
    let normal = |name: &str| goals(&c, name).remove(0).1;
    let shown = "(n : ℕ) → Path ℕ (hh n) (suc (hh n))";
    assert_eq!(normal("own"), shown);
    // (`Q x` is `ℕ`, so this is the same memo)
    assert_eq!(normal("motive-by-a-name"), shown);
    for name in ["other-step", "step-and-more", "a-variable"] {
        let normal = normal(name);
        // (however a raw eliminator is printed)
        assert!(
            normal.contains("elim ") && !normal.contains("Path ℕ (hh n)"),
            "{name}: {normal}"
        );
        assert!(normal.ends_with("(suc (hh n))"), "{name}: {normal}");
    }
}

/// A function that recurses two constructors down is compiled to a step `F` and a memo of its earlier results, `ℕ.below P F n`, in which `F` stands as an eliminator with
/// nothing to eliminate yet. There it is read as it was written. The call that a stuck eliminator's closure names
/// is right only in a case that has fired. (Until this change the cases of `F` were read under their own binders, where the memo may be any value, and an inner
/// eliminator there was named `gp (suc x)`, to which it does not compute. The audit of the calls that are shown failed on each of these texts, and the goal had no normal
/// form.) A fired call brings `F` to be read when it leaves such a function's call under a projection or an eliminator.
#[test]
fn the_step_that_stands_in_a_memo_is_read_as_it_was_written() {
    let c = check(
        "abbrev gp : ℕ → ℕ × ℕ
gp zero = (zero, zero)
gp (suc zero) = (suc zero, zero)
gp (suc (suc n)) = gp n

abbrev ug : ℕ → ℕ
ug zero = zero
ug (suc n) = (gp n).1

w : (n : ℕ) → ug (suc n) ≡ zero
w n = ?

abbrev gm : ℕ → ℕ → ℕ × ℕ
gm zero m = (m, m)
gm (suc n) zero = (n, n)
gm (suc zero) (suc m) = (m, m)
gm (suc (suc n)) (suc m) = gm n m

abbrev um : ℕ → ℕ → ℕ
um zero k = zero
um (suc n) k = (gm n k).1

wm : (n k : ℕ) → um (suc n) k ≡ zero
wm n k = ?

abbrev gh : ℕ → ℕ
gh zero = zero
gh (suc zero) = zero
gh (suc (suc n)) = gh n

abbrev uh : ℕ → ℕ
uh zero = zero
uh (suc n) = elim (gh n) [ zero ↦ zero | suc k ↦ k ]

wh : (n : ℕ) → uh (suc n) ≡ zero
wh n = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("w"), ["Path ℕ (gp n).1 0"]);
    // (the case splits the second argument first, so that its inner eliminator holds the memo and is not applied to it)
    assert_eq!(normal("wm"), ["Path ℕ (gm n k).1 0"]);
    // (no tuple: the call of `gh` waits under an eliminator)
    assert_eq!(normal("wh"), ["Path ℕ (uh (suc n)) 0"]);
}

/// A fired clause may leave a call of another function by cases under a projection, `ub b (suc n) = (gb b n).1`, and that call may wait on an argument of its own. Then the call
/// stays, in the computed form and in the normal form. The match cannot always name what is left of it: `gb` has fired on `tt2`, and the
/// eliminator that waits on `n` stands in a case of its outer one, handed to a memo; `gn`'s type is a name for a Π; `gv` matches on an indexed family. (They do not show
/// the raw eliminator with its memo as the computed form, some 600 characters, in part in the kernel's form, which antt does not read; nor as the normal form the outer
/// call, `ub tt2 (suc n)`, whose clause has fired.)
#[test]
fn a_call_that_a_fired_clause_left_under_a_projection_stays() {
    let c = check(
        "data B2 : Type 0 where
  tt2 : B2
  ff2 : B2

abbrev gb : B2 → ℕ → ℕ × ℕ
gb tt2 zero = (zero, zero)
gb tt2 (suc zero) = (suc zero, zero)
gb tt2 (suc (suc n)) = gb tt2 n
gb ff2 zero = (zero, zero)
gb ff2 (suc zero) = (zero, suc zero)
gb ff2 (suc (suc n)) = gb ff2 n

abbrev ub : B2 → ℕ → ℕ
ub b zero = zero
ub b (suc n) = (gb b n).1

s2 : (n : ℕ) → ub tt2 (suc n) ≡ zero
s2 n = ?

abbrev T3 : Type 0
T3 = ℕ → ℕ × ℕ

abbrev gn : T3
gn zero = (suc zero, zero)
gn (suc zero) = (suc zero, suc zero)
gn (suc (suc n)) = gn n

abbrev un : ℕ → ℕ
un zero = zero
un (suc n) = (gn n).1

n1 : (n : ℕ) → un (suc n) ≡ zero
n1 n = ?

abbrev gv : {n : ℕ} → Vec ℕ n → ℕ × ℕ
gv vnil = (zero, zero)
gv (vcons x vnil) = (x, zero)
gv (vcons x (vcons y v)) = gv v

abbrev uv : {n : ℕ} → Vec ℕ n → ℕ
uv vnil = zero
uv (vcons x v) = (gv v).1

v1 : {n : ℕ} (x : ℕ) (v : Vec ℕ n) → uv (vcons x v) ≡ zero
v1 x v = ?

abbrev f3 : B2 → ℕ → ℕ × ℕ
f3 tt2 n = ((gb tt2 (suc n)).0, zero)
f3 ff2 n = (zero, zero)

a3 : (n : ℕ) → (f3 tt2 n).0 ≡ zero
a3 n = ?

abbrev f6 : B2 → ℕ → ℕ × ℕ
f6 tt2 n = ((gb tt2 (suc n)).1, zero)
f6 ff2 n = (zero, zero)

a6 : (n : ℕ) → (f6 tt2 n).0 ≡ zero
a6 n = ?

abbrev g2 : ℕ → ℕ × ℕ
g2 zero = (zero, zero)
g2 (suc n) = (n, n)

abbrev g1 : B2 → ℕ → ℕ × ℕ
g1 tt2 n = g2 n
g1 ff2 n = (zero, zero)

abbrev u1 : ℕ → ℕ
u1 zero = zero
u1 (suc n) = (g1 tt2 n).1

b1 : (n : ℕ) → u1 (suc n) ≡ zero
b1 n = ?

abbrev gr : L (ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ
gr nil p = p
gr (cons x l) p = gr l x

abbrev ur : L (ℕ × ℕ) → ℕ
ur nil = zero
ur (cons p l) = (gr l p).1

b2 : (p : ℕ × ℕ) → ur (cons p nil) ≡ zero
b2 p = ?

c1 : (n : ℕ) → (gb tt2 n).1 ≡ zero
c1 n = ?

c2 : (n : ℕ) → gb tt2 n ≡ (zero, zero)
c2 n = ?

c3 : (n : ℕ) → suc (gb tt2 n).1 ≡ zero
c3 n = ?

abbrev isz : ℕ → ℕ
isz zero = suc zero
isz (suc n) = zero

c4 : (n : ℕ) → isz (gb tt2 n).1 ≡ zero
c4 n = ?

abbrev add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev T5 : ℕ → Type 0 → Type 0
T5 k A = L A

abbrev Ev : ℕ → Type 0
Ev zero = ℕ
Ev (suc zero) = ℕ
Ev (suc (suc zero)) = T5 (add zero zero) ℕ
Ev (suc (suc (suc n))) = T5 (add zero n) (Ev n)

d1 : (n : ℕ) → Ev (suc (suc (suc n)))
d1 n = ?

e1 : gb tt2 zero ≡ (zero, zero)
e1 = ?

e2 : Ev zero
e2 = ?

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

e3 : (n : ℕ) → half (suc (suc n)) ≡ zero
e3 n = ?

e4 : (k : ℕ) → k ≡ half zero
e4 k = ?

abbrev gy : ℕ → ℕ → ℕ
gy zero m = m
gy (suc zero) m = suc m
gy (suc (suc n)) m = gy n m

k1 : (m : ℕ) → gy zero m ≡ zero
k1 m = ?

abbrev Eqh : ℕ → Type 0
Eqh k = half k ≡ zero

k2 : Eqh zero
k2 = ?

k3 : (n : ℕ) → Eqh n
k3 n = ?

abbrev gp : ℕ → ℕ × ℕ → ℕ
gp zero p = p.0
gp (suc zero) p = p.1
gp (suc (suc n)) p = gp n p

k4 : (p : ℕ × ℕ) → gp zero p ≡ zero
k4 p = ?

k5 : (q : ℕ × ℕ) → gy zero q.0 ≡ zero
k5 q = ?

abbrev gd : ℕ → ℕ → ℕ
gd zero m = add m m
gd (suc zero) m = m
gd (suc (suc n)) m = gd n m

abbrev Eqd : ℕ → ℕ → Type 0
Eqd k m = gd k m ≡ zero

k6 : (m : ℕ) → Eqd zero m
k6 m = ?
",
    );
    let forms = |name: &str| {
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let shown = d.goals[0].goal.as_ref().expect("a goal");
        (d.goals[0].computed.clone(), shown.normal.clone())
    };
    let both =
        |computed: &str, normal: &str| (Some(computed.to_string()), Some(normal.to_string()));
    assert_eq!(
        forms("s2"),
        both("(gb tt2 n).1 ≡ 0", "Path ℕ (gb tt2 n).1 0")
    );
    assert_eq!(forms("n1"), both("(gn n).1 ≡ 0", "Path ℕ (gn n).1 0"));
    assert_eq!(forms("v1"), both("(gv v).1 ≡ 0", "Path ℕ (gv v).1 0"));
    // The projection on `f3 tt2 n` has fired, on the tuple that `f3` makes. The `.0` or `.1` in which the stuck value ends is another, from inside the field: no call of
    // `f3` or `f6` is kept for what stands beneath it. (The audit of the calls that are shown fails if one is.)
    for name in ["a3", "a6"] {
        let (computed, normal) = forms(name);
        let normal = normal.expect("a normal form");
        assert!(
            !normal.contains("internal error") && !normal.contains("f3") && !normal.contains("f6"),
            "{name}: {normal}"
        );
        assert!(
            !computed.is_some_and(|c| c.contains("f3") || c.contains("f6")),
            "{name}"
        );
    }
    // the last call that waits, not the first: `g1` has fired
    assert_eq!(forms("b1"), both("(g2 n).1 ≡ 0", "Path ℕ (g2 n).1 0"));
    // nothing of `gr nil p` waits: it has come to `p`
    assert_eq!(forms("b2"), both("p.1 ≡ 0", "Path ℕ p.1 0"));
    // Where such a call is the position itself, it stays: `gb` has fired on `tt2` and has come to `ℕ.rec_below …`, its own elimination under way. Nothing has computed, so
    // no computed form is said. (It is not `ℕ.rec_below (λ x. ℕ × ℕ) (elim ℕ {0} …) n`.)
    let normal_alone = |normal: &str| (None, Some(normal.to_string()));
    assert_eq!(forms("c1"), normal_alone("Path ℕ (gb tt2 n).1 0"));
    assert_eq!(forms("c2"), normal_alone("Path (ℕ × ℕ) (gb tt2 n) (0, 0)"));
    assert_eq!(forms("c3"), normal_alone("Path ℕ (suc (gb tt2 n).1) 0"));
    assert_eq!(forms("c4"), normal_alone("Path ℕ (isz (gb tt2 n).1) 0"));
    // Where the eliminator that was handed on HAS fired, what it came to is shown.
    assert_eq!(forms("d1").0.as_deref(), Some("T5 n (Ev n)"));
    // So it is where what it came to is no call: a constructor, a tuple, a type.
    assert_eq!(
        forms("e1"),
        both(
            "◌≡◌ {A = ℕ × ℕ} (0, 0) (0, 0)",
            "Path (ℕ × ℕ) (0, 0) (0, 0)"
        )
    );
    assert_eq!(forms("e2"), both("ℕ", "ℕ"));
    assert_eq!(
        forms("e3"),
        both("suc (half n) ≡ 0", "Path ℕ (suc (half n)) 0")
    );
    assert_eq!(forms("e4"), both("k ≡ 0", "Path ℕ k 0"));
    // So it is where the clause has come to a variable, and where a definition stands for a call of such a function in which a clause has fired.
    assert_eq!(forms("k1"), both("m ≡ 0", "Path ℕ m 0"));
    assert_eq!(forms("k2"), both("◌≡◌ {A = ℕ} 0 0", "Path ℕ 0 0"));
    // where nothing fires the definition stays
    assert_eq!(forms("k3"), normal_alone("Path ℕ (half n) 0"));
    // a clause that comes to a projection of a variable has fired too: no eliminator waits
    assert_eq!(forms("k4").0.as_deref(), Some("p.0 ≡ 0"));
    assert_eq!(forms("k5").0.as_deref(), Some("q.0 ≡ 0"));
    // and one that comes to a stuck call of another function, beneath a definition
    assert_eq!(forms("k6").0.as_deref(), Some("add m m ≡ 0"));
}

/// Two systems with no face are one term. A function into `(i : 𝕀) → ℕ [ ]` has such a system in its motive. (They are not compared by their `Args`, which record where an
/// empty run would start. The match would then find no call of such a function, and the audit would report the right call `dd n` as one that does not compute to its eliminator.)
#[test]
fn two_systems_with_no_face_are_one_term() {
    let c = check(
        "abbrev dd : ℕ → (i : 𝕀) → ℕ [ ]
dd zero = λ i. zero
dd (suc n) = λ i. dd n i

w : (n : ℕ) (i : 𝕀) → dd n i ≡ zero
w n i = ?

ws : (n : ℕ) (i : 𝕀) → dd (suc n) i ≡ zero
ws n i = ?

de : ℕ → (i : 𝕀) → ℕ [ ]
de zero = λ i. zero
de (suc n) = λ i. de n i

we : (n : ℕ) (i : 𝕀) → de (suc n) i ≡ zero
unfolding de
we n i = ?

vf : {n : ℕ} → Vec ℕ n → (i : 𝕀) → ℕ [ ]
vf vnil = λ i. zero
vf (vcons x xs) = λ i. vf xs i

wv : {n : ℕ} (v : Vec ℕ n) (i : 𝕀) → vf v i ≡ zero
unfolding vf
wv v i = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(normal("w"), ["Path ℕ (dd n i) 0"]);
    assert_eq!(normal("ws"), ["Path ℕ (dd n i) 0"]);
    assert_eq!(normal("we"), ["Path ℕ (de n i) 0"]);
    // (Over an indexed family the match alone finds a call. Here every build printed the eliminator, `(elim v as (λ n' x. (i' : 𝕀) → ℕ [ ]) [ … ]) i`.)
    assert_eq!(normal("wv"), ["Path ℕ (vf v i) 0"]);
}

/// A definition of the first shape whose `let` holds any other definition, applied to more than that definition binds and last to an eliminator, is
/// passed over. (The index reads every definition of the session, so a panic there would lose every goal that holds an eliminator.)
#[test]
fn a_let_that_holds_another_definition_applied_is_passed_over() {
    let c = check(
        "abbrev pl : ℕ → ℕ → ℕ → ℕ → ℕ
pl a b c d = a

abbrev k : ℕ → ℕ
k a = a

abbrev w : ℕ → ℕ → ℕ → ℕ
w = λ a. pl a (k a)

abbrev f : ℕ → ℕ → ℕ
f = λ n. let g = w n (elim n [ zero ↦ zero | suc j ↦ j ]) in λ m. g m

hp : (n : ℕ) → plus n zero ≡ n
unfolding plus
hp n = ?
",
    );
    assert_eq!(goals(&c, "hp")[0].1, "Path ℕ (plus n 0) n");
}

/// The functions of a `mutual` block that take the data type's parameter as an argument share their cases' definitions too, closed over the
/// parameter, so antt knows them for one block: with the parameter first, with another argument or the type's index before it, over two types,
/// under a course-of-values memo, and with two parameters that the functions take in different orders. So is a single function's call (`vl`; a recursion on a value of an indexed type may not take the type's index before the
/// parameter).
#[test]
fn a_stuck_call_of_a_function_that_takes_the_types_parameter_is_shown() {
    let c = check(
        "mutual
  evens : {A : Type 0} → L A → L A
  evens nil = nil
  evens (cons x xs) = cons x (odds xs)
  odds : {A : Type 0} → L A → L A
  odds nil = nil
  odds (cons x xs) = evens xs

g1 : (x : ℕ) (xs : L ℕ) → evens (cons x xs) ≡ nil
unfolding evens
g1 x xs = ?

mutual
  cu : (A : Type 0) → L A → ℕ → ℕ
  cu A nil k = k
  cu A (cons x xs) k = co (suc k) A xs
  co : ℕ → (A : Type 0) → L A → ℕ
  co k A nil = k
  co k A (cons x xs) = cu A xs (suc k)

g2 : (x : ℕ) (xs : L ℕ) (k : ℕ) → cu ℕ (cons x xs) k ≡ zero
unfolding cu
g2 x xs k = ?

mutual
  pa : {A : Type 0} → L A → ℕ
  pa nil = zero
  pa (cons x nil) = zero
  pa (cons x (cons y ys)) = suc (pb ys)
  pb : {A : Type 0} → L A → ℕ
  pb nil = zero
  pb (cons x xs) = pa xs

g3 : (x y : ℕ) (ys : L ℕ) → pa (cons x (cons y ys)) ≡ zero
unfolding pa
g3 x y ys = ?

mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil : Forest A
    fcons : Tree A → Forest A → Forest A

mutual
  sizeT : {A : Type 0} → Tree A → ℕ
  sizeT (node a f) = suc (sizeF f)
  sizeF : {A : Type 0} → Forest A → ℕ
  sizeF fnil = zero
  sizeF (fcons t f) = sizeT t

g4 : (a : ℕ) (f : Forest ℕ) → sizeT (node a f) ≡ zero
unfolding sizeT
g4 a f = ?

mutual
  keep : {A : Type 0} {n : ℕ} → A → Vec A n → ℕ
  keep d vnil = zero
  keep d (vcons x xs) = suc (blank d xs)
  blank : {n : ℕ} {A : Type 0} → A → Vec A n → ℕ
  blank d vnil = zero
  blank d (vcons x xs) = keep d xs

g5 : {n : ℕ} (d x : ℕ) (xs : Vec ℕ n) → keep d (vcons x xs) ≡ zero
unfolding keep
g5 d x xs = ?

data P2 (A B : Type 0) : Type 0 where
  pz : P2 A B
  ps : A → B → P2 A B → P2 A B

mutual
  tf : {A B : Type 0} → P2 A B → ℕ
  tf pz = zero
  tf (ps a b r) = suc (tg r)
  tg : {B A : Type 0} → P2 A B → ℕ
  tg pz = zero
  tg (ps a b r) = tf r

g7 : (a : ℕ) (b : L ℕ) (r : P2 ℕ (L ℕ)) → tf (ps a b r) ≡ zero
unfolding tf
g7 a b r = ?

vl : (A : Type 0) {n : ℕ} → Vec A n → ℕ
vl A vnil = zero
vl A (vcons x xs) = suc (vl A xs)

g6 : {n : ℕ} (x : ℕ) (xs : Vec ℕ n) → vl ℕ (vcons x xs) ≡ zero
unfolding vl
g6 x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name).remove(0).1;
    assert_eq!(normal("g1"), "Path (L ℕ) (cons x (odds xs)) nil");
    assert_eq!(normal("g2"), "Path ℕ (co (suc k) ℕ xs) 0");
    assert_eq!(normal("g3"), "Path ℕ (suc (pb ys)) 0");
    assert_eq!(normal("g4"), "Path ℕ (suc (sizeF f)) 0");
    assert_eq!(normal("g5"), "Path ℕ (suc (blank d xs)) 0");
    assert_eq!(normal("g6"), "Path ℕ (suc (vl ℕ xs)) 0");
    assert_eq!(normal("g7"), "Path ℕ (suc (tg r)) 0");
}

/// The functions of a `mutual` block on one type share a definition, `f.@0`, a name that no text can write: the tuple of them all, under their type's memo.
/// Where no call stands for what is left of it, it is shown written out, by the surface's own `elim`. To see that, the text is checked with no call shown at all. What is shown is
/// read back: `back` states it, and it converts with the call; with a case changed, `wrong`, it does not. No other goal here shows a numbered name either.
///
/// Checked as usual, each is a call. Seen from outside its module, `g` takes `b`, which it never uses: that argument is written `y`, the variable of the goal's
/// context that has its type.
#[test]
fn an_eliminator_that_no_call_stands_for_has_its_shared_cases_written_out() {
    let text = "data P2 (A B : Type 0) : Type 0 where
  pz : P2 A B
  ps : A → B → P2 A B → P2 A B

mod _ (B : Type 0) (b : B) where
  mutual
    f : {A : Type 0} → P2 A B → ℕ → ℕ
    f pz k = k
    f (ps x y r) k = suc (g r k)
    g : {A : Type 0} → P2 A B → ℕ → ℕ
    g pz k = k
    g (ps x y r) k = f r k

out : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → f (L ℕ) nil (ps x y r) zero ≡ zero
unfolding f
out x y r = ?

out' : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → f (L ℕ) nil (ps x y r) zero ≡ suc zero
unfolding f
out' x y r = ap suc ?

double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

mod _ (B : Type 0) (b : B) where
  mutual
    unfolding double
    pf : L B → ℕ → ℕ
    pf nil k = double (suc k)
    pf (cons x r) k = suc (pg r k)
    pg : L B → ℕ → ℕ
    pg nil k = k
    pg (cons x r) k = pf r (double (suc zero))

proof-first : (x : ℕ) (r : L ℕ) → pf ℕ zero (cons x r) zero ≡ zero
unfolding pf
proof-first x r = ?

proof-first' : (x : ℕ) (r : L ℕ) → pf ℕ zero (cons x r) zero ≡ suc zero
unfolding pf
proof-first' x r = ap suc ?

abbrev line : (i : 𝕀) → ℕ
line i = suc zero

mod _ (B : Type 0) (b : B) (i : 𝕀) where
  mutual
    di : L B → ℕ → ℕ
    di nil n = line i
    di (cons x r) n = suc (dj r (line i))
    dj : L B → ℕ → ℕ
    dj nil n = n
    dj (cons x r) n = di r n

a-dimension : (i : 𝕀) (x : ℕ) (r : L ℕ) → di ℕ zero i (cons x r) zero ≡ zero
unfolding di
a-dimension i x r = ?

a-dimension' : (i : 𝕀) (x : ℕ) (r : L ℕ) → di ℕ zero i (cons x r) zero ≡ suc zero
unfolding di
a-dimension' i x r = ap suc ?

data S1 : Type 0 where
  base : S1
  next : S1 → S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

mod _ (B : Type 0) (b : B) where
  hf : S1 → ℕ → ℕ
  hf base zero = zero
  hf base (suc n) = n
  hf (next c) n = suc (hf c n)
  hf (loop i) zero = zero
  hf (loop i) (suc n) = n

a-circle : (x : S1) (n : ℕ) → hf ℕ zero (next x) n ≡ zero
unfolding hf
a-circle x n = ?

a-circle' : (x : S1) (n : ℕ) → hf ℕ zero (next x) n ≡ suc zero
unfolding hf
a-circle' x n = ap suc ?

back : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → (‹shown›) ≡ g (L ℕ) nil r zero
unfolding f
back x y r = refl

wrong : (x : ℕ) (y : L ℕ) (r : P2 ℕ (L ℕ)) → (‹altered›) ≡ g (L ℕ) nil r zero
unfolding f
wrong x y r = refl
";
    // what the fired clause of `f` left in the type of the hole under `ap suc`; and the same with a case changed
    const SHOWN: &str = "(elim r as (λ x'. (ℕ → ℕ) × (ℕ → ℕ)) [ pz ↦ (λ k. k, λ k. k) | ps x' y' (r' → hr) ↦ (λ k. suc (hr.1 k), λ k. hr.0 k) ]).1 0";
    let altered = SHOWN.replacen("suc (hr.1 k)", "hr.1 k", 1);
    assert_ne!(altered, SHOWN);
    let text = &text
        .replace("‹shown›", SHOWN)
        .replace("‹altered›", &altered);
    let c = check(text);
    assert_eq!(goals(&c, "out")[0].1, "Path ℕ (suc (g (L ℕ) y r 0)) 0");
    assert_eq!(decl(&c, "back").status, crate::session::Status::Admitted);
    assert_eq!(decl(&c, "wrong").status, crate::session::Status::Rejected);
    // (the holes under `ap suc` have the eliminator that the fired clause left in their types as they are stated)
    let c = check_with_no_call_shown(text);
    assert!(
        goals(&c, "out'")[0].0.contains(SHOWN),
        "{}",
        goals(&c, "out'")[0].0
    );
    // (cases that take a proof first, since the block has an `unfolding` line; cases closed over a dimension; and a function on a circle,
    // whose cases' definitions stand in a motive and in faces, and are no arguments of an eliminator)
    for name in ["proof-first'", "a-dimension'", "a-circle'"] {
        let stated = &goals(&c, name)[0].0;
        assert!(
            stated.contains("(elim ") && !stated.contains(".@"),
            "{name}: {stated}"
        );
    }
    for name in ["proof-first'", "a-dimension'"] {
        assert!(goals(&c, name)[0].0.contains("(elim r as "), "{name}");
    }
}

/// After a split the normal form of a goal names the functions whose calls are stuck: one eliminator, one inside the case of another, and
/// that of an indexed family, whose cases hold a `let` for the index.
#[test]
fn a_goals_normal_form_names_the_calls_that_are_stuck() {
    let c = check(
        "pc : (n m : ℕ) → plus n m ≡ plus m n
unfolding plus
pc zero m = ?
pc (suc n) m = ?

ra : {A : Type 0} (xs ys : L A) → rev (app xs ys) ≡ app (rev ys) (rev xs)
unfolding rev app
ra nil ys = ?
ra (cons x xs) ys = ?

vapp : {A : Type 0} {n m : ℕ} → Vec A n → Vec A m → Vec A (plus n m)
unfolding plus
vapp vnil ys = ys
vapp (vcons x xs) ys = vcons x ?

vlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen vnil = zero
vlen (vcons x xs) = suc (vlen xs)

vl : {A : Type 0} {n : ℕ} (x : A) (xs : Vec A n) → vlen (vcons x xs) ≡ suc zero
unfolding vlen
vl x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name).into_iter().map(|g| g.1).collect::<Vec<_>>();
    assert_eq!(
        normal("pc"),
        [
            "Path ℕ m (plus m 0)",
            "Path ℕ (suc (plus n m)) (plus m (suc n))"
        ]
    );
    assert_eq!(
        normal("ra")[1],
        "Path (L A) (app (rev (app xs ys)) (cons x nil)) (app (rev ys) (app (rev xs) (cons x nil)))"
    );
    // (here the eliminator stood in the goal's type itself)
    assert_eq!(goals(&c, "vapp")[0].0, "Vec A (plus n' m)");
    assert_eq!(normal("vl"), ["Path ℕ (suc (vlen xs)) 1"]);
    for name in ["pc", "ra", "vapp", "vl"] {
        assert_eq!(decl(&c, name).status, Status::HasHoles, "{name}");
    }
}

/// A function is shown only if the task has unfolded it. An eliminator that is written by hand, to the letter the one that `plus` is compiled
/// to, stays as it was written: with no `unfolding` line, and under one that nothing in the declaration makes use of.
#[test]
fn a_function_that_the_task_has_not_unfolded_is_not_shown() {
    let body = "let e : ℕ → ℕ = elim n [ zero ↦ λ m. m | suc (k → h) ↦ λ m. suc (h m) ] in let g : e m ≡ zero = ? in zero";
    let c = check(&format!(
        "shut : (n m : ℕ) → ℕ
shut n m = {body}

under : (n m : ℕ) → ℕ
unfolding plus
under n m = {body}
"
    ));
    for name in ["shut", "under"] {
        assert_eq!(refusal(decl(&c, name)), "");
        let shown = &goals(&c, name)[0];
        assert!(
            shown.1.contains("(elim n as ") && !shown.1.contains("plus"),
            "{name}: {shown:?}"
        );
    }
}

/// An abstract function is shown as a call only where it equals its body. `peek` unfolds `plus` in one place alone, by `unfold … in`; the goal
/// beside that place holds `plus`'s eliminator, written by hand, and there `plus` does not unfold.
#[test]
fn an_abstract_function_is_shown_only_where_it_unfolds() {
    let c = check(
        "peek : (n m : ℕ) → ℕ
peek n m =
  let p : plus (suc n) m ≡ suc (plus n m) = unfold plus in refl in
  let e : ℕ → ℕ = elim n [ zero ↦ λ m. m | suc (k → h) ↦ λ m. suc (h m) ] in
  let g : e m ≡ zero = ? in
  zero
",
    );
    assert_eq!(refusal(decl(&c, "peek")), "");
    let shown = &goals(&c, "peek")[0];
    assert!(
        shown.1.contains("(elim n as ") && !shown.1.contains("plus n m"),
        "{shown:?}"
    );
}

/// An abstract function whose first argument is a face's proof is not read off its eliminator. Its call is shown as it stands written.
#[test]
fn an_abstract_function_that_takes_a_proof_first_keeps_its_arguments_in_place() {
    let c = check(
        "pick : [ 0 = 0 ] → {A : Type 0} → A → A → ℕ → A
pick a b n = elim n as (λ _. _) [ zero ↦ a | suc k ↦ b ]

abbrev via : ℕ → ℕ → ℕ
unfolding pick
via m n = pick m zero n

g : (m n : ℕ) → via m n ≡ zero
unfolding pick
g m n = ?
",
    );
    assert_eq!(refusal(decl(&c, "g")), "");
    let shown = &goals(&c, "g")[0];
    assert!(shown.1.contains("pick m 0 n"), "{shown:?}");
}

/// Two functions with one eliminator: each call is convertible with it. The one is shown that the declaration's own line unfolds.
#[test]
fn of_two_functions_with_one_eliminator_the_one_that_the_line_unfolds_is_shown() {
    let c = check(
        "abbrev sulp : ℕ → ℕ → ℕ
sulp m zero = m
sulp m (suc n) = suc (sulp m n)

a : (n m : ℕ) → plus (suc n) m ≡ zero
unfolding plus
a n m = ?

b : (n m : ℕ) → sulp m (suc n) ≡ zero
b n m = ?
",
    );
    assert!(
        goals(&c, "a")[0].1.contains("suc (plus n m)"),
        "{:?}",
        goals(&c, "a")
    );
    assert!(
        goals(&c, "b")[0].1.contains("suc (sulp m n)"),
        "{:?}",
        goals(&c, "b")
    );
}

/// The match finds a term for every leading argument, also for one that is no parameter of the data type and stands only beneath binders of the
/// eliminator: the element type of `rep`, the function and both types of `map`.
#[test]
fn a_leading_argument_that_is_no_parameter_of_the_data_type_is_found() {
    let c = check(
        "rep : {A : Type 0} → ℕ → A → L A
rep zero a = nil
rep (suc n) a = cons a (rep n a)

map : {A B : Type 0} → (A → B) → L A → L B
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

r : {A : Type 0} (n : ℕ) (a : A) → rep (suc n) a ≡ nil
unfolding rep
r n a = ?

m : {A B : Type 0} (f : A → B) (x : A) (xs : L A) → map f (cons x xs) ≡ nil
unfolding map
m f x xs = ?
",
    );
    assert!(
        goals(&c, "r")[0].1.contains("cons a (rep n a)"),
        "{:?}",
        goals(&c, "r")
    );
    assert!(
        goals(&c, "m")[0].1.contains("cons (f x) (map f xs)"),
        "{:?}",
        goals(&c, "m")
    );
}

/// A function whose body is a written `elim` is known again too. And where a leading argument is a function that was given as a λ, the eliminator's
/// cases hold the β-reducts: the λ is shown, made of what stands in the case.
#[test]
fn a_function_that_was_given_as_a_lambda_is_shown_as_one() {
    let c = check(
        "abbrev fold : {A B : Type 0} → (A → B → B) → B → L A → B
fold f b xs = elim xs [ nil ↦ b | cons x (xs → hxs) ↦ f x hxs ]

count : {A : Type 0} → (A → ℕ) → L A → ℕ
count w nil = zero
count w (cons x xs) = plus (w x) (count w xs)

a : (xs : L ℕ) → fold (λ x n. suc n) zero xs ≡ zero
a xs = ?

b : (k : ℕ) (x : ℕ) (xs : L ℕ) → count (λ y. plus y k) (cons x xs) ≡ zero
unfolding count
b k x xs = ?
",
    );
    assert!(
        goals(&c, "a")[0].1.contains("(λ x hxs. suc hxs) 0 xs) 0"),
        "{:?}",
        goals(&c, "a")
    );
    assert!(
        goals(&c, "b")[0].1.contains("(λ x'. plus x' k) xs)) 0"),
        "{:?}",
        goals(&c, "b")
    );
}

/// A function whose body is a written `elim` under TYPED binders is known again as well. In a body a typed binder's annotation stays in the term, as
/// `λ n. let _ : ℕ = n in …`, so the eliminator stands beneath those `let`s too, which are no binders of the function: all typed, the second
/// alone, a group whose second is eliminated. `len` never uses its second argument, which only the eliminator's closure tells: its environment holds the `let`s.
#[test]
fn a_written_elim_under_typed_binders_is_shown_as_the_call() {
    let c = check(
        "abbrev all : ℕ → ℕ → ℕ
all = λ (n : ℕ) (m : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

abbrev second : ℕ → ℕ → ℕ
second = λ n (m : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

abbrev group : ℕ → ℕ → ℕ
group = λ (m n : ℕ). elim n as (λ _. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]

a : (n m : ℕ) → all (suc n) m ≡ zero
a n m = ?

b : (n m : ℕ) → second (suc n) m ≡ zero
b n m = ?

c : (n m : ℕ) → group m (suc n) ≡ zero
c n m = ?

abbrev len : (A : Type 0) → ℕ → L A → ℕ
len = λ (A : Type 0) (unused : ℕ) (xs : L A). elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → h) ↦ suc h ]

d : (xs : L ℕ) → len ℕ (suc zero) (cons zero xs) ≡ zero
d xs = ?
",
    );
    for (name, normal) in [
        ("a", "Path ℕ (suc (all n m)) 0"),
        ("b", "Path ℕ (suc (second n m)) 0"),
        ("c", "Path ℕ (suc (group m n)) 0"),
        ("d", "Path ℕ (suc (len ℕ 1 xs)) 0"),
    ] {
        assert_eq!(goals(&c, name)[0].1, normal, "{name}");
    }
}

/// Fourteen functions of one shape, each calling the one before. Their nest of eliminators, written out, is known again: each part is asked about once.
#[test]
fn a_nest_of_eliminators_over_one_type_is_read_as_its_call() {
    let (mut text, mut nest) = (String::new(), "n0".to_string());
    for k in 0..14 {
        let rest = match k {
            0 => "n".to_string(),
            _ => format!("h{} n", k - 1),
        };
        text += &format!("abbrev h{k} : ℕ → ℕ\nh{k} zero = zero\nh{k} (suc n) = {rest}\n\n");
        nest = format!(
            "elim n{} as (λ _. ℕ) [ zero ↦ zero | suc n{k} ↦ {nest} ]",
            k + 1
        );
    }
    text += &format!("t : (n14 : ℕ) → h13 n14 ≡ n14\nt n14 = let p : ({nest}) ≡ n14 = ? in p\n");
    assert_eq!(goals(&check(&text), "t")[0].1, "Path ℕ (h13 n14) n14");
}

/// A binder that the function applies to something else than a bound variable is told where a variable stands for it: the step of a recursion on an accessibility proof, at an indexed family,
/// with the argument alone (`r`), and before or after a bound variable (`s`, `u`).
#[test]
fn a_binder_that_is_applied_to_a_term_is_told_by_the_variable_that_stands_for_it() {
    let c = check(
        "data Acc : ℕ → Type 0 where
  acc : {x : ℕ} → ((y : ℕ) → Acc y) → Acc x

abbrev r : (k : (ℕ → ℕ) → ℕ) (n : ℕ) → Acc n → ℕ
r k n (acc h) = k (λ m. r k m (h m))

abbrev s : (k : ℕ → (ℕ → ℕ) → ℕ) (n : ℕ) → Acc n → ℕ
s k n (acc h) = k n (λ m. s k m (h m))

abbrev u : (k : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) → Acc n → ℕ
u k n (acc h) = k (λ m. u k m (h m)) n

a : (k : (ℕ → ℕ) → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → r k n (acc h) ≡ zero
a k n h = ?

b : (k : ℕ → (ℕ → ℕ) → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → s k n (acc h) ≡ zero
b k n h = ?

c : (k : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) (h : (y : ℕ) → Acc y) → u k n (acc h) ≡ zero
c k n h = ?
",
    );
    for (name, normal) in [
        ("a", "Path ℕ (k (λ m. r k m (h m))) 0"),
        ("b", "Path ℕ (k n (λ m. s k m (h m))) 0"),
        ("c", "Path ℕ (k (λ m. u k m (h m)) n) 0"),
    ] {
        assert_eq!(goals(&c, name)[0].1, normal, "{name}");
    }
}

/// A function that has neither shape is not known again: here the `let` holds the eliminator ALREADY APPLIED, and binders follow it. `fx a b`
/// computes to the eliminator at `a`, so the eliminator at `b` is no call of it. (The call that stands written stays.)
#[test]
fn a_let_that_holds_the_eliminator_applied_is_no_shape() {
    let c = check(
        "abbrev K : ℕ → Type 0
K n = ℕ

abbrev fx : (a : ℕ) → ℕ → K a
fx a = let g : K a = elim a as (λ x. K a) [ zero ↦ zero | suc (k → h) ↦ zero ] in λ r. g

w : (a b : ℕ) → ℕ
w a b =
  let e : K a = elim b as (λ x. K a) [ zero ↦ zero | suc (k → h) ↦ zero ] in
  let g : fx a b ≡ e = ? in
  zero
",
    );
    assert_eq!(refusal(decl(&c, "w")), "");
    assert_eq!(
        goals(&c, "w")[0].1,
        "Path ℕ (fx a b) (elim b as (λ x. K a) [ zero ↦ 0 | suc k ↦ 0 ])"
    );
}

/// A function that was declared under a `mod _` block is written inside the block without the block's variables.
#[test]
fn a_function_of_a_block_is_written_inside_the_block_by_its_bare_name() {
    let c = check(
        "mod _ (A : Type 0) where
  cat : L A → L A → L A
  cat nil ys = ys
  cat (cons x xs) ys = cons x (cat xs ys)

  c : (x : A) (xs ys : L A) → cat (cons x xs) ys ≡ nil
  unfolding cat
  c x xs ys = ?
",
    );
    let shown = &goals(&c, "c")[0].1;
    assert!(
        shown.contains("cons x (cat xs ys)") && !shown.contains("elim L"),
        "{shown}"
    );
}

/// Of a call that stands in a goal's type or in a refusal's side as it is written, and is still there when all is computed, a goal and a refusal say
/// what it waits for. Not of a call that a clause has left.
#[test]
fn a_call_that_computes_no_further_says_what_it_waits_for() {
    let c = check(
        "abbrev sulp : ℕ → ℕ → ℕ
sulp m zero = m
sulp m (suc n) = suc (sulp m n)

g : {A : Type 0} {m : ℕ} → Vec A m → Vec A (sulp zero m)
g ys = ?

r : {A : Type 0} {m : ℕ} → Vec A m → Vec A (sulp zero m)
r ys = ys

e : (m : ℕ) → sulp zero m ≡ m
e m = ?

s : (n m : ℕ) → sulp m (suc n) ≡ zero
s n m = ?

f : (k : ℕ → ℕ) (m : ℕ) → Vec ℕ (sulp zero (k m))
f k m = ?
",
    );
    let waits = "`sulp 0 m` computes no further: `sulp` matches on `m`";
    assert_eq!(
        goals(&c, "g")[0].1,
        format!("the normal form reads as the type does: {waits}")
    );
    let said = refusal(decl(&c, "r"));
    assert!(said.ends_with(&format!(" — {waits}")), "{said}");
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "e").goals[0]),
        format!("sulp 0 m ≡ m  (unfolded: Path ℕ (sulp 0 m) m)  ({waits})")
    );
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "s").goals[0]),
        "sulp m (suc n) ≡ 0  (computed: suc (sulp m n) ≡ 0)"
    );
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "f").goals[0]),
        "Vec ℕ (sulp 0 (k m))  (`sulp 0 (k m)` computes no further: `sulp` matches on `k m`)"
    );
}

/// Tactics take such a call for one: they fit the lemma to it.
#[test]
fn tactics_see_such_a_call() {
    let with = |tactic: &str| {
        check(&format!(
            "ps : (n m : ℕ) → plus n (suc m) ≡ suc (plus n m)
ps n m = ?

t : (n m : ℕ) → plus (suc n) (suc m) ≡ suc (suc (plus n m))
unfolding plus
t n m = ap suc ({tactic})
"
        ))
    };
    for tactic in ["search ps", "rw ps refl", "simp ps", "search (ps n m)"] {
        let c = with(tactic);
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{tactic}: {}",
            refusal(decl(&c, "t"))
        );
    }
}

/// The plain print beside a shown term is the print with no call shown; it has none beside it in its turn.
#[test]
fn a_refusals_terms_keep_their_plain_print() {
    let text = "ps : (n : ℕ) → plus n zero ≡ n
ps n = ?

t : (n m : ℕ) → plus (suc n) (suc m) ≡ suc (suc (plus n m))
unfolding plus
t n m = ap suc (rw ps refl)
";
    let (c, none) = (check(text), check_with_no_call_shown(text));
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains("the goal `plus n (suc m) ≡ suc (plus n m)`"),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    assert_eq!(plain, decl(&none, "t").errors[0].words());
    assert_eq!(e.message.plain().plain(), e.message.plain());
}

/// The clause on where a mismatch's two types differ as printed speaks of the prints that the sentence shows. Made of the plain prints, it quoted the
/// raw eliminators, which its reader sees nowhere. Read plainly the refusal is what it is where no call is shown.
#[test]
fn where_two_types_differ_as_printed_is_told_of_the_prints_that_the_sentence_shows() {
    // (`Fam (suc n)` has fired, and what it left in the expected type is the function's eliminator at `n`; the found type has the call `Fam n` as it is written)
    let text = |name: &str| {
        format!(
            "data {name} (A : Type 0) (k : ℕ) : Type 0 where\n  box : {name} A k\n\n\
             Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = ℕ × {name} (Fam n) zero\n\n\
             t : (n : ℕ) → {name} (Fam n) (suc zero) → Fam (suc n)\nunfolding Fam\nt n b = (zero , b)\n"
        )
    };
    // the box's name; what the refusal begins with. (Of two prints that are short as shown nothing is said: the sentence shows them whole.)
    let long = "ABoxWithAVeryLongNameThatFillsTheLineOfTheMessageAndGoesOnForSomeBytesMore";
    for (name, begins) in [
        (
            long,
            "as printed, the two types differ only where one has `0` (expected), right after `… (Fam n)`, and the other has `1` (found); computed as far as they go, ".to_string(),
        ),
        (
            "ABoxWithAName",
            "computed as far as they go, the two types are `ABoxWithAName (Fam n) 0` (expected) and `ABoxWithAName (Fam n) 1` (found): expected type `ABoxWithAName (Fam n) 0`, "
                .to_string(),
        ),
    ] {
        let c = check(&text(name));
        let e = decl(&c, "t").errors.first().expect("a refusal");
        let (shown, plain) = (e.words().into_owned(), e.plain_words());
        assert!(shown.starts_with(&begins), "{shown}");
        assert!(!shown.contains("elim "), "{shown}");
        // (the plain prints first differ at the eliminator and the call, which are one type)
        let plainly = format!(
            "as printed, the two types first differ where one has `elim n as (λ x. Type 0) [ zero ↦ ℕ | suc (n' → hn) ↦ ℕ × {name} hn 0 ]` (expected), right after `{name} (`, and the other has `Fam n` (found)"
        );
        assert!(plain.starts_with(&plainly), "{plain}");
        let none = check_with_no_call_shown(&text(name));
        assert_eq!(
            plain,
            decl(&none, "t").errors.first().expect("a refusal").words()
        );
    }
}

/// So does the clause on two VALUES that a boundary holds against each other, where the refusal is made at once.
/// `Fam (suc n)` has fired, and what it left in the boundary of the extension type is the function's eliminator at `n`; the λ's body has the call `Fam n` as it is written.
#[test]
fn where_two_values_differ_as_printed_is_told_of_the_prints_that_the_sentence_shows() {
    const LONG: &str = "aFunctionOfTwoNaturalNumbersWithAVeryLongNameThatFillsTheLineOfTheMessage";
    let text = format!(
        "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\n\
         Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ {LONG} (size (Fam n)) zero | i = 1 ↦ {LONG} (size (Fam n)) zero ]\n\n\
         t : (n : ℕ) → Fam (suc n)\nunfolding Fam\nt n = λ i. {LONG} (size (Fam n)) (suc zero)\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.starts_with("as printed, the two values differ only where one has `1` (found), right after `… (size (Fam n))`, and the other has `0` (required); computed as far as they go, "),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    // (the plain prints first differ at the call and the eliminator, which are one type)
    assert!(
        plain.starts_with("as printed, the two values first differ where one has `Fam n` (found), right after `… (size (`, and the other has `elim n as (λ x. Type 0) [ zero ↦ ℕ | "),
        "{plain}"
    );
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// And so it is at the other places that hold two values or two indices against each other: a constructor's index, the faces of a cubical subtype, and a boundary that was decided late. In
/// the last row the two are short as shown, so nothing is shown of the clause, and the plain reading keeps it.
#[test]
fn the_clause_in_front_goes_by_what_the_sentence_shows_at_every_place() {
    const LONG: &str = "aFunctionOfTwoNaturalNumbersWithAVeryLongNameThatFillsTheLineOfTheMessage";
    for (text, begins) in [
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\ndata Ix : ℕ → Type 0 where\n  mk : (n : ℕ) → Ix n\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = Ix ({LONG} (size (T n)) zero)\n\nt : (n : ℕ) → T (suc n)\nt n = mk ({LONG} (size (T n)) (suc zero))\n"
            ),
            "as printed, the two indices differ only where one has `1` (the constructor's), right after `… (size (T n))`, and the other has `0` (the expected type's); ",
        ),
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\ndata Ix : ℕ → Type 0 where\n  mk : (n : ℕ) → Ix n\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = Ix ({LONG} (size (T n)) zero)\n\nabbrev sub2 : {{m : ℕ}} → Ix m → (i : 𝕀) → (ℕ [ i = 0 ↦ m ]) → ℕ\nsub2 = λ x i k. k\n\nt : (n : ℕ) → T (suc n) → 𝕀 → ℕ\nt n x = λ i. sub2 x i ({LONG} (size (T n)) (suc zero))\n"
            ),
            "as printed, the two values differ only where one has `1` (found), right after `… (size (T n))`, and the other has `0` (required)",
        ),
        (
            format!(
                "axiom size : Type 0 → ℕ\n\naxiom {LONG} : ℕ → ℕ → ℕ\n\nabbrev sel : ℕ → ℕ → ℕ → ℕ\nsel zero a b = a\nsel (suc k) a b = b\n\nabbrev Fam : ℕ → ℕ → Type 0\nFam c zero = ℕ\nFam c (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ {LONG} (size (Fam zero n)) (sel c zero (suc zero)) | i = 1 ↦ {LONG} (size (Fam zero n)) (sel c zero (suc zero)) ]\n\nabbrev K3 : {{c : ℕ}} → (n : ℕ) → Fam c (suc n) → Prim.Id ℕ c (suc zero) → ℕ\nK3 n p e = zero\n\nt : (n : ℕ) → ℕ\nt n = K3 n (λ i. {LONG} (size (Fam zero n)) zero) Prim.refl\n"
            ),
            "as printed, the two values differ only where one has `0` (found), right after `… (size (Fam 0 n))`, and the other has `(sel 1 0 1)` (required): ",
        ),
        (
            "axiom size : Type 0 → ℕ\n\naxiom g : ℕ → ℕ → ℕ\n\nabbrev Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = (i : 𝕀) → ℕ [ i = 0 ↦ g (size (Fam n)) zero | i = 1 ↦ g (size (Fam n)) zero ]\n\nt : (n : ℕ) → Fam (suc n)\nt n = λ i. g (size (Fam n)) (suc zero)\n".to_string(),
            "on the face `i = 0` this λ's body is `g (size (Fam n)) 1`, but the extension (path) type requires `g (size (Fam n)) 0` there",
        ),
    ] {
        let c = check(&text);
        let e = decl(&c, "t").errors.first().expect("a refusal");
        let (shown, plain) = (e.words().into_owned(), e.plain_words());
        assert!(!shown.contains("elim "), "{shown}");
        let none = check_with_no_call_shown(&text);
        assert_eq!(
            plain,
            decl(&none, "t").errors.first().expect("a refusal").words()
        );
        assert!(shown.starts_with(begins), "{shown}");
    }
}

/// The same where the two prints are short as shown and one is over 4,096 bytes plainly, so that the plain clause is made of the further prints: nothing is
/// shown of it, and read plainly it stands before the clause on what the two compute to, as it does where no call is shown.
#[test]
fn a_clause_of_which_nothing_is_shown_keeps_its_place_in_the_plain_reading() {
    let many = vec!["ℕ"; 1_500].join(" × ");
    let text = format!(
        "data Box (A : Type 0) (k : ℕ) : Type 0 where\n  box : Box A k\n\nBig : ℕ → Type 0\nBig zero = {many}\nBig (suc n) = ℕ × Box (Big n) zero\n\n\
         t : (n : ℕ) → Box (Big n) (suc zero) → Big (suc n)\nunfolding Big\nt n b = (zero , b)\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        !shown.contains("as printed") && !shown.contains("elim "),
        "{shown}"
    );
    assert!(
        shown.contains("expected type `Box (Big n) 0`, but this has type `Box (Big n) 1`"),
        "{shown}"
    );
    assert!(
        plain.starts_with("as printed, the two types first differ where one has `elim n as "),
        "{}",
        &plain[..200]
    );
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// A comparison that had to wait for a metavariable, and is refused at the declaration's end, shows a stuck eliminator as the call that left it, as a refusal that is made at once
/// does (its two sides were the plain copies). `Fam (suc n)` has fired, and what it left in the type of `p.1` is the function's eliminator at `n`. The type
/// that `take` wants there waits for `?k`, which `x` decides. Read plainly the refusal is what it is where no call is shown.
#[test]
fn a_comparison_that_waited_shows_the_call_that_a_fired_clause_left() {
    let text = "data Box (A : Type 0) : Type 0 where\n  box : Box A\n\ndata Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\n\
                Fam : ℕ → Type 0\nFam zero = ℕ\nFam (suc n) = ℕ × Box (L (Fam n))\n\n\
                W : ℕ → Type 0 → Type 0\nW zero A = A\nW (suc m) A = A\n\n\
                take : {k : ℕ} (n : ℕ) → Box (W k (Fam n)) → Q k → ℕ\ntake n a b = zero\n\n\
                t : (n : ℕ) → Fam (suc n) → Q zero → ℕ\nunfolding Fam W\nt n p x = take n p.1 x\n";
    let c = check(text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains(" ≟ ") && shown.contains("had to wait for a metavariable"),
        "{shown}"
    );
    assert!(
        shown.contains("`L (Fam n)`") && !shown.contains("elim "),
        "{shown}"
    );
    assert!(plain.contains("`L (elim n as "), "{plain}");
    let none = check_with_no_call_shown(text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// Whether the second run is made, which asks conversion where it refused ("compared part by part"), goes by the refusal's plain reading, and so does not hang on how a stuck
/// eliminator is displayed. The two types are short as written, and as shown they compute to short ones, of which the computed clause names a difference. Plainly they compute to
/// texts that agree for their first 4,096 bytes: there a session that shows no call makes the run, and so must this one.
#[test]
fn whether_conversion_is_asked_where_it_refused_goes_by_the_plain_reading() {
    let many = vec!["ℕ"; 1_500].join(" × ");
    let text = format!(
        "data Tag (k : ℕ) : Type 0 where\n  tag : Tag k\n\nBig : ℕ → Type 0\nBig zero = {many}\nBig (suc n) = ℕ × Big n\n\n\
         Pp : ℕ → ℕ → ℕ → Type 0\nPp n j k = Big (suc n) × Tag j × Tag k\n\n\
         t : (n : ℕ) → Pp n (suc zero) (suc zero) → Pp n zero (suc (suc zero))\nunfolding Pp Big\nt n b = b\n"
    );
    let c = check(&text);
    let e = decl(&c, "t").errors.first().expect("a refusal");
    let (shown, plain) = (e.words().into_owned(), e.plain_words());
    assert!(
        shown.contains(" — compared part by part, the two types first differ where one has "),
        "{shown}"
    );
    assert!(!shown.contains("elim "), "{shown}");
    let none = check_with_no_call_shown(&text);
    assert_eq!(
        plain,
        decl(&none, "t").errors.first().expect("a refusal").words()
    );
}

/// One process, two sessions, the same number of definitions: the second function takes its arguments the other way round. What the first session
/// learned of its functions is not asked in the second.
#[test]
fn what_one_session_knows_of_its_functions_is_not_asked_in_another() {
    let text = |clauses: &str, call: &str| {
        format!("f : ℕ → ℕ → ℕ\n{clauses}\nq : (n m : ℕ) → {call} ≡ zero\nunfolding f\nq n m = ?\n")
    };
    let one = check(&text(
        "f zero m = m\nf (suc n) m = suc (f n m)\n",
        "f (suc n) m",
    ));
    assert!(
        goals(&one, "q")[0].1.contains("suc (f n m)"),
        "{:?}",
        goals(&one, "q")
    );
    let other = check(&text(
        "f m zero = m\nf m (suc n) = suc (f m n)\n",
        "f m (suc n)",
    ));
    assert!(
        goals(&other, "q")[0].1.contains("suc (f m n)"),
        "{:?}",
        goals(&other, "q")
    );
}

/// Over every text of the surface fixtures that is refused, reported on or has holes, each checked twice as a module: as it is, and with no eliminator shown as a call. Nothing but
/// words may differ. And the PLAIN reading of each refusal ([`crate::elab::error::ElabError::plain_words`]), by which antt holds refusals against
/// each other, is to the letter what the refusal reads where no call is shown at all: the plain copies beside the shown terms, the strings
/// that were made of parts, and the clause on what the two sides compute to.
#[test]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
fn the_plain_reading_of_a_refusal_is_the_refusal_with_no_call_shown() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface");
    let mut files = Vec::new();
    let mut dirs: Vec<_> = ["reject", "report", "accept/holes"]
        .map(|d| root.join(d))
        .into();
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            let p = e.expect("entry").path();
            if p.is_dir() {
                dirs.push(p);
            } else if p.extension().is_some_and(|x| x == "antt") {
                files.push(p);
            }
        }
    }
    files.sort();
    let audited = crate::session::SHOWN_CALLS_AUDITED
        .each_ref()
        .map(|n| n.load(std::sync::atomic::Ordering::Relaxed));
    let (mut refusals, mut shown_otherwise, mut goals_otherwise) = (0, 0, 0);
    let mut wrong: Vec<String> = Vec::new();
    for f in &files {
        let src = std::fs::read_to_string(f).expect("readable");
        let both = antt_terms::with_large_stack(move |stack| {
            let options = || CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let none = Fault {
                declaration: String::new(),
                at: FaultAt::NoCallShown,
            };
            let modules = || MemoryModules(Default::default());
            (
                check_with(&src, "lib.App", &mut modules(), options()),
                check_with_fault(&src, "lib.App", &mut modules(), options(), none),
            )
        });
        let (shown, plain) = both;
        let name = f.file_name().unwrap().to_string_lossy().to_string();
        if shown.decls.len() != plain.decls.len() {
            wrong.push(format!("{name}: another number of declarations"));
            continue;
        }
        for (s, p) in shown.decls.iter().zip(&plain.decls) {
            let figures = |d: &DeclReport| {
                let kinds: Vec<_> = d.errors.iter().map(|e| (e.kind.name(), e.span)).collect();
                format!(
                    "{} {:?} {:?} {kinds:?} {}",
                    d.name,
                    d.status,
                    d.steps,
                    d.goals.len()
                )
            };
            if figures(s) != figures(p) {
                wrong.push(format!("{name}: {} | {}", figures(s), figures(p)));
                continue;
            }
            for (e, as_it_was) in s.errors.iter().zip(&p.errors) {
                refusals += 1;
                shown_otherwise += usize::from(e.words() != as_it_was.words());
                // (the sentence on what stands by its signature is in no plain reading, nor is the clause on what a short term computes to, nor the line on a guess)
                use crate::matter::Added::{
                    AGuessWasHeldBack, LastTriesWereLeftOut, TheCallCouldNotComputeWith,
                    WhatShortTermsComputeTo,
                };
                let in_no_plain_reading = |it| {
                    matches!(
                        it,
                        &TheCallCouldNotComputeWith { .. }
                            | &WhatShortTermsComputeTo { .. }
                            | &AGuessWasHeldBack
                            | &LastTriesWereLeftOut
                    )
                };
                let as_it_was = match as_it_was.message.added().iter().any(in_no_plain_reading) {
                    true => as_it_was.plain_words().into(),
                    false => as_it_was.words(),
                };
                if e.plain_words() != as_it_was {
                    wrong.push(format!(
                        "{name}: {}:\n  plain: {}\n  with no call shown: {}",
                        s.name,
                        e.plain_words(),
                        as_it_was
                    ));
                }
            }
            goals_otherwise += (s.goals.iter().zip(&p.goals))
                .filter(|(a, b)| a.goal != b.goal)
                .count();
        }
    }
    assert!(
        wrong.is_empty(),
        "{} differ, the first:\n{}",
        wrong.len(),
        wrong[0]
    );
    // (other tests run beside this one and count too: a floor)
    if crate::session::SHOWN_CALLS_ARE_AUDITED {
        let now = crate::session::SHOWN_CALLS_AUDITED
            .each_ref()
            .map(|n| n.load(std::sync::atomic::Ordering::Relaxed));
        eprintln!(
            "the audit of shown calls, meanwhile: {} held, {} that it could not hold",
            now[0] - audited[0],
            now[1] - audited[1]
        );
        assert!(now[0] - audited[0] >= 20, "{now:?} {audited:?}");
    }
    assert!(
        files.len() > 500 && refusals > 500 && shown_otherwise >= 5 && goals_otherwise >= 1,
        "{} texts, {refusals} refusals, {shown_otherwise} of them and {goals_otherwise} goals shown otherwise: too few to mean much",
        files.len()
    );
}

/// The audit of the calls that are shown (`crate::session::audit_shown_calls`), where the build has it, holds calls against their eliminators. (The
/// count is the whole process's: tests that run beside this one add to it.)
#[test]
fn the_audit_holds_the_calls_that_are_shown() {
    use std::sync::atomic::Ordering::Relaxed;
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    let before = crate::session::SHOWN_CALLS_AUDITED[0].load(Relaxed);
    let c = check(
        "s : (n m : ℕ) → plus (suc n) m ≡ plus m (suc n)
unfolding plus
s n m = ?
",
    );
    assert!(
        goals(&c, "s")[0].1.contains("suc (plus n m)"),
        "{:?}",
        goals(&c, "s")
    );
    assert!(crate::session::SHOWN_CALLS_AUDITED[0].load(Relaxed) >= before + 2);
}

/// A λ's variable has no type in the audit, so a path at an end may stand in the eliminator where the call has its value.
#[test]
fn the_audit_spares_a_path_at_an_end_on_either_side() {
    let c = check(
        "data B : Type 0 where
  t f : B
data Pr : Type 0 where
  mk : B → B → Pr
not : B → B
not b = b
abbrev at1 : (𝕀 → B) → B
at1 l = l 1
abbrev F : ℕ → B → B → Pr
F zero y x = let w : B = not y in elim w as (λ _. Pr) [ t ↦ mk x x | f ↦ mk y w ]
F (suc n) y x = F n y x
k : Path (Path B t t → Pr) (λ x. F (suc zero) (at1 λ i. x i) (at1 λ i. x i)) (λ x. mk t f)
k = ?h
",
    );
    assert!(decl(&c, "k").notes.is_empty(), "{:?}", decl(&c, "k").notes);
}

/// Beneath `(i : 𝕀) →` a call may use `i` as a dimension: the audit binds it as one.
#[test]
fn the_audit_binds_a_dimension_as_a_dimension() {
    let c = check(
        "s : (n m : ℕ) (p : n ≡ m) (i : 𝕀) → plus (p i) m ≡ m
unfolding plus
s n m p = ?
",
    );
    assert_eq!(refusal(decl(&c, "s")), "");
    assert!(decl(&c, "s").notes.is_empty(), "{:?}", decl(&c, "s").notes);
    // (the call is read: the normal form shows it, where `plus` has been unfolded and is stuck on `p i`)
    assert!(
        goals(&c, "s")[0].1.contains("plus (p i) m"),
        "{:?}",
        goals(&c, "s")
    );
}

/// Beneath `λ e.` the audit does not know that `e` is a path from `l`: it does not hold a call whose argument applies `e` at an end.
#[test]
fn the_audit_passes_by_a_path_whose_type_it_lacks() {
    let c = check(
        "abbrev along : {A : Type 0} (F : A → Type 0) {a b : A} → a ≡ b → F a → F b
along F p u = coe 0 1 (i. F (p i)) u

abbrev len : L ℕ → ℕ
len nil = zero
len (cons x xs) = suc (len xs)

abbrev size : {n : ℕ} → Vec ℕ n → ℕ
size vnil = zero
size (vcons x v) = suc (size v)

s : (Q : (A : Type 0) → (A → ℕ) → Type 0) (l : L ℕ) (v : Vec ℕ (len l)) → Q (l ≡ nil) (λ e. size (along (λ m. Vec ℕ (len m)) e v))
s Q l v = ?
",
    );
    assert_eq!(refusal(decl(&c, "s")), "");
    assert!(c.all_caught().is_empty(), "{:?}", c.all_caught());
}

/// And it has teeth: handed `plus m n` for the eliminator that is `plus n m`, it stops the declaration with an internal error.
#[test]
fn the_audit_refuses_a_wrong_call() {
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    let src = format!(
        "{PRE}s : (n m : ℕ) → plus (suc n) m ≡ plus m (suc n)
unfolding plus
s n m = ?
"
    );
    let c = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let wrong = Fault {
            declaration: "s".to_string(),
            at: FaultAt::AWrongCallShown,
        };
        check_with_fault(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
            wrong,
        )
    });
    let said = format!("{:?} {:?}", decl(&c, "s").errors, decl(&c, "s").notes);
    assert!(
        said.contains("would be shown as a call of `lib.App.plus`"),
        "{said}"
    );
}

/// It goes into a composition, a coercion and a pair: in each of these goals the calls stand inside such a form alone.
#[test]
fn the_audit_goes_into_a_composition_a_coercion_and_a_pair() {
    if !crate::session::SHOWN_CALLS_ARE_AUDITED {
        return;
    }
    for goal in [
        "(P : ℕ → Type 0) (n m : ℕ) (j : 𝕀) → P (hcom 0 1 (plus n m) [ j = 0 ↦ _. plus n m | j = 1 ↦ _. plus n m ])",
        "(F : 𝕀 → Type 0) (g : ℕ → F 0) (P : F 1 → Type 0) (n m : ℕ) → P (coe 0 1 (i. F i) (g (plus n m)))",
        "(P : ℕ × ℕ → Type 0) (n m : ℕ) → P (plus n m, zero)",
    ] {
        let src = format!("{PRE}s : {goal}\nunfolding plus\ns = ?\n");
        let c = antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let wrong = Fault {
                declaration: "s".to_string(),
                at: FaultAt::AWrongCallShown,
            };
            check_with_fault(
                &src,
                "lib.App",
                &mut MemoryModules(Default::default()),
                options,
                wrong,
            )
        });
        let said = format!("{:?} {:?}", decl(&c, "s").errors, decl(&c, "s").notes);
        assert!(
            said.contains("would be shown as a call of `lib.App.plus`"),
            "{goal}: {said}"
        );
    }
}

/// What stands under a face that holds a cofibration variable is passed by. Evaluated without the face, the partial element `g α *` meets no clause that
/// holds, and the audit would stop a declaration whose calls are all true.
#[test]
fn the_audit_passes_by_what_stands_under_a_cofibration_variable() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev g : (α : 𝔽) → [ α ] → ℕ
g α = [ α ↦ zero ]

s : (P : B → Type 0) (α : 𝔽) (n : ℕ) → P (hcom 0 1 (le (suc zero) n) [ α ↦ _. le (suc (g α)) n ])
s P α n = ?
"
    ));
    assert!(
        decl(&c, "s").errors.is_empty(),
        "{:?}",
        decl(&c, "s").errors
    );
}

/// The clause of a refusal on what its two sides compute to, without the clauses before it and the sentence after it.
fn computed_clause(words: &str) -> &str {
    let from = words
        .find("computed as far as they go, ")
        .expect("the clause");
    let rest = &words[from..];
    // (it ends at the first ": " outside backticks)
    let mut quoted = false;
    let end = rest.char_indices().find(|(i, c)| {
        quoted ^= *c == '`';
        !quoted && *c == ':' && rest[i + 1..].starts_with(' ')
    });
    &rest[..end.expect("the refusal's own sentence").0]
}

/// An operator by clauses, and a tree to ask a variable `e` about.
const OPERATOR: &str = "\
data 𝔹 : Type 0 where
  ff : 𝔹
  tt : 𝔹

data T : Type 0 where
  lf : ℕ → T
  nd : T → T → T

infixr 6 ◌&&◌
abbrev ◌&&◌ : 𝔹 → 𝔹 → 𝔹
ff && b = ff
tt && b = b

";

/// The clause on what the two sides of `t`'s refusal compute to, where `t` follows `before`. On the way: the refusal's plain reading is what it
/// reads where no call is shown at all.
fn the_clause_of(before: &str, t: &str) -> String {
    let src = format!("{PRE}{before}{t}");
    let (shown, plain) = antt_terms::with_large_stack(move |stack| {
        let options = || CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let none = Fault {
            declaration: String::new(),
            at: FaultAt::NoCallShown,
        };
        let modules = || MemoryModules(Default::default());
        (
            check_with(&src, "lib.App", &mut modules(), options()),
            check_with_fault(&src, "lib.App", &mut modules(), options(), none),
        )
    });
    let (e, as_it_was) = (&decl(&shown, "t").errors[0], &decl(&plain, "t").errors[0]);
    assert_eq!(e.plain_words(), as_it_was.words());
    computed_clause(&e.words()).to_string()
}

/// Shown as a call, a stuck operator has its first operand before it. So the texts `e (lf a) && e (lf b)` and `e (nd (lf a) (lf b))` agree up to
/// `e (`, past the place where the terms part. Read by their operators (`report::differ`) they differ only in the two whole sides of the `≡`, which
/// is also the one pair that the terms give. The halves show the call, also where one is too long, with no call shown, to go out as data.
#[test]
fn where_two_sides_first_differ_is_not_read_off_an_operators_first_operand() {
    for n in [30, 70] {
        let (a, b) = ("a".repeat(n), "b".repeat(n));
        assert_eq!(
            the_clause_of(
                OPERATOR,
                &format!(
                    "t : (e : T → 𝔹) ({a} {b} : ℕ) → e (nd (lf {a}) (lf {b})) ≡ e (lf {a}) && e (lf {b})\nt e {a} {b} = refl\n"
                )
            ),
            format!(
                "computed as far as they go, the two types differ only where one has `e (lf {a}) && e (lf {b})` (expected) and the other has `e (nd (lf {a}) (lf {b}))` (found)"
            )
        );
    }
}

/// The arguments of a shown call can come from the stuck eliminator's own arguments, which are printed as they were written. So `f Nat' n x`
/// and `f ℕ n y` first differ, as texts, at `Nat'` and `ℕ`, which are one type. The terms differ in `x` and `y` alone.
#[test]
fn where_two_sides_first_differ_is_not_read_off_an_argument_that_is_printed_as_written() {
    let (x, y) = ("x".repeat(56), "y".repeat(56));
    assert_eq!(
        the_clause_of(
            "data Id {A : Type 0} (x : A) : A → Type 0 where\n  rfl : Id x x\n\nabbrev Nat' : Type 0\nNat' = ℕ\n\nmod _ (A : Type 0) where\n  abbrev f : ℕ → A → A\n  f zero a = a\n  f (suc n) a = f n a\n\n",
            &format!("t : (n {x} {y} : ℕ) → Id (f Nat' n {x}) (f ℕ n {y})\nt n {x} {y} = rfl\n")
        ),
        format!(
            "computed as far as they go, the two indices differ only where one has `{x}` (the constructor's) and the other has `{y}` (the expected type's)"
        )
    );
}

/// Where the terms give no pair, here because it mentions `k`, which is bound above it, the clause is made of the shown texts, which are read by their
/// operators: the one body has `&&` and the other has none, so the two bodies are what differs (`report::differ`). By brackets
/// alone they first differ at `lf k`, inside the operator's first operand, and the clause would be the plain one, with a raw eliminator.
#[test]
fn where_the_terms_give_no_pair_the_shown_texts_are_read_by_their_operators() {
    let b = "b".repeat(60);
    let clause = the_clause_of(
        OPERATOR,
        &format!(
            "t : (P : (ℕ → 𝔹) → Type 0) (e : T → 𝔹) ({b} : ℕ) → P (λ k. e (nd (lf k) (lf {b}))) → P (λ k. e (lf k) && e (lf {b}))\nt P e {b} p = p\n"
        ),
    );
    assert_eq!(
        clause,
        format!(
            "computed as far as they go, the two types differ only where one has `e (lf k) && e (lf {b})` (expected) and the other has `e (nd (lf k) (lf {b}))` (found), both beneath the binder `k`"
        )
    );
}

/// Where the terms look unlike in several ways there is no one pair, and the first of them is not told: it might be a harmless one.
/// Here the sides differ in two arguments after a nest of stuck calls, which is longer than a text may be with no call
/// shown and short with calls shown. So the plain texts are alike as far as they are read. The shown ones first differ at `e (lf a) && e (lf b)` and
/// `e (nd (lf a) (lf b))`, but "first differ" is taken from them only if the plain texts first differ too. So the clause is the plain one.
#[test]
fn the_first_of_several_pairs_is_not_told() {
    let nest = (0..70).fold("n".to_string(), |nest, _| format!("(plus {nest} zero)"));
    assert_eq!(
        the_clause_of(
            OPERATOR,
            &format!(
                "t : (P : ℕ → 𝔹 → ℕ → Type 0) (e : T → 𝔹) (n a b y z : ℕ) → P {nest} (e (nd (lf a) (lf b))) y → P {nest} (e (lf a) && e (lf b)) z\nunfolding plus\nt P e n a b y z p = p\n"
            )
        ),
        "computed as far as they go, the first 4096 bytes of the two types are identical"
    );
}

/// For the tests below: a function that matches on two arguments.
const TWO_ARGUMENTS: &str = "data B : Type 0 where
  yes : B
  no : B

data T : B → Type 0 where
  tt : T yes

abbrev le : ℕ → ℕ → B
le zero m = yes
le (suc n) zero = no
le (suc n) (suc m) = le n m

";

/// `le (suc n) m` fires on its first argument and then waits on `m`. What is left is an eliminator from inside `le`, which is no function's own. The
/// call is the same value, and it stands written in the type: it is shown, and what it is stuck on is said.
#[test]
fn a_call_that_has_fired_on_one_argument_and_waits_on_another_stays_the_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}g : (n m : ℕ) → T (le (suc n) m)
g n m = ?

r : (n m : ℕ) → T (le (suc n) m)
r n m = tt

-- a definition that only stands for the call is opened, and the call stays
abbrev under : ℕ → ℕ → B
under m n = le (suc n) m

w : (n m : ℕ) → T (under m n)
w n m = ?

-- under a function by cases that waits on the call
abbrev Is : B → Type 0
Is yes = ℕ
Is no = L ℕ

i : (n m : ℕ) → Is (le (suc n) m)
i n m = ?

-- the constructor that has been matched is shown, whatever was written for it
abbrev same : ℕ → ℕ
same n = n

a : (n m : ℕ) → T (le (same (suc n)) m)
a n m = ?
"
    ));
    assert_eq!(
        goals(&c, "g"),
        [(
            "T (le (suc n) m)".to_string(),
            "the normal form reads as the type does: `le (suc n) m` is stuck on `m`".to_string()
        )]
    );
    let said = refusal(decl(&c, "r"));
    assert!(!said.contains("elim "), "{said}");
    assert_eq!(
        goals(&c, "w"),
        [("T (under m n)".to_string(), "T (le (suc n) m)".to_string())]
    );
    assert_eq!(
        goals(&c, "i")[0].1,
        "the normal form reads as the type does: `le (suc n) m` is stuck on `m`"
    );
    assert_eq!(goals(&c, "a")[0].1, "T (le (suc n) m)");
}

/// What such a call is stuck on is read off the stuck value. It is not said that the function matches on it: what waits may have come in with an
/// argument, or be what a fired clause has left.
#[test]
fn what_a_written_call_is_stuck_on_is_read_off_the_stuck_value() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev le3 : ℕ → ℕ → ℕ → B
le3 zero a b = yes
le3 (suc n) a zero = no
le3 (suc n) a (suc b) = le3 n a b

g : (n : ℕ) (p : ℕ × ℕ) → T (le3 (suc n) p.0 p.1)
g n p = ?

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc k) = k

-- `le3` waits on `pred m`, which waits on `m`
h : (n m : ℕ) → T (le3 (suc n) m (pred m))
h n m = ?

-- the match that waits is the argument's
abbrev hand : ℕ → (ℕ → B) → ℕ → B
hand zero f m = yes
hand (suc n) f m = f m

j : (n m : ℕ) → T (hand (suc n) (λ x. elim x [ zero ↦ yes | suc k ↦ no ]) m)
j n m = ?

-- a clause has fired, and the call that it left is shown
k : (n m : ℕ) → T (le (suc (suc n)) (suc m))
k n m = ?
"
    ));
    assert_eq!(
        goals(&c, "g")[0].1,
        "the normal form reads as the type does: `le3 (suc n) p.0 p.1` is stuck on `p.1`"
    );
    assert_eq!(
        goals(&c, "h")[0].1,
        "the normal form reads as the type does: `pred m` is stuck on `m`"
    );
    assert!(
        !goals(&c, "j")[0].1.contains("matches on"),
        "{:?}",
        goals(&c, "j")
    );
    assert_eq!(goals(&c, "k")[0].1, "T (le (suc n) m)");
}

/// Such a call stays under a dimension and in a face too: the ends of a path.
#[test]
fn a_written_call_stays_in_the_ends_of_a_path() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}g : (n m : ℕ) → le (suc n) m ≡ le (suc n) m
g n m = ?
"
    ));
    assert_eq!(goals(&c, "g")[0].1, "Path B (le (suc n) m) (le (suc n) m)");
}

/// A nest of such calls, each in an argument that the one around it does not match on, is read once at each level: sixteen deep it is still
/// within the display's steps.
#[test]
fn a_nest_of_written_calls_is_read_once_at_each_level() {
    let nest = (0..16).fold("yes".to_string(), |d, _| format!("(pick (suc n) i {d})"));
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev pick : ℕ → ℕ → B → B
pick zero i d = d
pick (suc n) zero d = d
pick (suc n) (suc i) d = pick n i d

g : (n i : ℕ) → T {nest}
g n i = ?
"
    ));
    assert_eq!(
        goals(&c, "g")[0].1,
        "the normal form reads as the type does: `pick (suc n) i yes` is stuck on `i`"
    );
}

/// A call that has fired on one argument and waits on another stays the call over a `mutual` block of data types too, whose eliminators the surface
/// cannot write.
#[test]
fn so_does_one_that_waits_on_a_value_of_a_mutual_block_of_data_types() {
    let c = check(
        "data B : Type 0 where
  yes : B
  no : B

data T : B → Type 0 where
  tt : T yes

mutual
  data Val : Type 0 where
    unit : Val
    many : Vals → Val

  data Vals : Type 0 where
    none : Vals
    more : Val → Vals → Vals

abbrev fits : ℕ → Val → B
fits zero unit = yes
fits zero (many vs) = no
fits (suc n) unit = no
fits (suc n) (many vs) = yes

g : (v : Val) → T (fits zero v)
g v = ?

r : (v : Val) → T (fits zero v)
r v = tt
",
    );
    assert_eq!(
        goals(&c, "g"),
        [(
            "T (fits 0 v)".to_string(),
            "the normal form reads as the type does: `fits 0 v` is stuck on `v`".to_string()
        )]
    );
    let said = refusal(decl(&c, "r"));
    assert!(said.contains("`fits 0 v`"), "{said}");
    assert!(!said.contains("elim "), "{said}");
}

/// A function of a `mod _` block that never uses one of the block's parameters: nothing in its eliminator tells what the call had there. The call as it
/// stands written has it.
#[test]
fn a_written_call_keeps_an_argument_that_the_function_never_uses() {
    let c = check(
        "mod _ (A : Type 0) (a : A) where
  abbrev twice : ℕ → ℕ
  twice zero = zero
  twice (suc n) = suc (suc (twice n))

g : (P : ℕ → Type 0) (n : ℕ) → P (twice ℕ zero n)
g P n = ?
",
    );
    assert_eq!(
        goals(&c, "g"),
        [(
            "P (twice ℕ 0 n)".to_string(),
            "the normal form reads as the type does: `twice ℕ 0 n` is stuck on `n`".to_string()
        )]
    );
}

/// The one pair in which a refusal's two sides differ is told with such a call too.
#[test]
fn a_half_of_the_one_unlike_pair_is_shown_as_the_written_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}data Cell : B → Type 0 where
  cell : (b : B) → Cell b

idc : (b : B) → Cell b → Cell b
idc b c = c

data Box : Type 0 where
  box : (b : B) → Cell b → Box

data Holds : Box → Type 0 where
  holds : (x : Box) → Holds x

lem : (n m : ℕ) → Holds (box _ (idc _ (idc _ (idc _ (cell (le (suc n) m))))))
lem n m = holds _

r : (n m : ℕ) (b : B) → Holds (box _ (idc _ (idc _ (idc _ (cell b)))))
r n m b = lem n m
"
    ));
    let said = refusal(decl(&c, "r"));
    // (the two texts are long enough for the clause to say where they differ, and not to quote them whole)
    assert!(
        said.contains("differ only where one has `b` (expected) and the other has `le (suc n) m` (found), in 5 places"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
}

/// Two sides that differ in two places have no one pair, and where their shown texts first differ is not believed if the plain texts do not first differ
/// there. The clause made of the plain texts would write every eliminator out. The two shown texts are quoted instead.
#[test]
fn two_sides_with_no_one_pair_are_quoted_as_they_are_shown() {
    let c = check(
        "abbrev get : {A : Type 0} → L A → ℕ → A → A
get nil i d = d
get (cons x xs) zero d = x
get (cons x xs) (suc i) d = get xs i d

abbrev map : {A C : Type 0} → (A → C) → L A → L C
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

entry : ℕ × ℕ → ℕ × ℕ
entry e = (dbl e.0, e.1)

abbrev spot : L (ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ
spot E i = ((get E i (zero, zero)).0, (get E i (zero, zero)).1, zero)

abbrev erase : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
erase s = (dbl s.0, s.1, s.2)

r : (P : ℕ × ℕ × ℕ → Type 0) (E : L (ℕ × ℕ)) (i : ℕ) → P (spot (map entry E) i) → P (erase (spot E i))
r P E i p = p

-- the same with longer names
long : (P : ℕ × ℕ × ℕ → Type 0) (the-frame-of-the-function-that-is-being-run : L (ℕ × ℕ)) (the-index-of-the-local-in-that-frame : ℕ)
  → P (spot (map entry the-frame-of-the-function-that-is-being-run) the-index-of-the-local-in-that-frame)
  → P (erase (spot the-frame-of-the-function-that-is-being-run the-index-of-the-local-in-that-frame))
long P the-frame-of-the-function-that-is-being-run the-index-of-the-local-in-that-frame p = p
",
    );
    let said = refusal(decl(&c, "r"));
    assert!(
        said.contains("computed as far as they go, the two types are `P (dbl (get E i (0, 0)).0, (get E i (0, 0)).1, 0)` (expected) and `P ((get (map entry E) i (0, 0)).0, (get (map entry E) i (0, 0)).1, 0)` (found)"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
    // (longer sides are told from where both readings first differ, and lose their middles)
    let said = refusal(decl(&c, "long"));
    assert!(
        said.contains("computed as far as they go, the two types differ only where one has `dbl (get the-frame-of-the-function-that-is-being-run ")
            && said.contains(" bytes]…"),
        "{said}"
    );
    assert!(!said.contains("elim "), "{said}");
}

/// An argument of a shown call that is not stuck itself is shown as it was written, so one value can read in two ways. Where the two shown texts first
/// differ is therefore not told of sides that show such a call: here it would be `same` against `1`, which are equal.
#[test]
fn where_two_sides_first_differ_is_not_read_off_the_arguments_of_a_written_call() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev same : ℕ → ℕ
same n = n

abbrev lek : ℕ → ℕ → ℕ → B
lek k zero m = yes
lek k (suc n) zero = no
lek k (suc n) (suc m) = lek k n m

abbrev one-way : ℕ → ℕ → B
one-way a b = lek (same (suc zero)) (suc a) b

abbrev another-way : ℕ → ℕ → B
another-way a b = lek (suc zero) (suc a) b

r : (P : B → ℕ → Type 0) (a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third : ℕ)
  → P (one-way a-long-name-for-the-first a-long-name-for-the-second) a-long-name-for-the-second
  → P (another-way a-long-name-for-the-first a-long-name-for-the-third) a-long-name-for-the-third
r P a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third p = p
"
    ));
    let said = refusal(decl(&c, "r"));
    let computed = said
        .split("computed as far as they go")
        .nth(1)
        .expect("the clause");
    let clause = computed.split(": expected type").next().expect("its end");
    assert!(
        clause.contains("`a-long-name-for-the-third` (expected) and the other has `a-long-name-for-the-second` (found)"),
        "{said}"
    );
}

/// A half of the one unlike pair stands in two places, one of them beneath a λ of the side. What the call has come to no longer mentions the λ's variable,
/// but the call as written does: it is not shown for the half, which would name a variable that nothing binds.
#[test]
fn a_half_is_not_shown_as_a_written_call_that_names_a_binder_of_the_side() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}abbrev fz : ℕ → ℕ → B
fz zero m = yes
fz (suc n) zero = no
fz (suc n) (suc m) = yes

r : (Q : (ℕ → B) → B → Type 0) (a-long-name-for-the-first a-long-name-for-the-second : ℕ) (a-long-name-for-the-third : B)
  → Q (λ z. fz (suc z) a-long-name-for-the-second) (fz (suc a-long-name-for-the-first) a-long-name-for-the-second)
  → Q (λ z. a-long-name-for-the-third) a-long-name-for-the-third
r Q a-long-name-for-the-first a-long-name-for-the-second a-long-name-for-the-third p = p
"
    ));
    let said = refusal(decl(&c, "r"));
    assert!(said.contains("in 2 places"), "{said}");
    assert!(!said.contains("fz (suc x"), "{said}");
}

/// The functions of a `mutual` block have definitions for their cases that are closed over what each case needs. So a parameter of the `mod _` block that
/// they never use stands in no closure, and nothing in the eliminator tells it. Where nothing can be chosen for it, a `_` would be decided by nothing. So the
/// eliminator is shown, which is read back.
#[test]
fn where_nothing_stands_for_an_argument_the_eliminator_is_shown() {
    let c = check(
        "mod _ {A : Type 0} (a : A) where
  mutual
    one : L ℕ → ℕ
    one nil = zero
    one (cons x xs) = suc (two xs)
    two : L ℕ → ℕ
    two nil = zero
    two (cons x xs) = one xs

i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs))
unfolding one
i P x xs = ?

back : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs)) → P (one zero (cons x xs))
unfolding one
back P x xs p = let h : P (suc (elim xs as (λ x'. ℕ × ℕ) [ nil ↦ (0, 0) | cons x' (xs' → hxs) ↦ (suc hxs.1, hxs.0) ]).1) = p in h
",
    );
    assert_eq!(goals(&c, "i")[0].1, format!("P (suc {}.1)", both("x'")));
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// An instance argument is left to the look-up.
#[test]
fn an_instance_argument_that_nothing_tells_keeps_the_call() {
    let c = check(&format!(
        "record K : Type 0 where
  n : ℕ

instance kk : K
kk = record {{ n = zero }}

{}i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one (cons x xs))
unfolding one
i P x xs = ?
",
        one_and_two("⦃k : K⦄", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two xs))");
}

/// The eliminator of `one` and `two` at `xs`, as it is shown with `x` for its binders.
fn both(x: &str) -> String {
    format!(
        "(elim xs as (λ {x}. ℕ × ℕ) [ nil ↦ (0, 0) | cons {x} (xs' → hxs) ↦ (suc hxs.1, hxs.0) ])"
    )
}

/// Two functions of a `mutual` block, under the block's header `block`. Neither uses a parameter of the block, but for what `at_nil` names.
fn one_and_two(block: &str, at_nil: &str) -> String {
    format!(
        "mod _ {block} where
  mutual
    one : L ℕ → ℕ
    one nil = {at_nil}
    one (cons x xs) = suc (two xs)
    two : L ℕ → ℕ
    two nil = {at_nil}
    two (cons x xs) = one xs

"
    )
}

/// An argument that nothing tells is one that the function never uses, so anything of its type gives the same value. Where no type mentions it either, a `_`
/// there is decided by nothing, and the goal cannot be pasted. So it is written as the outermost variable of the goal's context that has its declared type:
/// in the normal form, and in what a type as stated computes to. What is shown so is admitted.
#[test]
fn an_argument_that_nothing_tells_is_a_variable_of_the_context_that_has_its_type() {
    let c = check(&format!(
        "{}i : (P : ℕ → Type 0) (x y : ℕ) (xs : L ℕ) → P (one zero (cons y xs))
unfolding one
i P x y xs = ?

stated : (x : ℕ) (xs : L ℕ) → one zero (cons x xs) ≡ suc zero
unfolding one
stated x xs = ap suc ?

back : (P : ℕ → Type 0) (x y : ℕ) (xs : L ℕ) → P (suc (two x xs)) → P (one zero (cons y xs))
unfolding one
back P x y xs p = p
",
        one_and_two("(k : ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two x xs))");
    assert_eq!(goals(&c, "stated")[0].0, "two x xs ≡ 0");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// So too in what the two sides of a refusal compute to, among the variables that the sides name as they are quoted: `y` has the type too and stands further out, but
/// neither side names it. Where they name none of the type, the eliminator is shown.
#[test]
fn in_a_refusal_it_is_a_variable_that_the_quoted_sides_name() {
    let c = check(&format!(
        "data K : Type 0 where
  k0 : ℕ → K

data V : ℕ → Type 0 where
  v : (n : ℕ) → V n

{}named : (y u : K) (x : ℕ) (xs : L ℕ) → V (one u (cons x xs))
unfolding one
named y u x xs = v (one u xs)

none : (y : K) (x : ℕ) (xs : L ℕ) → V (one (k0 x) (cons x xs))
unfolding one
none y x xs = v (one (k0 x) xs)
",
        one_and_two("(k : K)", "zero")
    ));
    // (`k0` has a field, so nothing closed stands in)
    let raw = both("x'");
    for (name, one, two) in [
        ("named", "one u xs".to_string(), "(two u xs)".to_string()),
        ("none", format!("{raw}.0"), format!("{raw}.1")),
    ] {
        let said = decl(&c, name).errors[0].message.to_string();
        let computed = format!("`{one}` (the constructor's) and `suc {two}`");
        assert!(said.contains(&computed), "{said}");
    }
}

/// The argument that a function never uses can be a variable that the shown type itself binds, and uses nowhere else. Its binder then has a name.
#[test]
fn a_binder_that_only_a_shown_call_mentions_has_a_name() {
    let c = check(
        "abbrev All : ℕ → L ℕ → Type 0
All k nil = ℕ
All k (cons x xs) = ℕ × All k xs

abbrev G : L ℕ → Type 0
G xs = (k : ℕ) → All k (cons zero xs)

abbrev G2 : L ℕ → Type 0
G2 xs = (k : ℕ) × All k (cons zero xs)

g : (xs : L ℕ) → G xs
g xs = ?

g2 : (xs : L ℕ) → G2 xs
g2 xs = ?
",
    );
    assert_eq!(goals(&c, "g")[0].1, "(k : ℕ) → ℕ × All k xs");
    assert_eq!(goals(&c, "g2")[0].1, "(x : ℕ) × (ℕ × All x xs)");
}

/// Where no variable has the type `A → A` of such an argument, the identity stands for it.
#[test]
fn an_argument_that_nothing_tells_is_the_identity_where_no_variable_fits() {
    let c = check(&format!(
        "{}i : (P : ℕ → Type 0) (y : ℕ) (xs : L ℕ) → P (one suc (cons y xs))
unfolding one
i P y xs = ?

back : (P : ℕ → Type 0) (y : ℕ) (xs : L ℕ) → P (suc (two (λ x. x) xs)) → P (one suc (cons y xs))
unfolding one
back P y xs p = p
",
        one_and_two("(k : ℕ → ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two (λ x. x) xs))");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// Where no variable fits, a field of a variable stands there, its type read at the record's parameters and earlier fields; failing that, a constructor with no field.
#[test]
fn an_argument_that_nothing_tells_is_a_field_or_a_constructor_where_no_variable_fits() {
    for (block, given, shown) in [
        ("(m : ℕ) (w : W m)", "n (mk n)", "n s.at_n"),
        ("(m : ℕ) (w : W (suc m))", "n (mk (suc n))", ""),
        ("(f : (n : ℕ) → W n → W n)", "(λ n x. x)", ""),
        ("(k : K)", "k1", "k0"),
        ("(k : L K)", "(cons k1 nil)", "nil"),
    ] {
        let shown = match shown {
            "" => format!("{}.1", both("x")),
            chosen => format!("(two {chosen} xs)"),
        };
        let c = check(&format!(
            "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

data K : Type 0 where
  k0 k1 : K

record S (a : ℕ) : Type 0 where
  b : ℕ
  at_b : W b
  at_n : W a
  implicit : {{n : ℕ}} → W n → W n

{}i : (P : ℕ → Type 0) (n : ℕ) (s : S n) (xs : L ℕ) → P (one {given} (cons n xs))
unfolding one
i P n s xs = ?

back : (P : ℕ → Type 0) (n : ℕ) (s : S n) (xs : L ℕ) → P (one {given} (cons n xs))
unfolding one
back P n s xs = let h : P (suc {shown}) = ? in h
",
            one_and_two(block, "zero")
        ));
        assert_eq!(goals(&c, "i")[0].1, format!("P (suc {shown})"));
        let back = decl(&c, "back");
        assert!(back.errors.is_empty(), "{shown}");
    }
}

/// A closed term needs no variable.
#[test]
fn a_closed_term_stands_for_an_argument_where_the_goal_has_no_variable() {
    for (block, given, shown) in [
        ("(k : ℕ)", "(suc zero)", "0"),
        ("(k : ℕ → ℕ)", "suc", "(λ x. x)"),
    ] {
        let c = check(&format!(
            "data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n

xs : L ℕ
xs = nil

{}i : Q (one {given} (cons zero xs))
unfolding one
i = ?h
",
            one_and_two(block, "zero")
        ));
        assert_eq!(goals(&c, "i")[0].1, format!("Q (suc (two {shown} xs))"));
    }
}

/// A field that is private to another module is not taken.
#[test]
fn what_is_private_to_another_module_does_not_stand_for_an_argument() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n\n\
        pub data W : Type 0 where\n  mk : ℕ → W\n\npub record S : Type 0 where\n  hid : W\n  pub n : ℕ\n";
    let text = format!(
        "from Low use ℕ, zero, suc, L, nil, cons, W, mk, S

{}i : (P : ℕ → Type 0) (s : S) (xs : L ℕ) → P (one (mk zero) (cons zero xs))
unfolding one
i P s xs = ?
",
        one_and_two("(w : W)", "zero")
    );
    let c = super::modules::run_as(&[("Low", low)], "Top", &text);
    assert_eq!(goals(&c, "i")[0].1, format!("P (suc {}.1)", both("x")));
}

/// Where the type of one such argument mentions another, the two are chosen together: `v : W m` brings `m`, though `n` stands further out.
#[test]
fn two_arguments_that_nothing_tells_are_chosen_together() {
    let c = check(&format!(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

{}i : (P : ℕ → Type 0) (n m : ℕ) (v : W m) (x : ℕ) (xs : L ℕ) → P (one m v (cons x xs))
unfolding one
i P n m v x xs = ?

none : (P : ℕ → Type 0) (n : ℕ) (x : ℕ) (xs : L ℕ) → P (one zero (mk zero) (cons x xs))
unfolding one
none P n x xs = ?
",
        one_and_two("(a : ℕ) (w : W a)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two m v xs))");
    // (no variable is a `W` of anything)
    assert_eq!(goals(&c, "none")[0].1, format!("P (suc {}.1)", both("x'")));
}

/// An argument that nothing tells, but that the type of a told argument mentions, stays a blank: that type decides it when the text is read, and any other choice
/// would be ill typed. Here `a : ℕ` stands further out than `b`, and `p` is at `b`. (In the type as stated, which is printed from a term: in a normal form the
/// eliminator's closure tells `b`.)
#[test]
fn an_argument_that_the_type_of_a_told_argument_mentions_stays_a_blank() {
    let c = check(
        "mod _ (n : ℕ) (p : ℕ × Vec ℕ n) where
  cnt : L ℕ → ℕ
  cnt nil = p.0
  cnt (cons x xs) = suc (cnt xs)

stated : (a b : ℕ) (p : ℕ × Vec ℕ b) (x : ℕ) (xs : L ℕ) → cnt b p (cons x xs) ≡ suc zero
unfolding cnt
stated a b p x xs = ap suc ?

back : (a b : ℕ) (p : ℕ × Vec ℕ b) (x : ℕ) (xs : L ℕ) → cnt _ p xs ≡ zero → cnt b p (cons x xs) ≡ suc zero
unfolding cnt
back a b p x xs q = ap suc q
",
    );
    let stated = &goals(&c, "stated")[0].0;
    assert!(stated.contains("cnt _ p xs"), "{stated}");
    assert_eq!(decl(&c, "back").status, Status::Admitted);
}

/// A told argument can mention a variable that the goal itself binds, above the call: `f (λ x'. z) … xs` under `λ z`. No variable of the context has a type that
/// mentions `z`, so none is chosen for `b : W (F zero)`, which is `W z` there: `v : W zero` would be ill typed.
#[test]
fn a_told_argument_that_mentions_a_binder_of_the_goal_fits_no_type_of_the_context() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

mod _ (F : ℕ → ℕ) (b : W (F zero)) where
  f : L ℕ → ℕ
  f nil = zero
  f (cons x xs) = suc (plus (F x) (f xs))

abbrev comp : (ℕ → ℕ) → ℕ → ℕ
comp g = λ z. suc (g z)

stated : (v : W zero) (xs : L ℕ) → ◌≡◌ {A = ℕ → ℕ} (λ z. f (λ _. z) (mk z) (cons zero xs)) (λ z. suc zero)
unfolding f
stated v xs = ap comp ?
",
    );
    let stated = &goals(&c, "stated")[0].0;
    assert!(stated.contains("elim xs as"), "{stated}");
    assert!(!stated.contains(" v xs"), "{stated}");
}

/// A value that a goal's context keeps stands over the variables before its own line alone. Nothing is chosen in it, however many binders of its own it has: `w`, which comes
/// later, is not in scope there.
#[test]
fn nothing_is_chosen_in_a_value_that_the_context_keeps() {
    let c = check(
        "data K : Type 0 where
  kk : K

abbrev len : (A : Type 0) → K → L A → ℕ
len = λ (A : Type 0) (unused : K) (xs : L A). elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → h) ↦ suc h ]

t : (xs : L ℕ) → K → len ℕ kk (cons zero xs) ≡ suc (len ℕ kk xs)
t xs = let e : len ℕ kk (cons zero xs) ≡ suc (len ℕ kk xs) = refl in let h : ℕ → ℕ → ℕ = λ a b. elim xs as (λ _. ℕ) [ nil ↦ zero | cons x (ys → g) ↦ suc g ] in λ w. ?
",
    );
    let context = &decl(&c, "t").goals[0].context;
    let h = context
        .iter()
        .find(|e| e.name == "h")
        .expect("a line for h");
    let value = &h.value.as_ref().expect("a value").glued;
    assert_eq!(value, "λ a b. len ℕ _ xs");
}

/// Inside a block the bare name of a function of the block means the call at the block's own variables. So those stand for its first arguments when a later one is
/// chosen: `two` means `two a` here, and `u : W a` fits where `v : W m`, which stands further out, does not.
#[test]
fn what_the_bare_name_stands_for_is_held_against_the_type_of_a_later_argument() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

mod _ (a : ℕ) where
  mod _ (w : W a) where
    mutual
      one : L ℕ → ℕ
      one nil = zero
      one (cons x xs) = suc (two xs)
      two : L ℕ → ℕ
      two nil = zero
      two (cons x xs) = one xs

  i : (P : ℕ → Type 0) (m : ℕ) (v : W m) (u : W a) (x : ℕ) (xs : L ℕ) → P (one u (cons x xs))
  unfolding one
  i P m v u x xs = ?
",
    );
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two u xs))");
}

/// A case of an `elim` cannot name the variable that the `elim` matches, so that one is not chosen: in the case for `suc m` it is `m`, and in the case for `zero` a
/// constructor.
#[test]
fn what_an_enclosing_elim_matches_is_not_chosen() {
    let c = check(&format!(
        "{}j : (P : ℕ → Type 0) (n : ℕ) (xs : L ℕ) → P (one zero (cons zero xs))
unfolding one
j P n xs = elim n [ zero ↦ ? | suc m ↦ ? ]
",
        one_and_two("(k : ℕ)", "zero")
    ));
    let shown: Vec<String> = goals(&c, "j").into_iter().map(|g| g.1).collect();
    assert_eq!(shown, ["P (suc (two 0 xs))", "P (suc (two m xs))"]);
}

/// A function's declared type can end in a name for a function type, so that a call has more arguments than the type has arrows. What stands before the name is chosen
/// all the same. (Met in Rattle's logic: `name : List Val → ℕ → W 𝓤 Val`.)
#[test]
fn a_declared_type_that_ends_in_a_name_for_a_function_type_is_read_as_far_as_it_goes() {
    let c = check(
        "abbrev T2 : Type 0
T2 = ℕ → ℕ

mod _ (k : ℕ) where
  mutual
    one : L ℕ → T2
    one nil = λ m. m
    one (cons x xs) = λ m. suc (two xs m)
    two : L ℕ → T2
    two nil = λ m. m
    two (cons x xs) = λ m. one xs m

i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one zero (cons x xs) x)
unfolding one
i P x xs = ?
",
    );
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two x xs x))");
}

/// Nothing is chosen for an argument whose own type mentions an argument that a told type decides: `q : W n`, with `n` decided by the type of `p`. `v : W a` would be ill typed.
#[test]
fn nothing_is_chosen_where_the_type_mentions_a_blank_that_a_type_decides() {
    let c = check(
        "data W : ℕ → Type 0 where
  mk : (n : ℕ) → W n

mod _ (n : ℕ) (p : ℕ × Vec ℕ n) (q : W n) where
  cnt : L ℕ → ℕ
  cnt nil = p.0
  cnt (cons x xs) = suc (cnt xs)

stated : (a b : ℕ) (p : ℕ × Vec ℕ b) (v : W a) (u : W b) (x : ℕ) (xs : L ℕ) → cnt b p u (cons x xs) ≡ suc zero
unfolding cnt
stated a b p v u x xs = ap suc ?
",
    );
    let stated = &goals(&c, "stated")[0].0;
    assert!(stated.contains("elim xs as"), "{stated}");
}

/// Where an argument's type is itself an argument that nothing tells, `(A : Type 0) (a : A)`, the two are chosen only if a variable's own type is a variable that can be
/// named: `t : T` brings `T`. A type that is no variable, such as `ℕ`, is not taken: its own type is not known here.
#[test]
fn a_type_that_nothing_tells_is_chosen_only_as_a_variable() {
    let c = check(&format!(
        "{}i : (P : ℕ → Type 0) (T : Type 0) (t : T) (x : ℕ) (xs : L ℕ) → P (one T t (cons x xs))
unfolding one
i P T t x xs = ?

none : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one ℕ x (cons x xs))
unfolding one
none P x xs = ?
",
        one_and_two("(A : Type 0) (a : A)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two T t xs))");
    assert_eq!(goals(&c, "none")[0].1, format!("P (suc {}.1)", both("x'")));
}

/// A fired clause can leave its recursive call beneath a λ, as an argument of another call: `part x (λ d. walk xs K)`. In the computed form such a λ is read back as it was
/// written, and the stuck eliminator in it is told by its closure all the same, as in the normal form: `E`, which the call had, and not `x`, the outermost variable
/// whose type is written as the argument's is (`E`'s is `Fr`, a name for `ℕ`).
#[test]
fn beneath_a_lambda_of_the_computed_form_the_closure_tells_the_call() {
    let c = check(
        "abbrev Fr : Type 0
Fr = ℕ

part : ℕ → (ℕ → ℕ) → ℕ
part n f = f n

mod _ (k : ℕ) where
  walk : L ℕ → (ℕ → ℕ) → ℕ
  walk nil K = K zero
  walk (cons x xs) K = part x (λ d. walk xs K)

g : (P : ℕ → Type 0) (E : Fr) (x : ℕ) (xs : L ℕ) (K : ℕ → ℕ) → P (walk E (cons x xs) K)
unfolding walk
g P E x xs K = ?
",
    );
    let shown = "P (part x (λ d. walk E xs K))";
    assert_eq!(decl(&c, "g").goals[0].computed.as_deref(), Some(shown));
    assert_eq!(goals(&c, "g")[0].1, shown);
}

/// A variable is chosen by its type as a term. One that the text at the hole cannot name is not chosen, nor one of another type.
#[test]
fn no_variable_is_chosen_that_cannot_be_named_or_whose_type_is_not_the_arguments() {
    let c = check(&format!(
        "{}hidden : (P : ℕ → Type 0) → ℕ → (xs : L ℕ) → P (one zero (cons zero xs))
unfolding one
hidden P _ xs = ?

other : (P : ℕ → Type 0) (b : L ℕ) (xs : L ℕ) → P (one zero (cons zero xs))
unfolding one
other P b xs = ?
",
        one_and_two("(k : ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "hidden")[0].1, "P (suc (two 0 xs))");
    assert_eq!(goals(&c, "other")[0].1, "P (suc (two 0 xs))");
}

/// Inside the block the bare name means the call at the block's own variables, whatever else of that type is in scope.
#[test]
fn inside_the_block_the_bare_name_stays() {
    let c = check(&format!(
        "{}  i : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (one (cons x xs))
  unfolding one
  i P x xs = ?
",
        one_and_two("(k : ℕ)", "zero")
    ));
    assert_eq!(goals(&c, "i")[0].1, "P (suc (two xs))");
}

/// Two long sides with no one pair are quoted without their middles. Where they differ in the middles alone, what is quoted of the two reads alike and
/// would tell nothing: the plain clause is said.
#[test]
fn two_long_sides_that_differ_in_their_middles_alone_are_not_quoted() {
    let pad = "a-variable-with-a-name-so-long-that-it-alone-fills-what-is-kept-of-the-head-and-of-the-tail-of-a-quoted-side";
    let c = check(&format!(
        "{TWO_ARGUMENTS}r : (P : B → B → B → B → Type 0) ({pad} : B) (a b c : ℕ)
  → P {pad} (le (suc a) b) (le (suc a) c) {pad}
  → P {pad} (le (suc b) a) (le (suc c) a) {pad}
r P {pad} a b c p = p
"
    ));
    let said = refusal(decl(&c, "r"));
    assert!(
        said.contains("computed as far as they go, the two types "),
        "{said}"
    );
    assert!(
        !said.contains("computed as far as they go, the two types are `"),
        "{said}"
    );
}

/// What the closure holds is what the function was called with: a parameter that it never uses, an operation that was given as a λ, a family. A match
/// on terms could only guess at those: `F e` against `L ℕ` gives `ln L ℕ xs`, which unfolds to the eliminator and is ill typed.
#[test]
fn the_arguments_of_the_call_that_a_fired_clause_leaves_are_those_that_the_function_was_called_with()
 {
    let c = check(
        "mod _ (A : Type 0) (a : A) where
  abbrev len : L A → ℕ
  len nil = zero
  len (cons x xs) = suc (len xs)

  inside : (P : ℕ → Type 0) (x : A) (xs : L A) → P (len (cons x xs))
  inside P x xs = ?

outside : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (len ℕ zero (cons x xs))
outside P x xs = ?

mod _ {M : Type 0} (op : M → M → M) (e : M) where
  abbrev pw : ℕ → M → M
  pw zero a = e
  pw (suc n) a = op (pw n a) a

g : (P : ℕ → Type 0) (n a : ℕ) → P (pw plus zero (suc n) a)
g P n a = ?

-- an operation that is a field of a variable
v : (M : Type 0) (s : (M → M → M) × M) (P : M → Type 0) (n : ℕ) (a : M) → P (pw s.0 s.1 (suc n) a)
v M s P n a = ?

mod _ (F : ℕ → Type 0) (e : ℕ) where
  abbrev ln : L (F e) → ℕ
  ln nil = zero
  ln (cons x xs) = suc (ln xs)

f : (P : ℕ → Type 0) (x : L ℕ) (xs : L (L ℕ)) → P (ln (λ k. L ℕ) zero (cons x xs))
f P x xs = ?

push : ℕ → L ℕ → L ℕ
push n l = cons n l

mod _ {M : Type 0} (op : M → M → M) (e : M) where
  abbrev last : ℕ → M → M
  last zero a = op e a
  last (suc n) a = last n a

o : (P : L ℕ → Type 0) (n : ℕ) (a : L ℕ) → P (last (λ x y. push zero y) nil (suc (suc n)) a)
o P n a = ?

-- through the course-of-values memo
mod _ (b : ℕ) where
  abbrev half : ℕ → ℕ
  half zero = zero
  half (suc zero) = zero
  half (suc (suc n)) = suc (half n)

h : (P : ℕ → Type 0) (n : ℕ) → P (half zero (suc (suc n)))
h P n = ?
",
    );
    assert_eq!(goals(&c, "outside")[0].1, "P (suc (len ℕ 0 xs))");
    assert_eq!(goals(&c, "inside")[0].1, "P (suc (len xs))");
    assert_eq!(goals(&c, "g")[0].1, "P (plus (pw plus 0 n a) a)");
    assert_eq!(goals(&c, "v")[0].1, "P (s.0 (pw s.0 s.1 n a) a)");
    assert_eq!(goals(&c, "f")[0].1, "P (suc (ln (λ k. L ℕ) 0 xs))");
    assert_eq!(goals(&c, "o")[0].1, "P (last (λ x y. push 0 y) nil n a)");
    // (But the step of a recursion through the memo is a definition over the arguments that it mentions alone, so nothing holds `half`'s first one, and a variable of its type is shown.)
    assert_eq!(goals(&c, "h")[0].1, "P (suc (half n n))");
    // (the computed form is read in the same way)
    assert_eq!(
        decl(&c, "f").goals[0].computed.as_deref(),
        Some("P (suc (ln (λ k. L ℕ) 0 xs))")
    );
}

/// A nested pattern is compiled to an eliminator inside a case. The recursive call that a fired clause leaves is that inner eliminator, bare: no call
/// stands written for it, and no function has it for its own. Its motive's closure tells which clause of which function it is, and holds what the
/// function was called with: the constructor that was matched, and a parameter that the eliminator never mentions.
#[test]
fn the_call_that_a_fired_clause_leaves_in_a_nested_match_is_read_off_the_closure() {
    let c = check(&format!(
        "{TWO_ARGUMENTS}data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

sz : Z → Z
sz x = x

abbrev add : Z → Z → Z
add (pos zero) m = m
add (pos (suc n)) m = sz (add (pos n) m)
add (neg zero) m = sz m
add (neg (suc n)) m = add (neg n) m

a : (P : Z → Type 0) (n : ℕ) (m : Z) → P (add (pos (suc n)) m)
a P n m = ?

-- two constructors with one inner eliminator
abbrev twin : Z → Z → Z
twin (pos zero) m = m
twin (pos (suc n)) m = sz (twin (pos n) m)
twin (neg zero) m = m
twin (neg (suc n)) m = sz (twin (neg n) m)

w : (P : Z → Type 0) (n : ℕ) (m : Z) → P (twin (neg (suc n)) m)
w P n m = ?

-- the recursive call has another second argument than the call had
abbrev mv : Z → Z → Z
mv (pos zero) m = m
mv (pos (suc n)) m = mv (pos n) (sz m)
mv (neg n) m = m

v : (P : Z → Type 0) (n : ℕ) (m : Z) → P (mv (pos (suc n)) m)
v P n m = ?

-- a parameter of the block that the function never uses
mod _ (c u : ℕ) where
  abbrev blk : Z → ℕ → ℕ
  blk (pos zero) m = c
  blk (pos (suc n)) m = suc (blk (pos n) m)
  blk (neg n) m = m

b : (P : ℕ → Type 0) (c u n m : ℕ) → P (blk c u (pos (suc n)) m)
b P c u n m = ?

-- the hypothesis has fired too
l : (m : ℕ) → T (le (suc (suc (suc zero))) (suc m))
l m = ?
"
    ));
    assert_eq!(goals(&c, "a")[0].1, "P (sz (add (pos n) m))");
    assert_eq!(goals(&c, "w")[0].1, "P (sz (twin (neg n) m))");
    assert_eq!(goals(&c, "v")[0].1, "P (mv (pos n) (sz m))");
    assert_eq!(goals(&c, "b")[0].1, "P (suc (blk c u (pos n) m))");
    assert_eq!(goals(&c, "l")[0].1, "T (le 2 m)");
}

/// A written `elim`'s case can mention what the eliminator is applied to, or what hangs on that. A hypothesis keeps it as it was when the eliminator was
/// first come to, so what a fired clause leaves is no call of the function: `ff k m` would have `zero ↦ λ m'. k`, and the value has `zero ↦ λ m'. suc k`.
#[test]
fn an_eliminator_whose_cases_mention_what_it_is_applied_to_is_no_call_once_a_clause_has_fired() {
    let c = check(
        "data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

abbrev ff : ℕ → ℕ → ℕ
ff n m = elim n as (λ x. ℕ → ℕ) [ zero ↦ λ m'. n | suc (k → h) ↦ λ m'. suc (h m') ] m

a : (P : ℕ → Type 0) (k m : ℕ) → P (ff (suc k) m)
a P k m = ?

-- a later argument in a case
abbrev fg : ℕ → ℕ → ℕ
fg n m = elim n as (λ x. ℕ → ℕ) [ zero ↦ λ m'. m | suc (k → h) ↦ λ m'. suc (h (suc m')) ] m

b : (P : ℕ → Type 0) (k m : ℕ) → P (fg (suc k) m)
b P k m = ?

-- a written `elim` that a case of a function by cases is
abbrev fh : Z → ℕ → ℕ
fh (pos n) m = elim n as (λ x. ℕ → ℕ) [ zero ↦ λ m'. n | suc (k → h) ↦ λ m'. suc (h m') ] m
fh (neg n) m = m

c : (P : ℕ → Type 0) (k m : ℕ) → P (fh (pos (suc k)) m)
c P k m = ?

abbrev fi : Z → ℕ → ℕ
fi (pos n) m = elim m as (λ x. ℕ) [ zero ↦ m | suc (k → h) ↦ suc h ]
fi (neg n) m = m

d : (P : ℕ → Type 0) (n k : ℕ) → P (fi (pos n) (suc k))
d P n k = ?

-- the inner eliminator goes on by its own hypothesis, and its cases mention the outer one, which was computed from what it is applied to
abbrev fj : ℕ → ℕ
fj n = elim n as (λ x. ℕ) [ zero ↦ zero | suc (j → h) ↦ elim j as (λ x. ℕ) [ zero ↦ h | suc (i → g) ↦ plus h g ] ]

e : (P : ℕ → Type 0) (k : ℕ) → P (fj (suc (suc k)))
e P k = ?

-- the same in a function by cases, whose recursive call is compiled to the hypothesis
abbrev fk : ℕ → ℕ → ℕ
fk zero m = m
fk (suc j) m = elim j as (λ y. ℕ) [ zero ↦ fk j m | suc (i → g) ↦ suc (plus (fk j m) g) ]

f : (P : ℕ → Type 0) (k m : ℕ) → P (fk (suc (suc k)) m)
f P k m = ?

-- three deep: the innermost mentions what the middle one is applied to
abbrev fl : ℕ → ℕ
fl n = elim n as (λ x. ℕ) [ zero ↦ zero | suc j ↦ elim j as (λ x. ℕ) [ zero ↦ zero | suc i ↦ elim i as (λ x. ℕ) [ zero ↦ j | suc (l → g) ↦ suc g ] ] ]

g : (P : ℕ → Type 0) (k : ℕ) → P (fl (suc (suc (suc k))))
g P k = ?

-- the outer hypothesis is handed to the inner eliminator, whose own hypothesis hands it on as it is
abbrev fn : ℕ → ℕ → ℕ
fn n q = (elim n as (λ x. ℕ → ℕ) [ zero ↦ λ q'. q' | suc (j → h) ↦ λ q'. (elim j as (λ y. (ℕ → ℕ) → ℕ) [ zero ↦ λ u. u q' | suc (i → g) ↦ λ u. g u ]) h ]) q

i : (P : ℕ → Type 0) (k q : ℕ) → P (fn (suc (suc k)) q)
i P k q = ?

-- the outer eliminator's cases read `m`, so its hypothesis does; the inner one eliminates `m` and mentions that hypothesis
abbrev fo : ℕ → ℕ → ℕ
fo x m = elim x as (λ y. ℕ) [ zero ↦ m | suc (r → hr) ↦ elim m as (λ z. ℕ) [ zero ↦ hr | suc (j → g) ↦ suc g ] ]

j : (P : ℕ → Type 0) (r k : ℕ) → P (fo (suc (suc r)) (suc k))
j P r k = ?

-- no hypothesis: a composition is pushed through the eliminator, to the cap and the tubes, with the same closure
data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev fm : (S1 → ℕ) → S1 → ℕ
fm w s = elim s as (λ x. ℕ) [ base ↦ w s | loop i ↦ w s ]

h : (P : ℕ → Type 0) (w : S1 → ℕ) (k : S1) (j : 𝕀) → P (fm w (hcom 0 1 k [ j = 0 ↦ _. k | j = 1 ↦ _. k ]))
h P w k j = ?
",
    );
    for name in ["a", "b", "c", "d", "e", "f", "g", "h", "j"] {
        let shown = &goals(&c, name)[0].1;
        assert!(shown.contains("elim k as "), "{name}: {shown}");
    }
    // (here the whole value is stuck, and the call that stands written is shown)
    assert_eq!(
        goals(&c, "i")[0].1,
        "the normal form reads as the type does: `fn (suc (suc k)) q` is stuck on `k`"
    );
    // (The audit does not look inside a composition. The cap is no call. On the tubes' faces the composition is `k`, so the cases there read `w k`, and that is the call.)
    let computed = decl(&c, "h").goals[0].computed.as_deref();
    let cap = "P (hcom 0 1 (elim k as (λ x. ℕ) [ base ↦ w (hcom 0 1 k ";
    assert!(
        computed.is_some_and(|shown| shown.starts_with(cap)),
        "{computed:?}"
    );
}

/// A written `elim`'s motive need not abstract an argument whose type mentions what is eliminated. Taken from the closure beside the new argument, it would
/// make an ill-typed call of the right value: `wf k p` with `p : Tf (suc k)`.
#[test]
fn no_argument_is_taken_from_the_closure_whose_type_mentions_what_is_rebuilt() {
    let c = check(
        "abbrev Tf : ℕ → Type 0
Tf zero = ℕ
Tf (suc n) = ℕ → Tf n

abbrev wf : (n : ℕ) → Tf n → ℕ
wf n p = elim n as (λ x. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]

a : (P : ℕ → Type 0) (k : ℕ) (p : Tf (suc k)) → P (wf (suc k) p)
a P k p = ?

-- in a case of a function by cases
data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

abbrev Tg : Z → Type 0
Tg (pos n) = Tf n
Tg (neg n) = ℕ

abbrev wi : (z : Z) → Tg z → ℕ
wi (pos n) p = elim n as (λ x. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]
wi (neg n) p = zero

b : (P : ℕ → Type 0) (k : ℕ) (p : Tf (suc k)) → P (wi (pos (suc k)) p)
b P k p = ?

-- a field whose type mentions the field that is eliminated
data M : Type 0 where
  mk : (n : ℕ) → Tf n → M

abbrev wm : M → ℕ
wm (mk n v) = elim n as (λ x. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]

c : (P : ℕ → Type 0) (k : ℕ) (v : Tf (suc k)) → P (wm (mk (suc k) v))
c P k v = ?

-- the function's type is a name for a Π
abbrev W : Type 0
W = (n : ℕ) → Tf n → ℕ

abbrev ww : W
ww n p = elim n as (λ x. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]

e : (P : ℕ → Type 0) (k : ℕ) (p : Tf (suc k)) → P (ww (suc k) p)
e P k p = ?

-- the argument one constructor further in
data Box (A : Type 0) : Type 0 where
  box : A → Box A

abbrev wb : (n : ℕ) → Box (Tf n) → ℕ
wb n (box p) = elim n as (λ x. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]

d : (P : ℕ → Type 0) (k : ℕ) (p : Tf (suc k)) → P (wb (suc k) (box p))
d P k p = ?
",
    );
    for name in ["a", "b", "c", "d", "e"] {
        let shown = &goals(&c, name)[0].1;
        assert!(shown.contains("elim k as "), "{name}: {shown}");
    }
}

/// A function whose values are paths, applied to a dimension: the stuck eliminator stands beneath the application, and is looked up all the same.
#[test]
fn a_stuck_call_that_is_applied_to_a_dimension_is_read_off_the_closure() {
    let c = check(
        "data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev turn : Z → Path S1 base base
turn (pos zero) = λ i. base
turn (pos (suc n)) = λ i. turn (pos n) i
turn (neg n) = λ i. loop i

a : (P : S1 → Type 0) (n : ℕ) (i : 𝕀) → P (turn (pos (suc n)) i)
a P n i = ?
",
    );
    assert_eq!(goals(&c, "a")[0].1, "P (turn (pos n) i)");
}

/// The call that is read off a closure, where more stands around the eliminator or the function is of another kind: a projection after it, more arguments
/// than the clauses take, the memo of a function through `Below` beside a later argument, a function that is no `abbrev`, level parameters.
#[test]
fn a_call_is_read_off_the_closure_whatever_stands_around_the_eliminator() {
    let c = check(
        "data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

abbrev both : Z → ℕ → ℕ × ℕ
both (pos zero) m = (m, m)
both (pos (suc n)) m = both (pos n) m
both (neg n) m = (m, zero)

p : (P : ℕ → Type 0) (n m : ℕ) → P (both (pos (suc n)) m).0
p P n m = ?

abbrev fun : Z → ℕ → ℕ
fun (pos zero) = λ k. k
fun (pos (suc n)) = fun (pos n)
fun (neg n) = λ k. zero

o : (P : ℕ → Type 0) (n m : ℕ) → P (fun (pos (suc n)) m)
o P n m = ?

abbrev halfp : ℕ → ℕ → ℕ
halfp zero m = m
halfp (suc zero) m = m
halfp (suc (suc n)) m = suc (halfp n m)

h : (P : ℕ → Type 0) (n m : ℕ) → P (halfp (suc (suc (suc n))) m)
h P n m = ?

sealed : Z → ℕ → ℕ
sealed (pos zero) m = m
sealed (pos (suc n)) m = suc (sealed (pos n) m)
sealed (neg n) m = m

s : (P : ℕ → Type 0) (n m : ℕ) → P (sealed (pos (suc n)) m)
unfolding sealed
s P n m = ?

data LL {ℓ} (A : Type ℓ) : Type ℓ where
  lnil : LL A
  lcons : A → LL A → LL A

abbrev cnt {ℓ} : {A : Type ℓ} → Z → LL A → ℕ
cnt (pos zero) xs = zero
cnt (pos (suc n)) xs = suc (cnt (pos n) xs)
cnt (neg n) xs = zero

l {ℓ} : (A : Type ℓ) (P : ℕ → Type 0) (n : ℕ) (xs : LL A) → P (cnt (pos (suc n)) xs)
l A P n xs = ?
",
    );
    assert_eq!(goals(&c, "p")[0].1, "P (both (pos n) m).0");
    assert_eq!(goals(&c, "o")[0].1, "P (fun (pos n) m)");
    assert_eq!(goals(&c, "h")[0].1, "P (suc (halfp (suc n) m))");
    assert_eq!(goals(&c, "s")[0].1, "P (suc (sealed (pos n) m))");
    assert_eq!(goals(&c, "l")[0].1, "P (suc (cnt (pos n) xs))");
}

/// A recursive call that is handed on with an argument short, `iter (cost t) n k`, is compiled to a λ over what it is short of, `λ x. ht x`: no case of an emitted eliminator is η-short
/// (docs/elaborator/matches/ §20.5). What a fired clause leaves is shown as the whole call beneath that λ, `iter (λ x. cost t x) n k`: true, and it reads back; a few characters longer than the
/// text.
#[test]
fn a_call_that_is_short_of_its_last_arguments_is_shown() {
    let c = check(
        "abbrev iter : (ℕ → ℕ) → ℕ → ℕ → ℕ
iter f zero k = k
iter f (suc n) k = f (iter f n k)

data T : Type 0 where
  leaf : T
  rep : T → ℕ → T

abbrev cost : T → ℕ → ℕ
cost leaf k = suc k
cost (rep t n) k = iter (cost t) n k

a : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (cost (rep t n) k)
a P t n k = ?

-- a function of a `mutual` block, whose eliminator has no surface form
mutual
  data Ty : Type 0 where
    unit : Ty
    arr : Ty → ℕ → Ty
    str : Tys → Ty
  data Tys : Type 0 where
    tnil : Tys
    tcons : Ty → Tys → Tys

mutual
  size : Ty → ℕ → ℕ
  size unit k = k
  size (arr t n) k = iter (size t) n k
  size (str ts) k = sizes ts k
  sizes : Tys → ℕ → ℕ
  sizes tnil k = k
  sizes (tcons t ts) k = size t (sizes ts k)

b : (P : ℕ → Type 0) (t : Ty) (n k : ℕ) → P (size (arr t n) k)
unfolding size
b P t n k = ?

-- what the recursive call varies is not the function's last argument: the text hands on a λ, and the call in it is whole
abbrev flip : ℕ → T → ℕ
flip k leaf = suc k
flip k (rep t n) = iter (λ j. flip j t) n k

c : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (flip k (rep t n))
c P t n k = ?

-- a written `elim` can hand its hypothesis on, short of the function's FIRST argument: that is no call with arguments left off its end
abbrev first : ℕ → T → ℕ
first k t = (elim t as (λ _. ℕ → ℕ) [ leaf ↦ λ j. suc j | rep (t' → h) n ↦ λ j. iter h n j ]) k

d : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (first k (rep t n))
d P t n k = ?

-- or short of an implicit argument, which antt would fill in
data Q : ℕ → Type 0 where
  q : (a : ℕ) → Q a

abbrev iter2 : ((a : ℕ) → Q a → ℕ) → ℕ → (a : ℕ) → Q a → ℕ
iter2 f zero a b = a
iter2 f (suc n) a b = f a b

abbrev imp : T → {a : ℕ} → Q a → ℕ
imp t {a} b = (elim t as (λ _. (a : ℕ) → Q a → ℕ) [ leaf ↦ λ x y. x | rep (t' → h) n ↦ λ x y. iter2 h n x y ]) a b

e : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (imp (rep t n) (q k))
e P t n k = ?

-- the same function with that argument explicit
abbrev exp : T → (a : ℕ) → Q a → ℕ
exp t a b = (elim t as (λ _. (a : ℕ) → Q a → ℕ) [ leaf ↦ λ x y. x | rep (t' → h) n ↦ λ x y. iter2 h n x y ]) a b

f : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (exp (rep t n) k (q k))
f P t n k = ?

-- the cases mention the argument that the call would lack: the eliminator is no call of the function
abbrev own : T → ℕ → ℕ
own t k = (elim t as (λ _. ℕ → ℕ) [ leaf ↦ λ j. suc k | rep (t' → h) n ↦ λ j. iter h n k ]) k

g : (P : ℕ → Type 0) (t : T) (n k : ℕ) → P (own (rep t n) k)
g P t n k = ?

-- a function through `Below`: what is handed on is a part of the memo
abbrev below : ℕ → ℕ → ℕ
below zero k = k
below (suc zero) k = k
below (suc (suc n)) k = iter (below n) n k

h : (P : ℕ → Type 0) (n k : ℕ) → P (below (suc (suc n)) k)
h P n k = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(
        computed("a").as_deref(),
        Some("P (iter (λ x. cost t x) n k)")
    );
    assert_eq!(
        computed("b").as_deref(),
        Some("P (iter (λ x. size t x) n k)")
    );
    assert_eq!(
        computed("c").as_deref(),
        Some("P (iter (λ j. flip j t) n k)")
    );
    assert_eq!(
        computed("f").as_deref(),
        Some("P (iter2 (exp t) n k (q k))")
    );
    for name in ["d", "e", "g"] {
        assert!(
            computed(name).is_some_and(|shown| shown.contains("(elim t as ")),
            "{name}: {:?}",
            computed(name)
        );
    }
    assert_eq!(goals(&c, "h")[0].1, "P (iter (λ x. below n x) n k)");
}

/// An eliminator with nothing to eliminate is shown as the λ that a text would state: `λ x. elim x as … [ … ]`. The surface language has no other text for it. A function that
/// recurses two constructors down has as its step a λ over
/// what is eliminated and the memo, `λ x H. (elim x as … [ … ]) H`. (The
/// kernel's form, `elim ℕ {1} (λ x. …) …`, stops the parser.)
#[test]
fn an_eliminator_with_nothing_to_eliminate_is_shown_as_a_function() {
    const TEXT: &str = "data B2 : Type 0 where
  tt2 : B2
  ff2 : B2

abbrev Tv : ℕ → Type 0
Tv zero = ℕ
Tv (suc zero) = ℕ → ℕ
Tv (suc (suc n)) = ℕ → Tv n

lc : (n : ℕ) → ◌≡◌ {A = Tv (suc (suc n))} (λ _. ?) (λ _. ?)
lc n = ?

abbrev gv : {n : ℕ} → B2 → Vec ℕ n → ℕ × ℕ
gv tt2 vnil = (zero, zero)
gv tt2 (vcons x vnil) = (x, zero)
gv tt2 (vcons x (vcons y v)) = gv tt2 v
gv ff2 v = (zero, zero)

v3 : {n : ℕ} (x y : ℕ) (v : Vec ℕ n) → gv tt2 (vcons x (vcons y v)) ≡ (zero, zero)
v3 x y v = ?
";
    // the hole under the first λ of `lc`: its type is stated as the memo's component, which is shown as the call
    let c = check(TEXT);
    assert_eq!(goals(&c, "lc")[0].0, "Tv n");
    let stated = &goals(&check_with_no_call_shown(TEXT), "lc")[0].0;
    assert!(
        stated.starts_with("(ℕ.below (λ x. Type 0) (λ x H. (elim x as "),
        "{stated}"
    );
    // (it computes to `gv tt2 v`, which is stuck at the second split of `gv`)
    let normal = &goals(&c, "v3")[0].1;
    assert!(normal.contains("(gv tt2 v)"), "{normal}");
    for form in [stated, normal] {
        assert!(
            !form.contains("(elim ℕ {") && !form.contains("(elim Vec {"),
            "{form}"
        );
    }
    // Both read back, each at its own hole: so it parses, and converts with what it stands for.
    let pasted = TEXT
        .replacen(
            "(λ _. ?)",
            &format!("(λ _. let hh : {stated} = ? in hh)"),
            1,
        )
        .replace(
            "v3 x y v = ?",
            &format!("v3 {{n}} x y v = let hh : {normal} = ? in hh"),
        );
    let pasted = check(&pasted);
    for name in ["lc", "v3"] {
        let d = pasted.decls.iter().find(|d| d.name == name).expect(name);
        assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
    }
}

/// Functions of `mutual` blocks, and functions that recurse two constructors down, in forms that the tests above do not have: two functions at each sort of a `mutual` signature, so
/// that each is a component of its sort's elimination; the data type's parameter taken as an argument, with an earlier argument that is handed on and one that the calls vary; level
/// parameters. Whichever compiler of matches made the terms, the call that a fired clause leaves is shown, with the arguments of that call.
#[test]
fn the_call_that_a_fired_clause_leaves_is_shown_whatever_the_block_takes() {
    let c = check(
        "mutual
  data Tree (A : Type 0) : Type 0 where
    node : A → Forest A → Tree A
  data Forest (A : Type 0) : Type 0 where
    fnil : Forest A
    fcons : Tree A → Forest A → Forest A

-- two members at each sort
mutual
  sumT : Tree ℕ → ℕ
  sumT (node a f) = plus a (sumF f)
  sumF : Forest ℕ → ℕ
  sumF fnil = zero
  sumF (fcons t f) = plus (sumT t) (sumF f)
  cntT : Tree ℕ → ℕ → ℕ
  cntT (node a f) k = suc (cntF f k)
  cntF : Forest ℕ → ℕ → ℕ
  cntF fnil k = k
  cntF (fcons t f) k = cntT t (cntF f k)

g1 : (a : ℕ) (f : Forest ℕ) → sumT (node a f) ≡ zero
unfolding sumT
g1 a f = ?

g2 : (a : ℕ) (f : Forest ℕ) (k : ℕ) → cntT (node a f) k ≡ zero
unfolding sumT
g2 a f k = ?

g3 : (t : Tree ℕ) (f : Forest ℕ) (k : ℕ) → cntF (fcons t f) k ≡ zero
unfolding sumT
g3 t f k = ?

-- the type's parameter is an argument, an earlier argument is handed on, one varies
mutual
  szT : {A : Type 0} → ℕ → Tree A → ℕ → ℕ
  szT w (node a f) k = suc (szF w f (suc k))
  szF : {A : Type 0} → ℕ → Forest A → ℕ → ℕ
  szF w fnil k = plus w k
  szF w (fcons t f) k = szT w t (szF (suc w) f k)

g4 : {A : Type 0} (w : ℕ) (a : A) (f : Forest A) (k : ℕ) → szT w (node a f) k ≡ zero
unfolding szT
g4 w a f k = ?

g5 : {A : Type 0} (w : ℕ) (t : Tree A) (f : Forest A) (k : ℕ) → szF w (fcons t f) k ≡ zero
unfolding szT
g5 w t f k = ?

axiom P1 {ℓ} : {A : Type ℓ} → A → Type 0

-- level-polymorphic, through Below and in a block
data LL {ℓ} (A : Type ℓ) : Type ℓ where
  lnil : LL A
  lcons : A → LL A → LL A

every {ℓ} : {A : Type ℓ} → LL A → LL A
every lnil = lnil
every (lcons x lnil) = lcons x lnil
every (lcons x (lcons y ys)) = lcons x (every ys)

g6 {ℓ} : {A : Type ℓ} (x y : A) (ys : LL A) → P1 (every (lcons x (lcons y ys)))
unfolding every
g6 x y ys = ?

mutual
  ev {ℓ} : {A : Type ℓ} → LL A → LL A
  ev lnil = lnil
  ev (lcons x xs) = lcons x (od xs)
  od {ℓ} : {A : Type ℓ} → LL A → LL A
  od lnil = lnil
  od (lcons x xs) = ev xs

g7 {ℓ} : {A : Type ℓ} (x : A) (xs : LL A) → P1 (ev (lcons x xs))
unfolding ev
g7 x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name).remove(0).1;
    for (name, call) in [
        ("g1", "(plus a (sumF f))"),
        ("g2", "(suc (cntF f k))"),
        ("g3", "(cntT t (cntF f k))"),
        ("g4", "(suc (szF w f (suc k)))"),
        ("g5", "(szT w t (szF (suc w) f k))"),
        ("g6", "(lcons x (every ys))"),
        ("g7", "(lcons x (od xs))"),
    ] {
        let normal = normal(name);
        assert!(normal.contains(call), "{name}: {normal}");
        assert!(!normal.contains("elim "), "{name}: {normal}");
    }
}

/// Between a function's body and its eliminator there may stand definitions that the match looks through: a block's numbered definitions, a data type's `rec_below` and `below`,
/// `Prim.J`. A shown call rests on their bodies, so the answer lists them as read. For the function that the task has unfolded that adds nothing to the group's record: the task
/// has unfolded them itself on its way to the eliminator. What showing a call does add is the body of a function of the block that the task has NOT unfolded. Compiled after the
/// literature, a function over a `mutual` signature has its body in two definitions, its own and the numbered one that holds its sort's elimination: so there it adds both.
#[test]
fn a_shown_call_adds_no_read_of_what_the_task_has_looked_through() {
    use std::collections::{BTreeMap, BTreeSet};
    const TEXT: &str = "data Bool : Type 0 where
  true false : Bool

half : ℕ → ℕ → ℕ
half b zero = zero
half b (suc zero) = zero
half b (suc (suc n)) = suc (half b n)

hf : (n : ℕ) → half zero (suc (suc n)) ≡ zero
unfolding half
hf n = ?

vlen2 : {A : Type 0} {n : ℕ} → Vec A n → ℕ
vlen2 vnil = zero
vlen2 (vcons x vnil) = suc zero
vlen2 (vcons x (vcons y ys)) = suc (suc (vlen2 ys))

vl2 : {n : ℕ} (x y : ℕ) (ys : Vec ℕ n) → vlen2 (vcons x (vcons y ys)) ≡ zero
unfolding vlen2
vl2 x y ys = ?

mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n
  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n

ev : (n : ℕ) → even (suc n) ≡ true
unfolding even
ev n = ?

mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest

mutual
  size : Tree → ℕ
  size (node f) = suc (sizes f)
  sizes : Forest → ℕ
  sizes fnil = zero
  sizes (fcons t f) = plus (size t) (sizes f)

sz : (f : Forest) → size (node f) ≡ zero
unfolding size
sz f = ?
";
    // for each group: the definitions whose bodies its record lists as read
    let bodies = |shown: bool| -> BTreeMap<String, BTreeSet<String>> {
        let dir = std::env::temp_dir().join(format!(
            "antt-shown-calls-reads-{}-{shown}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let (src, cache) = (format!("{PRE}{TEXT}"), dir.clone());
        let c = antt_terms::with_large_stack(move |stack| {
            crate::elab::read_again::BY_THE_RULE.set(true);
            let options = CheckOptions {
                allow_holes: true,
                cache: Some(crate::session::Cache {
                    dir: cache,
                    threads: 0,
                }),
                ..CheckOptions::on(stack)
            };
            let modules = &mut MemoryModules(Default::default());
            match shown {
                true => check_with(&src, "lib.App", modules, options),
                false => {
                    let none = Fault {
                        declaration: String::new(),
                        at: FaultAt::NoCallShown,
                    };
                    check_with_fault(&src, "lib.App", modules, options, none)
                }
            }
        });
        let _ = std::fs::remove_dir_all(&dir);
        (c.group_records.iter())
            .map(|g| {
                let read = g
                    .reads
                    .iter()
                    .filter(|r| r.kind == crate::incr::ReadKind::Body);
                (g.name.clone(), read.map(|r| r.name.to_string()).collect())
            })
            .collect()
    };
    let (shown, none) = (bodies(true), bodies(false));
    for (goal, adds) in [
        ("hf", &[][..]),
        ("vl2", &[]),
        // (`odd` is told from `even` by unfolding it, which the goal alone asks)
        ("ev", &["lib.App.odd.@unfolding"]),
        ("sz", &["lib.App.size.@6", "lib.App.sizes.@unfolding"]),
    ] {
        let added: Vec<&str> = (shown[goal].difference(&none[goal]))
            .map(String::as_str)
            .collect();
        assert_eq!(added, adds, "{goal}: {:?}", shown[goal]);
        assert!(none[goal].is_subset(&shown[goal]), "{goal}");
    }
}

/// A `mutual` block with an `unfolding` line: the definitions that hold its functions' bodies take a proof first, and so does each definition that antt numbers for the block. The
/// call that a fired clause leaves is shown all the same: over a `mutual` signature, at one data type, and with a block's parameters.
#[test]
fn the_functions_of_a_block_that_unfolds_something_are_shown() {
    let c = check(
        "double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    fnil : Forest
    fcons : Tree → Forest → Forest

mutual
  unfolding double
  size : Tree → ℕ
  size (node f) = double (suc (sizes f))
  sizes : Forest → ℕ
  sizes fnil = zero
  sizes (fcons t f) = plus (size t) (sizes f)

sz : (f : Forest) → size (node f) ≡ zero
unfolding size double
sz f = ?

szs : (t : Tree) (f : Forest) → sizes (fcons t f) ≡ zero
unfolding size
szs t f = ?

mod _ (B : Type 0) (b : B) where
  mutual
    unfolding double
    pf : L B → ℕ → ℕ
    pf nil k = double (suc k)
    pf (cons x r) k = suc (pg r k)
    pg : L B → ℕ → ℕ
    pg nil k = k
    pg (cons x r) k = pf r (double (suc zero))

p : (x : ℕ) (r : L ℕ) → pf ℕ zero (cons x r) zero ≡ zero
unfolding pf
p x r = ?
",
    );
    let normal = |name: &str| goals(&c, name).remove(0).1;
    for (name, call) in [
        ("sz", "(sizes f)"),
        ("szs", "(plus (size t) (sizes f))"),
        ("p", "(suc (pg ℕ "),
    ] {
        let normal = normal(name);
        assert!(normal.contains(call), "{name}: {normal}");
        assert!(!normal.contains("elim "), "{name}: {normal}");
    }
}

/// A user's OWN definition that calls a data type's `rec_below` with a λ for its step is a function by cases through a memo in all but who wrote it, and nothing tells it from what matches
/// are compiled to after the literature. So it is shown as its call, and a goal says "computed" when a step of it has fired, whichever compiler of matches is on.
/// A `rec_below` call that a text writes at the position itself stays.
#[test]
fn a_users_own_definition_by_a_memo_is_shown_as_its_call() {
    let c = check(
        "h0 : ℕ → ℕ → ℕ
h0 x w = ℕ.rec_below {0} (λ _. ℕ) (λ y K. elim y as (λ y'. ℕ.Below {0} (λ _. ℕ) y' → ℕ) [ zero ↦ λ _. w | suc a ↦ λ K'. suc K'.0 ] K) x

e1 : (P : ℕ → Type 0) (u w : ℕ) → P (h0 (suc u) w)
unfolding h0
e1 P u w = ?

e2 : (P : ℕ → Type 0) (u w : ℕ) → P (h0 u w)
unfolding h0
e2 P u w = ?

e3 : (P : ℕ → Type 0) (u : ℕ) → P (ℕ.rec_below {0} (λ _. ℕ) (λ y K. y) u)
e3 P u = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(goals(&c, "e1")[0].1, "P (suc (h0 u w))");
    assert_eq!(computed("e1").as_deref(), Some("P (suc (h0 u w))"));
    let stuck = &goals(&c, "e2")[0].1;
    assert!(
        stuck.contains("`h0 u w` computes no further: `h0` matches on `u`"),
        "{stuck}"
    );
    assert_eq!(computed("e2"), None);
    assert_eq!(
        goals(&c, "e3")[0].0,
        "P (ℕ.rec_below (λ x. ℕ) (λ y K. y) u)"
    );
    assert_eq!(goals(&c, "e3")[0].1, "P u");
}

/// A function whose body is a WRITTEN `elim q [ … ]`. Compiled after the literature that is an annotated λ, applied: `λ … q. the (Y → B) (λ x. elim … x) q`. Its stuck call is shown
/// whichever compiler of matches made the term: at a plain data type, and at one with a path constructor.
#[test]
fn a_function_that_is_a_written_elim_is_shown() {
    let c = check(
        "pre : ℕ → ℕ → ℕ
pre d n = elim n [
  | zero ↦ d
  | suc (m → _) ↦ m
]

w1 : (P : ℕ → Type 0) (d n : ℕ) → P (suc (pre d n))
unfolding pre
w1 P d n = ?

data S¹ : Type 0 where
  base : S¹
  loop : base ≡ base

fl : (b : ℕ) → b ≡ b → S¹ → ℕ
fl b l s = elim s [
  | base ↦ b
  | loop i ↦ l i
]

w2 : (P : ℕ → Type 0) (b : ℕ) (l : b ≡ b) (s : S¹) → P (fl b l s)
unfolding fl
w2 P b l s = ?
",
    );
    for (name, call) in [("w1", "pre d n"), ("w2", "fl b l s")] {
        let (stated, normal) = goals(&c, name).remove(0);
        assert!(stated.contains(call), "{name}: {stated}");
        assert!(normal.contains(call), "{name}: {normal}");
        assert!(!normal.contains("elim "), "{name}: {normal}");
    }
}

/// A function that recurses on one argument and matches another inside the step: `λ y H b. elim b [ … H … ]`. The eliminator is not applied to the memo, which stands in its cases
/// alone. Its stuck call stays a call, and the compiler's own `ℕ.rec_below …` is never what is shown.
#[test]
fn a_step_that_first_matches_on_another_argument_is_known() {
    let c = check(
        "data B2 : Type 0 where
  tt2 : B2
  ff2 : B2

abbrev z2 : B2 → ℕ → ℕ
z2 tt2 zero = zero
z2 tt2 (suc n) = suc (z2 ff2 n)
z2 ff2 zero = zero
z2 ff2 (suc n) = z2 tt2 n

za : (n : ℕ) → z2 tt2 n ≡ zero
za n = ?

zb : (c : B2) (n : ℕ) → z2 c n ≡ zero
zb c n = ?
",
    );
    for name in ["za", "zb"] {
        let goal = &decl(&c, name).goals[0];
        let (stated, normal) = goals(&c, name).remove(0);
        for text in [Some(&stated), Some(&normal), goal.computed.as_ref()] {
            let text = text.map_or("", |text| text.as_str());
            assert!(!text.contains("rec_below"), "{name}: {text}");
        }
        assert!(stated.starts_with("z2 "), "{name}: {stated}");
    }
}

/// A call that only the stuck eliminator's closure tells, of a function for whose body nothing is argued: the call is PROPOSED, and is shown because the evaluator finds that it computes to
/// what is stuck. Whichever compiler of matches made the terms, the prints are these.
#[test]
fn a_call_that_the_closure_proposes_is_shown_where_the_evaluator_confirms_it() {
    let c = check(
        "data Step : Type 0 where
  deref : ℕ → Step
  field : ℕ → Step
  variant : ℕ → Step

-- a nested match on a field that is not recursive: compiled after the literature, the inner eliminator is handed the outer one's hypothesis
mod _ (σ E : ℕ) where
  abbrev walk : ℕ → L Step → ℕ
  walk sp nil = sp
  walk sp (cons (deref τ) st) = plus σ (walk τ st)
  walk sp (cons (field k) st) = walk (plus sp k) st
  walk sp (cons (variant k) st) = walk sp st

w1 : (P : ℕ → Type 0) (σ E sp : ℕ) (x : Step) (st : L Step) → P (walk σ E sp (cons x st))
w1 P σ E sp x st = ?

w2 : (P : ℕ → Type 0) (σ E sp k : ℕ) (x : Step) (st : L Step) → P (walk σ E sp (cons (field k) (cons x st)))
w2 P σ E sp k x st = ?

-- two functions with the same clauses: each is shown by its own name
abbrev hf : ℕ → ℕ
hf zero = zero
hf (suc zero) = zero
hf (suc (suc n)) = suc (hf n)

abbrev hf' : ℕ → ℕ
hf' zero = zero
hf' (suc zero) = zero
hf' (suc (suc n)) = suc (hf' n)

tw : (n : ℕ) → hf (suc (suc n)) ≡ hf' (suc (suc n))
tw n = ?

-- a clause has fired, and the call that it left came out of the memo: no link of the chain is that call
abbrev lx : ℕ → ℕ → ℕ
lx zero zero = zero
lx zero (suc zero) = zero
lx zero (suc (suc m)) = suc (lx zero m)
lx (suc zero) m = m
lx (suc (suc n)) m = lx n (suc m)

la : (n m : ℕ) → lx (suc (suc n)) m ≡ zero
la n m = ?

lb : (n m : ℕ) → lx n m ≡ zero
lb n m = ?
",
    );
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(computed("w1"), None, "{:?}", goals(&c, "w1"));
    assert!(
        !goals(&c, "w1")[0].1.contains("elim "),
        "{:?}",
        goals(&c, "w1")
    );
    assert_eq!(
        computed("w2").as_deref(),
        Some("P (walk σ E (plus sp k) (cons x st))")
    );
    assert_eq!(computed("tw").as_deref(), Some("suc (hf n) ≡ suc (hf' n)"));
    assert_eq!(computed("la").as_deref(), Some("lx n (suc m) ≡ 0"));
    assert_eq!(goals(&c, "la")[0].1, "Path ℕ (lx n (suc m)) 0");
    // (nothing has fired: the call stays)
    assert_eq!(computed("lb"), None);
    assert_eq!(goals(&c, "lb")[0].1, "Path ℕ (lx n m) 0");
}

/// A proposal may be false, and then the eliminator stays as it is. Each of these bodies, written by hand or in part, drew a false call when the closure's lookup argued from the syntax of
/// bodies that compute: what stands in the goal is no call of the function, though it is an eliminator from the function's body in the environment of a call. Beside each a control, of which
/// the call is true and is shown. (A build for tests audits each call that is shown, and panics at a false one.)
#[test]
fn a_call_that_the_closure_proposes_is_not_shown_where_it_computes_to_something_else() {
    let c = check(
        "-- the case's hypothesis is applied to another memo than the function's own
abbrev f2 : ℕ → ℕ
f2 x = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ y'. ℕ.Below {0} (λ _. ℕ) y' → ℕ) [ zero ↦ λ H'. zero | suc (k → h) ↦ λ H'. suc (h (ℕ.below {0} (λ _. ℕ) (λ m _. m) k)) ] H) x

t2 : (n : ℕ) → f2 (suc n) ≡ zero
t2 n = ?

abbrev g2 : ℕ → ℕ
g2 x = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ y'. ℕ.Below {0} (λ _. ℕ) y' → ℕ) [ zero ↦ λ H'. zero | suc (k → h) ↦ λ H'. suc (h H'.1) ] H) x

u2 : (n : ℕ) → g2 (suc n) ≡ zero
u2 n = ?

-- a case names the function's own argument, for which the step's binder stands
abbrev ff : ℕ → ℕ
ff n = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ _. ℕ) [ zero ↦ n | suc (k → h) ↦ suc h ]) n

t3 : (k : ℕ) → ff (suc k) ≡ zero
t3 k = ?

abbrev fg : ℕ → ℕ
fg n = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ _. ℕ) [ zero ↦ zero | suc (k → h) ↦ suc h ]) n

u3 : (k : ℕ) → fg (suc k) ≡ zero
u3 k = ?

-- a `let` over a written `elim` holds what the call rebuilds
abbrev fb : ℕ → ℕ
fb zero = zero
fb (suc j) = let y : ℕ = j in elim j as (λ _. ℕ) [ zero ↦ y | suc (i → g) ↦ suc g ]

t4 : (k : ℕ) → fb (suc (suc k)) ≡ zero
t4 k = ?

-- a step's binder stands for a hypothesis
abbrev f5 : ℕ → ℕ
f5 x = elim x as (λ _. ℕ) [ zero ↦ zero | suc (j → h) ↦ ℕ.rec_below {0} (λ _. ℕ) (λ z H. elim j as (λ _. ℕ) [ zero ↦ z | suc (i → g) ↦ suc g ]) h ]

t5 : (k : ℕ) → f5 (suc (suc k)) ≡ zero
t5 k = ?

-- beneath the λ of a `rec_below` that stays folded, the step's binder is a new variable
abbrev vc : ℕ → ℕ → ℕ
vc p q = elim q as (λ _. ℕ) [ zero ↦ zero | suc (a → b) ↦ ℕ.rec_below {0} (λ _. ℕ) (λ z H. elim a as (λ _. ℕ) [ zero ↦ zero | suc (c → d) ↦ p ]) p ]

t6 : (P : ℕ → Type 0) (u w : ℕ) → P (vc (suc u) (suc w))
t6 P u w = ?
",
    );
    let forms = |name: &str| {
        let goal = &decl(&c, name).goals[0];
        let normal = goal.goal.as_ref().and_then(|shown| shown.normal.clone());
        format!("{:?} {:?}", goal.computed, normal)
    };
    for (name, false_call) in [
        ("t2", "f2 n"),
        ("t3", "ff k"),
        ("t4", "fb (suc k)"),
        ("t5", "f5 (suc k)"),
        ("t6", "vc z"),
    ] {
        assert!(!forms(name).contains(false_call), "{name}: {}", forms(name));
    }
    for name in ["t2", "t3", "t4", "t5"] {
        assert!(forms(name).contains("elim "), "{name}: {}", forms(name));
    }
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(computed("u2").as_deref(), Some("suc (g2 n) ≡ 0"));
    assert_eq!(computed("u3").as_deref(), Some("suc (fg k) ≡ 0"));
}

/// The evaluator is run on a proposed call, and a shown call is to be read back. So a call is proposed only if it is well typed: no argument stays behind, as it was at the first call, whose
/// type mentions one that a hypothesis or a memo gives anew. Each of these texts drew an ill-typed call, which was shown or which stopped the evaluator ("eliminator of one declaration on a
/// constructor of another"), when that was asked at the stuck eliminator alone and not at each eliminator on the way to it.
#[test]
fn no_call_is_proposed_that_is_ill_typed() {
    let c = check(
        "abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = L ℕ

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev uze : (n : ℕ) → T n → ℕ
uze zero x = dbl x
uze (suc n) x = zero

-- the hypothesis comes back to the case for `zero` with the first call's `x : T 1`
abbrev f1 : (n : ℕ) → T n → ℕ → ℕ
f1 n x m = elim n as (λ _. ℕ) [ zero ↦ elim m as (λ _. ℕ) [ zero ↦ zero | suc (j → g) ↦ suc g ] | suc (k → h) ↦ h ]

a1 : (m : ℕ) → f1 (suc zero) (cons zero nil) m ≡ zero
a1 m = ?

-- and the call would compute with it
abbrev f2 : (n : ℕ) → T n → ℕ → ℕ
f2 n x m = let u : ℕ = uze n x in ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ _. ℕ) [ zero ↦ elim m as (λ _. ℕ) [ zero ↦ u | suc (j → g) ↦ suc g ] | suc (k → h) ↦ h ]) n

a2 : (m : ℕ) → f2 (suc zero) (cons zero nil) m ≡ zero
a2 m = ?

-- an index stays behind
abbrev vs : (n : ℕ) → Vec ℕ n → ℕ
vs n v = elim v as (λ n' x. ℕ) [ vnil ↦ zero | vcons {n = k} a (w → h) ↦ elim w as (λ n' x. ℕ) [ vnil ↦ h | vcons {n = j} b (u → g) ↦ h ] ]

a3 : (n x y z : ℕ) (w : Vec ℕ n) → vs (suc (suc (suc n))) (vcons x (vcons y (vcons z w))) ≡ zero
a3 n x y z w = ?

-- two entries of the environment that are out of step: `n` is handed on and given anew, `x : T n` is not
abbrev f4 : (n : ℕ) → T n → ℕ → ℕ → ℕ
f4 n x m p = (elim m as (λ _. ℕ → ℕ) [ zero ↦ λ n'. elim p as (λ _. ℕ) [ zero ↦ zero | suc (j → g) ↦ suc g ] | suc (i → h) ↦ λ n'. h (suc n') ]) n

a4 : (x : ℕ) (p : ℕ) → f4 zero x (suc zero) p ≡ zero
a4 x p = ?

-- the memo gives the step's binder anew, and the eliminator at hand is on another argument
abbrev f5 : (n : ℕ) → T n → ℕ → ℕ
f5 n x m = let u : ℕ = uze n x in ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ y'. ℕ.Below {0} (λ _. ℕ) y' → ℕ) [ zero ↦ λ H'. elim m as (λ _. ℕ) [ zero ↦ u | suc (j → g) ↦ suc g ] | suc k ↦ λ H'. H'.0 ] H) n

a5 : (m : ℕ) → f5 (suc zero) (cons zero nil) m ≡ zero
a5 m = ?

-- `x` is handed on, but the motive types it by the function's own `n`, which stays as it was
abbrev f6 : (n : ℕ) → T n → ℕ → ℕ
f6 n x m = let u : ℕ = uze n x in (elim n as (λ y. T n → ℕ) [ zero ↦ λ x'. elim m as (λ _. ℕ) [ zero ↦ u | suc (j → g) ↦ suc g ] | suc (k → h) ↦ λ x'. h x' ]) x

a6 : (m : ℕ) → f6 (suc zero) (cons zero nil) m ≡ zero
a6 m = ?

-- `n` is given anew at two places, and the hypothesis keeps the copy as it was
abbrev f7 : (n : ℕ) → T n → ℕ → ℕ
f7 n x m = let u : ℕ = uze n x in (elim n as (λ y. (n' : ℕ) → T n' → ℕ) [ zero ↦ λ n' x'. elim m as (λ _. ℕ) [ zero ↦ u | suc (j → g) ↦ suc g ] | suc (k → h) ↦ λ n' x'. h n' x' ]) n x

a7 : (m : ℕ) → f7 (suc zero) (cons zero nil) m ≡ zero
a7 m = ?

-- a control: no type mentions an argument
abbrev g : ℕ → L ℕ → ℕ → ℕ
g zero x m = m
g (suc zero) x zero = zero
g (suc zero) x (suc m) = m
g (suc (suc n)) x m = g n x m

b1 : (P : ℕ → Type 0) (x : L ℕ) (m : ℕ) → P (g (suc zero) x m)
b1 P x m = ?
",
    );
    for (name, ill_typed) in [
        ("a1", "f1 0 (cons"),
        ("a2", "f2 0 (cons"),
        ("a3", "vs (suc (suc (suc n))) (vcons {n = n}"),
        ("a4", "f4 1 x"),
        ("a5", "f5 0 (cons"),
        ("a6", "f6 0 (cons"),
        ("a7", "f7 0 (cons"),
    ] {
        let goal = &decl(&c, name).goals[0];
        let normal = goal.goal.as_ref().and_then(|shown| shown.normal.clone());
        let forms = format!("{:?} {:?} {:?}", goal.computed, normal, goal.normal_note);
        assert!(!forms.contains(ill_typed), "{name}: {forms}");
        assert!(!forms.contains("internal error"), "{name}: {forms}");
        assert_eq!(decl(&c, name).status, Status::HasHoles, "{name}");
    }
    assert!(
        !format!("{:?}", goals(&c, "b1")).contains("elim "),
        "{:?}",
        goals(&c, "b1")
    );
}

/// At an indexed family a match that is compiled after the literature applies its eliminator to the index once more, and to a `Prim.refl` for each index equation:
/// `vlen.@elim n xs n Prim.refl`. Such an application is the call only if it has the index in the place of the copy and `Prim.refl` in the place of the proof. Here the function's eliminator is written
/// by hand, as the new compiler makes it, at other arguments. (Each goal also holds a call that fires, so that its task has unfolded the function.)
#[test]
fn an_eliminator_at_an_indexed_family_is_the_call_only_at_the_index_again_and_at_refl() {
    let len = "(elim xs as (λ y x'. (n' : ℕ) → Prim.Id ℕ y n' → ℕ) [ vnil ↦ λ n' q. elim q as (λ n'' q'. ℕ) [ Prim.refl ↦ zero ] | vcons {n = n'} x' (xs' → hxs) ↦ λ n'' q. elim q as (λ n3 q'. ℕ) [ Prim.refl ↦ suc (hxs n' Prim.refl) ] ])";
    let sum = "(elim xs as (λ y x'. (n' : ℕ) → Prim.Id ℕ y n' → ℕ → ℕ) [ vnil ↦ λ n' q a'. (elim q as (λ n'' q'. ℕ → ℕ) [ Prim.refl ↦ λ a''. a'' ]) a' | vcons {n = n'} x' (xs' → hxs) ↦ λ n'' q a'. (elim q as (λ n3 q'. ℕ → ℕ) [ Prim.refl ↦ λ a''. hxs n' Prim.refl (plus x' a'') ]) a' ])";
    let c = check(&format!(
        "abbrev vlen : {{n : ℕ}} → Vec ℕ n → ℕ
vlen vnil = zero
vlen (vcons x xs) = suc (vlen xs)

abbrev vsum : {{n : ℕ}} → Vec ℕ n → ℕ → ℕ
vsum vnil a = a
vsum (vcons x xs) a = vsum xs (plus x a)

p1 : (P : ℕ → Type 0) {{n : ℕ}} (x : ℕ) (xs : Vec ℕ n) → P (vlen (vcons x xs))
p1 P x xs = ?

p2 : (P : ℕ → Type 0) {{n : ℕ}} (x a : ℕ) (xs : Vec ℕ n) → P (vsum (vcons x xs) a)
p2 P x a xs = ?

-- at the index and at Prim.refl: the call
c0 : {{n : ℕ}} (xs : Vec ℕ n) → {len} n Prim.refl ≡ vlen (vcons zero xs)
c0 {{n}} xs = ?

-- what only computes to Prim.refl: the call, once it has computed
c1 : {{n : ℕ}} (xs : Vec ℕ n) → {len} n (let z : Prim.Id ℕ n n = Prim.refl in z) ≡ vlen (vcons zero xs)
c1 {{n}} xs = ?

-- another variable in the place of the index's copy
g1 : {{n : ℕ}} (xs : Vec ℕ n) (m : ℕ) (p : Prim.Id ℕ n m) → {len} m p ≡ vlen (vcons zero xs)
g1 {{n}} xs m p = ?

-- the copy, and a variable in the place of Prim.refl
g2 : {{n : ℕ}} (xs : Vec ℕ n) (q : Prim.Id ℕ n n) → {len} n q ≡ vlen (vcons zero xs)
g2 {{n}} xs q = ?

-- the copy and a later argument change places
g3 : {{n : ℕ}} (xs : Vec ℕ n) (a : ℕ) (p : Prim.Id ℕ n a) → {sum} a p n ≡ vsum (vcons zero xs) a
g3 {{n}} xs a p = ?
"
    ));
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone().unwrap_or_default();
    assert_eq!(computed("p1"), "P (suc (vlen xs))");
    assert_eq!(computed("p2"), "P (vsum xs (plus x a))");
    assert_eq!(computed("c0"), "vlen xs ≡ suc (vlen xs)");
    assert_eq!(computed("c1"), "vlen xs ≡ suc (vlen xs)");
    for name in ["g1", "g2", "g3"] {
        let normal = &goals(&c, name)[0].1;
        for form in [&computed(name), normal] {
            let left = form.split(" [ ").next().unwrap_or_default();
            assert!(left.contains("(elim xs as "), "{name}: {form}");
        }
    }
}

/// Checks that the stated, computed and normal forms of each declaration's first goal are admitted when pasted back at its hole, which must end its clause. A form that holds an unsolved `?N`
/// is skipped.
fn every_form_reads_back(text: &str, c: &Checked) {
    for d in c.decls.iter().filter(|d| !d.goals.is_empty()) {
        let shown = d.goals[0].goal.as_ref().expect("a type");
        let forms = [
            Some(&shown.glued),
            d.goals[0].computed.as_ref(),
            shown.normal.as_ref(),
        ];
        let clause = (text.lines())
            .find(|l| l.starts_with(&format!("{} ", d.name)) && l.ends_with('?'))
            .expect("the clause");
        for form in forms.into_iter().flatten().filter(|f| !f.contains('?')) {
            let probe = format!("(let hh : {form} = ? in hh)");
            let pasted = check(&text.replace(clause, &clause.replace('?', &probe)));
            let d = decl(&pasted, &d.name);
            assert!(d.errors.is_empty(), "{form}: {}", refusal(d));
        }
    }
}

/// A call that is stuck at a split beneath the first, at an indexed family or with an argument whose type mentions what is matched, is read off the eliminator's closure: its arguments are
/// found to have their declared types, and the evaluator confirms it.
#[test]
fn a_call_that_is_stuck_at_an_inner_split_is_typed_by_its_values_and_shown() {
    const TEXT: &str = "data Ty : Type 0 where
  nat bool : Ty

data Ex : Ty → Type 0 where
  tru : Ex bool
  zer : Ex nat
  cond : {t : Ty} → Ex bool → Ex t → Ex t → Ex t
  isz : Ex nat → Ex bool

-- stuck at the inner pattern; nothing there mentions `x`
abbrev second : {n : ℕ} → Vec ℕ (suc (suc n)) → ℕ
second (vcons x (vcons y r)) = y

ga : (P : ℕ → Type 0) (n x : ℕ) (v : Vec ℕ (suc n)) → P (second (vcons x v))
ga P n x v = ?

-- the recursive call that a clause has left fires on its first argument and waits on its second
abbrev dot : {n : ℕ} → Vec ℕ n → Vec ℕ n → ℕ
dot vnil vnil = zero
dot (vcons x v) (vcons y w) = suc (dot v w)

gb : (P : ℕ → Type 0) (n x : ℕ) (v : Vec ℕ n) (w : Vec ℕ (suc n)) → P (dot (vcons x (vcons x v)) (vcons x w))
gb P n x v w = ?

-- the index is no variable
abbrev hd : {n : ℕ} → Vec ℕ (suc n) → ℕ
hd (vcons x v) = x

abbrev hd2 : {n : ℕ} → Vec ℕ (suc (suc n)) → ℕ
hd2 (vcons x v) = suc (hd v)

gc : (P : ℕ → Type 0) (n x : ℕ) (v : Vec ℕ (suc n)) → P (hd2 (vcons x v))
gc P n x v = ?

-- by a hypothesis that is handed on
abbrev opt : {t : Ty} → Ex t → Ex t
opt tru = tru
opt zer = zer
opt (isz a) = isz (opt a)
opt (cond tru a b) = opt a
opt (cond (isz c) a b) = cond (opt (isz c)) (opt a) (opt b)
opt (cond (cond c d e) a b) = cond (opt (cond c d e)) (opt a) (opt b)

gd : (t : Ty) (P : Ex t → Type 0) (c d e : Ex bool) (a b : Ex t) → P (opt (cond (cond c d e) a b))
gd t P c d e a b = ?

-- through the memo
abbrev opm : {t : Ty} → Ex t → Ex t
opm tru = tru
opm zer = zer
opm (isz a) = isz (opm a)
opm (cond tru a b) = opm a
opm (cond (isz c) a b) = cond (isz (opm c)) (opm a) (opm b)
opm (cond (cond c d e) a b) = cond (opm (cond c d e)) (opm a) (opm b)

ge : (t : Ty) (P : Ex t → Type 0) (c d e : Ex bool) (a b : Ex t) → P (opm (cond (cond c d e) a b))
ge t P c d e a b = ?

-- an argument whose type hangs on the index is handed from split to split
abbrev zip3 : {n : ℕ} → Vec ℕ n → Vec ℕ n → Vec ℕ n → ℕ
zip3 vnil vnil vnil = zero
zip3 (vcons x u) (vcons y v) (vcons z w) = suc (zip3 u v w)

gf : (P : ℕ → Type 0) (n x : ℕ) (u : Vec ℕ n) (v w : Vec ℕ (suc n)) → P (zip3 (vcons x (vcons x u)) (vcons x v) (vcons x w))
gf P n x u v w = ?

-- at a plain type, with an argument whose type mentions what is matched
NE : L ℕ → Type 0
NE nil = L ℕ
NE (cons a l) = ℕ

ne : (a : ℕ) (l : L ℕ) → NE (cons a l)
unfolding NE
ne a l = a

abbrev lst : (l : L ℕ) → NE l → ℕ
lst nil h = zero
lst (cons a nil) h = a
lst (cons a (cons b l)) h = lst (cons b l) (ne b l)

gg : (P : ℕ → Type 0) (a b : ℕ) (l : L ℕ) (h : NE (cons a (cons b l))) → P (lst (cons a (cons b l)) h)
gg P a b l h = ?

-- an `elim` that a clause's right-hand side writes stays: the clause has fired
abbrev pick : {n : ℕ} → Vec ℕ n → ℕ
pick vnil = zero
pick (vcons x v) = elim x [ zero ↦ pick v | suc k ↦ k ]

gh : (P : ℕ → Type 0) (n x : ℕ) (v : Vec ℕ n) → P (pick (vcons x v))
gh P n x v = ?
";
    let c = check(TEXT);
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(computed("ga"), None);
    for (name, shown) in [
        ("gb", "P (suc (dot (vcons x v) w))"),
        ("gc", "P (suc (hd v))"),
        ("gd", "P (cond (opt (cond c d e)) (opt a) (opt b))"),
        ("ge", "P (cond (opm (cond c d e)) (opm a) (opm b))"),
        ("gf", "P (suc (zip3 (vcons x u) v w))"),
        ("gg", "P (lst (cons b l) (ne b l))"),
        (
            "gh",
            "P (elim x as (λ x'. ℕ) [ zero ↦ pick v | suc k ↦ k ])",
        ),
    ] {
        assert_eq!(computed(name).as_deref(), Some(shown), "{name}");
    }
    every_form_reads_back(TEXT, &c);
}

/// In a type as stated no closure is at hand. The match on terms knows an eliminator inside a case, and a component of a memo at a constructor, if the term tells the whole call.
#[test]
fn an_inner_split_and_a_memos_component_are_shown_as_calls_in_a_stated_type() {
    const TEXT: &str = "abbrev two : ℕ → ℕ → ℕ
two zero m = m
two (suc n) zero = n
two (suc n) (suc m) = suc (two n m)

ga : (n m : ℕ) → two (suc (suc n)) (suc m) ≡ suc zero
ga n m = ap suc ?

abbrev init : L ℕ → L ℕ
init nil = nil
init (cons a nil) = nil
init (cons a (cons b l)) = cons a (init (cons b l))

gb : (a b : ℕ) (l : L ℕ) → init (cons a (cons b l)) ≡ cons a nil
gb a b l = ap (cons a) ?

NE : L ℕ → Type 0
NE nil = L ℕ
NE (cons a l) = ℕ

ne : (a : ℕ) (l : L ℕ) → NE (cons a l)
unfolding NE
ne a l = a

abbrev lst : (l : L ℕ) → NE l → ℕ
lst nil h = zero
lst (cons a nil) h = a
lst (cons a (cons b l)) h = suc (lst (cons b l) (ne b l))

gc : (a b : ℕ) (l : L ℕ) (h : NE (cons a (cons b l))) → lst (cons a (cons b l)) h ≡ suc zero
gc a b l h = ap suc ?

abbrev hd : {n : ℕ} → Vec ℕ (suc n) → ℕ
hd (vcons x v) = x

abbrev sm : (n : ℕ) → Vec ℕ n → ℕ
sm zero v = zero
sm (suc n) (vcons x v) = suc (sm n v)

gd : (n x : ℕ) (v : Vec ℕ (suc n)) → sm (suc (suc n)) (vcons x v) ≡ suc zero
gd n x v = ap suc ?

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

ge : (n : ℕ) → half (suc (suc n)) ≡ suc zero
ge n = ap suc ?

gf : (n : ℕ) → half (suc (suc (suc n))) ≡ suc zero
gf n = ap suc ?

abbrev evens : {n : ℕ} → Vec ℕ n → ℕ
evens vnil = zero
evens (vcons x vnil) = x
evens (vcons x (vcons y r)) = suc (evens r)

gg : (n x y : ℕ) (r : Vec ℕ n) → evens (vcons x (vcons y r)) ≡ suc zero
gg n x y r = ap suc ?

abbrev mutual
  pa : ℕ → ℕ
  pa zero = zero
  pa (suc zero) = zero
  pa (suc (suc n)) = suc (pb n)
  pb : ℕ → ℕ
  pb zero = suc zero
  pb (suc n) = pa n

gh : (n : ℕ) → pa (suc (suc n)) ≡ suc zero
gh n = ap suc ?

-- two constructors come to one eliminator: the term tells neither
data S : Type 0 where
  sl sr : ℕ → S
  up : S → S

abbrev both : S → ℕ → ℕ
both (sl n) zero = n
both (sl n) (suc m) = m
both (sr n) zero = n
both (sr n) (suc m) = m
both (up s) m = suc (both s m)

gi : (n m : ℕ) → both (up (sr n)) m ≡ suc zero
gi n m = ap suc ?

-- nothing in the eliminator tells the field
abbrev skip : S → ℕ → ℕ
skip (sl n) zero = zero
skip (sl n) (suc m) = m
skip (sr n) m = n
skip (up s) m = suc (skip s m)

gj : (n m : ℕ) → skip (up (sl n)) m ≡ suc zero
gj n m = ap suc ?
";
    let c = check(TEXT);
    for (name, shown) in [
        ("ga", "two (suc n) m ≡ 0"),
        ("gb", "init (cons b l) ≡ nil"),
        ("gc", "lst (cons b l) (ne b l) ≡ 0"),
        ("gd", "sm (suc n) v ≡ 0"),
        ("ge", "half n ≡ 0"),
        ("gf", "half (suc n) ≡ 0"),
        ("gg", "evens r ≡ 0"),
        ("gh", "pb n ≡ 0"),
        ("gi", "both (sr n) m ≡ 0"),
        ("gj", "skip (sl n) m ≡ 0"),
    ] {
        assert_eq!(goals(&c, name)[0].0, shown, "{name}");
        assert_eq!(decl(&c, name).goals[0].computed, None, "{name}");
    }
    every_form_reads_back(TEXT, &c);
}

/// A type that holds itself through a family of rows, as `Mu` does, is matched by `pattern abbrev`s. A memo's component at such a pattern's call, or at any name for a constructor, is the
/// recursive call, and the function's own eliminator, whose cases open records, is its call.
#[test]
fn a_function_over_patterns_of_a_family_is_shown_as_its_call() {
    let each = |line: &dyn Fn(usize) -> String| (0..8).map(line).collect::<String>();
    let text = format!(
        "data Part : Type 0 where\n  whole : Part\n  several : ℕ → Part

data Tag : Type 0 where\n  tn : Tag\n{}
abbrev Shape : Tag → Type 0\nShape tn = Unit {{0}}\n{}
abbrev kids : Tag → ℕ\nkids tn = zero\n{}
data Tree : Part → Type 0 where
  sup : (a : (t : Tag) × Shape t) → Tree (several (kids a.0)) → Tree whole
  none : Tree (several zero)
  more : {{n : ℕ}} → Tree whole → Tree (several n) → Tree (several (suc n))

pattern abbrev Nil : Tree whole\nNil = sup (tn, tt) none

{}abbrev All : Tree whole → Type 0\nAll Nil = Unit {{0}}\n{}
three : {{A B C : Type 0}} → A → B → C → A × B × C\nthree a b c = (a, b, c)

one : (x : ℕ) (l r : Tree whole) → All l → All (C3 x l r)\none x l r h = three refl h ?

wide : (x : ℕ) (l r : Tree whole) → All (C0 x l r) → All (C1 x l r) → All (C2 x l r) → All (C3 x l r)\nwide x = ?

abbrev odds : L ℕ → ℕ\nodds nil = zero\nodds (cons a nil) = a\nodds (cons a (cons b l)) = suc (odds l)

abbrev put : ℕ → L ℕ → L ℕ\nput a l = cons a l

two : (a b : ℕ) (l : L ℕ) → odds (put a (put b l)) ≡ suc zero\ntwo a b l = ap suc ?

data B : Type 0 where\n  tip : B\n  node : B → B → B

abbrev dag : B → B\ndag a0 = {}node a40 a40

abbrev left : B → ℕ\nleft tip = zero\nleft (node tip b) = zero\nleft (node (node a c) b) = suc (left a)

shared : (x : B) → left (dag x) ≡ suc zero\nshared x = (ap suc ?)

deep : (x y : ℕ) (l r s : Tree whole) → All l → All (C0 x l (C7 y r s))\ndeep x y l r s h = (refl, h, (refl, h, ?))

wrong : (x : ℕ) (l r : Tree whole) → All l → All (C3 x l r)\nwrong x l r h = (refl, h, tt)
",
        each(&|k| format!("  t{k} : Tag\n")),
        each(&|k| format!("Shape t{k} = ℕ × Unit {{0}}\n")),
        each(&|k| format!("kids t{k} = suc (suc zero)\n")),
        each(&|k| format!(
            "pattern abbrev C{k} : ℕ → Tree whole → Tree whole → Tree whole\nC{k} x l r = sup (t{k}, (x, tt)) (more l (more r none))\n\n"
        )),
        each(&|k| format!("All (C{k} x l r) = (x ≡ x) × All l × All r\n")),
        (0..40)
            .map(|k| format!("let a{} : B = node a{k} a{k} in ", k + 1))
            .collect::<String>(),
    );
    let c = check(&text);
    let stated = |name: &str| -> Vec<String> { goals(&c, name).into_iter().map(|g| g.0).collect() };
    assert_eq!(stated("one"), ["All r"]);
    // (beneath two patterns the stated type is no call: it is told computed, and cut short under the goal)
    let said = refusal(decl(&c, "deep"));
    assert!(
        said.contains("expected type `All r`, but this has type `All l`"),
        "{said}"
    );
    let shown = crate::report::goal_text(&decl(&c, "deep").goals[0]);
    assert!(shown.contains("⊢ All s") && shown.len() < 700, "{shown}");
    // (eight such calls: their eliminators are not read)
    let computed = decl(&c, "wide").goals[0]
        .computed
        .clone()
        .expect("computed");
    assert_eq!(computed.matches("All l × All r").count(), 4, "{computed}");
    assert_eq!(stated("two"), ["odds l ≡ 0"]);
    let said = refusal(decl(&c, "wrong"));
    assert!(said.contains("`All r`") && !said.contains("elim"), "{said}");
    // (what a name's `let`s share is not written out as a tree)
    assert!(stated("shared")[0].contains("(dag x)"));
    let but_that = text.split("shared :").next().expect("a text");
    every_form_reads_back(but_that, &check(but_that));
}

/// Where a hypothesis has come back, what the closure holds can make a call of the right value that is ill typed. It is not shown. Nor is a call taken from a term that only has the shape of an
/// eliminator or a memo.
#[test]
fn a_call_whose_values_do_not_have_the_declared_types_is_not_shown() {
    const TEXT: &str = "abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = L ℕ

-- the motive forgets the index, so the hypothesis comes back to a shorter vector with the first call's `n`
abbrev k1 : (n : ℕ) → Vec ℕ n → ℕ → ℕ
k1 n v m = elim v as (λ n' x. ℕ) [ vnil ↦ zero | vcons {n = k} a (w → h) ↦ elim w as (λ n' x. ℕ) [ vnil ↦ elim m as (λ _. ℕ) [ zero ↦ a | suc j ↦ j ] | vcons {n = j} b u ↦ suc h ] ]

ga : (P : ℕ → Type 0) (x y m : ℕ) → P (k1 (suc (suc zero)) (vcons x (vcons y vnil)) m)
ga P x y m = ?

-- the same call at the vector that the split is about: well typed, and it stays
gb : (P : ℕ → Type 0) (y m : ℕ) → P (k1 (suc zero) (vcons y vnil) m)
gb P y m = ?

-- what is eliminated has another index than the call would give it
abbrev k2 : (n : ℕ) → Vec ℕ n → ℕ
k2 n v = elim v as (λ n' x. ℕ) [ vnil ↦ n | vcons {n = k} a (w → h) ↦ suc h ]

gc : (P : ℕ → Type 0) (n x : ℕ) (w : Vec ℕ n) → P (k2 (suc n) (vcons x w))
gc P n x w = ?

-- a variable stays behind, of a type that mentions what the hypothesis gives anew
abbrev k3 : (n : ℕ) → T n → ℕ → ℕ
k3 n x m = elim n as (λ _. ℕ) [ zero ↦ elim m as (λ _. ℕ) [ zero ↦ zero | suc j ↦ j ] | suc (k → h) ↦ suc h ]

gd : (P : ℕ → Type 0) (x : L ℕ) (m : ℕ) → P (k3 (suc zero) x m)
gd P x m = ?

-- a field stays behind, whose type hangs on a parameter that mentions what is given anew
abbrev k4 : (n : ℕ) → L (T n) → ℕ → ℕ
k4 n l m = elim l as (λ _. ℕ) [ nil ↦ zero | cons a r ↦ elim n as (λ _. ℕ) [ zero ↦ elim m as (λ _. ℕ) [ zero ↦ zero | suc j ↦ j ] | suc (k → h) ↦ suc h ] ]

ge : (P : ℕ → Type 0) (x : L ℕ) (m : ℕ) → P (k4 (suc zero) (cons x nil) m)
ge P x m = ?

-- a function stays behind, whose type cannot be read off its value
abbrev k5 : (n : ℕ) → (T n → ℕ) → ℕ → ℕ
k5 n f m = elim n as (λ _. ℕ) [ zero ↦ elim m as (λ _. ℕ) [ zero ↦ zero | suc j ↦ j ] | suc (k → h) ↦ suc h ]

gf : (P : ℕ → Type 0) (m : ℕ) → P (k5 (suc zero) (λ l. zero) m)
gf P m = ?

-- what an inner eliminator eliminates, and its field, have types that speak of the first call's `n`, and the call would compute with it
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev uze : (n : ℕ) → T n → ℕ
uze zero x = dbl x
uze (suc n) x = zero

abbrev k6 : (n : ℕ) → L (T n) → ℕ → ℕ
k6 n l m = elim n as (λ _. ℕ) [ zero ↦ elim l as (λ _. ℕ) [ nil ↦ zero | cons a r ↦ elim m as (λ _. ℕ) [ zero ↦ uze n a | suc j ↦ j ] ] | suc (p → h) ↦ suc h ]

gh : (P : ℕ → Type 0) (m : ℕ) → P (k6 (suc zero) (cons nil nil) m)
gh P m = ?

-- so has what it hands on
abbrev k7 : (n : ℕ) → T n → ℕ → ℕ → ℕ
k7 n x m p = elim n as (λ _. ℕ) [ zero ↦ (elim m as (λ _. T n → ℕ) [ zero ↦ λ z. elim p as (λ _. ℕ) [ zero ↦ uze n x | suc j ↦ j ] | suc j ↦ λ z. zero ]) x | suc (k → h) ↦ suc h ]

gi : (P : ℕ → Type 0) (p : ℕ) → P (k7 (suc zero) nil zero p)
gi P p = ?

-- a term of the shape of an inner eliminator that no call has left: nothing in it ties the type of `k` and `x` to `n`
abbrev k8 : (n : ℕ) (g : ℕ → ℕ) (k : T n → ℕ) (x : T n) (m : ℕ) → ℕ
k8 n g k x zero = zero
k8 n g k x (suc zero) = k x
k8 n g k x (suc (suc i)) = g n

gj : (P : ℕ → ℕ → Type 0) (K : L ℕ → ℕ) (c : L ℕ) (G : ℕ → ℕ) (t y : ℕ) (w : T t → ℕ) (v : T t) → P (elim y as (λ _. ℕ) [ zero ↦ K c | suc i ↦ G t ]) (k8 t G w v (suc zero))
gj P K c G t y w v = ?

-- nor where `k x` is what the pattern computes to
abbrev k9 : (n : ℕ) → (T n → ℕ) → T n → ℕ → ℕ
k9 n k x m = elim m as (λ _. ℕ) [ zero ↦ zero | suc i ↦ elim i as (λ _. ℕ) [ zero ↦ (elim m as (λ _. T n → ℕ) [ zero ↦ k | suc j ↦ k ]) x | suc j ↦ dbl n ] ]

gk : (P : ℕ → ℕ → Type 0) (K : L ℕ → ℕ) (c : L ℕ) (t y : ℕ) (w : T t → ℕ) (v : T t) → P (elim y as (λ _. ℕ) [ zero ↦ K c | suc j ↦ dbl t ]) (k9 t w v (suc zero))
gk P K c t y w v = ?

abbrev k10 : (n : ℕ) → (T n → ℕ) → T n → ℕ → ℕ
k10 n k x zero = zero
k10 n k x (suc zero) = (Prim.J ℕ zero (λ _ _. T n → ℕ) k zero Prim.refl) x
k10 n k x (suc (suc i)) = dbl n

gl : (P : ℕ → ℕ → Type 0) (K : L ℕ → ℕ) (c : L ℕ) (t y : ℕ) (w : T t → ℕ) (v : T t) → P (elim y as (λ _. ℕ) [ zero ↦ K c | suc j ↦ dbl t ]) (k10 t w v (suc zero))
gl P K c t y w v = ?

-- a memo of another step, written by hand
abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

gg : (n : ℕ) → (ℕ.below {0} (λ _. ℕ) (λ y H. y) (suc (suc n))).1.0 ≡ half (suc (suc n))
gg n = ?
";
    let c = check(TEXT);
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    for (name, ill_typed) in [
        ("ga", "k1 2 (vcons {n = 0}"),
        ("gc", "k2 (suc n) w"),
        ("gd", "k3 0 x"),
        ("ge", "k4 0 (cons"),
        ("gf", "k5 0 "),
        ("gh", "k6 0 (cons"),
        ("gi", "k7 0 nil"),
        ("gj", "k8 t G K c"),
        ("gk", "k9 t K c"),
        ("gl", "k10 t K c"),
    ] {
        let forms = format!("{:?} {}", computed(name), goals(&c, name)[0].1);
        assert!(!forms.contains(ill_typed), "{name}: {forms}");
        assert_eq!(decl(&c, name).status, Status::HasHoles, "{name}: {forms}");
    }
    assert_eq!(computed("gb"), None);
    let stated = &goals(&c, "gg")[0].0;
    assert!(stated.starts_with("(ℕ.below "), "{stated}");
    every_form_reads_back(TEXT, &c);
}

/// A call's argument can be far longer than the eliminator, which need not hold it. Then the eliminator is shown, and the rest of the goal with it.
#[test]
fn a_call_whose_arguments_take_too_long_to_read_is_not_shown() {
    let c = check(
        "abbrev vr : (n : ℕ) → Vec ℕ n
vr zero = vnil
vr (suc n) = vcons zero (vr n)

abbrev dot : {n : ℕ} → Vec ℕ n → Vec ℕ n → ℕ
dot vnil vnil = zero
dot (vcons x v) (vcons y w) = suc (dot v w)

a : (x : ℕ) (w : Vec ℕ 150) → dot (vcons x (vr 150)) (vcons x w) ≡ x
a x w = ?
",
    );
    let computed = decl(&c, "a").goals[0].computed.clone().expect("a form");
    assert!(!computed.contains("not reached"), "{computed}");
    assert!(computed.contains("(elim "), "{computed}");
}

/// What the two tests below share: functions whose body is a written `elim`. With no motive it is compiled to `let x : ℕ = q in elim … x`, so the eliminator stands beneath a `let`.
const BENEATH_A_LET: &str = "record R : Type 0 where
  fst : ℕ
  snd : ℕ

abbrev pick : ℕ → ℕ → ℕ
pick c q = elim q [ zero ↦ c | suc (k → h) ↦ suc h ]

abbrev two : ℕ → ℕ → R
two c q = elim q [ zero ↦ record { fst = c ; snd = c } | suc (k → h) ↦ h ]

-- a `let` of the author's before it
abbrev ul : ℕ → ℕ → ℕ
ul c q = let z : ℕ = q in elim z [ zero ↦ c | suc (k → h) ↦ suc h ]

-- a `let` that a case mentions, before an `elim` with a motive
abbrev um : ℕ → ℕ → ℕ
um c q = let y : ℕ = suc c in elim q as (λ _. ℕ) [ zero ↦ y | suc (k → h) ↦ suc h ]

-- a `let` of another argument than the one that is eliminated
abbrev lc : ℕ → ℕ → ℕ
lc c q = let z : ℕ = c in elim q [ zero ↦ z | suc (k → h) ↦ suc h ]

-- a case mentions what is eliminated
abbrev mz : ℕ → ℕ
mz q = let z : ℕ = q in elim z as (λ _. ℕ) [ zero ↦ z | suc (k → h) ↦ suc h ]

-- what is eliminated is no argument of the function
abbrev nv : (ℕ → ℕ) → ℕ → ℕ
nv g q = elim (g q) [ zero ↦ q | suc (k → h) ↦ suc h ]

-- they come to `pick`'s eliminator, through `pick`
abbrev wr : ℕ → ℕ → ℕ
wr c q = let z : ℕ = q in pick c z

abbrev wd : ℕ → ℕ
wd q = pick q q

F : ℕ → ℕ
F n = ?

";

/// A function whose body is a written `elim q [ … ]` is shown as its call where no written call is left to keep: after a clause has fired, where the call is short of its last argument, and
/// where a component is taken of a call that is stuck on no variable. Each print, stated against what it was printed for, is admitted.
#[test]
fn a_written_elim_beneath_the_let_of_what_it_eliminates_is_shown_as_its_call() {
    let c = check(&format!(
        "{BENEATH_A_LET}p1 : (P : ℕ → Type 0) (c q : ℕ) → P (pick c (suc q))
p1 P c q = ?

p2 : (P : (ℕ → ℕ) → Type 0) (c : ℕ) → P (pick c)
p2 P c = ?

p3 : (P : ℕ → Type 0) (c n : ℕ) → P (two c (suc (F n))).fst
p3 P c n = ?

p4 : (P : ℕ → Type 0) (c q : ℕ) → P (ul c (suc q))
p4 P c q = ?

p5 : (P : ℕ → Type 0) (c q : ℕ) → P (um c (suc q))
p5 P c q = ?

p6 : (P : ℕ → Type 0) (c q : ℕ) → P (pick c q)
p6 P c q = ?

p7 : (P : ℕ → Type 0) (c q : ℕ) → P (lc c (suc q))
p7 P c q = ?

t1 : (c q : ℕ) → pick c (suc q) ≡ suc (pick c q)
t1 c q = refl

t2 : (c : ℕ) → pick c ≡ (λ q. pick c q)
t2 c = refl

t3 : (c n : ℕ) → (two c (suc (F n))).fst ≡ (two c (F n)).fst
t3 c n = refl

t4 : (c q : ℕ) → ul c (suc q) ≡ suc (ul c q)
t4 c q = refl

t5 : (c q : ℕ) → um c (suc q) ≡ suc (um c q)
t5 c q = refl

t7 : (c q : ℕ) → lc c (suc q) ≡ suc (lc c q)
t7 c q = refl
"
    ));
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone().unwrap_or_default();
    assert_eq!(computed("p1"), "P (suc (pick c q))");
    assert_eq!(goals(&c, "p2")[0].1, "P (λ q. pick c q)");
    assert_eq!(computed("p3"), "P (two c (F n)).fst");
    assert_eq!(computed("p4"), "P (suc (ul c q))");
    assert_eq!(computed("p5"), "P (suc (um c q))");
    assert_eq!(computed("p7"), "P (suc (lc c q))");
    assert_eq!(
        goals(&c, "p6")[0].1,
        "the normal form reads as the type does: `pick c q` computes no further: `pick` matches on `q`"
    );
    for name in ["t1", "t2", "t3", "t4", "t5", "t7"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {}", refusal(d));
    }
}

/// Near misses of the test above are not shown as the call that they miss. After `mz (suc q)` has fired, the eliminator that is left holds `suc q` in a case, where `mz q` would hold `q`. `nv` eliminates `g q`, which
/// is no argument of it. An eliminator that is written by hand with another case than `pick`'s is no call of `pick`. `wr` and `wd` come to an eliminator only through `pick`, a definition of
/// the author's that is not looked through: what they leave is shown as a call of `pick`, which it is.
#[test]
fn a_near_miss_of_a_written_elim_beneath_a_let_is_not_shown_as_that_call() {
    let c = check(&format!(
        "{BENEATH_A_LET}n1 : (P : ℕ → Type 0) (q : ℕ) → P (mz (suc q))
n1 P q = ?

n2 : (P : (ℕ → ℕ) → Type 0) (g : ℕ → ℕ) → P (nv g)
n2 P g = ?

n3 : (c q : ℕ) → elim q as (λ _. ℕ) [ zero ↦ c | suc (k → h) ↦ h ] ≡ pick c (suc q)
n3 c q = ?

n4 : (P : ℕ → Type 0) (c q : ℕ) → P (wr c (suc q))
n4 P c q = ?

n5 : (P : ℕ → Type 0) (q : ℕ) → P (wd (suc q))
n5 P q = ?

-- the call that `n1` must not show
t6 : (q : ℕ) → mz (suc q) ≡ suc (mz q)
t6 q = refl

t8 : (c q : ℕ) → wr c (suc q) ≡ suc (pick c q)
t8 c q = refl

t9 : (q : ℕ) → wd (suc q) ≡ suc (pick (suc q) q)
t9 q = refl
"
    ));
    for (name, shown, call) in [
        ("n1", "P (suc (elim q as (λ x. ℕ) [ zero ↦ suc q | ", "mz q"),
        (
            "n2",
            "P (λ q. elim (g q) as (λ x. ℕ) [ zero ↦ q | ",
            "nv g q",
        ),
        (
            "n3",
            "(elim q as (λ x. ℕ) [ zero ↦ c | suc (k → h) ↦ h ])",
            "pick c q ≡",
        ),
        ("n4", "P (suc (pick c q))", "wr c q"),
        ("n5", "P (suc (pick (suc q) q))", "wd q"),
    ] {
        let goal = &decl(&c, name).goals[0];
        let normal = goal.goal.as_ref().and_then(|shown| shown.normal.clone());
        let forms = format!("{:?} {:?}", goal.computed, normal);
        assert!(forms.contains(shown), "{name}: {forms}");
        assert!(!forms.contains(call), "{name}: {forms}");
    }
    assert_eq!(decl(&c, "t6").status, Status::Rejected);
    for name in ["t8", "t9"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {}", refusal(d));
    }
}

/// A function by clauses binds its eliminator at its root, `let f2.@elim = elim … in λ x v. f2.@elim x v`, so its cases stand in the value of a `let`. `f2` splits its first argument there, and in the
/// case for `lf` it goes two constructors down on the second, through `ℕ.rec_below`. That call is the function's own elimination under way, and is never what is shown: the goal computes on.
/// `gl` is its author's own: a `let` whose variable heads what follows, and whose value hands a λ to `ℕ.rec_below`. That λ is read where the variable stands, so it is seen that a clause has fired.
/// `wh` is a near miss: there a λ stands beneath the `let`, which is no binder of the function for the recognizer. It has no shape, and is shown as before.
#[test]
fn a_step_in_a_case_of_the_eliminator_that_the_root_binds_is_known() {
    let c = check(
        "data Tr : Type 0 where
  lf : Tr
  nd : Tr → Tr → Tr

f2 : Tr → ℕ → ℕ
f2 lf zero = suc zero
f2 lf (suc zero) = zero
f2 lf (suc (suc v)) = f2 lf v
f2 (nd a b) v = f2 a (suc v)

abbrev gl : ℕ → ℕ
gl x = let g : ℕ → ℕ = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ _. ℕ) [ zero ↦ zero | suc k ↦ k ]) in g x

abbrev wh : ℕ → ℕ → ℕ
wh c = let g : ℕ → ℕ = ℕ.rec_below {0} (λ _. ℕ) (λ y H. elim y as (λ _. ℕ) [ zero ↦ c | suc k ↦ k ]) in λ q. g q

g1 : (P : ℕ → Type 0) → P (f2 lf zero)
unfolding f2
g1 P = ?

g2 : (P : ℕ → Type 0) → P (f2 lf (suc zero))
unfolding f2
g2 P = ?

g3 : (P : ℕ → Type 0) (n : ℕ) → P (f2 lf (suc (suc n)))
unfolding f2
g3 P n = ?

g4 : (P : ℕ → Type 0) (c q : ℕ) → P (wh c q)
g4 P c q = ?

g5 : (P : ℕ → Type 0) (n : ℕ) → P (gl (suc n))
g5 P n = ?

t1 : f2 lf zero ≡ suc zero
unfolding f2
t1 = refl

t3 : (n : ℕ) → f2 lf (suc (suc n)) ≡ f2 lf n
unfolding f2
t3 n = refl
",
    );
    for (name, stated, computed) in [
        ("g1", "P (f2 lf 0)", "P 1"),
        ("g2", "P (f2 lf 1)", "P 0"),
        ("g3", "P (f2 lf (suc (suc n)))", "P (f2 lf n)"),
        ("g5", "P (gl (suc n))", "P n"),
    ] {
        let goal = &decl(&c, name).goals[0];
        assert_eq!(goals(&c, name)[0].0, stated, "{name}");
        assert_eq!(goal.computed.as_deref(), Some(computed), "{name}");
    }
    assert_eq!(
        goals(&c, "g4")[0].1,
        "P (elim q as (λ x. ℕ) [ zero ↦ c | suc k ↦ k ])"
    );
    for name in ["t1", "t3"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {}", refusal(d));
    }
}

/// The read-back keeps a call of its own for a stuck value only where it is told that the display will not show the value's eliminators as calls.
/// Of a projection that is no component of the function's own, `(gv v).1`, it was told so at once. But the display, which is told no call for the whole either, goes on beneath the
/// projection and names `gv v`. Now the answer goes on too. (On the no, the last call on the way was kept: at an indexed family that is the `Prim.J` of the function's own step,
/// `(Prim.J ℕ n (λ n' q. ℕ × ℕ) (gv v) n Prim.refl).1`.)
///
/// And an argument that the match finds beneath binders of the eliminator, which it does not mention, is handed to the copier as a term of the place, so that it tells what an argument tells: `map f xs`,
/// not `map {A = A} {B = B} f xs`. It is still the match's call, so it is said what the function matches on. The λs that the match makes for `f x` in the function's text go again where they only
/// apply a definition: `map entry xs`.
#[test]
fn a_call_beneath_a_projection_and_an_argument_from_beneath_binders_are_shown() {
    let c = check(
        "abbrev gv : {n : ℕ} → Vec ℕ n → ℕ × ℕ
gv vnil = (zero, zero)
gv (vcons x vnil) = (x, zero)
gv (vcons x (vcons y v)) = gv v

abbrev uv : {n : ℕ} → Vec ℕ n → ℕ
uv vnil = zero
uv (vcons x v) = (gv v).1

v1 : {n : ℕ} (x : ℕ) (v : Vec ℕ n) → uv (vcons x v) ≡ zero
v1 x v = ?

pv1 : {n : ℕ} (x : ℕ) (v : Vec ℕ n) → uv (vcons x v) ≡ (gv v).1
pv1 x v = refl

abbrev g2 : ℕ → (ℕ × ℕ) × ℕ
g2 zero = ((zero, zero), zero)
g2 (suc n) = ((n, n), n)

v2 : (P : ℕ → Type 0) (n : ℕ) → P (g2 n).0.1
v2 P n = ?

abbrev g3 : ℕ → (ℕ → ℕ) × ℕ
g3 zero = (λ k. k, zero)
g3 (suc n) = (λ k. n, n)

v3 : (P : ℕ → Type 0) (n k : ℕ) → P ((g3 n).0 k)
v3 P n k = ?

-- a near miss: what stands beneath the projection is no function's eliminator
abbrev w4 : ℕ → ℕ
w4 n = (elim n as (λ _. ℕ × ℕ) [ zero ↦ (zero, suc zero) | suc (k → h) ↦ (k, k) ]).1

v4 : (P : ℕ → Type 0) (n : ℕ) → P (suc (w4 n))
v4 P n = ?

map : {A B : Type 0} → (A → B) → L A → L B
map f nil = nil
map f (cons x xs) = cons (f x) (map f xs)

m : {A B : Type 0} (f : A → B) (x : A) (xs : L A) → map f (cons x xs) ≡ nil
unfolding map
m f x xs = ?

pm : {A B : Type 0} (f : A → B) (x : A) (xs : L A) → map f (cons x xs) ≡ cons (f x) (map f xs)
unfolding map
pm f x xs = refl

e3 : {A B : Type 0} (f : A → B) (xs : L A) → map f xs ≡ nil
unfolding map
e3 f xs = ?

entry : ℕ → ℕ × ℕ
entry n = (n, n)

e5 : (x : ℕ) (xs : L ℕ) → map entry (cons x xs) ≡ nil
unfolding map
e5 x xs = ?

pe5 : (x : ℕ) (xs : L ℕ) → map entry (cons x xs) ≡ cons (entry x) (map entry xs)
unfolding map
pe5 x xs = refl

-- a λ that does more than apply a definition stays, made of what stands in the case
e6 : (k x : ℕ) (xs : L ℕ) → map (λ y. plus y k) (cons x xs) ≡ nil
unfolding map
e6 k x xs = ?

vl : {A B : Type 0} {n : ℕ} → (A → B) → Vec A n → ℕ
vl f vnil = zero
vl f (vcons x xs) = vl f xs

e2 : {A B : Type 0} {n : ℕ} (f : A → B) (x : A) (xs : Vec A n) → vl f (vcons x xs) ≡ zero
unfolding vl
e2 f x xs = ?
",
    );
    let normal = |name: &str| goals(&c, name)[0].1.clone();
    assert_eq!(normal("v1"), "Path ℕ (gv v).1 0");
    // (it is the match that tells these now, so it is said what the function matches on)
    for (name, call, function) in [("v2", "g2 n", "g2"), ("v3", "g3 n", "g3")] {
        let note = format!(
            "the normal form reads as the type does: `{call}` computes no further: `{function}` matches on `n`"
        );
        assert_eq!(normal(name), note);
    }
    assert!(normal("v4").contains("(elim n as "), "{}", normal("v4"));
    assert_eq!(normal("m"), "Path (L B) (cons (f x) (map f xs)) nil");
    assert_eq!(normal("e3"), "Path (L B) (map f xs) nil");
    assert_eq!(
        decl(&c, "e3").goals[0].normal_note.as_deref(),
        Some("`map f xs` computes no further: `map` matches on `xs`")
    );
    assert_eq!(normal("e2"), "Path ℕ (vl f xs) 0");
    assert!(normal("e5").contains("(map entry xs)"), "{}", normal("e5"));
    assert!(
        normal("e6").contains("(λ x'. plus x' k) xs)"),
        "{}",
        normal("e6")
    );
    for name in ["pv1", "pm", "pe5"] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::Admitted, "{name}: {}", refusal(d));
    }
}

/// A record that the match has opened is written by what the text may name: a component by its label, whatever another record hides under that label, and a record with a private field by its
/// name, where the place has its type. Each goal is pasted at its hole.
#[test]
fn an_opened_record_is_shown_by_what_the_text_may_name() {
    const LOW: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n
pub record R : Type 0 where\n  pub a : ℕ\n  pub b : ℕ\n\npub record S : Type 0 where\n  pub a : ℕ\n  b : ℕ\n
pub data E : ℕ → Type 0 where\n  ez : E zero\n\npub data D : ℕ → Type 0 where\n  d : (n : ℕ) → D n\n
pub data Same : ℕ → ℕ → Type 0 where\n  same : (n : ℕ) → Same n n\n
abbrev pub F : ℕ → Type 0\nF zero = R\nF (suc n) = S\n\nabbrev pub as_r : S → R\nas_r s = record { a = s.a; b = s.b }\n
abbrev pub Fam : S → Type 0\nFam s = elim s.a as (λ _. Type 0) [ zero ↦ ℕ → ℕ | suc k ↦ ℕ ]\n";
    let check = |text: String| {
        antt_terms::with_large_stack(move |stack| {
            let low = [("lib.Low".to_string(), LOW.to_string())];
            let options = CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            };
            let src = format!(
                "from lib.Low use ℕ, zero, suc, R, S, E, ez, D, Same, same, F, as_r, Fam\n\n{text}"
            );
            let modules = &mut MemoryModules(low.into_iter().collect());
            check_with(&src, "lib.App", modules, options)
        })
    };
    for (signature, left, shown, context) in [
        (
            "(p : F zero) (q : F (suc zero)) → E p.a → E q.a → D p.b",
            "p q ez ez",
            "D p.b",
            "p ≔ record {a = 0; b = p.b} : F 0  (computed: R)\nq : F 1  (computed: S)",
        ),
        (
            "(P : S → Type 0) (q : S) → E q.a → P q → P q",
            "P q ez x",
            "P q",
            "P : S → Type 0\nq : S\nx : P q",
        ),
        (
            "(P : S × ℕ → Type 0) (q : S × ℕ) → E q.0.a → P q",
            "P q ez",
            "P (q.0, q.1)",
            "P : S × ℕ → Type 0\nq : S × ℕ",
        ),
        (
            "(P : S → R → Type 0) (q : S) → E q.a → P q (as_r q)",
            "P q ez",
            "P q (as_r q)",
            "P : S → R → Type 0\nq : S",
        ),
        // (a part of another record stands in it)
        (
            "(P : F (suc zero) → Type 0) (p : F zero) (q : F (suc zero)) → E p.b → Same p.a q.a → P q",
            "P p q ez (same _)",
            "P q",
            "P : F 1 → Type 0  (computed: S → Type 0)\np ≔ record {a = q.a; b = 0} : F 0  (computed: R)\nq : F 1  (computed: S)",
        ),
        // (the private field is solved too)
        (
            "(P : S → Type 0) (n : ℕ) (q : S) → E q.a → Same n (as_r q).b → P q",
            "P n q ez (same _)",
            "P q",
            "P : S → Type 0\nn : ℕ\nq : S",
        ),
    ] {
        let text = |hole: &str| format!("f : {signature}\nf {left} = {hole}\n");
        let c = check(text("?"));
        assert_eq!(goals(&c, "f")[0].0, shown);
        assert_eq!(decl(&c, "f").goals[0].context_text(), context);
        let pasted = check(text(&format!("let h : {shown} = ? in h")));
        assert!(decl(&pasted, "f").errors.is_empty(), "{shown}");
    }
    // a normal form goes by the value, and does not take a record of another type for the name
    let normal = |ty: &str| {
        let text = format!("f : (P : R → Type 0) (q : S) → E q.a → {ty}\nf P q ez = ?\n");
        goals(&check(text), "f").remove(0).1
    };
    assert_eq!(normal("Fam q"), "ℕ → ℕ");
    assert_eq!(
        normal("P (as_r q)"),
        "P record {a = 0; b = q.‹private lib.Low.S.b›}"
    );
}

/// What a goal shows at a leaf can be written there: a component of a variable that the match opened is its projection, and a hypothesis at arguments that
/// no call writes is the call at those. Each row: the function with `#` for a type at the hole's place, the type, what the goal shows, and its context. What is shown, pasted there, converts with the type.
#[test]
fn a_goal_at_a_leaf_is_read_when_pasted() {
    const OVER: &str = "data D : ℕ → Type 0 where\n  d : (n : ℕ) → D n\n\ndata E : ℕ → Type 0 where\n  ez : E zero\n\nrecord R : Type 0 where\n  fst : ℕ\n  snd : ℕ\n\nrecord Pr (A B : Type 0) : Type 0 where\n  l : A\n  r : B\n\ndata W : Type 0 where\n  wz : W\n  lim : (ℕ → W) → W\n\ndata A : ℕ → Type 0 where\n  acc : (x : ℕ) → ((y : ℕ) → D y → A y) → A x\n\n";
    let under = |call: &str| format!("let r : (ℕ → ℕ) → ℕ = λ k. {call} in let z : # = ? in zero");
    for (text, ty, shown, context) in [
        (
            "f : (p : ℕ × ℕ) → E p.0 → D p.1 → ℕ\nf p ez x = let z : # = ? in zero\n"
                .to_string(),
            "D p.1",
            "D p.1",
            &["p ≔ (0, p.1) : ℕ × ℕ", "x : D p.1"][..],
        ),
        // (the record type is what a call computes to)
        (
            "abbrev T : ℕ → Type 0\nT zero = R\nT (suc n) = ℕ\n\nf : (p : T zero) → E p.fst → ℕ\nf p ez = let z : # = ? in zero\n"
                .to_string(),
            "D p.snd",
            "D p.snd",
            &["p ≔ record {fst = 0; snd = p.snd} : T 0  (computed: R)"],
        ),
        // (the named hypothesis of a field that is a function)
        (
            "data T : Type 0 where\n  hub : (ℕ → T) → T\n\nf : T → ℕ\nf = elim [ hub (g → h) ↦ let z : # = ? in zero ]\n"
                .to_string(),
            "D (h zero)",
            "D (h 0)",
            &["g : ℕ → T", "h : ℕ → ℕ"],
        ),
        // (a variable is listed above the line that names it)
        (
            "data B : ℕ → Type 0 where\n  b : (x : ℕ) → D x → B x\n\nf : (x : ℕ) → B x → ℕ\nf _ (b x h) = let z : # = ? in zero\n"
                .to_string(),
            "D x",
            "D x",
            &["x : ℕ", "h : D x"],
        ),
        (
            "f : (p : ℕ × R) → E p.1.fst → ℕ\nf p ez = let z : # = ? in zero\n".to_string(),
            "D (plus p.0 p.1.snd)",
            "D (plus p.0 p.1.snd)",
            &["p ≔ (p.0, record {fst = 0; snd = p.1.snd}) : ℕ × R"],
        ),
        (
            format!(
                "f : (n m : ℕ) → ℕ\nf zero m = zero\nf (suc n) m = {}\n",
                under("f n (k m)")
            ),
            "D (r suc)",
            "D (f n (suc m))",
            &["n : ℕ", "m : ℕ", "r ≔ λ k. f n (k m) : (ℕ → ℕ) → ℕ"],
        ),
        (
            format!(
                "f : (m n : ℕ) → ℕ\nf m zero = zero\nf m (suc n) = {}\n",
                under("f (k m) n")
            ),
            "D (r suc)",
            "D (f (suc m) n)",
            &["n : ℕ", "m : ℕ", "r ≔ λ k. f (k m) n : (ℕ → ℕ) → ℕ"],
        ),
        (
            format!(
                "f : (n a b : ℕ) → ℕ\nf zero a b = zero\nf (suc n) a b = {}\n",
                under("f n (k a) (k a)")
            ),
            "D (r suc)",
            "D (f n (suc a) (suc a))",
            &[
                "n : ℕ",
                "a : ℕ",
                "b : ℕ",
                "r ≔ λ k. f n (k a) (k a) : (ℕ → ℕ) → ℕ",
            ],
        ),
        (
            format!(
                "f : (n m : ℕ) → ℕ\nf zero m = zero\nf (suc zero) m = zero\nf (suc (suc n)) m = {}\n",
                under("f n (k m)")
            ),
            "D (r suc)",
            "D (f n (suc m))",
            &["n : ℕ", "m : ℕ", "r ≔ λ k. f n (k m) : (ℕ → ℕ) → ℕ"],
        ),
        (
            "f : (p : Pr R ℕ) → E p.l.fst → ℕ\nf p ez = let z : # = ? in zero\n".to_string(),
            "D p.l.snd",
            "D p.l.snd",
            &["p ≔ record {l = record {fst = 0; snd = p.l.snd}; r = p.r} : Pr R ℕ"],
        ),
        // (an argument that is a defined name, with the value of another argument)
        (
            "f : (n m : ℕ) → ℕ\nf zero m = zero\nf (suc n) m = let r : (ℕ → ℕ) → ℕ = λ k. f n (k m) in let y : ℕ = n in let s : ℕ = f n y in let z : # = ? in zero\n".to_string(),
            "D (r suc)",
            "D (f n (suc m))",
            &["n : ℕ", "m : ℕ", "r ≔ λ k. f n (k m) : (ℕ → ℕ) → ℕ", "y ≔ n : ℕ", "s ≔ f n y : ℕ"],
        ),
        (
            format!(
                "f : W → ℕ → ℕ\nf wz m = zero\nf (lim g) m = {}\n",
                under("f (g (k m)) (k zero)")
            ),
            "D (r suc)",
            "D (f (g (suc m)) 1)",
            &["g : ℕ → W", "m : ℕ", "r ≔ λ k. f (g (k m)) (k 0) : (ℕ → ℕ) → ℕ"],
        ),
        (
            format!(
                "mutual\n  f : W → ℕ\n  f wz = zero\n  f (lim g) = {}\n  e : W → ℕ\n  e wz = zero\n  e (lim g) = f (g zero)\n",
                under("e (g (k zero))")
            ),
            "D (r suc)",
            "D (e (g 1))",
            &["g : ℕ → W", "r ≔ λ k. e (g (k 0)) : (ℕ → ℕ) → ℕ"],
        ),
        // (an argument that is solved by a field with no name gives the field its name)
        (
            format!(
                "f : (x : ℕ) → A x → ℕ\nf x (acc _ h) = {}\n",
                under("f (k x) (h (k x) (d (k x)))")
            ),
            "D (plus x (r suc))",
            "D (plus x (f (suc x) (h (suc x) (d (suc x)))))",
            &[
                "h : (y : ℕ) → D y → A y",
                "x : ℕ",
                "r ≔ λ k. f (k x) (h (k x) (d (k x))) : (ℕ → ℕ) → ℕ",
            ],
        ),
    ] {
        let goal = |ty: &str| {
            let c = check(&format!("{OVER}{}", text.replace('#', ty)));
            let g = &decl(&c, "f").goals[0];
            let lines = crate::report::context_lines(g);
            (
                g.goal_text(),
                lines
                    .iter()
                    .map(|l| l.trim().to_string())
                    .collect::<Vec<_>>(),
            )
        };
        let (found, lines) = goal(ty);
        assert_eq!(
            (&*found, lines),
            (shown, context.iter().map(|l| l.to_string()).collect()),
            "{text}"
        );
        // (a value of the shown type is one of the type that the text states)
        let stated = format!("{shown} → {ty} = λ w. w");
        let c = check(&format!("{OVER}{}", text.replace("# = ?", &stated)));
        assert_eq!(decl(&c, "f").status, Status::Admitted, "{text}");
    }
}

/// In a goal, the name that covers a case, or its projection, is written for the case's constructor wherever the place has the name's type. What is computed goes by the constructor, and shows
/// the name again if that leaves no field to show. Each goal in the table is pasted back. A refusal lists no context, and shows the constructor.
#[test]
fn a_name_that_covers_a_case_is_written_for_its_constructor() {
    const OVER: &str = "data S (A B : Type 0) : Type 0 where\n  l : A → S A B\n  r : S A B\n\ndata O {ℓ} (A : Type ℓ) : Type ℓ where\n  no : O A\n  so : A → O A\n\ndata B : ℕ → Type 0 where\n  b : (x : ℕ) → B x\n  c : (x : ℕ) → ℕ → B x\n\nabbrev to : S ℕ ℕ → S ℕ (O ℕ)\nto (l x) = l x\nto r = r\n\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev is_l : {A B : Type 0} → S A B → ℕ\nis_l (l x) = suc zero\nis_l r = zero\n\nabbrev Res : Type 0 → Type 0\nRes A = S (A → A) (ℕ × ℕ)\n\ng : Res ℕ → ℕ\ng s = zero\n\ndata C : Type 0 where\n  base : C\n  loop : (i : 𝕀) → C [ i = 0 ↦ base | i = 1 ↦ base ]\n\nboth : {A : Type 0} {a : A} → Id A a a → Id A a a → ℕ\nboth x y = zero\n\n";
    for (text, stated, computed, context) in [
        (
            "f : (n : ℕ) → Vec ℕ n → Id ℕ (dbl n) n\nf zero v = Prim.refl\nf n v = ?\n",
            "Id ℕ (dbl n) n",
            "Id ℕ (suc (suc (dbl x'))) (suc x')",
            &["x' : ℕ  (not in scope)", "n ≔ suc x' : ℕ", "v : Vec ℕ n"][..],
        ),
        (
            "f : (o : O (O ℕ)) → Id (O (O ℕ)) o o\nf = elim [ no ↦ Prim.refl | so no ↦ Prim.refl | p ↦ ? ]\n",
            "Id (O (O ℕ)) p p",
            "",
            &["x' : ℕ  (not in scope)", "p ≔ so (so x') : O (O ℕ)"],
        ),
        (
            "f : (s : S ℕ ℕ) → Id (S ℕ (O ℕ)) (to s) r\nf r = Prim.refl\nf s = ?\n",
            "Id (S ℕ (O ℕ)) (to s) r",
            "Id (S ℕ (O ℕ)) (l x) r",
            &["x : ℕ  (not in scope)", "s ≔ l x : S ℕ ℕ"],
        ),
        (
            "f : (s : S (ℕ → ℕ) (ℕ × ℕ)) → (n : ℕ) → Id ℕ (is_l s) (g s)\nf r = ?\nf s = ?\n",
            "ℕ → Id ℕ (is_l s) (g s)",
            "ℕ → Id ℕ 1 (g s)",
            &["x : ℕ → ℕ  (not in scope)", "s ≔ l x : S (ℕ → ℕ) (ℕ × ℕ)"],
        ),
        (
            "f : (p : ℕ × ℕ) → (w : B p.1) → Id (B p.1) w w\nf (zero , k) (b _) = Prim.refl\nf (suc n , k) w = Prim.refl\nf p w = ?\n",
            "Id (B p.1) w w",
            "",
            &[
                "x5 : ℕ  (not in scope)",
                "p ≔ (0, p.1) : ℕ × ℕ",
                "w ≔ c p.1 x5 : B p.1",
            ],
        ),
        (
            "f : (p : ℕ × S ℕ ℕ × ℕ) → Id ℕ (is_l p.1) p.2 → Id ℕ (dbl p.0) p.2\nf (zero , s , k) h = ?\nf (suc n , r , k) h = ?\nf p h = ?\n",
            "Id ℕ (dbl p.0) p.2",
            "Id ℕ (suc (suc (dbl n))) p.2",
            &[
                "n : ℕ  (not in scope)",
                "x5 : ℕ  (not in scope)",
                "p ≔ (suc n, l x5, p.2) : ℕ × S ℕ ℕ × ℕ",
                "h : Id ℕ (is_l p.1) p.2  (computed: Id ℕ 1 p.2)",
            ],
        ),
        (
            "f : (x : C) → Id C x x\nf base = Prim.refl\nf y = ?\n",
            "Id C y y",
            "",
            &[
                "i : 𝕀  (not in scope)",
                "y ≔ loop i : C",
                "boundary i = 0 ↦ Prim.refl | i = 1 ↦ Prim.refl",
            ],
        ),
        (
            "f : (s : S ℕ ℕ) → Id (S ℕ ℕ) s s → ℕ\nf r h = zero\nf s h = both ? h\n",
            "Id (S ℕ ℕ) s s",
            "",
            &[
                "x' : ℕ  (not in scope)",
                "s ≔ l x' : S ℕ ℕ",
                "h : Id (S ℕ ℕ) s s",
            ],
        ),
        (
            "f : (s t : S ℕ ℕ) → Id (S ℕ ℕ) s t → Id ℕ (is_l s) (suc zero)\nf r t e = ?\nf s t Prim.refl = ?\n",
            "Id ℕ (is_l s) 1",
            "Id ℕ 1 1",
            &[
                "x' : ℕ  (not in scope)",
                "s ≔ l x' : S ℕ ℕ",
                "t ≔ s : S ℕ ℕ",
            ],
        ),
    ] {
        let c = check(&format!("{OVER}{text}"));
        let last = goals(&c, "f").pop();
        assert_eq!(last, Some((stated.into(), computed.into())), "{text}");
        let lines = crate::report::context_lines(decl(&c, "f").goals.last().expect("a goal"));
        assert_eq!(lines.iter().map(|l| l.trim()).collect::<Vec<_>>(), context);
        let (before, after) = text.rsplit_once('?').expect("a hole");
        let pasted = format!("{OVER}{before}(let it : {stated} = ? in it){after}");
        assert_eq!(refusal(decl(&check(&pasted), "f")), "", "{pasted}");
    }
    let c = check(&format!(
        "{OVER}f : S ℕ ℕ → ℕ\nf r = zero\nf s = let k : Id (S ℕ (O ℕ)) (elim s as (λ t. S ℕ (O ℕ)) [ l y ↦ l y | r ↦ r ]) (to s) = ? in zero\n"
    ));
    assert_eq!(goals(&c, "f")[0].0, "Id (S ℕ (O ℕ)) (l x') (to s)");
    let c = check(&format!(
        "{OVER}abbrev Tower : ℕ → Type 0\nTower zero = ℕ\nTower (suc n) = Tower n × Tower n\n\nf : S ℕ ℕ → ℕ\nf r = zero\nf s = let k : Id (S ℕ (Tower 22)) (elim s as (λ t. S ℕ (Tower 22)) [ l y ↦ l y | r ↦ r ]) r = ? in zero\n"
    ));
    let steps = decl(&c, "f").steps.elaboration;
    assert!(steps < 10_000, "{steps} steps");
    // (the steps for one goal's lines are bounded: the last to be read show the constructor)
    let (wide, facts) = (["ℕ"; 100].join(" × "), "P s → ".repeat(300));
    let names: String = (0..300).map(|k| format!(" h{k}")).collect();
    let c = check(&format!(
        "{OVER}data P {{A : Type 0}} : A → Type 0 where\n\nf : (s : S ℕ ({wide})) → {facts}ℕ\nf r{names} = zero\nf s{names} = ?\n"
    ));
    let lines = crate::report::context_lines(&decl(&c, "f").goals[0]);
    let showing = |so: &str| lines.iter().filter(|l| l.contains(so)).count();
    let (named, not) = (showing(": P s"), showing("} (l x"));
    assert!(named > 0 && not > 0, "{named} {not}");
    let c = check(&format!(
        "{OVER}f : (s : S ℕ ℕ) → s ≡ s\nf r = refl\nf s = λ i. ?\n"
    ));
    let faces = decl(&c, "f").goals[0].boundary.iter();
    let values = faces.map(|face| face.term.as_ref().map(|value| &*value.glued));
    assert_eq!(values.collect::<Vec<_>>(), [Some("s"), Some("s")]);
    let c = check(
        "data T (A B : Type 0) : Type 0 where\n  pt : A → T A B\n  seg : (a : A) (i : 𝕀) → T A B [ i = 0 ↦ pt a | i = 1 ↦ pt a ]\n\nf : T ℕ ℕ → T ℕ (ℕ × ℕ)\nf (pt a) = pt a\nf y = ?\n",
    );
    let faces = decl(&c, "f").goals[0].boundary.iter();
    let values = faces.map(|face| face.term.as_ref().map(|value| &*value.glued));
    assert_eq!(values.collect::<Vec<_>>(), [Some("pt a"), Some("pt a")]);
    let c = check(&format!(
        "{OVER}data E (A : Type 0) : A → Type 0 where\n  e1 : (x : A) → E A x\n  e2 : (x : A) → E A x\n\ndata At {{A : Type 0}} : A → Type 0 where\n\non : (X : Type 0) → (i : 𝕀) → ([ i = 0 ] → X) → ℕ\non X i u = zero\n\nf : (i : 𝕀) (q : ◌≡◌ {{A = O ℕ}} no no) (d : E (O ℕ) (q i)) (u : O ℕ) → ℕ\nf i _ (e1 x) u = zero\nf i _ d no = zero\nf i _ d u = on (At {{A = E (O (O ℕ)) no}} (e2 no) → At u → At d) i ?\n"
    ));
    const UNDER: &str = "At {A = E (O (O ℕ)) no} (e2 no) → At u → At {A = E (O ℕ) no} (e2 no)";
    assert_eq!(goals(&c, "f")[0], (UNDER.into(), String::new()));
    let c = check(&format!(
        "{OVER}f : (n : ℕ) → Id ℕ (dbl n) n\nf zero = Prim.refl\nf n = Prim.refl\n"
    ));
    let words = refusal(decl(&c, "f"));
    assert!(words.contains("`dbl (suc x)`"), "{words}");
}

/// What was tried for a blank shows the call that waits on the blank, and not the eliminator that the call has come to.
#[test]
fn what_was_tried_for_a_blank_shows_the_call() {
    let c = check(
        "abbrev size : L ℕ → ℕ\nsize nil = zero\nsize (cons x xs) = suc (size xs)\n\nsame : (xs : L ℕ) (n : ℕ) → Id ℕ n (size xs) → ℕ\nsame xs n h = n\n\nf : (a n : ℕ) (rest : L ℕ) → Id ℕ n (size (cons a rest)) → ℕ\nf a n rest h = same _ _ h\n",
    );
    let tried = &decl(&c, "f").obligations[0].constraints[0];
    assert_eq!(
        [&*tried.lhs, &*tried.rhs],
        ["size (?0 a n rest h)", "size (cons a rest)"]
    );
}

/// A line that is too wide is laid out from its own type, also where a variable has moved above it.
#[test]
fn a_wide_line_behind_a_variable_that_moved_is_laid_out() {
    let wide = ["D x"; 40].join(" → ");
    let c = check(&format!(
        "data D : ℕ → Type 0 where\n  d : (n : ℕ) → D n\n\ndata B : ℕ → Type 0 where\n  b : (x : ℕ) → ({wide}) → B x\n\nf : (x : ℕ) → B x → ℕ\nf _ (b x h) = ?\n"
    ));
    let context = &decl(&c, "f").goals[0].context;
    let laid_out: Vec<_> = (context.iter())
        .map(|line| (&*line.name, line.ty_lines.is_some()))
        .collect();
    assert_eq!(laid_out, [("x", false), ("h", true)]);
}

/// At a path constructor's face the value that is wanted holds hypotheses, call or no call in the text. A goal's boundary and the refusal show each as the call.
#[test]
fn a_face_shows_a_hypothesis_as_the_call() {
    const OVER: &str = "data T : Type 0 where\n  inc : ℕ → T\n  squash : (a b : T) (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev flat : T → T → 𝕀 → T\nflat a b i = inc zero\n\n";
    for (text, [at_0, at_1], filled) in [
        (
            "f : T → T\nf (inc n) = inc n\nf (squash a b i) = #\n",
            ["f a", "f b"],
            "squash (f a) (f b) i",
        ),
        (
            "f : ℕ → T → ℕ → T\nf zero t m = t\nf (suc k) (inc n) m = inc m\nf (suc k) (squash a b i) m = #\n",
            ["f (suc k) a m", "f (suc k) b m"],
            "squash (f (suc k) a m) (f (suc k) b m) i",
        ),
        (
            "f : T → ℕ → T\nf (inc n) = λ m. inc m\nf (squash a b i) = #\n",
            ["f a", "f b"],
            "λ m. squash (f a m) (f b m) i",
        ),
    ] {
        let with = |body: &str| check(&format!("{OVER}{}", text.replace('#', body)));
        let lines = crate::report::context_lines(&decl(&with("?"), "f").goals[0]).join("\n");
        let boundary = format!("boundary i = 0 ↦ {at_0} | i = 1 ↦ {at_1}");
        assert!(
            lines.contains(&boundary) && !lines.contains("not in scope"),
            "{lines}"
        );
        assert_eq!(decl(&with(filled), "f").status, Status::Admitted, "{text}");
        let wrong = filled.replace("squash", "flat");
        let said = decl(&with(&wrong), "f").errors[0].message.to_string();
        assert!(said.contains(at_0), "{said}");
        assert!(!said.contains("what the recursive call on"), "{said}");
    }
    // two patterns of one path constructor, each dimension by its own name; and what the two values compute to, of a function that never calls itself
    for (text, wanted) in [
        (
            "f (squash (inc n) b i) = squash (f (inc n)) (f b) i\nf (squash (squash a c j) b i) = squash a b i\n",
            "on the face `j = 0` the case `f (squash (squash a c j) b i)` gives",
        ),
        (
            "f (squash a b i) = flat a b i\n",
            "`inc 0` (found) and `f a` (required)",
        ),
    ] {
        let c = check(&format!("{OVER}f : T → T\nf (inc n) = inc n\n{text}"));
        let said = decl(&c, "f").errors[0].message.to_string();
        assert!(said.contains(wanted), "{said}");
    }
}

/// A path that a case applies to its dimension is shown as it stands if it has the declared type. If the case needs every declared face, it stands where its type has those faces, and is
/// written out where not. Otherwise no call is shown. Each normal form is pasted at its hole.
#[test]
fn a_path_with_other_faces_than_the_declared_ones_is_written_out_or_no_call_is_shown() {
    const OVER: &str = "data Q : Type 0 where\n  pt : ℕ → Q\n  eq : (a : ℕ) (i : 𝕀) → Q [ i = 0 ↦ pt a | i = 1 ↦ pt a ]\n
data H : Type 0 where\n  hp : ℕ → H\n  hq : (a : ℕ) (i : 𝕀) → H [ i = 0 ↦ hp a ]\n
abbrev both : (f : ℕ → ℕ) (h : (a : ℕ) → f a ≡ f a) (q : Q) → ℕ\nboth f h (pt a) = f a\nboth f h (eq a i) = h a i\n
abbrev more : (f : ℕ → ℕ) (h : (a : ℕ) → f a ≡ zero) (q : H) → ℕ\nmore f h (hp a) = f a\nmore f h (hq a i) = h a i\n
abbrev half : (a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]\nhalf a = λ i. a\n
stays : (f : ℕ → ℕ) (a : ℕ) → f a ≡ f a\nstays f a = refl\n
abbrev Stays : (ℕ → ℕ) → Type 0\nStays f = (a : ℕ) → f a ≡ f a\n\nfolded : (f : ℕ → ℕ) → Stays f\nfolded f a = refl\n\n";
    let of_q = |f: &str, h: &str| {
        format!(
            "(q : Q) → P (both F e (pt zero)) (elim q as (λ _. ℕ) [ pt a ↦ {f} | eq a i ↦ {h} a i ])"
        )
    };
    let of_h = |h: &str| {
        format!(
            "(q : H) → P (more F z (hp zero)) (elim q as (λ _. ℕ) [ hp a ↦ F a | hq a i ↦ {h} a i ])"
        )
    };
    for (rest, shown) in [
        (of_q("F a", "e"), "(both F e q)"),
        (of_q("F a", "stays F"), "(both F (stays F) q)"),
        (of_q("F a", "folded F"), "(both F (folded F) q)"),
        (of_q("F a", "turned"), "(both F turned q)"),
        (of_q("a", "half"), "(both (λ a. a) (λ a. λ i. half a i) q)"),
        (of_h("z"), "(more F z q)"),
        (of_h("e"), "hq a i ↦ e a i ])"),
        (of_h("one"), "hq a i ↦ one a i ])"),
    ] {
        let text = |hole: &str| {
            format!(
                "{OVER}g : (P : ℕ → ℕ → Type 0) (F : ℕ → ℕ) (e : (a : ℕ) → F a ≡ F a) (z : (a : ℕ) → F a ≡ zero) (one : (a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ F a ]) \
                 (turned : (a : ℕ) → (i : 𝕀) → ℕ [ i = 1 ↦ F a | i = 0 ↦ F a ]) {rest}\ng P F e z one turned q = {hole}\n"
            )
        };
        let normal = goals(&check(&text("?")), "g").remove(0).1;
        assert!(normal.ends_with(shown), "{normal}");
        let pasted = check(&text(&format!("let h' : {normal} = ? in h'")));
        assert!(decl(&pasted, "g").errors.is_empty(), "{normal}");
    }
}

/// A stuck call of a `where` function is shown by the function's name where the text can write it, and pastes back.
#[test]
fn a_where_function_is_shown_by_its_name() {
    const BLOCK: &str = "  where
    len : {A : Type 0} → L A → ℕ\n    len nil = c\n    len (cons x l) = suc (len l)
    go : L ℕ → ℕ → ℕ\n    go nil a = a\n    go (cons x l) a = let b = plus a x in go l b
    map : (ℕ → ℕ) → L ℕ → L ℕ\n    map f nil = nil\n    map f (cons x l) = cons (f x) (map f l)
    fib : ℕ → ℕ\n    fib zero = c\n    fib (suc zero) = c\n    fib (suc (suc k)) = plus (fib k) (len l)
    app_at : (A : Type 0) → (A → ℕ) → A → L A → ℕ\n    app_at A k x nil = k x\n    app_at A k x (cons y l) = c\n";
    let text = |ty: &str, body: &str| {
        format!(
            "g : (P : ℕ → Type 0) (c : ℕ) (l : L ℕ) (u : ℕ → ℕ) (K : L ℕ → ℕ) → ℕ\ng P c l u K = let r : {ty} = {body} in c\n{BLOCK}"
        )
    };
    for (ty, binders, shown) in [
        ("P (len (cons c l))", "", "P (suc (len l))"),
        ("go (cons c l) 0 ≡ go l c", "", "go l (plus 0 c) ≡ go l c"),
        (
            "(k : L ℕ) → P (len (map u k))",
            "",
            "(k : L ℕ) → P (len (map u k))",
        ),
        ("P (fib c)", "", "P (fib c)"),
        // (a variable hides it; and the call might be ill typed, since nothing fixes the types of `K` and `l`)
        ("ℕ → P (len l)", "λ len. ", "P (elim l "),
        (
            "P (elim l as (λ _. ℕ) [ nil ↦ K l | cons y l ↦ c ])",
            "",
            "P (elim l ",
        ),
    ] {
        let goal = goals(&check(&text(ty, &format!("{binders}?"))), "g")
            .remove(0)
            .0;
        assert!(goal.starts_with(shown), "{goal}");
        let pasted = check(&text(ty, &format!("{binders}let h : {goal} = ? in h")));
        assert!(decl(&pasted, "g").errors.is_empty(), "{goal}");
    }
    for (body, words) in [
        ("refl", "expected type `len l ≡ c`"),
        ("search", "no proof of `len l ≡ c` was found"),
    ] {
        let refused = refusal(decl(&check(&text("len l ≡ c", body)), "g"));
        assert!(refused.contains(words), "{refused}");
        assert!(!refused.contains("A clause has fired"), "{refused}");
    }
    // (not where the name means a nearer function, which a call's own task is told too)
    let text = "f : (P : ℕ → Type 0) → ((k : ℕ) → P k → ℕ) → ℕ → ℕ
f P u j = j\n  where
    w : ℕ → ℕ\n    w zero = 0\n    w (suc k) = w k
    T : Type 0\n    T = P (w j)
    g : T\n    g = search\n      where
        w : ℕ → ℕ\n        w zero = 1\n        w (suc k) = let r : T = ? in k\n";
    let checked = check(text);
    assert!(goals(&checked, "f")[0].0.starts_with("P (elim j "));
    assert!(refusal(decl(&checked, "f")).contains("`P (elim j "));
    // (nor an escaped name under a binder, a name that antt made, a function of one variable twice; and no sentence says that a term reads as itself)
    let text = "record Pt : Type 0 where\n  x : ℕ\n
f : (P F : ℕ → Type 0) (u : (j : ℕ) → F j → ℕ) (K : (x y : ℕ) → F y) (p q : Pt) → ℕ → ℕ
f P F u K p q k =
  let r : («in» : ℕ) → P (v «in») = ? in let s : P x = ? in let t : P (w (λ x y. K y x) k) = ? in lem k
  where
    open (elim k as (λ _. Pt) [ zero ↦ p | suc j ↦ q ]) use x
    «in» : ℕ → ℕ\n    «in» zero = 0\n    «in» (suc j) = j
    v : ℕ → ℕ\n    v j = «in» j
    w : ((x y : ℕ) → F x) → ℕ → ℕ\n    w g zero = 0\n    w g (suc j) = u j (g j j)
    T : ℕ → Type 0\n    T zero = ℕ → ℕ\n    T (suc n) = ℕ
    lem : ℕ → ℕ\n    lem a = let h : T a → ℕ = #λ t. t 0 in a\n";
    let shown = goals(
        &check(&text.replace('#', "λ _. a in let h : (ℕ → ℕ) → ℕ = ")),
        "f",
    );
    let raw = |it: &(String, String)| it.0.contains("P (elim ");
    assert!(shown.len() == 3 && shown.iter().all(raw), "{shown:?}");
    let refused = refusal(decl(&check(&text.replace('#', "")), "f"));
    assert!(
        refused.contains("`T a`") && !refused.contains("reads"),
        "{refused}"
    );
    // (not in another clause, nor before it is declared)
    let text = "f : (P : ℕ → Type 0) → ℕ → ℕ → ℕ
f P zero k = w k\n  where
    early : P (elim k as (λ _. ℕ) [ zero ↦ 0 | suc j ↦ j ])\n    early = ?
    w : ℕ → ℕ\n    w zero = 0\n    w (suc j) = j
f P (suc n) k = let r : P (elim k as (λ _. ℕ) [ zero ↦ 0 | suc j ↦ j ]) = ? in k\n";
    let both = goals(&check(text), "f");
    assert!(both.len() == 2 && both.iter().all(|it| it.0.starts_with("P (elim k ")));
}

/// An eliminator that a function's shape fits is shown as its call only if the call is known to be well typed. Each function has an eliminator of its shape at arguments of
/// other types, which is not shown as the call, and one at arguments of the declared types, which is. Each normal form is pasted at its hole.
#[test]
fn a_call_is_shown_only_if_it_is_known_to_be_well_typed() {
    const OVER: &str = "data Bool : Type 0 where\n  false true : Bool\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = L ℕ\n\n\
        abbrev inner : (n : ℕ) (k : T n → ℕ) (r : ℕ) (m : ℕ) → ℕ\ninner n k r m = elim m as (λ _. ℕ) [ zero ↦ r | suc i ↦ n ]\n\n";
    const OF_T: &str = "(P : ℕ → ℕ → Type 0) (K : L ℕ → ℕ) (c : L ℕ) (t y : ℕ) (b : Bool) (w : T t → ℕ) (v : T t) → P";
    const BY_Y: &str = "elim y as (λ _. ℕ) [ zero ↦ # | suc i ↦ t ]";
    let by_b = format!("elim b as (λ _. ℕ) [ false ↦ {BY_Y} | true ↦ t ]");
    let pairs = "(P : ℕ → ℕ → Type 0) (q : ℕ × Bool) (t y : ℕ) (v : ℕ × T t) → P";
    let types = "(A C : Type 1) (B : Type 0) (h : B → A → B) (H : C → A → C) (P : (B → A → B) → (# → A → #) → Type 0) (y : ℕ) → P";
    // (the function; the goal's type up to the call, its binders, and the call that has the function read; the eliminator; what fills it at other types, and at the declared ones; the call then)
    for (function, (before, binders, read), elim, [other, declared], call) in [
        // a binder that is applied
        (
            "f : (n : ℕ) (k : T n → ℕ) (x : T n) (m : ℕ) → ℕ\nf n k x m = elim m as (λ _. ℕ) [ zero ↦ k x | suc i ↦ n ]",
            (OF_T, "P K c t y b w v", "f t w v zero"),
            BY_Y,
            ["K c", "w v"],
            "f t w v y",
        ),
        // one that is projected from
        (
            "f : (n : ℕ) (p : ℕ × T n) (m : ℕ) → ℕ\nf n p m = elim m as (λ _. ℕ) [ zero ↦ p.0 | suc i ↦ n ]",
            (pairs, "P q t y v", "f t v zero"),
            BY_Y,
            ["q.0", "v.0"],
            "f t v y",
        ),
        // a type in a function type, of another universe
        (
            "f : (A : Type 1) (B : Type 0) (h : B → A → B) (m : ℕ) → B → A → B\nf A B h m = elim m as (λ _. B → A → B) [ zero ↦ h | suc i ↦ h ]",
            (types, "A C B h H P y", "f A B h zero"),
            "elim y as (λ _. # → A → #) [ zero ↦ (#) | suc i ↦ (#) ]",
            ["C", "B"],
            "f A B h y",
        ),
        // an argument that an inner call never uses
        (
            "f : (n : ℕ) (k : T n → ℕ) (x : T n) (j : ℕ) (m : Bool) → ℕ\nf n k x j m = elim m as (λ _. ℕ) [ false ↦ inner n k (k x) j | true ↦ n ]",
            (OF_T, "P K c t y b w v", "f t w v zero false"),
            &*by_b,
            ["K c", "w v"],
            "f t w v y b",
        ),
        // a type that only the types of other arguments tell
        (
            "f : (A : Type 0) (k : A → ℕ) (x : A) (n m : ℕ) → ℕ\nf A k x n m = elim m as (λ _. ℕ) [ zero ↦ k x | suc i ↦ n ]",
            (
                "(P : ℕ → ℕ → Type 0) (C : Type 1) (J : C → ℕ) (d : C) (K : L ℕ → ℕ) (c : L ℕ) (t y : ℕ) → P",
                "P C J d K c t y",
                "f ℕ suc zero zero zero",
            ),
            BY_Y,
            ["J d", "K c"],
            "f _ K c t y",
        ),
    ] {
        for (filling, is_shown) in [(other, false), (declared, true)] {
            let ty = (format!("{before} ({read}) ({elim})").replace('#', filling))
                .replace("(C)", "H")
                .replace("(B)", "h");
            let text =
                |hole: &str| format!("{OVER}abbrev {function}\n\ng : {ty}\ng {binders} = {hole}\n");
            let normal = goals(&check(&text("?")), "g").remove(0).1;
            assert_eq!(
                normal.ends_with(&format!(" ({call})")),
                is_shown,
                "{normal}"
            );
            assert_eq!(normal.contains("elim "), !is_shown, "{normal}");
            let pasted = check(&text(&format!("let h' : {normal} = ? in h'")));
            assert!(decl(&pasted, "g").errors.is_empty(), "{normal}");
        }
    }
    // (a path with other faces than the declared ones, at a call at constructors)
    let text = format!(
        "{OVER}data Q : Type 0 where\n  pt : ℕ → Q\n  eq : (a : ℕ) (i : 𝕀) → Q [ i = 0 ↦ pt a | i = 1 ↦ pt a ]\n\n\
         abbrev half : (a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]\nhalf a = λ i. a\n\n\
         abbrev f : (b : Bool) (k : ℕ → ℕ) (h : (a : ℕ) → k a ≡ k a) (q : Q) → ℕ\nf true k h q = zero\nf false k h (pt a) = k a\nf false k h (eq a i) = h a i\n\n\
         g : (P : ℕ → ℕ → Type 0) (q : Q) → P (f false (λ a. a) (λ a i. a) (pt zero)) (elim q as (λ _. ℕ) [ pt a ↦ a | eq a i ↦ half a i ])\ng P q = ?\n"
    );
    assert!(goals(&check(&text), "g")[0].1.contains("elim q "));
    // (an honest call whose argument was applied: the one that is read off the closure is shown)
    let text = format!(
        "{OVER}abbrev f : (n : ℕ) (k : T n → ℕ) (x : T n) (m : ℕ) → ℕ\nf n k x zero = k x\nf n k x (suc i) = suc (plus n (f n k x i))\n\n\
         g : (P : ℕ → Type 0) (K : L ℕ → ℕ) (t y : ℕ) (cv : T t → L ℕ) (v : T t) → P (f t (λ z. K (cv z)) v (suc y))\ng P K t y cv v = ?\n"
    );
    assert_eq!(
        goals(&check(&text), "g")[0].1,
        "P (suc (plus t (f t (λ z. K (cv z)) v y)))"
    );
}

/// A probe under a catch-all is refused in one case. That is told under its first goal, and not again under a goal that the term fits.
#[test]
fn a_probes_refusal_is_told_under_its_first_goal() {
    let c = check(
        "data K : Type 0 where\n  a : K\n  b : K\n  c : K\n\nf : (k : K) → Id K k c\nf a = ?\nf k = {! Prim.refl !}\n",
    );
    let told = |g: &crate::report::Goal| g.probe.as_ref().and_then(|probe| probe.error.clone());
    let told: Vec<String> = decl(&c, "f").goals.iter().filter_map(told).collect();
    assert!(told[0].contains("This is the case `f b`"), "{told:?}");
    assert_eq!(
        told[1..],
        ["the term is refused at one of this hole's goals, as told under the first"]
    );
}

/// The cases of a catch-all that have one goal show it once.
#[test]
fn the_cases_that_have_one_goal_show_it_once() {
    const OVER: &str = "data K : Type 0 where\n  a : K\n  b : ℕ → K\n  c : K → K\n\n";
    for (text, contexts) in [
        (
            "f : K → K → ℕ\nf a a = zero\nf x y = ?\n",
            &[&[
                "x4 : ℕ  (not in scope)",
                "x ≔ a : K  (in the first of several cases with this goal)",
                "y ≔ b x4 : K  (in the first of several cases with this goal)",
            ][..]][..],
        ),
        ("f : K → ℕ\nf a = zero\nf _ = ?\n", &[&["_ : ℕ"]]),
        (
            "f : (k : K) → Id K k k\nf (b n) = Prim.refl\nf k = ?\n",
            &[&["k ≔ a : K"], &["x : K  (not in scope)", "k ≔ c x : K"]],
        ),
        // (a type that holds a blank is not computed)
        (
            "abbrev G : K → ℕ → Type 0\nG a n = ℕ\nG (b m) n = ℕ\nG (c j) n = K\n\nf : K → ℕ\nf a = zero\nf k = let z : G k _ = ? in zero\n",
            &[
                &["x' : ℕ  (not in scope)", "k ≔ b x' : K"],
                &["x' : K  (not in scope)", "k ≔ c x' : K"],
            ],
        ),
        // (and in both branches of a disjunction)
        (
            "f : 𝕀 → (K → ℕ) → ℕ\nf i g = hcom 0 1 zero [ (i = 0) ∨ (i = 1) ↦ j. let h : K → ℕ = elim [ a ↦ zero | k ↦ ? ] in zero ]\n",
            &[&[
                "i : 𝕀",
                "g : K → ℕ",
                "j : 𝕀",
                "x' : ℕ  (not in scope)",
                "k ≔ b x' : K  (in the first of several cases with this goal)",
                "given i = 0 ∨ i = 1",
            ]],
        ),
    ] {
        let c = check(&format!("{OVER}{text}"));
        let lines = |g| -> Vec<String> {
            let lines = crate::report::context_lines(g);
            lines.iter().map(|l| l.trim().to_string()).collect()
        };
        let shown: Vec<_> = decl(&c, "f").goals.iter().map(lines).collect();
        assert_eq!(shown, contexts, "{text}");
    }
}
