// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Named blocks: the names that antt makes in them, and what a line gives to their names.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const BASE: &str = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a
◌≡◌ {A = A} x y = Path A x y

abbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x
refl {x = x} = λ i. x

pub record Some : Type 0 where
  pub n : ℕ
";
const USE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some\n";
const LINE: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌, refl, Some
mod Line {ℓ} (a : ℕ) where

abbrev pub top : ℕ
top = a

pub mod X {κ} (b : ℕ) where
  abbrev pub f : ℕ → ℕ
  f zero = a
  f (suc _) = b

  abbrev pub T : Type ((ℓ ⊔ κ) + 1)
  T = Type ℓ → Type κ

  instance abbrev pub some : Some
  some = record { n = b }

  pub mod Y (c : ℕ) where
    abbrev pub g : ℕ
    g = f c

  pub from Y use g
";

fn run(entry: &str, more: &[(&str, &str)]) -> (Checked, String) {
    let all = [("lib.Base", BASE), ("lib.Line", LINE)];
    let all = all.iter().chain(more);
    let map = Map::from_iter(all.map(|(name, text)| (name.to_string(), text.to_string())));
    let entry = format!("{USE}{entry}");
    antt_terms::with_large_stack(move |stack| {
        let c = check_with(
            &entry,
            "lib.App",
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        );
        let print = antt_text::session::print_items(&c.globals, &c.own_items(), stack);
        (c, print.expect("it prints"))
    })
}

/// The kind and the words of the first refusal; empty if all is admitted.
fn refusal(text: &str) -> (String, String) {
    let (c, _) = run(text, &[]);
    if let Some(stopped) = &c.stopped {
        return ("stopped".into(), format!("{stopped:?}"));
    }
    let refused = c.decls.iter().find(|d| d.status != Status::Admitted);
    refused.map_or_else(Default::default, |d| match d.errors.first() {
        Some(e) => (e.kind.name(), e.words().replace("`X.", "`")),
        None => (d.status.name().into(), String::new()),
    })
}

#[track_caller]
fn admitted(text: &str) {
    assert_eq!(refusal(text), Default::default(), "{text}");
}

/// `$f` is a name of the block inside it, and `X$f` after it. The twin has `mod _`, and `X-f` for both.
fn twins(text: &str) -> [String; 2] {
    let named = text.replace("X$", "X.").replace('$', "");
    let dashed = (text.replace("X$", "$").replace('$', "X-")).replace("mod X", "mod _");
    [named, dashed]
}

#[track_caller]
fn as_its_twin(text: &str) -> String {
    let [named, dashed] = twins(text).map(|it| {
        admitted(&it);
        run(&it, &[]).1
    });
    let less = |it: &str| {
        let items = it
            .split("\n\n")
            .filter(|it| !it.contains("module.@generated"));
        let items = Vec::from_iter(items).join("\n\n");
        items.replace("X.", "").replace("X-", "")
    };
    assert_eq!(less(&named), less(&dashed), "{text}");
    named
}

#[test]
fn what_is_made_for_a_function_is_named_below_it() {
    let print = as_its_twin(
        "mod X (k : ℕ) where
  pub $add : ℕ → ℕ
  $add zero = k
  $add (suc n) = step ($add n)
    where
      step : ℕ → ℕ
      step m = suc m

  mutual
    pub $even : ℕ → ℕ
    $even zero = k
    $even (suc n) = $odd n
    pub $odd : ℕ → ℕ
    $odd zero = zero
    $odd (suc n) = $even n

  pub $at : $add zero ≡ k
  unfolding $add
  $at = refl

  pub $by : $even zero ≡ $even zero
  $by = unfold $even in refl {x = k}

add : ℕ → ℕ
add n = step n
  where
    step : ℕ → ℕ
    step m = X$add m m

after : X$add zero zero ≡ zero
unfolding X$add
after = refl

too : X$odd zero (suc zero) ≡ zero
unfolding X$even
too = refl
",
    );
    for name in ["X.add.@where.step", "@{X.add}", "@{X.even,X.odd}", "@{add}"] {
        assert!(print.contains(name), "{name}: {print}");
    }
}

#[test]
fn what_is_derived_for_a_type_is_named_below_it() {
    let print = as_its_twin(
        "mod X (A : Type 0) where
  pub data $L : Type 0 where
    $nil : $L
    $cons : A → $L → $L

  mutual
    pub data $E : Type 0 where
      $ez : $E
      $es : $O → $E
    pub data $O : Type 0 where
      $os : $E → $O

  pub data $C : Type 0 where
    $base : $C
    $loop : (i : 𝕀) → $C [ i = 0 ↦ $base | i = 1 ↦ $base ]

  pub record $R : Type 0 where
    pub it : $L
    pub same : it ≡ it

  pub $len : $L → ℕ
  $len $nil = zero
  $len ($cons _ l) = suc ($len l)

  pub $two : $L → ℕ
  $two $nil = zero
  $two ($cons _ $nil) = zero
  $two ($cons _ ($cons _ l)) = suc ($two l)

  pub $below : $L → Type 0
  $below l = $L.Below {0} (λ _. ℕ) l

  abbrev $mk : $L → $R
  $mk l = record { it = l; same = refl }

  open $mk $nil use it

  pub $opened : $L
  $opened = it

len : X$L ℕ → ℕ
len X$nil = zero
len (X$cons n l) = suc (len l)

depth : X$E ℕ → ℕ
depth e = elim e as (λ _. ℕ) (λ _. ℕ) [ X$ez ↦ zero | X$es (_ → h) ↦ suc h | X$os (_ → h) ↦ h ]

field : X$R ℕ → X$L ℕ
field r = r.it

apart : (l : X$L ℕ) → Id (X$L ℕ) l l → Type 0
apart l = X$L.NoConfusion {0} ℕ ℕ l l
",
    );
    for name in ["X.L.Below", "X.L.ap_cons", "X.R.it", "X.O.no_confusion"] {
        assert!(print.contains(name), "{name}: {print}");
    }
}

#[test]
fn a_constructor_is_found_by_its_bare_name() {
    let d = "mod X where\n  pub data D : Type 0 where\n    on : D\n    off : D\n\n";
    admitted(&format!(
        "{d}a : X.D\na = X.D.on\n\nb : X.D → X.D\nb X.D.on = X.off\nb X.off = X.D.on\n"
    ));
    let near = refusal(&format!(
        "{d}from X use D\n\nb : D → D\nb on = D.on\nb _ = D.on\n"
    ))
    .1;
    assert!(near.contains("write `on`"), "{near}");
}

#[test]
fn what_a_block_keeps_is_held_on_terms() {
    let x =
        "pub mod X where\n  secret : ℕ\n  secret = zero\n\n  data S : Type 0 where\n    s : S\n\n";
    let each = [
        "  abbrev pub f : ℕ\n  f = secret\n",
        "  pub f : secret ≡ secret\n  f = refl\n",
        "  abbrev pub f : ℕ\n  f = g\n    where\n      g : ℕ\n      g = secret\n",
        "  abbrev K : {A : Type 0} → A → Type 0\n  K {A = A} _ = A\n\n  abbrev t : S\n  t = s\n\n  pub f : (x : _) → x ≡ t → ℕ\n  f _ _ = zero\n",
        "  P : ℕ → Type 0\n  P _ = ℕ\n\n  p : P secret\n  unfolding P\n  p = zero\n\n  abbrev pub f : _\n  f = p\n",
    ];
    for it in each {
        let named = refusal(&format!("{x}{it}"));
        let unnamed = refusal(&format!("{}{it}", x.replace("pub mod X", "mod _")));
        assert!(!named.0.is_empty(), "{it}");
        assert_eq!(named, unnamed, "{it}");
    }
}

#[test]
fn a_field_or_a_child_is_not_a_blocks_item() {
    let kid = "from lib.Base use ℕ, zero\n\npub k : ℕ\nk = zero\n\npub mod X where\n  pub f : ℕ\n  f = zero\n";
    let text = "pub mod Kid\n\npub record X : Type 0 where\n  pub it : ℕ\n\npub mod X where\n  abbrev pub get : X → ℕ\n  get r = r.it\n\nabbrev pub a : X → ℕ\na r = X.get r\n\npub b : (r : X) → X.it r ≡ Kid.k → Kid.X.f ≡ X.get r → ℕ\nb _ _ _ = zero\n";
    let (c, _) = run(text, &[("lib.App.Kid", kid)]);
    assert!(c.accepted(), "{:?} {:?}", c.stopped, c.decls);
}

#[test]
fn a_line_gives_the_parameters_from_the_outermost_block_on() {
    let (one, two, three) = ("(suc zero)", "(suc (suc zero))", "(suc (suc (suc zero)))");
    let each = [
        format!("use lib.Line {{0}} {one} as L\n\nt : L.X.f {{0}} {two} zero ≡ {one}\nt = refl\n"),
        format!(
            "use lib.Line {{0}} {one} as L\n\nt : L.X.Y.g {{0}} {two} {three} ≡ {two}\nt = refl\n"
        ),
        format!(
            "from lib.Line.X {{0, 1}} {one} {two} use f, g, T\n\nt : f zero ≡ {one}\nt = refl\n\nu : g zero ≡ {one}\nu = refl\n\nv : T\nv A = Type 0\n"
        ),
        format!(
            "from lib.Line.X.Y {{0, 1}} {one} {two} {three} use g\n\nt : g ≡ {two}\nt = refl\n"
        ),
        format!(
            "from lib.Line.X {{0, 1}} {one} {two} use f\n\nt : f (suc zero) ≡ {two}\nt = refl\n"
        ),
        format!(
            "from lib.Line.X {{0, 1}} {one} {two} use some\n\nabbrev n : ⦃s : Some⦄ → ℕ\nn ⦃s⦄ = s.n\n\nt : n ≡ {two}\nt = refl\n"
        ),
        format!("from lib.Line.X {{0, 1}} use T\n\nv : T {one} {two}\nv A = Type 0\n"),
    ];
    each.iter().for_each(|it| admitted(it));
    let other =
        format!("from lib.Line.X {{0, 1}} {one} {two} use f\n\nt : f zero ≡ {two}\nt = refl\n");
    assert_eq!(refusal(&other).0, "TypeMismatch");
}

#[test]
fn a_line_in_the_file_gives_what_the_place_does_not_share() {
    let x = "mod App {ℓ} (a : ℕ) where

abbrev top : ℕ
top = a

mod _ (b : ℕ) where
  abbrev pub mid : ℕ
  mid = b

  mod X {κ} (c : ℕ) where
    abbrev pub f : ℕ → ℕ
    f zero = a
    f (suc zero) = b
    f (suc (suc _)) = c

  use X {0} zero as In

  inside : In.f (suc zero) ≡ b
  inside = refl

";
    admitted(&format!(
        "{x}from X {{0}} top zero use f\n\nt : f zero ≡ f (suc zero)\nt = refl\n\nu : X.f {{0}} a zero zero ≡ a\nu = refl\n"
    ));
}

#[test]
fn a_pattern_of_a_block_takes_its_parameters_from_the_type() {
    let x = "mod X (A : Type 0) where
  pub data L : Type 0 where
    nil : L
    cons : A → L → L

  pattern abbrev pub one : A → L
  one a = cons a nil

";
    admitted(&format!(
        "{x}from X ℕ use L, one, nil, cons\n\nf : L → ℕ\nf (one a) = a\nf _ = zero\n"
    ));
    admitted(&format!("{x}f : X.L ℕ → ℕ\nf (X.one a) = a\nf _ = zero\n"));
}

#[test]
fn a_refusal_in_a_block_reads_as_in_an_unnamed_one() {
    let d = "  data D : Type 0 where\n    on : D\n    up : D → D\n\n";
    let each = [
        "  f : D → ℕ\n  f on = k\n",
        "  f : D → ℕ\n  f on = k\n  f (up d) = f (up d)\n",
        "  f : D → ℕ\n  f on = k\n  f (up d) = f d\n  f on = k\n",
        "  mutual\n    f : D → ℕ\n    f d = g d\n    g : D → ℕ\n    g d = f d\n",
        "  f : D → ℕ\n  f = elim [ on ↦ k ]\n",
        "  f : D → ℕ\n  f (on d) = k\n  f _ = k\n",
        "  f : D → ℕ\n  f d = g\n    where\n      g : ℕ\n      g = f d\n",
        "  data E : D → Type 0 where\n    e : E on\n\n  f : (d : D) → E d → ℕ\n  f (up d) e = k\n",
        "  f : D ≡ D\n  f = on\n",
        "  f : {d : D} → ℕ\n  f = k\n\n  g : ℕ\n  g = f\n",
    ];
    for it in each {
        let [named, unnamed] =
            ["mod X", "mod _"].map(|b| refusal(&format!("{b} (k : ℕ) where\n{d}{it}")));
        assert!(!named.0.is_empty(), "{it}");
        assert_eq!(named, unnamed, "{it}");
    }
}

#[test]
fn a_tactic_takes_a_blocks_names() {
    as_its_twin(
        "mod X (k : ℕ) where
  pub $f : ℕ → ℕ
  $f n = n

  pub $law : (n : ℕ) → $f n ≡ n
  unfolding $f
  $law n = refl

  pub $a : $f ($f k) ≡ k
  $a = simp $law refl

  pub $b : $f k ≡ k
  $b = rw ($law k) refl

c : (k : ℕ) → X$f k (X$f k k) ≡ k
c k = simp (X$law k) refl

ruleset laws = X$law

d : (k : ℕ) → X$f k (X$f k k) ≡ k
d k = simp laws refl
",
    );
}

/// A bundle in a named block opens the block's private names for whoever can name it, and is held to what it shows.
#[test]
fn a_bundle_in_a_named_block() {
    let text = "pub data N : Type 0 where\n  z : N\n\npub mod X where\n  own : N\n  own = z\n  pub f : N\n  f = own\n  \
        pub unfolding all = (f, own)\n  pub unfolding some = f\n\nt : Id N X.f z\nunfolding X.all\nt = refl\n";
    let refused = antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(text, stack);
        let of = (c.decls.iter()).filter(|d| d.status != crate::session::Status::Admitted);
        Vec::from_iter(of.map(|d| d.name.clone()))
    });
    assert_eq!(refused, ["X.some"]);
}
