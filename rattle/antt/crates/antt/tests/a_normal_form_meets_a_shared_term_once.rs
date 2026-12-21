// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body holds each instance of a chain once, though as a tree it doubles with each link. `antt nf` goes by the graph.

/// The normal form of `name`, under a chain of so many instances with two premises each.
fn normal_form(links: usize, name: &'static str) -> String {
    antt_terms::with_large_stack(move |stack| {
        let n = format!("{}z{}", "(s ".repeat(links), ")".repeat(links));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
record F {{ℓ}} (n : N) (A : Type ℓ) : Type ℓ where\n  tag : N\n
instance f {{ℓ}} : {{n : N}} {{A : Type ℓ}} ⦃a : F (s n) A⦄ ⦃b : F n A⦄ → F (s (s n)) A\nf = record {{ tag = z }}\n
want {{ℓ}} : (n : N) (A : Type ℓ) ⦃f : F n A⦄ → N\nwant n A = z\n
shut {{ℓ}} : (A : Type ℓ) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nshut A = want {n} A\n
abbrev readable : (A : Type 0) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nreadable A = let g : N → N = λ x. want {n} A in g z\n
caller : (a : F z N) (b : F (s z) N) (c : F z (Type 0)) (d : F (s z) (Type 0)) → N × N
caller a b c d = (shut N ⦃a = a⦄ ⦃b = b⦄, shut (Type 0) ⦃a = c⦄ ⦃b = d⦄)\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        assert!(checked.accepted(), "{text}");
        checked.normal_form(name).expect("a normal form")
    })
}

#[test]
fn a_chain_of_instances_is_evaluated_by_its_links() {
    for name in ["shut", "readable", "caller"] {
        assert_eq!(normal_form(30, name), normal_form(2, name), "{name}");
    }
}

/// The types of the definition, of an axiom, of a data type and of a record double with each call.
#[test]
fn types_are_evaluated_by_their_graphs() {
    antt_terms::with_large_stack(|stack| {
        let long = format!("F {}zero{}", "(dup ".repeat(40), ")".repeat(40));
        let text = format!(
            "data N : Type 0 where\n  zero : N\n
data P (A B : Type 0) : Type 0 where\n  pair : A → B → P A B\n
abbrev dup : {{A : Type 0}} → A → P A A\ndup x = pair x x\n
F : {{A : Type 0}} → A → Type 0\nF x = N\n
own : {long} → N\nown x = zero\n
shut : ({long} → N) → {long} → N\nshut g x = g x\n
data J : {long} → Type 0 where\n  j : (y : {long}) → J y\n
by_cases : (y : {long}) → J y → N\nby_cases y (j _) = zero\n
record R : Type 0 where\n  r : {long}\n
same : R → R\nsame x = x\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        assert!(checked.accepted(), "{text}");
        for name in ["own", "shut", "by_cases", "same"] {
            let kept = checked.normal_form_keeping_proofs(name, (1 << 12, false));
            assert!(kept.is_ok(), "{name}");
        }
    })
}

/// What the value shares is written at each use, and each costs a step.
#[test]
fn the_step_limit_bounds_what_is_written() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let full = |n| format!("full {}z{}", "(s ".repeat(n), ")".repeat(n));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
data T : Type 0 where\n  leaf : T\n  node : T → T → T\n
full : N → T\nfull z = leaf\nfull (s n) = let t = full n in node t t\n
small : T\nsmall = {}\n\nlarge : T\nlarge = {}\n",
            full(14),
            full(17)
        );
        let mut options = CheckOptions::on(stack);
        options.limits = options.limits.with_max_steps(200_000);
        let checked = check_file_with(&text, options);
        assert!(checked.accepted(), "{text}");
        assert!(checked.normal_form("small").is_ok());
        let met = checked.normal_form("large").map_err(|e| e.limit);
        assert_eq!(met, Err(Some(antt_terms::store::Resource::Steps)));
    })
}

/// A text is written once, and so is its end behind what is stuck.
#[test]
fn a_long_text_is_not_written_at_each_link() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let text = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.Char use Char\nfrom Prim.Native.String use String, ◌∷◌\n
text : ℕ → ℕ → String\ntext zero x = \"\"\ntext (suc n) x = \"a\" ∷ text n x\n
closed : ℕ → String\nclosed _ = text 32768 0\n\nopen_ : ℕ → String\nopen_ x = text 32768 x\n
behind : Char → String\nbehind c = \"b\" ∷ c ∷ text 32768 0\n
beside : ℕ → String × Path ℕ 0 0\nbeside x = (text 32768 x, λ i. 0)\n
mixed : ℕ → Char → String\nmixed zero c = \"\"\nmixed (suc n) c = \"a\" ∷ c ∷ mixed n c\n
cut : Char → String\ncut c = mixed 32768 c\n";
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let mut options = CheckOptions::on(stack);
        options.natives = natives.select("nat,char,string").expect("offered");
        options.limits = options.limits.with_max_bytes(1 << 27);
        let checked = check_file_with(text, options);
        assert!(checked.accepted());
        let long = format!("\"{}\"", "a".repeat(32768));
        for (name, front) in [
            ("closed", "λ x. "),
            ("open_", "λ x. "),
            ("behind", "λ c. \"b\" ∷ c ∷ "),
        ] {
            let it = checked.normal_form(name).expect("a normal form");
            assert!(it == format!("{front}{long}"), "{name}");
        }
        let kept = |name, most| checked.normal_form_keeping_proofs(name, (most, false));
        let beside = kept("beside", 1 << 20).expect("a normal form").0;
        assert!(beside == format!("λ x. ({long}, λ i. 0)"));
        assert!(kept("cut", 1 << 10).expect("a beginning").0.len() < 1 << 12);
    })
}

/// A proof that no limit would serve stays as it is written, wherever it stands in data.
#[test]
fn a_dear_proof_is_not_computed() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let many = format!("{}(s z){}", "(twice ".repeat(60), ")".repeat(60));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
many : N\nmany = {many}\n
same : N → Path N z z\nsame z = λ i. z\nsame (s n) = same n\n
all : N → (k : N) → Path N k k\nall z = λ k i. k\nall (s n) = all n\n
data D : Type 0 where\n  d : N → Path N z z → D\n
axiom ax : Path N z z → N\n
path : N × Path N z z\npath = (z, same many)\n
function : N × ((k : N) → Path N k k)\nfunction = (z, all many)\n
field : D\nfield = d z (same many)\n
argument : N\nargument = ax (same many)\n
bound : (Path N z z → N) → N\nbound f = f (same many)\n"
        );
        let mut options = CheckOptions::on(stack);
        options.limits = options.limits.with_max_steps(1_000_000);
        let checked = check_file_with(&text, options);
        for name in ["path", "function", "field", "argument", "bound"] {
            let kept = checked.normal_form_keeping_proofs(name, (1 << 12, true));
            let (text, _) = kept.unwrap_or_else(|e| panic!("{name}: {}", e.message));
            assert!(text.contains(" many"), "{name}: {text}");
        }
    })
}

/// The indices that a print leaves out grow as the square of its length.
#[test]
fn a_short_print_is_whole_however_much_it_leaves_out() {
    antt_terms::with_large_stack(|stack| {
        let n = format!("{}(s z){}", "(twice ".repeat(9), ")".repeat(9));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
abbrev twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
data V : N → Type 0 where\n  vz : V z\n  vs : {{n : N}} → N → V n → V (s n)\n
mk : (n : N) → V n\nmk z = vz\nmk (s n) = vs z (mk n)\n
same : N → Path N z z\nsame n = λ i. z\n
v : Path N z z × V {n}\nv = (same z, mk {n})\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        for whole in [false, true] {
            let read = checked.normal_form_keeping_proofs("v", (1 << 12, whole));
            let read = read.expect("a print").0;
            assert!(read.len() <= 1 << 12 && read.contains("same z"), "{read}");
            assert_eq!(read.matches("vs").count(), 1 << 9);
        }
    })
}

/// A cut text ends at an argument that is left out and too large for a cut copy, so all is read. If that meets a limit, there is still a beginning.
#[test]
fn a_text_that_ends_early_has_a_beginning() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, Left, check_file_with};
        let [a, b, c] =
            [12, 15, 40].map(|n| format!("(full {}z{})", "(s ".repeat(n), ")".repeat(n)));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
data T : Type 0 where\n  leaf : T\n  node : T → T → T\n
abbrev full : N → T\nfull z = leaf\nfull (s n) = let t = full n in node t t\n
data L (t : T) : Type 0 where\n  nil : L t\n
axiom ax : {{t : T}} → L t → N\n
axiom of : {{A : Type 0}} → N → A → N\n
axiom x : L {a}\naxiom y : L {b}\n
same : N → Path N z z\nsame n = λ i. z\n
long : Path N z z × N\nlong = (same z, of (ax x) {c})\n
short : N\nshort = of (ax x) (ax y)\n"
        );
        let mut options = CheckOptions::on(stack);
        options.limits = options.limits.with_max_steps(1_000_000);
        let checked = check_file_with(&text, options);
        let most = 1 << 14;
        let read = |name, whole| checked.normal_form_keeping_proofs(name, (most, whole));
        let (long, left) = read("long", false).expect("a beginning");
        assert!(long.len() > most && long.starts_with("(same z, of (ax x) (node "));
        assert!(left == Left::AtALimit { proofs: true } && read("long", true).is_err());
        assert_eq!(read("short", false).expect("a print").0, "of (ax x) (ax y)");
    })
}

/// What is put off has its type from its place, so one text at two types is read at each.
#[test]
fn one_text_is_read_at_each_of_its_types() {
    antt_terms::with_large_stack(|stack| {
        let text = "data N : Type 0 where\n  z : N\n
abbrev P : N → N → Type 0\nP a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n
t : (a b c d : N) → (P a b → N) × (P c d → N)
t a b c d = (let u : N = z in λ p. p 0, let u : N = z in λ p. p 0)\n";
        let checked = antt_elab::session::check_file(text, stack);
        let read = checked.normal_form("t").expect("a normal form");
        assert!(read.ends_with("(λ p. a, λ p. c)"), "{read}");
    })
}

/// Data is read by a list of work, so its depth costs no stack but the printer's and the kernel's.
#[test]
fn deep_data_is_read() {
    antt_terms::with_large_stack(|stack| {
        let n = format!("{}(s z){}", "(twice ".repeat(18), ")".repeat(18));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
deep : N\ndeep = {n}\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        let read = checked.normal_form_keeping_proofs("deep", (1 << 20, true));
        assert_eq!(read.expect("a print").0.matches('s').count(), 1 << 18);
    })
}

/// Over a cache the type of an axiom names a definition whose body was not loaded.
#[test]
fn a_body_that_is_withheld_is_passed_over() {
    use antt_elab::session::{Cache, CheckOptions, check_path};
    let dir = std::env::temp_dir().join(format!("antt-nf-withheld-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a folder");
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub two : N\ntwo = s (s z)\n\npub data P (n : N) : Type 0 where\n  mk : P n\n";
    for (file, text) in [
        ("antt-project.json", r#"{"name": "fx", "src": "."}"#),
        ("Low.antt", low),
        ("Lib.antt", "pub mod Low\npub mod Top\n"),
    ] {
        std::fs::write(dir.join(file), text).expect("a file");
    }
    for round in 0..2 {
        let top = format!(
            "from fx.Low use N, z, two, P\n\naxiom ax : P two\n\nabbrev x : P two\nx = ax\n\nabbrev r{round} : N\nr{round} = z\n"
        );
        let path = dir.join("Top.antt");
        std::fs::write(&path, &top).expect("a file");
        let cache = Some(Cache {
            dir: dir.join("cache"),
            threads: 0,
        });
        let normal = antt_terms::with_large_stack(move |stack| {
            let options = CheckOptions {
                cache,
                session_wanted: false,
                ..CheckOptions::on(stack)
            };
            check_path(&path, &top, options).normal_form("x").ok()
        });
        assert!(
            normal.as_ref().is_some_and(|it| it.ends_with("ax")),
            "{normal:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
