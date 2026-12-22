// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Path` is a name of the prelude: a file that brings in no library reads the path types that antt prints.

use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, Status, check_with};

/// No `use` line, and no `Path` of the file's own.
const PRE: &str = "\
data N : Type 0 where
  z : N
  s : N → N

abbrev Eq : N → N → Type 0
Eq a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Eq2 : (a b : N) → Eq a b → Eq a b → Type 0
Eq2 a b p q = (i : 𝕀) → Eq a b [ i = 0 ↦ p | i = 1 ↦ q ]

";

/// `PRE` and then `text`, with holes allowed.
fn check(text: &str) -> Checked {
    check_under("", text)
}

/// [`check`] with `header` before `PRE`, beside a module `lib.M` that has a data type `F` and a `Path` like a library's.
fn check_under(header: &str, text: &str) -> Checked {
    check_and_then(header, text, |c, _| c)
}

/// [`check_under`], and then `ask` on the thread of the check, whose stack the answers are printed on.
fn check_and_then<R: Send + 'static>(
    header: &str,
    text: &str,
    ask: impl FnOnce(Checked, antt_terms::StackBudget) -> R + Send + 'static,
) -> R {
    let src = format!("{header}{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let beside =
            format!("pub data F : Type 0 where\n  ff : F\n\nabbrev pub {LIKE_THE_PRELUDES}");
        let mut modules = MemoryModules([("lib.M".to_string(), beside)].into_iter().collect());
        ask(check_with(&src, "lib.App", &mut modules, options), stack)
    })
}

/// A `Path` that unfolds to what the prelude's unfolds to, at whatever level, as each of our libraries' does.
const LIKE_THE_PRELUDES: &str = "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n";

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The text after "unfolded:" in a goal is cut out and written back as a type. An element of the goal's type has that type, and the other
/// way round. Three shapes: a path, a path between paths, and the prelude's `IsProp`, whose unfolding holds a path type under binders.
#[test]
fn the_unfolded_form_of_a_goal_reads_back_where_no_library_is_brought_in() {
    for (binders, arguments, goal, expected) in [
        ("(a : N) → ", "a ", "Eq a a", "Path N a a"),
        (
            "(a b : N) (p q : Eq a b) → ",
            "a b p q ",
            "Eq2 a b p q",
            "Path (Path N a b) p q",
        ),
        ("", "", "IsProp N", "(x : N) → (y : N) → Path N x y"),
    ] {
        let asked = check(&format!("g : {binders}{goal}\ng {arguments}= ?\n"));
        let g = decl(&asked, "g");
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        assert_eq!(printed, expected, "{goal}");
        let read = check(&format!(
            "there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
        ));
        for name in ["there", "back"] {
            let d = decl(&read, name);
            assert_eq!(d.status, Status::Admitted, "{goal}, {name}: {:?}", d.errors);
        }
    }
}

/// Where the word `Path` means something else, antt writes the prelude's item by its whole name: under a variable of the context, under
/// a binder of the printed text itself, and in a file that declares a `Path`, brings one by a `use` line, or opens a field of that name.
/// The short word stays where the file's `Path`, its own or a library's, unfolds to the same type and is called alike. Each print is read
/// back, as above.
#[test]
fn the_preludes_path_is_written_whole_where_the_word_means_something_else() {
    for (header, own, binders, arguments, goal, expected) in [
        (
            "",
            "",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "abbrev All : Type 0\nAll = (Path : N) → Eq Path Path\n\n",
            "",
            "",
            "All",
            "(Path : N) → Prim.Path N Path Path",
        ),
        (
            "",
            "abbrev Path : N → N → N → Type 0\nPath A a b = N\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "from lib.M use F as Path\n\n",
            "",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        // (where a line brings an item under the word `Prim` too, the whole name stands behind `package.`)
        (
            "from lib.M use F as Prim\n\n",
            "",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "package.Prim.Path N a a",
        ),
        // (so too below a definition of that name that is declared and refused: to the reader the name is bound all the same)
        (
            "",
            "Prim : N\nPrim = Type 0\n\n",
            "(Path a : N) → ",
            "Path a ",
            "Eq a a",
            "package.Prim.Path N a a",
        ),
        // (the word is a part of the name of an operator in scope, an item's or a variable's: bare, it is read as the part)
        (
            "",
            "infixl 6 ◌Path◌\n◌Path◌ : N → N → N\na Path b = a\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "",
            "(◌Path◌ : N → N → N) (a : N) → ",
            "◌Path◌ a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "record R : Type 0 where\n  Path : N\n\nabbrev t : R\nt = record { Path = z }\n\nopen t use Path\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            concat!(
                "abbrev ",
                "Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n"
            ),
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Path N a a",
        ),
        // (with a second level parameter, which no argument tells, `Path N a a` is refused)
        (
            "",
            "abbrev Path {ℓ m} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        // (The same body at a fixed level takes no type of another level: one at `Type 1` refuses `N`. So does one at the very level of
        // the type that is shown: the print does not turn on which level that is.)
        (
            "",
            "abbrev Path : (A : Type 1) → A → A → Type 1\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "",
            "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
        (
            "from lib.M use Path\n\n",
            "",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Path N a a",
        ),
        // (the same body, but its first argument is implicit, so `Path N a a` is not how it is called)
        (
            "",
            "abbrev Path : {A : Type 0} → A → A → Type 0\nPath {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n",
            "(a : N) → ",
            "a ",
            "Eq a a",
            "Prim.Path N a a",
        ),
    ] {
        let asked = check_under(
            header,
            &format!("{own}g : {binders}{goal}\ng {arguments}= ?\n"),
        );
        let g = decl(&asked, "g");
        assert_eq!(g.status, Status::HasHoles, "{goal}: {:?}", g.errors);
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        assert_eq!(printed, expected, "{goal}");
        let read = check_under(
            header,
            &format!(
                "{own}there : {binders}{goal} → ({printed})\nthere {arguments}x = x\n\nback : {binders}({printed}) → {goal}\nback {arguments}x = x\n"
            ),
        );
        for name in ["there", "back"] {
            let d = decl(&read, name);
            assert_eq!(d.status, Status::Admitted, "{goal}, {name}: {:?}", d.errors);
        }
    }
}

/// The word is judged by what it means at the place of the print. `abbrev Path : A → A → Type ℓ` in `mod _ {ℓ} (A : Type ℓ)` is the prelude's `Path` below
/// the block, where it takes `A`. Inside the block it stands at the block's `A` and takes no type: `Path N a a` is refused there. So too under a level parameter alone, and in
/// the outer of two blocks. A block with no parameter changes nothing, nor does a block around the goal alone. Each print is read back where it was shown.
#[test]
fn inside_its_blocks_a_path_of_the_file_is_not_the_preludes() {
    const BODY: &str = "(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]";
    // what stands above the goal; how far the goal is indented; the goal's unfolded form
    for (above, pad, expected) in [
        (
            format!(
                "mod _ {{ℓ}} (A : Type ℓ) where\n  abbrev Path : A → A → Type ℓ\n  Path a b = {BODY}\n\n"
            ),
            "  ",
            "Prim.Path N a a",
        ),
        (
            format!(
                "mod _ {{ℓ}} (A : Type ℓ) where\n  abbrev Path : A → A → Type ℓ\n  Path a b = {BODY}\n\n"
            ),
            "",
            "Path N a a",
        ),
        (
            format!(
                "mod _ {{ℓ}} where\n  abbrev Path : (A : Type ℓ) → A → A → Type ℓ\n  Path A a b = {BODY}\n\n"
            ),
            "  ",
            "Prim.Path N a a",
        ),
        (
            format!(
                "mod _ {{ℓ}} where\n  mod _ (A : Type ℓ) where\n    abbrev Path : A → A → Type ℓ\n    Path a b = {BODY}\n\n"
            ),
            "  ",
            "Prim.Path N a a",
        ),
        (
            format!(
                "mod _ where\n  abbrev Path {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ\n  Path A a b = {BODY}\n\n"
            ),
            "  ",
            "Path N a a",
        ),
        (
            format!("abbrev {LIKE_THE_PRELUDES}mod _ (B : Type 0) where\n"),
            "  ",
            "Path N a a",
        ),
    ] {
        let asked = check(&format!("{above}{pad}g : (a : N) → Eq a a\n{pad}g a = ?\n"));
        let g = decl(&asked, "g");
        assert_eq!(g.status, Status::HasHoles, "{above}: {:?}", g.errors);
        let shown = g.goals[0].goal.as_ref().expect("a type");
        let printed = shown.normal.as_deref().expect("an unfolded form");
        assert_eq!(printed, expected, "{above}{pad}");
        let read = check(&format!(
            "{above}{pad}there : (a : N) → Eq a a → ({printed})\n{pad}there a x = x\n\n{pad}back : (a : N) → ({printed}) → Eq a a\n{pad}back a x = x\n"
        ));
        for name in ["there", "back"] {
            let d = decl(&read, name);
            assert_eq!(
                d.status,
                Status::Admitted,
                "{above}{pad}{name}: {:?}",
                d.errors
            );
        }
    }
}

/// So too where the declaration itself binds the word somewhere else: outside that binder the word means what the header brings. Guards against a
/// goal there that showed `Path N a a`, which is refused when pasted: the header's `Path` is a data type. In such
/// a declaration a library's own `Path` counts as something else too: the print is longer than it need be. Each print is written back as the
/// type, and gives itself.
#[test]
fn the_preludes_path_is_written_whole_where_the_declaration_binds_the_word_elsewhere() {
    let bound_elsewhere = "let u : N = (let Path : N = a in Path) in ?";
    for (header, body, expected) in [
        ("from lib.M use F as Path\n\n", "?", "Prim.Path N a a"),
        (
            "from lib.M use F as Path\n\n",
            bound_elsewhere,
            "Prim.Path N a a",
        ),
        ("from lib.M use Path\n\n", "?", "Path N a a"),
        (
            "from lib.M use Path\n\n",
            bound_elsewhere,
            "Prim.Path N a a",
        ),
    ] {
        let unfolded = |ty: &str| {
            let asked = check_under(header, &format!("g : (a : N) → {ty}\ng a = {body}\n"));
            let g = decl(&asked, "g");
            assert_eq!(g.status, Status::HasHoles, "{header}{body}: {:?}", g.errors);
            let shown = g.goals[0].goal.as_ref().expect("a type");
            (shown.normal.clone()).unwrap_or_else(|| g.goals[0].goal_text())
        };
        assert_eq!(unfolded("Eq a a"), expected, "{header}{body}");
        assert_eq!(unfolded(expected), expected, "{header}{body}");
    }
}

/// `antt nf` and `antt type`, which print when the check is over, write the prelude's `Path` whole too, in a file that has a `Path` of its own.
#[test]
fn what_the_session_prints_of_a_checked_file_writes_it_whole_too() {
    let text = "abbrev Path : N → N → N → Type 0\nPath A a b = N\n\nabbrev T : Type 0\nT = Eq z z\n\n\
                k : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
    let (nf, ty) = check_and_then("", text, |c, stack| {
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
    });
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
    // (and behind `package.` where a line brings an item under the word `Prim`)
    let (nf, ty) = check_and_then("from lib.M use F as Prim\n\n", text, |c, stack| {
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
    });
    assert_eq!(nf.as_deref(), Some("package.Prim.Path N z z"));
    assert_eq!(ty.as_deref(), Some("package.Prim.Path N z z → N"));
    // (so too under an operator of which the word is a part)
    let text = "infixl 6 ◌Path◌\n◌Path◌ : N → N → N\na Path b = a\n\nabbrev T : Type 0\nT = Eq z z\n\n\
                k : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
    let (nf, ty) = check_and_then("", text, |c, stack| {
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
    });
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
    // (and under a binder of the printed term itself that is such an operator, which only the copier sees)
    let text = "abbrev U : Type 0\nU = (◌Path◌ : N → N → N) → Eq (◌Path◌ z z) z\n";
    let nf = check_and_then("", text, |c, _| c.normal_form("U").ok());
    assert_eq!(
        nf.as_deref(),
        Some("(◌Path◌ : N → N → N) → Prim.Path N (◌Path◌ z z) z")
    );
    // (so too below an `open` line that brings a field of that name)
    let text = "record R : Type 0 where\n  Path : N\n\nabbrev r : R\nr = record { Path = z }\n\nopen r use Path\n\n\
                abbrev T : Type 0\nT = Eq z z\n\nk : ((i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]) → N\nk p = z\n";
    let (nf, ty) = check_and_then("", text, |c, stack| {
        (c.normal_form("T").ok(), c.type_of("k", stack).ok())
    });
    assert_eq!(nf.as_deref(), Some("Prim.Path N z z"));
    assert_eq!(ty.as_deref(), Some("Prim.Path N z z → N"));
}

/// A file's own operator for paths: what `rw` has opened is written with it, and an unfolded form that opened nothing else is not said. `Path` stays where the
/// ends do not tell the type, where the name means something else, over a line that varies, and in the normal forms of a refusal's sides. Each goal is pasted back.
#[test]
fn a_type_of_paths_is_written_by_the_files_operator_where_that_reads_back() {
    const EQ: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        abbrev Is : N → N → Type 0\nIs a b = a ≡ b\n\nabbrev two : N\ntwo = s (s z)\n\nrecord R : Type 1 where\n  ◌≡◌ : N → N → Type 0\n\n";
    for (signature, clause, shown) in [
        ("(e : a ≡ b) → f a ≡ b", "e = rw e #", "f b ≡ b"),
        ("(e : a ≡ b) → a ≡ b", "e = #", "a ≡ b"),
        (
            "(e : a ≡ b) → Is a two",
            "e = #",
            "Is a two  (unfolded: a ≡ 2)",
        ),
        (
            "(e : a ≡ b) → Is two a",
            "e = #",
            "Is two a  (unfolded: 2 ≡ a)",
        ),
        (
            "(e : a ≡ b) → Is two two",
            "e = #",
            "Is two two  (unfolded: Path N 2 2)",
        ),
        (
            "(p q : Is a b) → Eq2 a b p q",
            "p q = #",
            "Eq2 a b p q  (unfolded: p ≡ q)",
        ),
        (
            "(◌≡◌ : N → N → N) → Is a b",
            "◌≡◌ = #",
            "Is a b  (unfolded: Path N a b)",
        ),
        (
            "(r : R) → Is a b",
            "r = #\n  where\n    open r use ◌≡◌",
            "Is a b  (unfolded: Path N a b)",
        ),
        // (no body of the operator was read)
        (
            "(x : N) → Eq a b",
            "x = #",
            "Eq a b  (unfolded: Path N a b)",
        ),
    ] {
        let text = |hole: &str| {
            let clause = clause.replace('#', hole);
            format!("{EQ}g : (f : N → N) (a b : N) → {signature}\ng f a b {clause}\n")
        };
        let c = check(&text("?"));
        assert_eq!(decl(&c, "g").goals[0].goal_text(), shown);
        let last = shown.rsplit("(unfolded: ").next().expect("a form");
        let last = last.strip_suffix(')').filter(|_| last != shown);
        let pasted = check(&text(&format!(
            "(let h : {} = ? in h)",
            last.unwrap_or(shown)
        )));
        assert!(decl(&pasted, "g").errors.is_empty(), "{shown}");
    }
    let c = check(&format!(
        "{EQ}g : (a : N) → a ≡ s a → Is two a\ng a e = e\n"
    ));
    let said = decl(&c, "g").errors[0].words();
    assert!(
        said.contains("`Path N 2 a` (expected) and `Path N a (s a)` (found)"),
        "{said}"
    );
    // (a term that failed its check is shown in full)
    let c = check(&format!(
        "{EQ}g : (f : N → N) (a b : N) (e : f a ≡ a) (p : f a ≡ b) → p ≡ p\ng f a b e p = rw e ?\n"
    ));
    let said = decl(&c, "g").errors[0].words();
    assert!(said.contains("`Path N ") && !said.contains("{_}"), "{said}");
    // (so is the part in which a print is cut)
    let long = format!("{}b{}", "h a (".repeat(900), ")".repeat(900));
    let c = check(&format!(
        "{EQ}g : (h : N → N → N) (a b : N) (e : a ≡ b) → {long} ≡ a\ng h a b e = rw e a\n"
    ));
    let said = decl(&c, "g").errors[0].words();
    assert!(
        said.contains("`Path N (h b (") && !said.contains("{_}"),
        "{said:.300}"
    );
}
