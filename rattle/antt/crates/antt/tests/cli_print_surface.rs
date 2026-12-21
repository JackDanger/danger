// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt print FILE.antt [NAME]`: what the kernel holds of a surface file, as core text (`crates/antt-text/src/lib.rs`). It is for whoever wants
//! to see which term antt took a text for. What it prints is only text, so the tests hand it back: to antt's reader
//! of core text here, and by trees over a whole library in `crates/antt-export/tests/reads_back.rs`.

mod common;

use std::path::PathBuf;
use std::process::Command;

struct Project {
    dir: PathBuf,
}

const BASE: &str = "\
pub data Bool : Type 0 where
  true : Bool
  false : Bool

abbrev pub not : Bool → Bool
not b = elim b [ true ↦ false | false ↦ true ]
";

const MAIN: &str = "\
from pr.Base use Bool, true, false, not

and : Bool → Bool → Bool
and true b = b
and false b = false

record Pt : Type 0 where
  x : Bool
  y : Bool

swap : Pt → Pt
swap p = go p.x where
  go : Bool → Pt
  go b = record { x = not p.y ; y = b }
";

impl Project {
    fn new(tag: &str) -> Project {
        let dir =
            std::env::temp_dir().join(format!("antt-print-surface-{tag}-{}", common::unique()));
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        let p = Project { dir };
        p.write("antt-project.json", "{ \"name\": \"pr\" }\n");
        p.write("src/Base.antt", BASE);
        p.write("src/Main.antt", MAIN);
        p
    }
    fn write(&self, file: &str, text: &str) {
        common::write(self.dir.join(file), text).expect("write");
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", self.dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    fn printed(&self, args: &[&str]) -> String {
        let (code, text, err) = self.antt(&[&["print", "--no-cache"], args].concat());
        assert_eq!(code, 0, "{args:?}: {err}");
        assert_eq!(err, "", "{args:?}");
        text
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Of one declaration: its item as the kernel holds it, nothing unfolded and nothing left out, with what antt made beside it.
/// An abstract definition is a symbol, its body under a name of its own, and a sealed constant that equals the body where the symbol holds.
/// A function by clauses binds its eliminator by a `let`, `and.elim`, whose motive and cases bind again what stands after the matched argument, and is
/// `λ x̄.` that eliminator applied. An `elim b [ … ]` with no motive binds its scrutinee by a `let`.
#[test]
fn one_declaration_is_printed_as_the_kernel_holds_it() {
    let p = Project::new("one");
    assert_eq!(
        p.printed(&["src/Main.antt", "and"]),
        "\
symbol \"pr.Main.@{and}\" ≤ ⊤

\"pr.Main.and.@unfolding\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\"
\"pr.Main.and.@unfolding\" = let \"and.@elim\" : \"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\" = elim \"pr.Base.Bool\" {0} (λ x. \"pr.Base.Bool\" → \"pr.Base.Bool\") (λ b. b) (λ b. \"pr.Base.false\") in λ x b. \"and.@elim\" x b

sealed \"pr.Main.and\" : Sub (\"pr.Base.Bool\" → \"pr.Base.Bool\" → \"pr.Base.Bool\") [Υ \"pr.Main.@{and}\" ↦ \"pr.Main.and.@unfolding\"]

"
    );
    // (`not` is not unfolded, and the `where` function is an item of its own)
    let swap = p.printed(&["src/Main.antt", "swap"]);
    assert!(
        swap.contains(
            "\"pr.Main.swap.@where.go\" = λ p b. record {x = \"pr.Base.not\" p.y; y = b}\n"
        ),
        "{swap}"
    );
    assert_eq!(
        p.printed(&["src/Main.antt", "Pt"]),
        "record \"pr.Main.Pt\" : Type 0 where\n  x : \"pr.Base.Bool\"\n  y : \"pr.Base.Bool\"\n\n"
    );
    // another module's, by the name that is printed
    assert_eq!(
        p.printed(&["src/Main.antt", "pr.Base.not"]),
        "\"pr.Base.not\" : \"pr.Base.Bool\" → \"pr.Base.Bool\"\n\"pr.Base.not\" = λ b. let x : \"pr.Base.Bool\" = b in elim \"pr.Base.Bool\" {0} (λ x'. \"pr.Base.Bool\") \"pr.Base.false\" \"pr.Base.true\" x\n\n"
    );
}

/// NAME may be written as the end of the file could write it: as it is imported, behind a qualifier, or by a path through modules that pass it on.
#[test]
fn a_name_is_read_as_the_file_reads_it() {
    let p = Project::new("names");
    p.write(
        "src/Face.antt",
        "pub from pr.Base use Bool, not as flip\npub use pr.Base as B\nfrom pr.Base use true\n",
    );
    p.write("src/Far.antt", "pub use pr.Face as F\n");
    // (a module spelled like the type, whose `true` the constructor covers)
    p.write("src/Bool.antt", "abbrev pub true : Type 1\ntrue = Type 0\n");
    p.write(
        "src/Lv.antt",
        "mod Lv {l} where\n\nabbrev pub U : Type (l + 1)\nU = Type l\n",
    );
    p.write(
        "src/Top.antt",
        "from pr.Face use Bool, flip as turn\nuse pr.Face\nuse pr.Bool\nfrom pr.Lv {0} use U\n\nabbrev u : Type 1\nu = U\n",
    );
    let asked = |cmd, name| p.antt(&[cmd, "--no-cache", "src/Top.antt", name]);
    for cmd in ["type", "nf", "print"] {
        let not = asked(cmd, "pr.Base.not");
        assert_eq!(not.0, 0, "{cmd}: {}", not.2);
        // (the last through a module that the file does not import)
        for name in ["turn", "Face.flip", "pr.Face.B.not", "pr.Far.F.B.not"] {
            assert_eq!(asked(cmd, name), not, "{cmd} {name}");
        }
        // (another module's name for it, a private row, a module, a name at the levels of its line, and no name)
        for name in ["flip", "pr.Face.true", "Face", "U", "turn turn"] {
            assert_eq!(asked(cmd, name).0, 2, "{cmd} {name}");
        }
    }
    assert_eq!(asked("print", "Bool.true"), asked("print", "pr.Base.Bool"));
    assert_eq!(asked("type", "Bool.true").0, 2);
    let (_, _, private) = asked("type", "pr.Face.true");
    assert!(private.contains("private"), "{private}");
}

/// Over the cache `antt type` answers as without it: where imports are elaborated on threads, and of a child's private definition.
#[test]
fn a_type_is_the_same_over_the_cache() {
    let p = Project::new("type-cached");
    let refused = "pub no : Bool\nno = Bool\n";
    for m in ["One", "Two"] {
        let text = format!("from pr.Base use Bool, true\n\npub a : Bool\na = true\n\n{refused}");
        p.write(&format!("src/{m}.antt"), &text);
    }
    p.write(
        "src/Top.antt",
        "from pr.Base use Bool\nuse pr.One\nuse pr.Two\n\nb : Bool → Bool\nb _ = One.a\n\nc : Bool\nc = Two.a\n",
    );
    p.write("src/Par.antt", "from pr.Par.Kid use a\n");
    std::fs::create_dir(p.dir.join("src/Par")).expect("mkdir");
    p.write(
        "src/Par/Kid.antt",
        "pub a : Type 1\na = Type 0\n\nhidden : Type 1\nhidden = Type 0\n",
    );
    for (file, name) in [("src/Top.antt", "b"), ("src/Par.antt", "Kid.hidden")] {
        let fresh = p.antt(&["type", "--no-cache", file, name]);
        assert_eq!(fresh.0, 0, "{name}: {}", fresh.2);
        for run in ["cold", "warm"] {
            let over = p.antt(&["type", "-j", "4", file, name]);
            assert_eq!((over.0, &over.1), (0, &fresh.1), "{run} {name}: {}", over.2);
        }
    }
}

/// So does `antt print` of a name: of a type over a definition that is named after it, and of what only an import imports.
#[test]
fn a_print_is_the_same_over_the_cache() {
    let p = Project::new("print-cached");
    p.write("src/Deep.antt", "pub x : Type 1\nx = Type 0\n");
    p.write(
        "src/Low.antt",
        "from pr.Deep use x\n\npub data P (a : Type 1) : Type 0 where\n  p0 : P a\n\npub mk : P x\nmk = p0\n\n\
         pub mod V where\n  pub s : Type 1\n  s = Type 0\n\npub data V : Type 0 where\n  v0 : P V.s → V\n",
    );
    p.write(
        "src/Top.antt",
        "from pr.Low use mk, V, v0\n\npub b : V → V\nb v = let m = mk in v\n",
    );
    for name in ["V", "v0", "mk", "b", "pr.Deep.x"] {
        let fresh = p.printed(&["src/Top.antt", name]);
        for run in ["cold", "warm"] {
            let over = p.antt(&["print", "src/Top.antt", name]);
            assert_eq!((over.0, &over.1), (0, &fresh), "{run} {name}: {}", over.2);
        }
    }
}

/// Two texts that differ in one case of an `elim` have two prints: the print is of the term, and shows which case got which side.
#[test]
fn what_a_case_was_read_as_shows() {
    let p = Project::new("cases");
    let as_written = p.printed(&["src/Base.antt", "not"]);
    p.write(
        "src/Base.antt",
        &BASE.replace("true ↦ false | false ↦ true", "true ↦ true | false ↦ false"),
    );
    let other = p.printed(&["src/Base.antt", "not"]);
    assert!(
        as_written.contains("\"pr.Base.false\" \"pr.Base.true\" x"),
        "{as_written}"
    );
    assert!(
        other.contains("\"pr.Base.true\" \"pr.Base.false\" x"),
        "{other}"
    );
}

/// Of a file: the items of its own declarations, and not those of the modules that it imports. With `--standalone`: those too, as far
/// as the file's rest on them, first; and then the text is a core file that antt checks by itself, and prints as it stands.
#[test]
fn a_file_is_printed_alone_or_with_all_that_it_rests_on() {
    let p = Project::new("file");
    let own = p.printed(&["src/Main.antt"]);
    assert!(
        own.contains("sealed \"pr.Main.swap\" : ") && !own.contains("data \"pr.Base.Bool\""),
        "{own}"
    );
    for asked in [&["src/Main.antt"][..], &["src/Main.antt", "swap"]] {
        let whole = p.printed(&[&["--standalone"], asked].concat());
        assert!(
            whole.starts_with("data \"pr.Base.Bool\" : Type 0 where\n"),
            "{whole}"
        );
        assert!(whole.ends_with(&p.printed(asked)), "{whole}");
        p.write("whole.core.antt", &whole);
        let (code, out, err) = p.antt(&["check", "whole.core.antt"]);
        assert_eq!(code, 0, "{whole}\n{out}{err}");
        assert_eq!(p.printed(&["whole.core.antt"]), whole);
        // (of a core file too a name picks one declaration)
        assert_eq!(
            p.printed(&["whole.core.antt", "pr.Main.swap"]),
            p.printed(&["src/Main.antt", "swap"])
        );
    }
}

/// What a file rests on is listed in one order, however its modules came in: from their texts or the cache, in one process or several.
#[test]
fn what_a_file_rests_on_stands_in_one_order() {
    let p = Project::new("order");
    let slow: String = (0..400)
        .map(|k| format!("f{k} : Bool → Bool\nf{k} b = not (not b)\n\n"))
        .collect();
    let (mut uses, mut all) = (String::new(), String::from("true"));
    for (k, m) in ["Z", "A", "Q", "C", "X", "E"].iter().enumerate() {
        let more = if k % 2 == 0 { &*slow } else { "" };
        let text =
            format!("from pr.Base use Bool, not\n\n{more}pub g : Bool → Bool\ng b = not b\n");
        p.write(&format!("src/{m}.antt"), &text);
        uses += &format!("use pr.{m}\n");
        all = format!("{m}.g ({all})");
    }
    let main = format!("from pr.Base use Bool, true\n{uses}\nall : Bool\nall = {all}\n");
    p.write("src/Main.antt", &main);
    let first = p.printed(&["--standalone", "-j", "1", "src/Main.antt"]);
    let places =
        ["A", "C", "E", "Q", "X", "Z"].map(|m| first.find(&format!("sealed \"pr.{m}.g\"")));
    assert!(places.is_sorted() && places[0].is_some(), "{first}");
    for jobs in ["4", "1", "4"] {
        let (_, text, err) = p.antt(&["print", "--standalone", "-j", jobs, "src/Main.antt"]);
        assert_eq!(text, first, "-j {jobs}: {err}");
    }
}

/// What is not there is said, and what is only partly there.
#[test]
fn what_cannot_be_printed_is_said() {
    let p = Project::new("said");
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "nothing"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(err.contains("named `nothing`"), "{err}");
    // a constructor's name prints the data type that declares it
    assert_eq!(
        p.printed(&["src/Main.antt", "pr.Base.true"]),
        p.printed(&["src/Main.antt", "pr.Base.Bool"])
    );
    // what is built into the kernel is printed where it is asked for, and a note says what it is
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "Prim.Equiv"]);
    assert!(
        code == 0 && out.starts_with("\"Prim.Equiv\" {"),
        "{out}{err}"
    );
    assert!(err.contains("built into the kernel"), "{err}");
    // a refused declaration is not in the kernel; the rest of the file is printed, and the exit status is the check's
    p.write("src/Main.antt", &format!("{MAIN}\nbad : Bool\nbad = Pt\n"));
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt"]);
    assert_eq!(code, 1, "{err}");
    assert!(
        out.contains("sealed \"pr.Main.swap\" : ") && !out.contains("pr.Main.bad"),
        "{out}"
    );
    assert!(err.contains("not every declaration was admitted"), "{err}");
    // (so is it where the refused declaration itself is asked for, and the words say why it is not there)
    let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", "bad"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("not every declaration of src/Main.antt was admitted"),
        "{err}"
    );
    let (code, out, _) = p.antt(&["print", "--no-cache", "src/Main.antt", "swap"]);
    assert!(
        code == 0 && out.contains("sealed \"pr.Main.swap\" : "),
        "{out}"
    );
    // over the cache the print is the same, and a note says what it rests on
    p.write("src/Main.antt", MAIN);
    let fresh = p.printed(&["src/Main.antt"]);
    assert_eq!(p.antt(&["check", "."]).0, 0);
    let (code, cached, err) = p.antt(&["print", "src/Main.antt"]);
    assert_eq!((code, &cached), (0, &fresh), "{err}");
    assert!(err.contains("on trust, from the cache"), "{err}");
    // a cached file is listed whole
    let (code, _, err) = p.antt(&["print", "cache/pr.Main.oantt", "swap"]);
    assert_eq!(code, 2, "{err}");
}

/// A native literal is written so that it can be taken for nothing else. In core text `"x"` is the name `x`, and `0` is an end of the interval: written
/// as its extension writes it, the constant function at the text "x" would print as the identity. The mark is a bare backslash. antt's
/// reader takes it for a literal's, and the reference checker refuses it. `antt check` binds no extension in a core file, so it refuses such a print; a note says so.
#[test]
fn a_native_literal_is_taken_for_nothing_else() {
    let p = Project::new("literals");
    p.write(
        "antt-project.json",
        "{ \"native-extensions\": [\"nat\", \"char\", \"string\"], \"name\": \"pr\" }\n",
    );
    p.write(
        "src/Main.antt",
        "from Prim.Native.Nat use ℕ, suc\nfrom Prim.Native.String use String\n\nabbrev konst : String → String\nkonst x = \"x\"\n\nabbrev ident : String → String\nident x = x\n\nabbrev one : ℕ → ℕ\none n = suc 0\n",
    );
    let body = |name: &str| {
        let (code, out, err) = p.antt(&["print", "--no-cache", "src/Main.antt", name]);
        assert_eq!(code, 0, "{err}");
        let body = out.lines().nth(1).expect("two lines").to_string();
        body.split_once(" = ").expect("an equation").1.to_string()
    };
    assert_eq!(body("konst"), "λ x. \\string \"x\"");
    assert_eq!(body("ident"), "λ x. x");
    // (as an argument it stands in parentheses)
    assert!(body("one").ends_with(" (\\nat 0)"), "{}", body("one"));
    let (code, whole, err) = p.antt(&[
        "print",
        "--no-cache",
        "--standalone",
        "src/Main.antt",
        "konst",
    ]);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("this print may not check by itself"), "{err}");
    p.write("whole.core.antt", &whole);
    let (code, _, err) = p.antt(&["check", "whole.core.antt"]);
    assert_eq!(code, 1, "{err}");
    for text in [
        "f = \\nat 5",
        "f = g (\\string \"x\")",
        "λ \"\\u{5c}nat\". \\nat 0",
    ] {
        let ours = antt_text::lexer::lex(text, 0, text.len()).expect("it is read");
        let is_a_literal = |t: &&(_, _)| matches!(t.0, antt_text::lexer::Tok::Lit(..));
        assert_eq!(ours.iter().filter(is_a_literal).count(), 1, "{text}");
    }
}

/// A system at the end of a constructor's type is read as its boundary. So behind an index that is a system the empty boundary is printed, and the print checks.
#[test]
fn an_index_that_is_a_system_is_not_taken_for_the_boundary() {
    let p = Project::new("system");
    let fam = "data Fam : Bool → Type 0 where\n  at : (b : Bool) → Fam ([ 0 = 0 ↦ b ])\n  along : (b : Bool) (i : 𝕀) → Fam ([ 0 = 0 ↦ b ]) [ ]\n";
    p.write("src/Main.antt", &format!("from pr.Base use Bool\n\n{fam}"));
    let printed = p.printed(&["--standalone", "src/Main.antt"]);
    assert_eq!(printed.matches(" ↦ b] []\n").count(), 2, "{printed}");
    p.write("fam.core.antt", &printed);
    assert_eq!(p.printed(&["fam.core.antt"]), printed);
}

/// An item that is too long as a tree is printed with a `let` for each large part that it repeats, and the print checks.
#[test]
fn what_a_long_item_repeats_is_bound_by_lets() {
    let p = Project::new("long");
    let nest = format!("{}a{}", "(dup ".repeat(23), ")".repeat(23));
    let chain = |f: &str, x: &str, n| (0..n).fold(x.to_string(), |t, _| format!("({f} {t})"));
    let tree = (0..5).fold("q0".to_string(), |t, _| format!("(q2 {t} {t})"));
    let at = (0..11).fold("(h i)".to_string(), |t, _| {
        format!("(one {{A = L i}} {{B = L i}} {t} {t})")
    });
    let above = "from pr.Base use Bool\n\ndata Bx (A B : Type 0) : Type 0 where\n  bx : A → B → Bx A B\n\n\
                 dup : {A : Type 0} → A → Bx A A\ndup x = bx x x\n\ndata Tk {Y : Type 0} (y : Y) : Type 0 where\n  tk : Tk y\n\n\
                 one : {A B : Type 0} → A → B → A\none a b = a\n\n";
    for item in [
        "f : (A : Type 0) → A → A\nf A a = one a NEST",
        "f : (a : Bool) → Tk NEST → Bool\nf a t = a",
        "f : (a : Bool) → Path Bool (one a NEST) (one a NEST)\nf a = λ i. one a NEST",
        "record R (a : Bool) : Type 0 where\n  x : Tk NEST",
        "data D : Bool → Type 0 where\n  c : (a : Bool) → Tk NEST → D (one a NEST)",
        // (under faces with two clauses and with none, in a tube, and in the line of a `tcoe`, whose form is read)
        "f : (i : 𝕀) (u : [ i = 0 ∨ i = 1 ] → Type 0) (A : Type 0) (a : A) → [ i = 0 ∨ i = 1 ] → (x : u) → Tk NEST → u\nf i u A a x t = one x NEST",
        "f : (u : [ 0 = 1 ] → Type 0) (a : Bool) → Tk NEST → [ 0 = 1 ] → u → Bool\nf u a t = [ ]",
        "abbrev fst : {A B : Type 0} → A → B → A\nfst a b = a\n\nf : (A : Type 0) (i : 𝕀) (u : [ i = 0 ] → A) (a : A) → A\nf A i u a = hcom 0 1 a [ i = 0 ↦ j. fst a (one NEST u) ]",
        "data Ix (A : Type 0) : Bool → Type 0 where\n  ix : (b : Bool) → Ix A b\n\nf : (A : Type 0) (a : A) (b : Bool) → Ix (Tk NEST) b → Ix (Tk NEST) b\nf A a b x = coe 0 1 (i. Ix (Tk NEST) b) (one x (tcoe 0 1 (i. Ix (Tk NEST)) x))",
        "f : (φ : 𝔽) (A : Type 0) → ([ φ ] → A) → [ φ ] → A\nf φ A a = one a NEST",
        // (constructors and tuples, which have their types from their places)
        "data T : Type 0 where\n  leaf : T\n  node : T → T → T\n\ntwin : {a : T} → Id T a a → Id T (node a a) (node a a)\ntwin p = refl\n\nf : Id T leaf leaf → Bool → Bool\nf a b = one b PAIRS",
        "twin : {A : Type 0} {a : A} → Id A a a → Id (A × A) (a, a) (a, a)\ntwin p = refl\n\nf : (A : Type 0) (x : A) → Id A x x → A\nf A x a = one x PAIRS",
        "twin : {A : Type 0} {a : A} → Id A a a → Id (Bx A A) (bx a a) (bx a a)\ntwin p = refl\n\nf : (x : Bool) (a : Id Bool x x) → Tk PAIRS → Bool\nf x a t = x",
        // (a written `let` whose value has its type from its place does not stand for the same text at another type)
        "data Q (A : Type 0) : Type 0 where\n  q0 : Q A\n  q2 : Q A → Q A → Q A\n\nu : {A : Type 0} → A → Q (Bool → Bool) → A\nu w a = w\n\nf : Bool → Bool\nf = let y : Q Bool = (let z : Bool = Bool.true in TREE) in λ a. one (u a (let z : Bool = Bool.true in TREE)) NEST",
        // (a value that stands once by its variable and once written out, inside calls that are alike)
        "n : Bool → Bool\nn b = b\n\nf : (h : WIDE → WIDE) (g : WIDE → Bool) (p : WIDE) (m : Bool → Bool → Bool → Bool) (b : Bool) (A : Type 0) → A → Bool\nf h g p m b = let x = VALUE in λ A a. one (m (m (g x) OVER b) (m (g VALUE) OVER (n b)) b) NEST",
        // (under a λ in a field)
        "record R : Type 1 where\n  g : (A : Type 0) → A → A\n\nf : R\nf = record { g = λ A a. one a NEST }",
        "data L : Type 1 where\n  lm : ((A : Type 0) → A → A) → L\n\nf : L\nf = lm λ A a. one a NEST",
        // (and in a face, a path, a `coe` and the rows of a system)
        "abbrev h : (A : Type 0) → A → A\nh A a = one a NEST\n\nf : ((A : Type 0) → A → A) [ 0 = 0 ↦ λ A a. one a NEST ]\nf = λ A a. one a NEST",
        "f : (i : 𝕀) → ((A : Type 0) → A → A) [ ]\nf = λ i A a. one a NEST",
        "f : (A : Type 0) → A → A\nf = coe 0 1 (i. (A : Type 0) → A → A) (λ A a. one a NEST)",
        "f : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (A : Type 0) → A → A\nf i = [ i = 0 ↦ λ A a. one a NEST | i = 1 ↦ λ A a. a ]",
        // (a row that has its type where the face around it holds)
        "f : (i j : 𝕀) (P : (k : 𝕀) → Type 0 [ k = 0 ↦ Bool → Bool ]) (g : P i) (b : Bool) → [ (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ] → Bool\nf i j P g b = [ j = 0 ↦ let a = g b in one a NEST | j = 1 ↦ b ]",
        // (two faces with one text, whose parts have other types there)
        "data F (L : (k : 𝕀) → Type 0 [ ]) : Type 1 where\n  pt : (A : Type 0) → A → F L\n  sq : (h : (k : 𝕀) → L k [ ]) (i : 𝕀) → F L [ i = 0 ↦ pt (L i) AT | i = 1 ↦ pt (L i) AT ]",
        // (two path constructors whose faces are one text over fields of other types)
        "data H : Type 0 where\n  p : Bool → H\n  q : (b a : Bool) (i : 𝕀) → H [ i = 0 ↦ p (one b NEST) ]\n  r : (b : Bool) (a : Bool → Bool) (i : 𝕀) → H [ i = 0 ↦ p (one b NEST) ]",
    ] {
        p.write(
            "src/Main.antt",
            &format!(
                "{above}{}\n",
                item.replace("NEST", &nest)
                    .replace("WIDE", &format!("Tk {}", chain("n", "Bool.true", 60)))
                    .replace("VALUE", &chain("h", "p", 20))
                    .replace("OVER", &chain("n", "(g x)", 20))
                    .replace("TREE", &tree)
                    .replace("AT", &at)
                    .replace("PAIRS", &nest.replace("dup", "twin"))
            ),
        );
        let printed = p.printed(&["--standalone", "src/Main.antt"]);
        assert!(printed.len() < 100_000, "{item}");
        p.write("long.core.antt", &printed);
        assert_eq!(p.antt(&["check", "long.core.antt"]).0, 0, "{item}");
    }
}

/// Under a face that cannot hold a text need have no type, and a long one is printed all the same.
#[test]
fn a_long_text_under_a_false_face_is_printed() {
    let p = Project::new("dead");
    let tree = |of: &str, leaf: &str, n| {
        (0..n).fold(format!("({leaf})"), |t, _| format!("({of} {t} {t})"))
    };
    let dead = format!("g (d c0) (nd c0 {})", tree("nd", "c0", 4));
    let text = format!(
        "data T : Type 0 where\n  c0 : T\n  nd : T → T → T\n\npr : T → T → T\npr = λ x y. nd x y\n\nd : T\nd = c0\n\n\
         g : (A : Type 0) → A → T\ng = λ A a. c0\n\nf : T → T\nf = λ x. hcom 0 1 T [0 = 1 ↦ z. {}] x\n",
        tree("pr", &dead, 9)
    );
    p.write("dead.core.antt", &text);
    assert!(p.printed(&["dead.core.antt", "f"]).contains("hcom"));
}

/// `antt type` of a statement that is a graph prints it if its size lies in what the print leaves out, and else says that it is too long.
#[test]
fn the_type_of_a_statement_that_is_a_graph_ends() {
    let p = Project::new("graph");
    let nest = format!("{}x{}", "(dup ".repeat(40), ")".repeat(40));
    let text = "from pr.Base use Bool\n\nabbrev dup : {A : Type 0} → A → A × A\ndup x = (x, x)\n\nF : {A : Type 0} → A → Type 0\nF x = Bool\n\n\
                G : (A : Type 0) → A → Type 0\nG A x = Bool\n\nf : (x : Bool) → F NEST → Bool\nf x y = x\n\ng : (x : Bool) → G _ NEST → Bool\ng x y = x\n";
    p.write("src/Main.antt", &text.replace("NEST", &nest));
    let (code, printed, _) = p.antt(&["type", "--no-cache", "src/Main.antt", "f"]);
    assert!(code == 0 && printed.contains(&nest), "{printed}");
    let (code, _, err) = p.antt(&["type", "--no-cache", "src/Main.antt", "g"]);
    assert!(code == 3 && err.contains("as a tree"), "{err}");
}
