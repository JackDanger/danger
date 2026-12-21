// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt nf --shared FILE NAME`: a closed value of first-order data printed as a module of definitions
//! that keeps the sharing the value has in memory (`crates/antt-elab/src/shared.rs`). What it prints is
//! only text, so each test hands the text back to antt: it must check, and `refl` must prove it equal
//! to the definition that it was printed from.

mod common;

use std::path::PathBuf;
use std::process::Command;

struct Project {
    dir: PathBuf,
}

const DATA: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Tree : Type 0 where
  leaf : Tree
  node : Tree → Tree → Tree

pub data Vecℕ : ℕ → Type 0 where
  vnil : Vecℕ zero
  vcons : {n : ℕ} → ℕ → Vecℕ n → Vecℕ (suc n)

pub data Sized : Type 0 where
  sized : {n : ℕ} → Vecℕ n → Tree → Sized

pub data Mark : Type 0 where
  m- : Mark

pub data Marked : Mark → Type 0 where
  marked : (k : Mark) → Marked k

pub data Dashed : Type 0 where
  dashed : { -n : ℕ } { !k : Mark } { «in» : ℕ } → Vecℕ -n → Marked !k → Vecℕ «in» → Tree → Dashed

pub data T (A : Type 0) : Type 0 where
  stub : T A
  tip : A → T A
  fork : T A → T A → T A

pub data Both : Type 0 where
  both : T ℕ → T Tree → Both

pub data Ix : T ℕ → Type 0 where
  ix : (t : T ℕ) → Ix t

pub data At : Tree → Type 0 where
  at : (t : Tree) → At t

pub data Bx {A : Type 0} (a : A) : Type 0 where
  bx : Bx a

data Hidden : Type 0 where
  hid : Hidden

abbrev hidden : Hidden
hidden = hid

abbrev pub forty : ℕ
forty = ten+ (ten+ (ten+ (ten+ zero)))
  where
    ten+ : ℕ → ℕ
    ten+ n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
";

/// A second `leaf`, so that the bare name says too little.
const OTHER: &str = "\
pub data Twig : Type 0 where
  leaf : Twig
  twig : Twig → Twig → Twig
";

const VALUES: &str = "\
from sh.Data use ℕ, zero, suc, Tree, leaf, node, Vecℕ, vnil, vcons, Sized, sized, T, stub, tip, fork, Both, both, Ix, ix, At, at, Bx, bx, forty, m-, marked, Dashed, dashed
use sh.Other
from sh.Other use Twig, twig

abbrev pub grow : ℕ → Tree → Tree
grow zero t = t
grow (suc n) t = grow n (node t t)

abbrev pub big : Tree
big = grow forty leaf

abbrev pub one : Sized
one = sized (vcons zero vnil) big

abbrev pub dash : Dashed
dash = dashed vnil (marked m-) vnil big

abbrev pub growᵗ : ℕ → Twig → Twig
growᵗ zero t = t
growᵗ (suc n) t = growᵗ n (twig t t)

abbrev pub twigs : Twig
twigs = growᵗ forty Other.leaf

abbrev pub growᵀ : ℕ → T ℕ → T ℕ
growᵀ zero t = t
growᵀ (suc n) t = growᵀ n (fork t t)

abbrev pub small : T ℕ
small = growᵀ (suc (suc zero)) (tip zero)

abbrev pub large : T ℕ
large = growᵀ forty (tip zero)

abbrev pub indexed : Ix large
indexed = ix large

abbrev pub growᴾ : (A : Type 0) → ℕ → T A → T A
growᴾ A zero t = t
growᴾ A (suc n) t = growᴾ A n (fork t t)

abbrev pub twice : Both
twice = both (growᴾ ℕ forty stub) (growᴾ Tree forty stub)

abbrev pub placed : At big
placed = at big

abbrev pub boxed : Bx (suc zero)
boxed = bx

abbrev pub function : ℕ → ℕ
function = λ n. suc n
";

impl Project {
    fn new(tag: &str) -> Project {
        let dir = std::env::temp_dir().join(format!("antt-nf-shared-{tag}-{}", common::unique()));
        std::fs::create_dir_all(dir.join("src")).expect("mkdir");
        let p = Project { dir };
        p.write("antt-project.json", "{ \"name\": \"sh\" }\n");
        p.write("src/Data.antt", DATA);
        p.write("src/Other.antt", OTHER);
        p.write("src/Values.antt", VALUES);
        p
    }
    fn write(&self, file: &str, text: &str) {
        common::write(self.dir.join(file), text).expect("write");
    }
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(common::antt_program())
            .args(args)
            .arg("--no-cache")
            .current_dir(&self.dir)
            .env_remove("XDG_RUNTIME_DIR")
            .output()
            .expect("antt runs");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
    /// Prints `name` of `Values` with its sharing, puts the text beside it as the module `Printed`, and
    /// has antt check that `Printed.name` is `Values.name`, at `ty`, by `refl`. Gives back the text.
    fn round_trip(&self, name: &str, ty: &str) -> String {
        let (code, text, err) = self.antt(&["nf", "--shared", "src/Values.antt", name]);
        assert_eq!(code, 0, "{name}: {err}");
        self.write("src/Printed.antt", &text);
        self.write(
            "src/Same.antt",
            &format!(
                "use sh.Data\nuse sh.Other\nuse sh.Values\nuse sh.Printed\n\nabbrev pub same : Id ({ty}) Values.{name} Printed.{name}\nsame = refl\n"
            ),
        );
        let (code, out, err) = self.antt(&["check", "src/Same.antt"]);
        assert_eq!(code, 0, "{name}: the printed text:\n{text}\n{out}{err}");
        text
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// 2⁴¹ nodes as a tree, 41 as a graph. `antt nf` cannot print it, and `--shared` prints a definition at
/// every fourth depth: there a name saves 30 written nodes, and one depth lower it would save 14.
#[test]
fn a_value_that_is_small_only_as_a_graph_is_printed_and_is_the_value() {
    let p = Project::new("big");
    let (code, _, err) = p.antt(&["nf", "src/Values.antt", "big"]);
    assert_eq!(code, 3, "as a tree it is beyond printing: {err}");
    let text = p.round_trip("big", "Data.Tree");
    assert!(text.len() < 4_000, "{text}");
    // (`leaf` is declared twice, so it is written `Data.leaf`)
    assert!(
        text.starts_with("use sh.Data\nfrom sh.Data use Tree, node\n"),
        "{text}"
    );
    let named = (text.lines()).filter(|l| l.starts_with("abbrev big·") && l.ends_with(" : Tree"));
    assert_eq!(named.count(), 9, "{text}");
    assert!(
        text.contains("\nabbrev pub big : Tree\nbig = node (node (node (node big·37 big·37) "),
        "{text}"
    );
    let (_, _, err) = p.antt(&["nf", "--shared", "src/Values.antt", "big"]);
    assert!(
        err.contains(
            "src/Values.antt: big: printed as 10 definition(s); as a graph the value has 41 node(s)"
        ),
        "{err}"
    );
}

/// Of a normal form over 1 MiB a beginning is printed, with exit status 3, and `--whole` prints all of it. A short print stays whole, though it leaves out as much.
#[test]
fn a_long_normal_form_is_cut_unless_all_of_it_is_asked_for() {
    let p = Project::new("cut");
    let seventeen = format!("{}zero{}", "(suc ".repeat(17), ")".repeat(17));
    let text = format!(
        "from sh.Data use At, T, Tree, fork, leaf, stub, suc, tip, zero, ℕ\nfrom sh.Values use grow\n\nabbrev pub t : Tree\nt = grow {seventeen} leaf\n\n\
         abbrev first : {{A : Type 0}} → T A → ℕ\nfirst stub = zero\nfirst (tip a) = zero\nfirst (fork l r) = first l\n\nabbrev pub short : T (At t) → ℕ\nshort x = first x\n"
    );
    p.write("src/Long.antt", &text);
    let (code, short, err) = p.antt(&["nf", "src/Long.antt", "short"]);
    assert!(code == 0 && short.len() < 200, "{short}{err}");
    let (code, beginning, err) = p.antt(&["nf", "src/Long.antt", "t"]);
    assert_eq!(code, 3, "{err}");
    assert!(err.contains("`--whole` prints all of it"), "{err}");
    let (code, whole, err) = p.antt(&["nf", "--whole", "src/Long.antt", "t"]);
    assert_eq!((code, whole.matches("leaf").count()), (0, 1 << 17), "{err}");
    let shown = beginning.trim_end().strip_suffix('…').expect("a mark");
    assert!(
        shown.len() == 4096 && whole.starts_with(shown),
        "{beginning}"
    );
}

#[test]
fn an_implicit_field_is_written_by_its_name() {
    let p = Project::new("implicit");
    let text = p.round_trip("one", "Data.Sized");
    assert!(
        text.contains("one = sized {n = suc zero} (vcons {n = zero} zero vnil) (node "),
        "{text}"
    );
}

/// `{-` opens a block comment and `{!` a probe, `-}` closes a comment, and a name may begin or end so: a space keeps the brace from it.
/// Unspaced, the printed text did not read back. And a name that is a word of the language is written escaped.
#[test]
fn a_brace_is_kept_from_an_implicit_fields_name_and_from_a_value_that_ends_with_a_dash() {
    let p = Project::new("dashed");
    let text = p.round_trip("dash", "Data.Dashed");
    assert!(
        text.contains(
            "dash = dashed { -n = zero} { !k = m- } {«in» = zero} vnil (marked m-) vnil (node "
        ),
        "{text}"
    );
}

/// `leaf` is declared twice in what the session holds, so it is written after its module's name, which a `use` line
/// brings; `twig` is not.
#[test]
fn a_name_that_is_declared_twice_is_written_after_its_module() {
    let p = Project::new("twice");
    let text = p.round_trip("twigs", "Other.Twig");
    assert!(text.contains("twig Other.leaf Other.leaf"), "{text}");
    assert!(text.starts_with("use sh.Other\n"), "{text}");
    assert!(text.contains("from sh.Other use Twig, twig"), "{text}");
}

/// A name that is a part of an operator's is written after its module's, and a library that a name of the text hides behind `package`.
#[test]
fn a_name_is_kept_from_an_operators_part_and_a_library_from_a_name() {
    let p = Project::new("part");
    let data = "pub data sh : Type 0 where\n  x : sh\n  ◌x◌ : sh → sh → sh\n";
    p.write("src/Part.antt", data);
    let value = "use sh.Part\n\nabbrev pub v : Part.sh\nv = Part.◌x◌ Part.x Part.x\n";
    p.write("src/Two.antt", value);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "v"]);
    assert_eq!(code, 0, "{err}");
    p.write("src/Printed.antt", &text);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    assert_eq!(code, 0, "{text}\n{out}{err}");
}

/// A native number or text is printed as a literal, however it was made: in a value, and in the type of one.
#[test]
fn a_native_number_or_text_is_a_literal() {
    let p = Project::new("numbers");
    let project = "{ \"name\": \"sh\", \"native-extensions\": [\"nat\", \"char\", \"string\"] }\n";
    p.write("antt-project.json", project);
    let value = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌
from Prim.Native.Char use char\nfrom Prim.Native.String use String, [], ◌∷◌\n
pub data Vec : ℕ → Type 0 where\n  end : Vec zero\n  more : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n
abbrev pub two : Vec (suc (suc zero))\ntwo = more (suc (2 + 2)) (more zero end)\n
abbrev pub word : String\nword = char 97 tt ∷ char 98 tt ∷ []\n";
    p.write("src/Two.antt", value);
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "two"]);
    let says = "two : Vec 2\ntwo = more {n = 1} 5 (more {n = 0} 0 end)\n";
    assert!(code == 0 && text.contains(says), "{text}{err}");
    p.write("src/Printed.antt", &text);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    assert_eq!(code, 0, "{text}\n{out}{err}");
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "word"]);
    assert!(code == 0 && text.contains("word = \"ab\""), "{text}{err}");
    let stuck = "from Prim.Native.Nat use ℕ, suc\n\naxiom given : ℕ\n\nabove : ℕ\nabove = suc (suc given)\n";
    p.write("src/Stuck.antt", stuck);
    let (code, _, err) = p.antt(&["nf", "--shared", "src/Stuck.antt", "above"]);
    assert!(code == 1 && err.contains("it holds a stuck term"), "{err}");
}

/// The definitions that the text makes keep off a constructor's name.
#[test]
fn a_made_name_keeps_off_a_declared_one() {
    let p = Project::new("made");
    p.write("src/Other.antt", &format!("{OTHER}  big·37 : Twig\n"));
    assert!(p.round_trip("big", "Data.Tree").contains("big··37"));
}

/// A value of a type with parameters gets a definition too, at its type as the walk found it.
#[test]
fn a_value_of_a_type_with_parameters_is_defined_at_its_type() {
    let p = Project::new("parameters");
    let text = p.round_trip("small", "Data.T Data.ℕ");
    assert!(
        text.contains(
            "\nabbrev pub small : T ℕ\nsmall = fork (fork (tip zero) (tip zero)) (fork (tip zero) (tip zero))"
        ),
        "{text}"
    );
    let text = p.round_trip("large", "Data.T Data.ℕ");
    let named = text
        .lines()
        .filter(|l| l.starts_with("abbrev large·") && l.ends_with(" : T ℕ"));
    // (depths 3, 7, … 39)
    assert_eq!(named.count(), 10, "{text}");
}

/// The root's type is written from its value: an implicit argument by its name, and the module of
/// whatever stands in it imported.
#[test]
fn the_type_is_written_so_that_it_reads_back() {
    let p = Project::new("type");
    let text = p.round_trip("boxed", "Data.Bx (Data.suc Data.zero)");
    assert!(
        text.contains("\nabbrev pub boxed : Bx {A = ℕ} (suc zero)\nboxed = bx\n"),
        "{text}"
    );
}

/// A value that stands in a type is defined like any other, and the signature names it.
#[test]
fn a_large_value_in_the_type_is_named_there() {
    let p = Project::new("index");
    let text = p.round_trip("placed", "Data.At Values.big");
    assert!(text.len() < 4_000, "{text}");
    assert!(
        text.contains("\nabbrev pub placed : At placed·41\nplaced = at placed·41\n"),
        "{text}"
    );
    // the same where the value's own type has a parameter
    let text = p.round_trip("indexed", "Data.Ix Values.large");
    assert!(text.len() < 4_000, "{text}");
}

/// Equal values are one node. One that is met at two types has no one type, so it gets no definition;
/// where the sharing lies in such nodes, the text is refused and not written.
#[test]
fn a_text_that_would_be_too_large_is_refused() {
    let p = Project::new("too-large");
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "twice"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("the text would have over 5 million nodes (the value has 42 as a graph)")
            && err.ends_with("not printed [NotShared]\n"),
        "{err}"
    );
}

/// No text can declare a name that ends in a segment which antt made, so such a definition's value is printed under another.
#[test]
fn the_value_of_a_definition_that_antt_numbered_is_called_shared() {
    let p = Project::new("numbered");
    let clause =
        |lhs: &str, tree: &str| format!("f {lhs} = h\n  where\n    h : Tree\n    h = {tree}\n");
    let (first, second) = (clause("zero", "leaf"), clause("(suc n)", "node leaf leaf"));
    let head = "from sh.Data use ℕ, zero, suc, Tree, leaf, node\n\nabbrev pub f : ℕ → Tree\n";
    p.write("src/Two.antt", &format!("{head}{first}{second}"));
    let (code, text, err) = p.antt(&["nf", "--shared", "src/Two.antt", "f.@where.h.@again-2"]);
    assert_eq!(code, 0, "{err}");
    let wanted = "\nabbrev pub shared : Tree\nshared = node leaf leaf\n";
    assert!(text.ends_with(wanted), "{text}");
    p.write("src/Printed.antt", &text);
    let (code, out, err) = p.antt(&["check", "src/Printed.antt"]);
    assert_eq!(code, 0, "{text}\n{out}{err}");
}

/// A `use` line names its module as a new module beside the checked file can write it. No path leads from `sh` to `lib.Hid.K`, since `mod Hid` is not
/// `pub` in `lib`, and `lib.Open` passes that module on. `Far` reaches no module that does. Its text goes by the modules of `lib` all the same, and is refused once none passes the items on.
#[test]
fn a_use_line_names_its_module_as_a_module_beside_the_file_can_write_it() {
    let p = Project::new("through");
    std::fs::create_dir_all(p.dir.join("lib/Hid")).expect("mkdir");
    p.write(
        "antt-project.json",
        r#"{ "name": "sh", "mounts": { "lib": "lib" } }"#,
    );
    p.write("lib/antt-project.json", r#"{ "name": "lib", "src": "." }"#);
    p.write(
        "lib/Lib.antt",
        "pub mod Open\npub mod Ty\npub mod Ren\npub mod Give\nmod Hid\n",
    );
    p.write("lib/Hid.antt", "pub mod K\n");
    p.write(
        "lib/Hid/K.antt",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data D : Type 0 where\n  below : D\n\nabbrev pub d : D\nd = below\n",
    );
    p.write("lib/Open.antt", "pub use lib.Hid.K\n");
    p.write("lib/Ty.antt", "pub from lib.Hid.K use N, D, d\n");
    p.write("lib/Ren.antt", "");
    p.write(
        "lib/Give.antt",
        "from lib.Hid.K use N, z, s\n\nabbrev pub M : Type 0\nM = N\n\nabbrev pub one : M\none = s z\n",
    );
    p.write(
        "src/Values.antt",
        "abbrev pub two : lib.Open.K.N\ntwo = lib.Open.K.s (lib.Open.K.s lib.Open.K.z)\n",
    );
    let text = p.round_trip("two", "lib.Open.K.N");
    assert!(text.starts_with("from lib.Open.K use N, s, z\n"), "{text}");
    // (only the data type is passed on: a constructor is written behind it)
    p.write("lib/Open.antt", "");
    p.write(
        "src/Values.antt",
        "from lib.Ty use N\n\nabbrev pub two : N\ntwo = N.s (N.s N.z)\n",
    );
    let text = p.round_trip("two", "lib.Ty.N");
    assert!(
        text.starts_with("from lib.Ty use N\n") && text.ends_with("\ntwo = N.s (N.s N.z)\n"),
        "{text}"
    );
    // (passed on under other names: each is written behind a qualifier for the module that passes it on)
    p.write(
        "lib/Ren.antt",
        "pub from lib.Hid.K use N as M, z as zz, s as ss\n",
    );
    p.write(
        "src/Values.antt",
        "abbrev pub two : lib.Ren.M\ntwo = lib.Ren.ss (lib.Ren.ss lib.Ren.zz)\n",
    );
    let text = p.round_trip("two", "lib.Ren.M");
    assert!(
        text.starts_with("use lib.Ren\n") && text.ends_with("\ntwo = Ren.ss (Ren.ss Ren.zz)\n"),
        "{text}"
    );
    p.write(
        "src/Far.antt",
        "abbrev pub mine : lib.Give.M\nmine = lib.Give.one\n",
    );
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Far.antt", "mine"]);
    assert!(
        code == 0 && out.ends_with("\nmine = Ren.ss Ren.zz\n"),
        "{out}{err}"
    );
    p.write("lib/Ren.antt", "");
    p.write("lib/Ty.antt", "pub from lib.Hid.K use D, d\n");
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Far.antt", "mine"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("antt found no way to write `lib.Hid.K."),
        "{err}"
    );
    // (a constructor that is spelled like a definition derived for its type is written behind the type like any other)
    p.write(
        "src/Values.antt",
        "abbrev pub two : lib.Ty.D\ntwo = lib.Ty.d\n",
    );
    let text = p.round_trip("two", "lib.Ty.D");
    assert!(text.ends_with("\ntwo = D.below\n"), "{text}");
    // (`sh.Values` itself sees its `mod Sec`, which is not `pub`. A module beside it does not, but can take from it what it passes on.)
    std::fs::create_dir_all(p.dir.join("src/Values")).expect("mkdir");
    p.write(
        "src/Values/Sec.antt",
        "pub data W : Type 0 where\n  w : W\n",
    );
    p.write(
        "src/Values.antt",
        "mod Sec\n\nabbrev pub two : sh.Values.Sec.W\ntwo = sh.Values.Sec.w\n",
    );
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "two"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("antt found no way to write `sh.Values.Sec.")
            && err.contains("its module is private to this file's module and the modules below it"),
        "{err}"
    );
    p.write(
        "src/Values.antt",
        "mod Sec\npub from sh.Values.Sec use W, w\n\nabbrev pub two : W\ntwo = w\n",
    );
    let text = p.round_trip("two", "Values.W");
    assert!(text.starts_with("from sh.Values use W, w\n"), "{text}");
}

#[test]
fn what_is_no_first_order_data_is_refused_in_words() {
    let p = Project::new("refused");
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Values.antt", "function"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(err.contains("it holds a function or a path"), "{err}");
    let (code, _, err) = p.antt(&["nf", "--shared", "src/Values.antt", "nothing"]);
    assert_eq!(code, 2, "{err}");
    assert!(
        err.contains("no admitted definition named `nothing`"),
        "{err}"
    );
    let (code, out, err) = p.antt(&["nf", "--shared", "src/Data.antt", "hidden"]);
    assert_eq!((code, out.as_str()), (1, ""), "{err}");
    assert!(
        err.contains("`sh.Data.Hidden` is private to its module (it is not marked `pub`)"),
        "{err}"
    );
    // a file that no project makes a module is not checked at all
    let alone = p.dir.join("Alone.antt");
    common::write(
        &alone,
        "data B : Type 0 where\n  t f : B\n\nabbrev x : B\nx = t\n",
    )
    .expect("write");
    let outside =
        std::env::temp_dir().join(format!("antt-nf-shared-alone-{}.antt", std::process::id()));
    std::fs::rename(&alone, &outside).expect("move");
    let (code, out, err) = p.antt(&["nf", "--shared", outside.to_str().expect("utf-8"), "x"]);
    let _ = common::remove_file(&outside);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(err.contains(":1:1: NoModule: "), "{err}");
}
