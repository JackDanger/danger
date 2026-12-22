// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a definition computes to, as data (`antt_elab::items::KernelItems::value`).

use antt_elab::items::{Datum, KernelItems};
use antt_elab::session::{CheckOptions, check_file_with};
use antt_terms::ErrorKind;

const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌
from Prim.Native.Char use Char, char
from Prim.Native.String use String, [], ◌∷◌

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

down : ℕ → List ℕ → List ℕ
down zero rest = rest
down (suc n) rest = down n (cons (n + 255) rest)

two : List ℕ × Unit {0}
two = (down 2 nil, tt)

many : List ℕ
many = down 100000 nil

length : List ℕ → ℕ
length nil = zero
length (cons _ rest) = suc (length rest)

made : List ℕ
made = cons zero (cons (suc (1 + 1)) (cons (length (down 256 nil)) (cons (suc 18446744073709551615) nil)))

spelled : Char × String × String
spelled = (char (96 + 1) tt, char 98 tt ∷ \"c\" ∷ \"d\", [])

wide : ℕ
wide = 3 ^ 4000000000

axiom given : ℕ

stuck : List ℕ
stuck = cons given nil

above : ℕ
above = suc (suc given)
";

#[test]
fn a_value_is_listed_node_by_node_through_abstract_definitions() {
    antt_terms::with_large_stack(|stack| {
        let natives =
            antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat,char,string");
        let options = CheckOptions {
            natives: natives.expect("they are offered"),
            ..CheckOptions::on(stack)
        };
        let checked = check_file_with(TEXT, options);
        let value = |name| KernelItems::of(&checked.globals).value(&checked.kernel_name(name));
        let short = |it: &Datum| match it {
            Datum::Constructor { name, fields } => {
                format!("{}/{fields}", name.rsplit('.').next().expect("a name"))
            }
            Datum::Record { labels } => format!("{labels:?}"),
            Datum::Literal { extension, bytes } => format!("{extension} {bytes:?}"),
        };
        let two: Vec<String> = value("two").expect("data").iter().map(short).collect();
        let wanted = r#"["0", "1"] cons/2 nat [255] cons/2 nat [0, 1] nil/0 []"#;
        assert_eq!(two.join(" "), wanted);
        // (a number, a character and a text are literals, however they were made)
        let spelled: Vec<String> = value("spelled").expect("data").iter().map(short).collect();
        let wanted = r#"["0", "1", "2"] char [97] string [98, 99, 100] string []"#;
        assert_eq!(spelled.join(" "), wanted);
        let made: Vec<String> = value("made").expect("data").iter().map(short).collect();
        let wanted = "cons/2 nat [] cons/2 nat [3] cons/2 nat [0, 1] cons/2 nat [0, 0, 0, 0, 0, 0, 0, 0, 1] nil/0";
        assert_eq!(made.join(" "), wanted);
        // (and the session's arena keeps none of it)
        let nodes = || checked.globals.terms().final_lengths();
        let before = nodes();
        assert_eq!(value("many").expect("data").len(), 200_001);
        assert_eq!(nodes(), before);
        // (a host may ask inside a region of its own)
        let region = checked.globals.terms().scratch();
        assert!(value("made").is_ok() && checked.normal_form("made").is_ok());
        drop(region);
        let wide = value("wide").expect_err("a limit").message;
        assert!(
            wide.contains("one operation alone was charged more"),
            "{wide}"
        );
        for (name, kind) in [
            ("down", ErrorKind::NotYetSupported),
            ("stuck", ErrorKind::NotYetSupported),
            ("above", ErrorKind::NotYetSupported),
            ("given", ErrorKind::UnknownDefinition),
            ("none", ErrorKind::UnknownDefinition),
        ] {
            assert_eq!(value(name).expect_err(name).kind, kind, "{name}");
        }
    });
}
