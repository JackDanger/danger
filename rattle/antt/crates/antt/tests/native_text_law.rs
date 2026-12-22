// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The LAW of the `char` and `string` extensions' native operations (see
//! `antt_terms::native::ScalarLiterals::reduce`): at literals, what the extension computes IS what the module's checked
//! body computes. The kernel cannot check it. This test samples it, through the kernel, as `native_ops_law.rs` does for
//! `nat`: the modules' own definitions are admitted a second time under reference names (`lenᴿ`, …), which nothing binds,
//! so they compute by their clauses over the same `Char` and `String`. For a spread of texts conversion must find the
//! native answer and the reference's equal. The reference text is the modules' source with the operations' names changed
//! and its comments, marks, lemmas and data declarations dropped, so it cannot drift.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The operations, by their names in the two modules.
const OPS: [&str; 8] = [
    "len_utf8", "◌++◌", "len", "count", "compare", "char_at", "slice", "find",
];

/// The definitions of `module` from its first operation on, as abbreviations: no comment, mark, `use` line, fixity, data
/// declaration or lemma (the one that stands in a module itself ends in `-def`).
fn definitions(module: &str, from: &str) -> String {
    let body = &module[module.find(from).expect("the module has this line")..];
    let mut out = String::new();
    for block in body.split("\n\n") {
        let lines = block
            .lines()
            .filter(|l| !l.starts_with("--") && !l.starts_with("infix"));
        let lines: Vec<&str> = lines.collect();
        let Some(first) = lines.first() else { continue };
        let bare = ["abbrev ", "pub "]
            .iter()
            .fold(*first, |l, mark| l.strip_prefix(mark).unwrap_or(l));
        let name = bare.split(' ').next().expect("a signature");
        if bare.starts_with("data ") || name.ends_with("_def") {
            continue;
        }
        out += &format!("abbrev {bare}\n{}\n\n", lines[1..].join("\n"));
    }
    out
}

fn reference_module() -> String {
    let mut out = definitions(antt_native::char::MODULE, "abbrev width₃")
        + &definitions(antt_native::string::MODULE, "-- (native) Rust's `push_str`");
    out = out.replace("◌++◌", "◌++ᴿ◌").replace(" ++ ", " ++ᴿ ");
    // (`compare_ℕ` is `nat`'s, and stays; in `char`'s module it is written `compare`)
    out = out
        .replace("compare_ℕ", "\0")
        .replace("(compare (code c)", "(\0 (code c)");
    for f in [
        "len_utf8", "len", "count", "compare", "char_at", "slice", "find", "width₃", "width₂",
        "width", "then", "past", "fits", "same", "begins",
    ] {
        // (whole words: `len` begins `len_utf8`)
        let mut renamed = String::new();
        let mut rest = &*out;
        while let Some(at) = rest.find(f) {
            let after = &rest[at + f.len()..];
            let whole = !after
                .starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | 'ᴿ' | '₂' | '₃'))
                && !rest[..at].ends_with(char::is_alphanumeric);
            renamed += &rest[..at + f.len()];
            renamed += if whole { "ᴿ" } else { "" };
            rest = after;
        }
        out = renamed + rest;
    }
    out = out.replace('\0', "compare_ℕ");
    assert!(
        out.contains("abbrev lenᴿ : String → ℕ")
            && out.contains("len_utf8ᴿ c + lenᴿ s")
            && !out.contains("_def"),
        "renamed the operations, dropped the lemmas:\n{out}"
    );
    format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌-◌, Ordering, compare as compare_ℕ\n\
         from Prim.Native.Char use Char, char, code, nul, len_utf8, IsScalar\n\
         from Prim.Native.String use String, [], ◌∷◌, ◌++◌, len, count, compare, char_at, slice, find\n\
         infixl 65 ◌++ᴿ◌\n\n{out}"
    )
}

/// Texts of one to four bytes a character, the empty one, two in which a beginning repeats, what needs an escape, and the
/// ends of the ranges.
const TEXTS: [&str; 14] = [
    "",
    "a",
    "ab",
    "ba",
    "aab",
    "aaab",
    "λ",
    "aλb",
    "→𝕀",
    "𝕀→",
    "a\0b",
    "\u{7f}\u{80}\u{7ff}\u{800}",
    "\u{ffff}\u{10000}",
    "\u{d7ff}\u{e000}\u{10ffff}",
];

#[test]
fn native_operations_agree_with_their_checked_bodies_at_literals() {
    antt_terms::with_large_stack(|stack| {
        let (mut src, mut names) = (reference_module(), Vec::new());
        let mut law = |ty: &str, native: String, reference: String| {
            let name = format!("law-{}", names.len());
            src.push_str(&format!(
                "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {native} | i = 1 ↦ {reference} ]\n{name} i = {reference}\n\n"
            ));
            names.push(name);
        };
        let lit = antt_text::quoted::write;
        for s in TEXTS {
            let q = lit(s);
            law("ℕ", format!("len {q}"), format!("lenᴿ {q}"));
            law("ℕ", format!("count {q}"), format!("countᴿ {q}"));
            for c in s.chars() {
                let c = lit(c.encode_utf8(&mut [0; 4]));
                law("ℕ", format!("len_utf8 {c}"), format!("len_utf8ᴿ {c}"));
            }
            for i in 0..=s.len() + 1 {
                law(
                    "Char",
                    format!("char_at {q} {i}"),
                    format!("char_atᴿ {q} {i}"),
                );
                for j in 0..=s.len() + 1 {
                    law(
                        "String",
                        format!("slice {q} {i} {j}"),
                        format!("sliceᴿ {q} {i} {j}"),
                    );
                }
            }
            // positions past 2⁶⁴
            let (far, farther) = ("18446744073709551617", "18446744073709551618");
            law(
                "Char",
                format!("char_at {q} {far}"),
                format!("char_atᴿ {q} {far}"),
            );
            for (a, b) in [
                ("0", far),
                ("1", far),
                (far, farther),
                (farther, far),
                (far, "1"),
            ] {
                law(
                    "String",
                    format!("slice {q} {a} {b}"),
                    format!("sliceᴿ {q} {a} {b}"),
                );
            }
            for t in TEXTS {
                let t = lit(t);
                law("String", format!("{q} ++ {t}"), format!("{q} ++ᴿ {t}"));
                law(
                    "Ordering",
                    format!("compare {q} {t}"),
                    format!("compareᴿ {q} {t}"),
                );
                law("ℕ", format!("find {q} {t}"), format!("findᴿ {q} {t}"));
            }
        }
        // the clause that proof fields put on trust: the module's `IsScalar` holds at the number of
        // every character that has a payload. Sampled: a constructor folds only where it does. (Where it does not hold:
        // fixtures/native/accept/ACharIsANumberWithAProof.antt.)
        let ends = [
            0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x1_0000, 0x10_FFFF,
        ];
        let spread = (0..0x11_0000).step_by(4099);
        for c in ends.into_iter().chain(spread).filter_map(char::from_u32) {
            let q = lit(c.encode_utf8(&mut [0; 4]));
            law("Char", format!("char {} tt", u32::from(c)), q);
        }
        // the upper end of the range, from both sides (its other ends are in that fixture)
        law("Type 0", "IsScalar 1114111".to_string(), "Unit".to_string());
        law("Type 0", "IsScalar 1114112".to_string(), "⊥".to_string());
        assert_eq!(
            OPS.len(),
            antt_native::char::OPS.len() + antt_native::string::OPS.len()
        );
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat,char,string")
            .expect("all three are offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}\n{src}", checked.stopped);
        let failures: Vec<String> = (checked.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| {
                let why = (d.errors.first()).map_or(String::new(), |e| e.message.finding());
                format!("{}: {:?} {why}", d.name, d.status)
            })
            .collect();
        assert!(
            failures.is_empty(),
            "the native result and the body disagree (or the reference module failed):\n{}",
            failures.join("\n")
        );
        for n in &names {
            assert!(checked.decls.iter().any(|d| &d.name == n), "{n} missing");
        }
        eprintln!("{} law instances checked", names.len());
    });
}
