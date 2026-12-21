// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The LAW of the `nat` extension's native operations (see
//! `antt_terms::native::ScalarLiterals::reduce`): on numerals, what the extension computes IS what
//! the module's checked body computes. The kernel cannot check it. This test samples it, through
//! the kernel. The module's own definitions are admitted a second time under reference names (`◌+ᴿ◌`,
//! …), which nothing binds, so they compute by their clauses over the same ℕ. For a spread
//! of argument pairs, one past the 64-bit word among them, conversion must find
//! `a ∘ᴺ b ≡ a ∘ᴿ b`: the left side natively (the module's operation, renamed at the import), the
//! right by the body. The reference text is the module's source with the operation names changed
//! and its comments, marks and unneeded declarations dropped, so it cannot drift.

// (Rattle's gate builds this test under Bazel from this one file. A second file taken in here builds under Cargo and
// breaks their gate.)
use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The module's definitions under reference names. Its data types ℕ and Ordering are dropped and
/// imported instead, so that both sides compute in the one ℕ that is bound to the numerals. The
/// order, `Fin` and `∣`, which no operation mentions, are dropped. The native operations are imported as `◌+ᴺ◌` and
/// so on: a use that the renaming missed is then an unknown name, not a call of the native one.
fn reference_module() -> String {
    let src = antt_native::nat::MODULE;
    let body = src
        .split_once("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n")
        .expect("the module declares ℕ first")
        .1;
    let mut out = body.to_string();
    for dropped in [
        "pub data Ordering : Type 0 where\n  lt eq gt : Ordering\n",
        "infix 50 ◌≤◌ ◌<◌\npub data ◌≤◌ : ℕ → ℕ → Type 0 where\n  zero-le : {n : ℕ} → zero ≤ n\n  suc-le-suc : {n m : ℕ} → n ≤ m → suc n ≤ suc m\n",
        "abbrev pub ◌<◌ : ℕ → ℕ → Type 0\nn < m = suc n ≤ m\n",
        "abbrev pub Fin : ℕ → Type 0\nFin n = (i : ℕ) × (i < n)\n",
        "infix 50 ◌∣◌\nabbrev pub ◌∣◌ : ℕ → ℕ → Type 0\na ∣ b = ∥ ((c : ℕ) × ((i : 𝕀) → ℕ [ i = 0 ↦ b | i = 1 ↦ a * c ])) ∥₁\n",
    ] {
        assert!(out.contains(dropped), "the module declares:\n{dropped}");
        out = out.replace(dropped, "");
    }
    // (comments go first: an operator's sign may stand in one; the `unfolding` lines go, and each marked definition is an
    // `abbrev`, so that the reference computes by its clauses; `pub` goes too: nothing names the reference from outside)
    out = (out.lines())
        .filter(|l| !l.starts_with("--") && !l.starts_with("unfolding "))
        .fold(String::new(), |s, l| {
            let marks = ["unfoldable ", "abbrev ", "pub "];
            let bare = (marks.iter()).fold(l, |l, mark| l.strip_prefix(mark).unwrap_or(l));
            let defines =
                bare.len() < l.len() && !bare.starts_with("data ") && !bare.starts_with("record ");
            s + if defines { "abbrev " } else { "" } + bare + "\n"
        });
    for op in ["+", "*", "-", "/", "%", "^"] {
        out = out
            .replace(&format!("◌{op}◌"), &format!("◌{op}ᴿ◌"))
            .replace(&format!(" {op} "), &format!(" {op}ᴿ "));
    }
    for f in [
        "compare",
        "divmod",
        "div_helper",
        "mod_helper",
        "pred",
        "min",
        "max",
        "digits",
        "bitwise",
        "differ",
        "bit_and",
        "bit_or",
        "bit_xor",
        "shift_left",
        "shift_right",
        "halvings",
        "log2",
    ] {
        out = out.replace(f, &format!("{f}ᴿ"));
    }
    assert!(
        !out.contains(" + ")
            && out.contains("abbrev ◌+ᴿ◌ : ℕ → ℕ → ℕ")
            && out.contains("Ordering.lt"),
        "renamed the operations, kept the types"
    );
    // (the names are replaced wherever their letters stand: none may be the beginning of a longer name)
    assert!(
        (out.split('ᴿ').skip(1)).all(|after| !after.starts_with(char::is_alphanumeric)),
        "a renamed name is the beginning of a longer one:\n{out}"
    );
    format!(
        "from Prim.Native.Nat use ℕ, zero, suc, Ordering, ◌+◌ as ◌+ᴺ◌, ◌*◌ as ◌*ᴺ◌, ◌-◌ as ◌-ᴺ◌, ◌/◌ as ◌/ᴺ◌, ◌%◌ as ◌%ᴺ◌, ◌^◌ as ◌^ᴺ◌, compare as compareᴺ, min as minᴺ, max as maxᴺ, bit_and as bit_andᴺ, bit_or as bit_orᴺ, bit_xor as bit_xorᴺ, shift_left as shift_leftᴺ, shift_right as shift_rightᴺ, log2 as log2ᴺ\n{out}"
    )
}

/// Argument pairs: every pair of small numerals (the clauses' base and step cases many times
/// over, division by zero included), a few larger ones, and — because the bodies recurse on the
/// FIRST argument of `+`/`*`, on the smaller of `-`/`compare`/`min`/`max`, and on the dividend of `/` and `%` —
/// a small operand against a HUGE one (2⁶⁴−1, 2⁶⁴, 2⁶⁴+1, 10³⁰, 2¹²⁷): those reach `reduce`'s large
/// branch and `checked_add`'s overflow seam while the body stays affordable. (Two huge operands,
/// `*`'s large branch except `0 * huge`, and every power whose value passes 400, except `huge ^ 0`, are beyond the
/// unary body; `native_ops_large.rs` and `crates/antt-native/tests/nat_second_oracle` hold those to another oracle.)
fn samples() -> Vec<(u128, u128)> {
    let mut v = Vec::new();
    for a in 0..=12u128 {
        for b in 0..=12u128 {
            v.push((a, b));
        }
    }
    for &(a, b) in &[
        (40, 7),
        (7, 40),
        (63, 64),
        (64, 63),
        (100, 1),
        (1, 100),
        (99, 99),
        (128, 3),
    ] {
        v.push((a, b));
    }
    v
}

/// (small, HUGE) pairs per operation index, ordered so the body's recursion is on the small side.
fn seam_samples(op: usize) -> Vec<(u128, u128)> {
    let w = 1u128 << 64;
    let huge = [w - 1, w, w + 1, 10u128.pow(30), 1u128 << 127];
    let small = [0u128, 1, 2, 3, 5, 12];
    let mut v = Vec::new();
    for &h in &huge {
        for &s in &small {
            match op {
                // +: recursion on the first argument; *: only 0 · huge is affordable by the body
                0 => v.push((s, h)),
                1 => {
                    if s == 0 {
                        v.push((s, h));
                    }
                }
                // -, compare, min and max: the smaller operand bounds the recursion, on either side
                2 | 5 | 7 | 8 => {
                    v.push((s, h));
                    v.push((h, s));
                }
                // on binary digits: the body halves the second argument too, unless the first is 0
                9..=11 => {
                    if s == 0 {
                        v.push((s, h));
                    }
                }
                // ^: a huge base to the power 0 is the body's first clause; its other powers multiply
                // by the base, which is beyond the body
                6 => {
                    if s == 0 {
                        v.push((h, s));
                    }
                }
                // / and %: recursion on the dividend; and huge by 0, the first clause
                _ => {
                    v.push((s, h));
                    if s == 0 {
                        v.push((h, 0));
                    }
                }
            }
        }
    }
    v
}

#[test]
fn native_operations_agree_with_their_checked_bodies_on_numerals() {
    antt_terms::with_large_stack(|stack| {
        let mut src = reference_module();
        src.push('\n');
        let ops: [(&str, &str, &str); 15] = [
            ("+ᴺ", "+ᴿ", "ℕ"),
            ("*ᴺ", "*ᴿ", "ℕ"),
            ("-ᴺ", "-ᴿ", "ℕ"),
            ("/ᴺ", "/ᴿ", "ℕ"),
            ("%ᴺ", "%ᴿ", "ℕ"),
            ("compareᴺ", "compareᴿ", "Ordering"),
            ("^ᴺ", "^ᴿ", "ℕ"),
            ("minᴺ", "minᴿ", "ℕ"),
            ("maxᴺ", "maxᴿ", "ℕ"),
            ("bit_andᴺ", "bit_andᴿ", "ℕ"),
            ("bit_orᴺ", "bit_orᴿ", "ℕ"),
            ("bit_xorᴺ", "bit_xorᴿ", "ℕ"),
            ("shift_leftᴺ", "shift_leftᴿ", "ℕ"),
            ("shift_rightᴺ", "shift_rightᴿ", "ℕ"),
            ("log2ᴺ", "log2ᴿ", "ℕ"),
        ];
        let mut names = Vec::new();
        for (k, (nat, reference, ty)) in ops.iter().enumerate() {
            for (a, b) in samples().into_iter().chain(seam_samples(k)) {
                // (multiplication by the unary body is quadratic: keep its larger samples out)
                if k == 1 && a * b > 400 {
                    continue;
                }
                // (and a power by it is worse: keep to results that it can write out)
                if k == 6 && b > 1 && a.checked_pow(b as u32).is_none_or(|p| p > 400) {
                    continue;
                }
                // (a shift computes that power; `log2` has one argument)
                if matches!(k, 12 | 13) && (b > 6 || a > 12) || k == 14 && (b > 12 || a > 128) {
                    continue;
                }
                let name = format!("law-{k}-{a}-{b}");
                let (lhs, rhs) = if k == 14 {
                    let n = 13 * a.min(12) + b;
                    (format!("{nat} {n}"), format!("{reference} {n}"))
                } else if nat.starts_with(char::is_alphabetic) {
                    (format!("{nat} {a} {b}"), format!("{reference} {a} {b}"))
                } else {
                    (format!("{a} {nat} {b}"), format!("{a} {reference} {b}"))
                };
                src.push_str(&format!(
                    "abbrev {name} : (i : 𝕀) → {ty} [ i = 0 ↦ {lhs} | i = 1 ↦ {rhs} ]\n{name} i = {rhs}\n\n"
                ));
                names.push(name);
            }
        }
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let failures: Vec<String> = checked
            .decls
            .iter()
            .filter(|d| d.status != Status::Admitted)
            .map(|d| {
                format!(
                    "{}: {:?} {}",
                    d.name,
                    d.status,
                    (d.errors.first()).map_or(String::new(), |e| e.message.finding())
                )
            })
            .collect();
        assert!(
            failures.is_empty(),
            "the native result and the body disagree (or the reference module failed):\n{}",
            failures.join("\n")
        );
        // every law declaration was there and admitted
        for n in &names {
            assert!(checked.decls.iter().any(|d| &d.name == n), "{n} missing");
        }
        eprintln!("{} law instances checked", names.len());
    });
}
