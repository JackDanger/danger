#!/usr/bin/env python3
# Modified by Anthropic, 2026-12-13

"""Generate the negPath benchmark at decimal sizes for antt, cctt and cubical Agda
(bench/cross/README.md, "negPath").

The program is cctt's tests/bench/negPath.cctt: transport true along the univalence path of
boolean negation composed with itself n times in the universe. antt's transcription is
bench/negpath.core.antt (whose own sizes are powers of two); this writes the same prelude with
decimal n so that the three systems run equal n, and for antt and cctt both ways of demanding the
answer: printing the normal form (nf) and deciding it by conversion against the expected boolean
(conv) — the latter is what a proof checker does. cctt's and Agda's BoolPathN n is n compositions
of n+1 negation paths (iter starts from negPath); antt's powPath n is n compositions of n negation
paths onto refl — one V-coercion in n of difference, and opposite expected parity.

Usage: gen_negpath.py ANTT_BENCH_DIR CCTT_DIR OUT_DIR
  writes OUT_DIR/antt/negpath_N_{nf,conv}.core.antt, CCTT_DIR/tests/bench/negPath_{base,N_nf,N_conv}.cctt
  (they must sit beside basics/nat/bool.cctt, which they import; cctt's own files are not touched),
  OUT_DIR/agda-cubical/BoolBench{Base,N}.agda (+ bench.agda-lib). Keep OUT_DIR outside the antt
  source tree: its tests load every *.antt file under fixtures/ and bench/.
"""

import os
import sys

SIZES = [1000, 10000, 100000, 1000000]
CCTT_NUM = {1000: "n1k", 10000: "n10k", 100000: "n100k", 1000000: "n1m"}


def antt_numerals():
    # decimal numerals by the eliminator: ten = suc^10 zero, then products
    return """addN : ℕ → ℕ → ℕ
addN = λ a b. elim ℕ {0} (λ _. ℕ) b (λ k ih. suc ih) a

mulN : ℕ → ℕ → ℕ
mulN = λ a b. elim ℕ {0} (λ _. ℕ) zero (λ k ih. addN b ih) a

ten : ℕ
ten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
n1000 : ℕ
n1000 = mulN ten (mulN ten ten)
n10000 : ℕ
n10000 = mulN ten n1000
n100000 : ℕ
n100000 = mulN ten n10000
n1000000 : ℕ
n1000000 = mulN n1000 n1000
"""


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    antt_bench, cctt_dir, out = sys.argv[1:]
    src = open(os.path.join(antt_bench, "negpath.core.antt"), encoding="utf-8").read()
    prelude = src[: src.index("double : ℕ → ℕ")]
    os.makedirs(os.path.join(out, "antt"), exist_ok=True)
    os.makedirs(os.path.join(out, "agda-cubical"), exist_ok=True)
    # a project file so that Agda finds the cubical library (agda.withPackages registers it)
    with open(
        os.path.join(out, "agda-cubical", "bench.agda-lib"), "w", encoding="utf-8"
    ) as f:
        f.write("name: negpath-bench\ndepend: cubical\ninclude: .\n")
    bench = os.path.join(cctt_dir, "tests", "bench")
    # cctt: the base (imports + BoolPathN + val; negPath.cctt's unused `fun` is left out), then per n
    head = """
import basics;
import nat;
import bool;

BoolPathN (n : ℕ) :=
  iter (Bool = Bool) (λ p. p ∙ negPath) negPath n;

val (n : ℕ) : Bool := coe 0 1 (BoolPathN n) true;
"""
    with open(os.path.join(bench, "negPath_base.cctt"), "w", encoding="utf-8") as f:
        f.write(head)
    for n in SIZES:
        body = (
            prelude
            + antt_numerals()
            + f"""
t{n} : IsEquivNot → Bool
t{n} = λ c. transportPow c n{n} true
"""
        )
        with open(
            os.path.join(out, "antt", f"negpath_{n}_nf.core.antt"),
            "w",
            encoding="utf-8",
        ) as f:
            f.write(body)  # run as: antt nf FILE t{n}
        with open(
            os.path.join(out, "antt", f"negpath_{n}_conv.core.antt"),
            "w",
            encoding="utf-8",
        ) as f:
            f.write(
                body
                + f"""
-- decided by conversion: η on c, then the transport computes to true (n even)
conv{n} : Path (IsEquivNot → Bool) t{n} (λ c. true)
conv{n} = ⟨i⟩ λ c. true
"""
            )
        with open(
            os.path.join(bench, f"negPath_{n}_nf.cctt"), "w", encoding="utf-8"
        ) as f:
            f.write(
                head + f"\ntest := val {CCTT_NUM[n]};\n"
            )  # run as: cctt FILE nf test
        with open(
            os.path.join(bench, f"negPath_{n}_conv.cctt"), "w", encoding="utf-8"
        ) as f:
            f.write(head + f"\ntest : val {CCTT_NUM[n]} = false := refl;\n")
        with open(
            os.path.join(out, "agda-cubical", f"BoolBench{n}.agda"),
            "w",
            encoding="utf-8",
        ) as f:
            f.write(f"""{{-# OPTIONS --cubical --guardedness #-}}
-- cctt's agda/BoolBench.agda at n = {n} (its `open import Cubical.Foundations.Everything` is
-- spelled as the Prelude: cubical 0.9 ships no Everything modules, and its library-wide
-- --guardedness flag must be repeated by an importer; its unused `fun` is left out; nothing else differs)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Bool

BoolPathN : ℕ → Bool ≡ Bool
BoolPathN n = iter n (λ p → p ∙ notEq) notEq

val : ℕ → Bool
val n = transport (BoolPathN n) true

test : val {n} ≡ false
test = refl
""")
    with open(
        os.path.join(out, "agda-cubical", "BoolBenchBase.agda"), "w", encoding="utf-8"
    ) as f:
        f.write("""{-# OPTIONS --cubical --guardedness #-}
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Bool

BoolPathN : ℕ → Bool ≡ Bool
BoolPathN n = iter n (λ p → p ∙ notEq) notEq

val : ℕ → Bool
val n = transport (BoolPathN n) true
""")
    print("sizes:", SIZES)


if __name__ == "__main__":
    main()
