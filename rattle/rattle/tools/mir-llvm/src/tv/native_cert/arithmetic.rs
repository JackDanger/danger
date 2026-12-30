//! Natural-number forms of the integer lemmas in asm_tv/arithmetic.
//! All constants come from the checked instruction pattern. Each generated
//! theorem must pass AnTT on its own, including the two signs separately.
const HALF: u64 = 1 << 31;
const FULL: u64 = 1 << 32;

pub(in super::super) fn quotient(d: u64, m: u64, scale: u64) -> String {
    // For negative input -y, floor(-y*m/scale)+1 = -floor((y*m-1)/scale).
    format!(
        "from Prim.Native.Nat use ℕ, ◌*◌, ◌-◌, ◌/◌, ◌<◌, ◌≤◌
from std.Path use ◌≡◌

pub quotient_positive : (y : ℕ) → y < {HALF} → y * {m} / {scale} ≡ y / {d}
quotient_positive y h = omega

pub quotient_negative : (y : ℕ) → 0 < y → y ≤ {HALF} → (y * {m} - 1) / {scale} ≡ y / {d}
quotient_negative y p h = omega

abbrev pub Refutation : Type 0
Refutation =
    ((y : ℕ) → y < {HALF} → y * {m} / {scale} ≡ y / {d}) ×
    ((y : ℕ) → 0 < y → y ≤ {HALF} → (y * {m} - 1) / {scale} ≡ y / {d})

pub unsat : Refutation
unsat = (quotient_positive, quotient_negative)

pub data Violation : Type 0 where
  positive_error : (y : ℕ) → y < {HALF} → (y * {m} / {scale} ≡ y / {d} → ⊥) → Violation
  negative_error : (y : ℕ) → 0 < y → y ≤ {HALF} → ((y * {m} - 1) / {scale} ≡ y / {d} → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (positive_error y h wrong) = wrong (deny.0 y h)
refute deny (negative_error y p h wrong) = wrong (deny.1 y p h)
"
    )
}

pub(in super::super) fn rotate(m: u64, bias: u64, odd: u64, scale: u64, limit: u64) -> [String; 3] {
    // Shift the signed interval by 2^31 into [0,2^32). Multiplication
    // by the odd multiplier preserves the shift modulo 2^32.
    let shifted = bias + HALF;
    let d = odd * scale;
    let high = FULL / scale;
    let residual = HALF - bias * odd;
    let multiple = HALF - residual;
    let inverse = format!(
        "from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌<◌
from std.Path use ◌≡◌

abbrev pub Refutation : Type 0
Refutation = (y : ℕ) → y < {FULL} →
    (((y * {m} + {shifted}) % {FULL}) * {odd} + {residual}) % {FULL} ≡ y

pub unsat : Refutation
unsat y h = omega

pub data Violation : Type 0 where
  failed : (y : ℕ) → y < {FULL} →
    ((((y * {m} + {shifted}) % {FULL}) * {odd} + {residual}) % {FULL} ≡ y → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (failed y h wrong) = wrong (deny y h)
"
    );
    let prelude = "from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌/◌, ◌<◌, ◌≤◌
from std.Path use ◌≡◌";
    // The original signed y is divisible by d iff y+2^31 has remainder
    // 2^31 mod d. The recognizer establishes bias=scale*floor(2^31/d).
    let complete = format!(
        "{prelude}

abbrev pub Refutation : Type 0
Refutation = (n : ℕ) → n < {FULL} → (n * {odd} + {residual}) % {FULL} % {d} ≡ {residual} →
    n / {scale} + n % {scale} * {high} ≤ {limit}

pub unsat : Refutation
unsat n h e = omega

pub data Violation : Type 0 where
  failed : (n : ℕ) → n < {FULL} → (n * {odd} + {residual}) % {FULL} % {d} ≡ {residual} →
    (n / {scale} + n % {scale} * {high} ≤ {limit} → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (failed n h e wrong) = wrong (deny n h e)
"
    );
    let sound = format!(
        "{prelude}

abbrev pub Refutation : Type 0
Refutation = (n : ℕ) → n < {FULL} → n / {scale} + n % {scale} * {high} ≤ {limit} →
    (n * {odd} + {residual}) % {FULL} + {multiple} ≡ n / {scale} * {d} + {HALF}

pub unsat : Refutation
unsat n h e = omega

pub data Violation : Type 0 where
  failed : (n : ℕ) → n < {FULL} → n / {scale} + n % {scale} * {high} ≤ {limit} →
    ((n * {odd} + {residual}) % {FULL} + {multiple} ≡ n / {scale} * {d} + {HALF} → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (failed n h e wrong) = wrong (deny n h e)
"
    );
    [inverse, complete, sound]
}

// Split the effect of MSUB into a quotient identity on magnitudes and
// subtraction modulo 2^w. The product has the dividend's sign, even for
// the signed case with a negative divisor. Both encodings agree at zero.
pub(in super::super) fn variable_remainder(modulus: u128) -> String {
    format!(
        "from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌*◌, ◌/◌, ◌%◌
from native.Nat use mod-add-div
from std.Path use ◌≡◌

abbrev modulus : ℕ
modulus = {modulus}

abbrev pos : ℕ → ℕ
pos x = x % modulus

abbrev neg : ℕ → ℕ
neg x = (modulus - pos x) % modulus

abbrev sub : ℕ → ℕ → ℕ
sub a b = (modulus + a - b) % modulus

abbrev both : ℕ → ℕ → ℕ → Type 0
both a p r = (sub (pos a) (pos p) ≡ pos r) × (sub (neg a) (neg p) ≡ neg r)

parts : (a p r : ℕ) → r + p ≡ a → both a p r
parts a p r h = (omega, omega)

abbrev pub Refutation : Type 0
Refutation = (a d : ℕ) → both a (d * (a / d)) (a % d)

pub unsat : Refutation
unsat a d = parts a (d * (a / d)) (a % d) (mod-add-div a d)

pub data Violation : Type 0 where
  wrong : (a d : ℕ) → (both a (d * (a / d)) (a % d) → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (wrong a d disagree) = disagree (deny a d)
"
    )
}

/// Literal word semantics of UMULH/MUL with both shifts. The correction
/// uses modular subtraction, with one word added before Nat subtraction.
/// A changed shift or multiplier must prove the new formula from scratch.
pub(in super::super) fn unsigned_quotient(
    width: u32,
    before: u64,
    m: u64,
    add: bool,
    after: u64,
    d: u64,
) -> String {
    let full = super::pow2(width);
    let wide = super::pow2(2 * width);
    let h = format!("((x / {before}) * {m} % {wide} / {full})");
    let (ops, numerator) = if add {
        (
            ", ◌+◌, ◌-◌",
            format!("(({h} + ((x / {before} + {full} - {h}) % {full} / 2)) % {full})"),
        )
    } else {
        ("", h)
    };
    format!(
        "from Prim.Native.Nat use ℕ, ◌*◌, ◌/◌, ◌%◌, ◌<◌{ops}
from std.Path use ◌≡◌

abbrev pub Refutation : Type 0
Refutation = (x : ℕ) → x < {full} → {numerator} / {after} ≡ x / {d}

pub unsat : Refutation
unsat x bound = omega

pub data Violation : Type 0 where
  failed : (x : ℕ) → x < {full} → ({numerator} / {after} ≡ x / {d} → ⊥) → Violation

pub refute : Refutation → Violation → ⊥
refute deny (failed x bound error) = error (deny x bound)
"
    )
}
