-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Mirrors the Lean file of the same name.
-- Results of conversions between number formats.
use X86.Arith.FloatArith.{Precision-control, Precision-rounding}
use X86.Arith.FloatCompare.{Precision-format}
use X86.Arith.Ieee
use X86.Arith.Ieee.{FloatFormat, FloatFormat-width, FloatResult, FloatResult-resize, FloatValue}
use X86.Arith.Ieee.FloatValue.{finite, infinity, nan}
use X86.Arith.Packed.{Sign-saturate}
use X86.Arith.Scalar.{Sign-toInt}
use X86.Base.Bits
use X86.Base.Bits.{Bits}
use X86.Base.Size
use X86.Init.{Int, Nat, divNat, false, max, true, if◌then◌else◌, ◌#◌, ◌+++◌, ◌/◌, ◌^◌, ◌∷◌}
use X86.State.Mxcsr
use X86.State.Mxcsr.{Mxcsr, RoundMode, eqFloatException}
use X86.State.Mxcsr.FloatException.{inexact, invalid, overflow}
use X86.Std.Int
use X86.Std.List
use X86.Syntax.General.{Sign}
use X86.Syntax.LaneSize.{
  Conversion-source, Conversion-target, IeeePrecision-precision, SsePrecision-precision,
}
use X86.Syntax.Operand.{Rounding}
use X86.Syntax.Simd.{Conversion, Format16, Fraction, Precision}
use X86.Syntax.Simd.Conversion.{float, fromInt, toByte, toInt, toSaturated}
use X86.Syntax.Simd.Format16.{bfloat16, half}
use X86.Syntax.Simd.Fraction.{rounded, truncated}

unfoldable pub Conversion-reporting : (encoded : Rounding) → Conversion → Rounding
Conversion-reporting encoded (toByte _ src _) = Precision-rounding encoded src
Conversion-reporting encoded (float _ _) = encoded
Conversion-reporting encoded (fromInt _ _ _) = encoded
Conversion-reporting encoded (toInt _ _ _ _) = encoded
Conversion-reporting encoded (toSaturated _ _ _) = encoded

-- The wider of source and result fills the vector length.
unfoldable pub Conversion-count : (k : Conversion) (bits : Nat) → Nat
Conversion-count k bits =
    bits / max (Size.bits (Conversion-source k)) (Size.bits (Conversion-target k))

unfoldable pub Fraction-control : (c : Mxcsr) → Fraction → Mxcsr
Fraction-control c rounded = c
Fraction-control c truncated = record c { mode = RoundMode.towardZero }

-- The source format decides how denormals are read, and the target how they are written.
unfoldable pub convertFloat : {n : Nat} (src dst : Precision) (c : Mxcsr) (x : Bits n)
    → FloatResult (FloatFormat-width (Precision-format dst))
convertFloat src dst c x =
    Ieee.convert (Precision-format src) (Precision-format dst)
      (record (Precision-control c src) { flushToZero = (Precision-control c dst).flushToZero })
      (Bits.zext (FloatFormat-width (Precision-format src)) x)

unfoldable pub floatToInt :
    {n : Nat} (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) → Sign → FloatResult m
floatToInt t c m x Sign.signed = Ieee.toSigned t c m (Bits.zext (FloatFormat-width t) x)
floatToInt t c m x Sign.unsigned = Ieee.toUnsigned t c m (Bits.zext (FloatFormat-width t) x)

-- The result for a number out of range.
unfoldable pub Sign-limit : (sign : Sign) (m : Nat) → FloatValue → Bits m
Sign-limit sign m (finite false _) = Sign-saturate m (Int.ofNat (2 ^ m)) sign
Sign-limit sign m (infinity false) = Sign-saturate m (Int.ofNat (2 ^ m)) sign
Sign-limit sign m (finite true _) = Sign-saturate m (Int.neg (Int.ofNat (2 ^ m))) sign
Sign-limit sign m (infinity true) = Sign-saturate m (Int.neg (Int.ofNat (2 ^ m))) sign
Sign-limit sign m (nan _) = 0 # m

unfoldable pub floatToSaturated :
    {n : Nat} (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) (sign : Sign) → FloatResult m
floatToSaturated t c m x sign =
    let r = floatToInt t c m x sign in
    let limit = Sign-limit sign m (Ieee.unpack t c (Bits.zext (FloatFormat-width t) x)) in
    record { value = if List.contains r.raised invalid then limit else r.value; raised = r.raised }

-- From a lane of `n` bits to one of `m` bits. An integer that overflows is also inexact.
-- SDM 2 VCVTSI2SH.
module _ {n : Nat} (c : Mxcsr) (m : Nat) (x : Bits n) where
  unfoldable pub Conversion-apply : Conversion → FloatResult m
  Conversion-apply (float src dst) =
      FloatResult-resize m
        (convertFloat (IeeePrecision-precision src) (IeeePrecision-precision dst) c x)
  Conversion-apply (fromInt sign _ dst) =
      let r =
        FloatResult-resize m
          (Ieee.ofInt (Precision-format (IeeePrecision-precision dst)) c (Sign-toInt x sign)) in
      if List.contains r.raised overflow then record r { raised = inexact ∷ r.raised } else r
  Conversion-apply (toInt fraction src sign _) =
      floatToInt (Precision-format (IeeePrecision-precision src))
        (Fraction-control (Precision-control c (IeeePrecision-precision src)) fraction) m x sign
  Conversion-apply (toSaturated src sign _) =
      floatToSaturated (Precision-format (SsePrecision-precision src))
        (Fraction-control c truncated) m x sign
  Conversion-apply (toByte fraction src sign) = FloatResult-resize m (
      floatToSaturated (Precision-format src) (Fraction-control (Precision-control c src) fraction)
        8 x sign)

unfoldable pub toBfloat16 : (x : Bits 32) → Bits 16
toBfloat16 x = (Ieee.convert Ieee.single Ieee.bfloat16 Mxcsr.flushing x).value

unfoldable pub toBfloat16Lanes : {n : Nat} (m : Nat) (x : Bits n) → Bits m
toBfloat16Lanes m x = Bits.ofLanes m 16 λ i. toBfloat16 (Bits.lane x 32 i)

-- Widening a bfloat16 only appends zeros, so even a signaling NaN is kept.
unfoldable pub Format16-toSingle : (x : Bits 16) → Format16 → Bits 32
Format16-toSingle x half = (Ieee.convert Ieee.half Ieee.single Mxcsr.initial x).value
Format16-toSingle x bfloat16 = x +++ 0 # 16

unfoldable pub Format16-ofSingle : (x : Bits 32) → Format16 → Bits 16
Format16-ofSingle x half = (convertFloat Precision.single Precision.half Mxcsr.flushing x).value
Format16-ofSingle x bfloat16 = toBfloat16 x
