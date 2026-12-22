#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that an `asm fn` has a theorem only if its machine code is proved, and what its author is told.
source "$(dirname "$0")/steps.sh"
logic+=(--untracked)

step() {
  "$RATTLE" "$1" --crate-name app --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}" "$work/main.rt"
}

# Takes the instructions, what they claim, and the file of proofs.
prove() {
  cat > "$work/specs.antt" <<END
from RattleAssembly.Body use Body
from RattleAssembly.Machine use Instruction
use RattleAssembly.Mnemonics as M
from RattleAssembly.Notation use jmp, label, mov, rax, rbx, rdi, reg, ret, vreg
from RattleAssembly.WideNotation use vpdpbusd
from std.List use [], ◌∷◌
from std.Path use ◌≡◌

pub hidden : Instruction
hidden = ret

abbrev pub body : Body
body = record { code = [ $1 ]; Claims = $2 }
END
  step contracts --antt "Lib.antt=$work/specs.antt" &&
    step theorem --contracts "$work/contracts" --antt "Lib.antt=$work/$3"
}

# Takes the words that the error has, and then the same.
refused() {
  if ! fails prove "${@:2}" || ! grep -q -e "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

cat > "$work/main.rt" <<'END'
#[total]
asm fn idle(_x: u64) for "x86-64-v3" { specs.body } {}
END

: > "$work/none.antt"
cat > "$work/proof.antt" <<'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.app.crate.assembly as assembly
from RattleAssembly.Machine use performs, returns
from std.Path use refl

pub idle-asm-by_hand {𝓁} : assembly.idle {𝓁}
idle-asm-by_hand _ _ _ _ = record {
  result = tt;
  left = tt;
  is_valid = (tt, tt);
  is_allowed = tt;
  is_only = λ _ _ _ _. (refl, refl);
  computes = record {
    floats_fit = omega;
    runs = λ _ _. performs _ _ (refl, refl) (returns (refl, tt, tt));
  };
}
END

prove 'mov rax (reg rdi), ret' Unit proof.antt
refused 'idle-asm-by_hand' 'mov rax (reg rdi), ret' Unit none.antt
refused 'idle-claims-by_hand' 'mov rax (reg rdi), ret' 'rax ≡ rbx' proof.antt
refused 'instruction 3 jumps to a label' 'mov rax (reg rdi), ret, jmp 1' Unit proof.antt
refused 'instruction 3 is a label' 'mov rax (reg rdi), ret, label 1, label 1' Unit proof.antt
refused 'has to be an .abbrev' 'mov rax (reg rdi), ret, hidden' Unit proof.antt

# It would do nothing in the goal, so its author is told before there is a proof.
refused 'instruction 2 has no form' 'mov rax (reg rdi), M.test M.al M.al, ret' Unit none.antt

# Only a function for a processor with AVX-512 may have it, and that one has to.
refused 'instruction 3 needs AVX-512' 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
sed -i 's/x86-64-v3/x86-64-v4+vbmi2+vnni+vpopcntdq/' "$work/main.rt"
prove 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
refused 'has to use AVX-512' 'mov rax (reg rdi), ret' Unit proof.antt
sed -i 's/x86-64-v4[^"]*/x86-64-v3/' "$work/main.rt"

if ! fails step contracts --processor x86-64-v4+vbmi2+vnni+vpopcntdq ||
  ! grep -q 'take this `--processor`' "$work/errors"; then
  echo "a step that has no use for the processor has to refuse it"
  exit 1
fi

# Its caller keeps a value in this register.
refused 'saved (registers_at' 'mov rbx (reg rdi), ret' Unit proof.antt

# A generated module with this many definitions is usually divided.
cp "$work/main.rt" "$work/one.rt"
cp "$work/proof.antt" "$work/many.antt"
for n in {1..128}; do
  sed "s/idle/idle$n/" "$work/one.rt" >> "$work/main.rt"
  sed -n "/^pub idle/,\$ { s/idle/idle$n/g; p }" "$work/proof.antt" >> "$work/many.antt"
done
prove 'mov rax (reg rdi), ret' Unit many.antt
cp "$work/one.rt" "$work/main.rt"

echo 'fn main() -> u8 { idle(0); 0 }' >> "$work/main.rt"
prove 'mov rax (reg rdi), ret' Unit proof.antt
if "$RATTLE" verdict --crate-name app --mir --output "$work/mir" "${logic[@]}" "$work/theorem" 2> "$work/errors" ||
  ! grep -q "a file of MIR can't hold" "$work/errors"; then
  echo "a verdict has to refuse to write MIR that calls machine code"
  cat "$work/errors"
  exit 1
fi
cp "$work/one.rt" "$work/main.rt"

# A macro's arguments can be in its clauses and its code.
cat > "$work/main.rt" <<'END'
macro_rules! idle {
    ($limit:literal, $code:path) => {
        #[total]
        asm fn idle(x: u64) requires { x < $limit } for "x86-64-v3" { $code } {}
    };
}

idle!(10, specs::body);
END
prove 'mov rax (reg rdi), ret' Unit proof.antt

# Takes some declarations, and the type of the parameter.
borrowing() {
  { echo "$1"; sed "s/u64/${2//&/\\&}/" "$work/one.rt"; } > "$work/main.rt"
}

borrowing 'struct Inner([i16; 2]); #[repr(C)] struct Outer { a: Inner, b: f32, c: [Inner; 3], d: [bool; 4] }' '&[Outer; 1000]'
prove 'mov rax (reg rdi), ret' Unit proof.antt

while IFS='|' read -r words declarations; do
  borrowing "$declarations #[repr(C)] struct Outer { all: [Inner; 2] }" '&mut Outer'
  refused "can't borrow the .Inner. in .Outer., since .*$words" 'mov rax (reg rdi), ret' Unit proof.antt
done <<'END'
any order|struct Inner(u32, u32);
padding|#[repr(C)] struct Inner(u8, u32);
padding|#[repr(C)] struct Inner(u32, u8);
padding|#[repr(align(8))] struct Inner(u32);
no fields|struct Inner;
other than|struct Inner(char);
other than|struct Inner(u128);
other than|struct Inner(*const u8);
isn't a struct|enum Inner { Only(u8) }
generic|struct Inner<T = u8>(T);
ghost field|struct Inner { n: u8, ghost is_small: { n < 8 } }
END
cp "$work/one.rt" "$work/main.rt"

# The default tactic's failure on a wrong reference isn't about the claims.
sed -i 's/{ specs.body } {}/{ specs.body } { let _next = _x + 1; }/' "$work/main.rt"
sed -i 's/Path use refl/&, ◌≡◌\nfrom Prim.Native.Nat use ℕ, ◌+◌/' "$work/proof.antt"
cat >> "$work/proof.antt" <<'END'

pub plus_zero : (n : ℕ) → 0 + n ≡ n
plus_zero n = omega

pub ruleset default_tactic = (plus_zero)
END
refused "its tactic doesn't prove" 'mov rax (reg rdi), ret' Unit proof.antt
