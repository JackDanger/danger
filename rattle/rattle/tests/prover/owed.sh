#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A ghost member that an impl leaves out comes from specs/Impls.antt or from proofs/Impls.antt.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# An antt file of a crate, with this text after the usual imports.
antt() {
  printf 'from Prim.Native.Nat use ℕ, ◌≤◌\nfrom std.Bool use Bool, false, true\nfrom std.Path use refl, ◌≡◌\n%s\n' "$2" > "$work/$1.antt"
  echo "$work/$1.antt"
}

tactic='pub at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero _ = omega
pub ruleset default_tactic = (at_least_zero)'

# prove CRATE SOURCE MEMBERS ANSWERS DEPENDENCY..., with $specs in specs/Lib.antt.
prove() {
  local source=("$work/$1.rt") below=() name
  for name in "${@:5}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done

  echo "$2" > "$work/$1.rt"
  local files=(
    --antt "Lib.antt=$(antt "$1-specs" "${specs:-}")"
    --antt "Impls.antt=$(antt "$1-members" "$3")"
    --antt "../proofs/Impls.antt=$(antt "$1-answers" "$4")"
  )
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${below[@]}" "${files[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
      --antt "Lib.antt=$(antt proofs "$tactic")"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected the refusal: $1"
    cat "$work/errors"
    exit 1
  fi
}

# app SOURCE MEMBERS ANSWERS
app() {
  local it='from Rattle.app.types use It'
  prove app "use lib::*; pub struct It; $1" "$it"$'\n'"$2" "$it"$'\n'"$3" lib
}

step logic lib "${logic[@]}"
prove lib '#[lang = "prelude"] pub mod prelude {}
  pub trait Score {
      ghost value: { Self → ℕ };
      ghost is_small: { (x : Self) → value x ≤ 9 };
      fn score(&self) -> u8 ensures { result ≡ value self.now };
  }
  pub trait Guarded {
      ghost pre: { Self → Bool };
      ghost is_stable: { pre ≡ pre };
      fn run(&self) -> u8 requires { pre self.now ≡ true } ensures { result ≡ 1 };
  }
  pub trait Lenient {
      ghost pre: { Self → Type 0 } = { λ _. ⊤ };
      fn run(&self) -> u8 requires { pre self.now } ensures { result ≡ 1 };
  }
  pub trait Quiet {
      ghost shows: { Self → Type 0 } = { λ _. ⊤ };
      fn run(&self) ensures { shows self.now } {}
  }
  pub trait Roomy { ghost room: { Self → (n : ℕ) × (7 ≤ n) }; }
  pub trait Grows: Roomy { fn next(&self) -> u8 ensures { result ≤ (Self-Roomy.room self.now).0 }; }
  pub trait Two {
      ghost one: { Self → ℕ };
      ghost other: { Self → ℕ };
      fn run(&self) ensures { one self.now ≡ other self.now };
  }
  pub trait Rated { ghost rate: { Self → ℕ }; }' '' ''

# member WORDS TRAIT NAME TYPE BODY
member() { printf '%s impl-%s-for-It-%s : It → %s\nimpl-%s-for-It-%s _ = %s\n' "$1" "$2" "$3" "$4" "$2" "$3" "$5"; }

# The second space gets an answer past the hint about abbreviations, so that only antt can refuse it.
picked() { member 'abbrev  pub' "$@"; }

score='impl Score for It { fn score(&self) -> u8 { 7 } }'
value() { member 'abbrev pub' Score value ℕ "$1"; }
law() { member pub Score is_small "$1 ≤ 9" omega; }

# Each missing member is named, even though nothing uses the impl.
refused 'owes `Score`'"'"'s `value: Self → ℕ`' app "$score" '' ''
grep -qF 'export `impl-Score-for-It-is_small` from' "$work/errors"
refused 'move it to specs/Impls.antt' app "$score" '' "$(value 7; law 7)"

# A comment declares nothing, and only the source and the specs can make a private constant visible.
app "$score" "$(value 7)" "$(law 7)
-- abbrev pub impl-Score-for-It-is_small : an earlier try"
app "$score" "pub from Prim.Native.Nat use suc -- and not impl-Score-for-It-other
$(value 7)" "$(law 7)"
specs='{- No It-first_value -} -- or It-first_values' app '' '' ''
refused 'SECRET' app 'const SECRET: u8 = 7;' '' 'from Rattle.app.types use SECRET'
app 'const SECRET: u8 = 7;' 'from Rattle.app.types use SECRET' 'from Rattle.app.types use SECRET'

# A false law, a true one that isn't the trait's, and a function that the method doesn't compute.
refused 'omega' app "$score" "$(value 10)" "$(law 10)"
refused 'expected type' app "$score" "$(value 10)" "$(law 7)"
refused 'goal' app "$score" "$(value 8)" "$(law 8)"

# An answer can't rest on the contracts that it fills, and no spec or clause can name one.
refused 'contracts' app "$score" "$(value 7)" "from Rattle.app.contracts use impl-Score-for-It-members
$(law 7)"
seven=$'abbrev pub seven : ℕ\nseven = 7\n'
specs='from Rattle.app.crate.impl_proofs use seven' refused 'impl_proofs' app "$score" "$(value 7)" "$seven$(law 7)"
refused 'impl_proofs' app "$score" "from Rattle.app.crate.impl_proofs use seven
$(value seven)" "$seven$(law 7)"
refused 'Rattle' app "$score pub fn f() -> u8 ensures { result ≡ Rattle.app.crate.impl_proofs.seven } { 7 }" \
  "$(value 7)" "$seven$(law 7)"

# Each of these proves if a spec gives the member, and not if a proof does.
guarded='impl Guarded for It { ghost is_stable = { specs.same }; fn run(&self) -> u8 { 2 } }'
same=$'pub same : {A : Type 0} {x : A} → x ≡ x\nsame = refl'
specs=$same app "$guarded" "$(picked Guarded pre Bool false)" ''
specs=$same refused 'goal' app "$guarded" '' "$(picked Guarded pre Bool false)"

grows='impl Roomy for It {} impl Grows for It { fn next(&self) -> u8 { 255 } }'
room=$(picked Roomy room '(n : ℕ) × (7 ≤ n)' '(999, omega)')
app "$grows" "$room" ''
refused 'goal' app "$grows" '' "$room"

both=$(picked Two one ℕ 0; picked Two other ℕ 0)
app 'impl Two for It { fn run(&self) {} }' "$both" ''
refused 'goal' app 'impl Two for It { fn run(&self) {} }' '' "$both"

# A spec that isn't found doesn't let a proof's function stand in, and one that is found wins.
specs="from Rattle.app.types use It
$(value 8)" refused 'expected type' app "$score" '' "$(picked Score value ℕ 7; law 7)"
refused 'goal' app "$score" "$(value 8)" "$(picked Score value ℕ 7; law 8)"

# Neither an answer's type nor an instance in proofs/ fills an argument of a ghost line.
open='impl Guarded for It { ghost pre = { specs.always }; fn run(&self) -> u8 { 2 } }'
stable='abbrev pub no : It → Bool
no _ = false
pub impl-Guarded-for-It-is_stable : no ≡ no
impl-Guarded-for-It-is_stable = refl'
specs=$'abbrev pub always : {b : Bool} {A : Type 0} → A → Bool\nalways {b} _ = b' \
  refused 'implicit argument {b}' app "$open" '' "$stable"
specs='pub record Choice : Type 0 where
  pub it : Bool
abbrev pub always : ⦃c : Choice⦄ {A : Type 0} → A → Bool
always ⦃c⦄ _ = c.it' refused 'instance' app "$open" '' "from Rattle.app.specs use Choice
instance pub chosen : Choice
chosen = record { it = false }
$stable"

# A spec replaces a default, for the impl and for its clients. A proof doesn't, even if a comment in the spec names it.
lenient='impl Lenient for It { fn run(&self) -> u8 { 2 } }'
never=$(picked Lenient pre 'Type 0' ⊥)
refused 'goal' app "$lenient" '' "$never"
refused 'impl-Lenient-for-It-pre' app "$lenient" '-- as impl-Lenient-for-It-pre' "$never"
app "${lenient/2/1}" "$never" ''
refused 'run-requires' prove client 'use lib::Lenient; pub fn f(it: &app::It) -> u8 { it.run() }' '' '' lib app

# It counts as a ghost line does, beside a default body that needs the default.
refused 'write that method here too' app 'impl Quiet for It {}' "$(picked Quiet shows 'Type 0' ⊥)" ''

# No spec is ignored: one that is re-exported, private, misspelled, beside a ghost line, or for an impl that has moved.
specs="from Rattle.app.types use It
$never" app "$lenient" 'pub from Rattle.app.specs use impl-Lenient-for-It-pre' ''
refused 'impl-Lenient-for-It-pre' app "${lenient/2/1}" "${never/ pub/}" ''
refused 'no written impl' app "${lenient/2/1}" "${never//-pre/-per}" ''
refused 'no written impl' app "${lenient/2/1}" 'pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
specs="from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'unfoldable pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
specs="from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'pub  from Rattle.app.specs use impl-Lenient-for-It-per' ''
specs="from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'unfoldable\n  pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
specs="from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'pub use Rattle.app.specs.{\n\n-- a comment\n  impl-Lenient-for-It-per}' ''
specs="from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" $'mod _ where\n  pub from Rattle.app.specs use impl-Lenient-for-It-per' ''
specs="mod specs (n : ℕ) where
from Rattle.app.types use It
${never//-pre/-per}" refused 'no written impl' app "${lenient/2/1}" 'pub use(Rattle.app.specs 3).{impl-Lenient-for-It-per}' ''
specs="from Rattle.app.types use It
$never" refused 'the glob of' app "${lenient/2/1}" 'pub from Rattle.app.specs use *' ''
refused 'no written impl' app 'impl Lenient for It { ghost pre = { λ _. ⊤ }; fn run(&self) -> u8 { 1 } }' "$never" ''
refused 'no written impl' app 'pub mod m { impl lib::Rated for crate::It {} }' "$(picked Rated rate ℕ 8)" \
  "$(picked Rated rate ℕ 7 | sed 's/impl-/m-impl-/')"

# A client's contract learns nothing from a dependency's proofs, by either name.
rated='pub fn f(it: &app::It) -> u8 ensures { result ≡ (specs.rated {0}).rate it.now } { 7 }'
alias='pub from Rattle.app.contracts use impl-Rated-for-It-members as rated'
app 'impl Rated for It {}' "$(picked Rated rate ℕ 7)" ''
specs=$alias prove client "$rated" '' '' lib app
app 'impl Rated for It {}' '' "$seven$(picked Rated rate ℕ seven)"
specs=$alias refused 'goal' prove client "$rated" '' '' lib app
specs=$'pub from Rattle.app.crate use -- a comment\n  impl_proofs.seven' \
  refused 'impl_proofs' prove client '' '' '' lib app

# Editing a member changes the contracts that clients read.
client='use lib::Score;
  pub fn f(it: &app::It) -> u8 ensures { result ≡ 7 } { it.score() }'
app "$score" "$(value 7)" "$(law 7)"
prove client "$client" '' '' lib app
app "${score/7/8}" "$(value 8)" "$(law 8)"
refused 'goal' prove client "$client" '' '' lib app

# A file that a step finds by its path has no other path that the step would miss.
echo 'mod loud { pub fn g() {} } pub mod quiet { pub fn f() { crate::loud::g() } }' > "$work/app.rt"
table=$(antt table 'from Prim.Native.String use String
from RattleDescriptions.Mode use Allowance, no_more, unrestricted
from std.List use List, [], ◌∷◌
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
allowances = [
  ("quiet", no_more),
]')

# whole ARGUMENT..., which checks the contracts in the theorem's step.
whole() {
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" --contracts "$work/lib.contracts" "$@"
}

# limited PATH
limited() { whole --spec "Lib.antt=$(antt root 'pub mod Allows')" --spec "$1=$table"; }

whole
refused 'effects' limited Allows.antt
refused 'has to be specs/Allows.antt' limited Allows/Lib.antt
refused "isn't a module's path" limited Allows.Lib.antt

unowed=$(antt unowed $'abbrev pub impl-Rated-for-It-rate : ℕ\nimpl-Rated-for-It-rate = 7')
refused 'no written impl' whole --spec "Impls/Lib.antt=$unowed"
refused "isn't a module's path" whole --spec "Impls.Lib.antt=$unowed"
refused "isn't a module's path" whole --spec "../proofs/Impls.antt2.antt=$unowed"
refused "isn't a module's path" whole --spec "../proofs/Other.antt=$unowed"
refused "isn't a module's path" whole --antt "Impls.antt2.antt=$unowed"
refused 'has to be specs/Allows.antt' whole --antt "Allows.antt=$table"
refused 'has to be specs/Allows.antt' proving_step contracts app "$work/app.rt" --interface "$work/lib.interface" \
  --contracts "$work/lib.contracts" --tests --antt "ForTests/Allows.antt=$table"

# antt checks what the compiler reads of the table, so no other list or meaning can lift a limit.
sed 's/"quiet", no_more/"quiet", unrestricted/' "$table" > "$work/lifted.antt"
table=$work/lifted.antt limited Allows.antt
sed 's/no_more, unrestricted$/no_more as unrestricted/' "$work/lifted.antt" > "$work/renamed.antt"
table=$work/renamed.antt refused "aren't those of" limited Allows.antt
printf 'abbrev pub others {𝓁} : List (String × Allowance {𝓁})\nothers = [\n  ("quiet::f", unrestricted),\n]\n' >> "$table"
refused 'must have its entries' limited Allows.antt

# The entries can't be in another file, whether all of them or some.
sed 's/allowances/more/' "$work/lifted.antt" > "$work/more.antt"

# elsewhere LIST
elsewhere() {
  local text='from Prim.Native.String use String
from Rattle.app.specs.Limits use more
from RattleDescriptions.Mode use Allowance, unrestricted
from std.List use List, [], ◌++◌, ◌∷◌
abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})
allowances = '
  whole --spec "Lib.antt=$(antt root $'pub mod Allows\npub mod Limits')" --spec "Limits.antt=$work/more.antt" \
    --spec "Allows.antt=$(antt passed "$text$1")"
}

refused 'must have its entries' elsewhere more
refused "aren't those of" elsewhere $'[\n  ("loud", unrestricted),\n] ++ more'

# A path has to have a function, and a type's name isn't its impl's.
echo 'pub struct It(pub u8); impl It { pub fn f(&self) {} } pub mod quiet { pub fn f() {} }' > "$work/app.rt"

# listing PATH
listing() {
  sed "s/\"quiet\", unrestricted/\"$1\", no_more/; s/, unrestricted$//" "$work/lifted.antt" > "$work/listing.antt"
  table=$work/listing.antt limited Allows.antt
}

listing quiet
listing impl-It
refused '`quite` has no function' listing quite
refused '`qui` has no function' listing qui
refused '`It` has no function to limit, or is a type' listing It

# A line with no limit may be for another build's code.
sed 's/"quiet"/"tests"/' "$work/lifted.antt" > "$work/absent.antt"
table=$work/absent.antt limited Allows.antt

# A line for one impl doesn't stand for another of that name, and a method with no body has no limit.
echo 'pub struct It(pub u8); impl It { pub fn f(&self) {} } impl It { pub fn g(&self) {} } pub trait Can { fn h(&self); }' > "$work/app.rt"
refused '`impl-It` has no function to limit, or is a type, or misses' listing impl-It
refused '`impl-It-2` has no function to limit, or is a type, or misses' listing impl-It-2
refused '`Can` has no function' listing Can
echo 'pub trait Can { fn h<T>(&self, it: &T); }' > "$work/app.rt"
refused '`Can` has no function' listing Can
