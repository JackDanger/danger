#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A step refuses a file that is cut, damaged or of another kind, and a verdict compares the ids of all
# that a sliced crate has, and not only of its slice.
source "$(dirname "$0")/../steps.sh"
mkdir -p "$work"/{first,second,bad}
failed=0

# step BUILD STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
}

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"

# prove BUILD CRATE SOURCE DEPENDENCY...
prove() {
  local source=("$work/$1/$2.rt") below=() name
  echo "$3" > "$work/$1/$2.rt"
  for name in "${@:4}"; do
    source+=(--interface "$work/$1/$name.interface")
    below+=(--contracts "$work/$1/$name.contracts")
  done
  step "$1" interface "$2" "${source[@]}"
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
    --antt "Lib.antt=$work/Lib.antt" ${sliced:-}
}

# refused CASE MESSAGE COMMAND...
refused() {
  if ! fails "${@:3}"; then
    echo "NOT REFUSED $1"
    failed=1
  elif ! grep -qE -- "$2" "$work/errors"; then
    echo "OTHER ERROR $1: $(head -c 200 "$work/errors" | head -n 2)"
    failed=1
  fi
}

library() {
  echo "#[lang = \"prelude\"] pub mod prelude {} pub fn status() -> u8 ensures { result ≡ $1 } { $1 }"
}

step first logic lib "${logic[@]}"
sliced=--sliced
prove first lib "$(library 7)"
prove second lib "$(library 8)"
sliced=
echo 'fn main() -> u8 ensures { result ≡ 7 } { lib::status() }' > "$work/first/app.rt"

# Takes the contracts files of the library.
theorem_over() {
  proving_step first theorem app "$work/first/app.rt" --interface "$work/first/lib.interface" \
    $(printf -- '--contracts %s ' "$@") --antt "Lib.antt=$work/Lib.antt"
}

verdict_over() {
  proving_step first verdict app "$@" "$work/first/app.theorem"
}

theorem_over "$work/first/lib.contracts"
verdict_over "$work/first/lib.theorem"
cp "$work/first/lib.contracts.below" "$work/bad/lib.contracts.below"

# spoil FILE COMMAND..., where the command is given the spoiled copy.
spoil() {
  local size bad part
  size=$(stat -c %s "$1") bad=$work/bad/$(basename "$1")
  for cut in 1 7 8 9 16 40 $((size / 2)) $((size - 40)) "$size"; do
    head -c $((size - cut)) "$1" > "$bad"
    refused "$bad cut by $cut" 'damaged|in this logic' "${@:2}" "$bad"
  done
  for more in x xxxxxxxx '\0\0\0\0\0\0\0\0'; do
    { cat "$1"; printf "$more"; } > "$bad"
    refused "$bad with $more" damaged "${@:2}" "$bad"
  done
  cat "$1" "$1" > "$bad"
  refused "$bad twice" damaged "${@:2}" "$bad"

  # Each part has a line that names its module.
  for part in $(grep -abo -e '--@ module' "$1" | cut -d : -f 1); do
    cp "$1" "$bad"
    printf '\377' | dd of="$bad" bs=1 seek=$((part + 200)) conv=notrunc status=none
    cmp -s "$1" "$bad" || refused "$bad with a byte at $part + 200" damaged "${@:2}" "$bad"
  done

  # What comes before the first part, and the file's last bytes.
  part=$(grep -abo -m 1 -e '--@ module' "$1" | head -n 1 | cut -d : -f 1)
  for at in $(seq $((part - 700)) 50 $((part - 50))) $((size - 50)) $((size - 20)) $((size - 9)); do
    cp "$1" "$bad"
    printf '\377' | dd of="$bad" bs=1 seek="$at" conv=notrunc status=none
    cmp -s "$1" "$bad" || refused "$bad with a byte at $at" damaged "${@:2}" "$bad"
  done
}

spoil "$work/first/lib.contracts" theorem_over
theorem_over "$work/first/lib.contracts"
spoil "$work/first/lib.theorem" verdict_over
[[ ! -e $work/first/app.verdict ]] || { echo "AN EXECUTABLE STAYED"; failed=1; }

# The first build's file up to a place inside antt's interface, and then the second's.
for file in contracts theorem; do
  for part in $(grep -abo -e '--@ module' "$work/first/lib.$file" | cut -d : -f 1); do
    { head -c "$part" "$work/first/lib.$file"; tail -c +$((part + 1)) "$work/second/lib.$file"; } > "$work/bad/lib.$file"
    if [[ $file == contracts ]]; then use=theorem_over; else use=verdict_over; fi
    cmp -s "$work"/{bad,first}/lib.$file || refused "$file mixed at $part" 'damaged|one build' $use "$work/bad/lib.$file"
  done
  theorem_over "$work/first/lib.contracts"
done

# Files of other kinds.
for other in lib.theorem lib.contracts.below lib.contracts.layouts; do
  cp "$work/first/$other" "$work/bad/lib.contracts"
  refused "$other as contracts" damaged theorem_over "$work/bad/lib.contracts"
done
cp "$work/first/lib.interface" "$work/bad/lib.contracts"
refused "an interface as contracts" 'wrong kind of file' theorem_over "$work/bad/lib.contracts"
theorem_over "$work/first/lib.contracts"
proving_step first typing lib --sliced "$work/first/lib.theorem"
refused "a sliced crate's typing as a theorem" 'damaged|in this logic' verdict_over "$work/first/lib.typing"
head -c -40 "$work/first/lib.theorem" > "$work/bad/lib.theorem"
refused "a cut theorem, typed as sliced" damaged proving_step bad typing lib --sliced "$work/bad/lib.theorem"
refused "contracts as a theorem" damaged verdict_over "$work/first/lib.contracts"
refused "an interface as a theorem" 'wrong kind of file' verdict_over "$work/first/lib.interface"

# A crate has one contracts file.
refused "two builds' contracts" 'two contracts files' theorem_over "$work"/{first,second}/lib.contracts
refused "two builds' contracts, turned" 'two contracts files' theorem_over "$work"/{second,first}/lib.contracts
theorem_over "$work/first/lib.contracts"

# A crate's own records are read whole.
own_theorem() {
  proving_step bad theorem lib "$work/first/lib.rt" --contracts "$work/bad/lib.contracts" --antt "Lib.antt=$work/Lib.antt"
}
records=$work/first/lib.contracts.records
cp "$work/first/lib.contracts" "$work/bad"
cp "$records" "$work/bad"
own_theorem
head -c -1 "$records" > "$work/bad/lib.contracts.records"
refused "cut records" damaged own_theorem
{ printf x; tail -c +2 "$records"; } > "$work/bad/lib.contracts.records"
refused "records with another first byte" damaged own_theorem
{ cat "$records"; echo junk; } > "$work/bad/lib.contracts.records"
refused "records with more after them" damaged own_theorem
{ head -c -20 "$records"; printf '~'; tail -c 19 "$records"; } > "$work/bad/lib.contracts.records"
refused "records with a changed byte" damaged own_theorem
: > "$work/bad/lib.contracts.records"
refused "no records" damaged own_theorem
verdict_over "$work/first/lib.theorem"
refused "another build's theorem" 'one build' verdict_over "$work/second/lib.theorem"
refused "both builds' theorems" '.' verdict_over "$work"/{second,first}/lib.theorem
refused "both builds' theorems, turned" '.' verdict_over "$work"/{first,second}/lib.theorem

# A crate with nothing in it is whole, whether it comes before or after a part of it.
prove first empty '' lib
prove first over 'pub fn one() -> u8 { 1 }' lib empty
for order in 'empty over' 'over empty'; do
  prove first app 'fn main() -> u8 { over::one() }' lib $order
  proving_step first verdict app "$work"/first/{lib,empty,over,app}.theorem
done

# The odd name has the id of lib::f. Nothing reaches either, or only one is reached.
sliced=--sliced
prove first lib '#[lang = "prelude"] pub mod prelude {} fn f() {} pub fn g() { f() } pub fn h() {}'
prove first other 'fn ze9ihx0mt83xv() {} pub fn k() {}'
sliced=
for body in 'lib::h(); other::k()' 'lib::g()' ''; do
  prove first app "fn main() { $body }" lib other
  refused "a collision beside: $body" 'have the same hash' proving_step first verdict app "$work"/first/{lib,other,app}.theorem
done

exit $failed
