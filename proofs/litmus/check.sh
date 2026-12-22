#!/bin/sh
set -eu
here=$(dirname "$0")
herd=${HERD:-herd7}
libdir=${HERD_LIBDIR:+-set-libdir $HERD_LIBDIR}
drift=0
while read -r test model want; do
  out=$(timeout 120 $herd $libdir -model "$model" "$here/$test")
  got=$(printf '%s\n' "$out" | sed -n 's/^Observation [^ ]* \([A-Za-z]*\) .*/\1/p')
  if [ "$got" = "$want" ]; then
    echo "ok $test $model $got"
  else
    echo "DRIFT $test $model: expected $want, herd7 says ${got:-nothing}"
    drift=1
  fi
  states="$here/${test%.litmus}.states"
  if [ "$model" = aarch64.cat ] && [ -f "$states" ]; then
    if printf '%s\n' "$out" | sed -n '/^States/,/^Ok$\|^No$/p' | sed '1d;$d' | sed 's/ *$//' | cmp -s - "$states"; then
      echo "ok $test states"
    else
      echo "DRIFT $test: herd7's states differ from ${states##*/}"
      drift=1
    fi
  fi
done < "$here/expected"
exit $drift
