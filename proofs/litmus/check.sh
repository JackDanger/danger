#!/bin/sh
set -eu
here=$(dirname "$0")
herd=${HERD:-herd7}
libdir=${HERD_LIBDIR:+-set-libdir $HERD_LIBDIR}
drift=0
while read -r test model want; do
  got=$(timeout 120 $herd $libdir -model "$model" "$here/$test" | sed -n 's/^Observation [^ ]* \([A-Za-z]*\) .*/\1/p')
  if [ "$got" = "$want" ]; then
    echo "ok $test $model $got"
  else
    echo "DRIFT $test $model: expected $want, herd7 says ${got:-nothing}"
    drift=1
  fi
done < "$here/expected"
exit $drift
