#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
usr=work/root/usr
lib=$usr/lib/x86_64-linux-gnu

echo "Compiling rays.c, which takes most of the time."
run $usr/libexec/gcc/x86_64-linux-gnu/15/cc1 -quiet -O2 -march=x86-64-v3 -fno-math-errno -nostdinc \
  -I $usr/lib/gcc/x86_64-linux-gnu/15/include -I $usr/include/x86_64-linux-gnu -I $usr/include \
  rays.c -o work/out/rays.s
echo "Assembling and linking."
run $usr/bin/x86_64-linux-gnu-as work/out/rays.s -o work/out/rays.o
run $usr/bin/x86_64-linux-gnu-ld.bfd -dynamic-linker /lib64/ld-linux-x86-64.so.2 -rpath-link $lib \
  $lib/crt1.o $lib/crti.o work/out/rays.o $lib/libc.so.6 $lib/crtn.o -o work/out/rays
{ status run work/out/rays; sha256sum work/out/rays; } | expect
