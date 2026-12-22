#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# run.sh [ubuntu] [shell] [OPTIONS]: the options go to x86-run --boot.
cd "$(dirname "$0")" || exit
NATIVE=
. ../common.sh
./build.sh
build
kernel=work/vmlinux memory=64
if [ "${1:-}" = ubuntu ]; then
  shift
  kernel=work/root/boot/vmlinuz-7.0.0-14-generic memory=256 expected=expected-ubuntu
fi
boot() {
  "$runner" --boot $kernel --memory $memory --initrd work/initrd --cores 4 --append retain_initrd "$@"
}
if [ "${1:-}" = shell ]; then
  shift
  echo "Booting. The prompt takes minutes. Ctrl-] stops the machine."
  boot "$@"
  exit
fi
echo "Booting."

status boot "$@" < session | sed -uE 's/\r|\x1B\[6n//g' | tee work/console
# Boot messages that report no trouble are left out, and times and counts are masked, because they
# depend on the compiler that built the kernel.
sed -E "1,/^BusyBox/{/$trouble/!d}; s/^\[.{12}\] //; /^ *(4|[A-Z]{3}):/s/ +[1-9][0-9]* / N /g" \
  work/console | compare
