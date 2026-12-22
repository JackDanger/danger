#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Options go to x86-run: ./run.sh --amd uses SVM in place of VMX.
cd "$(dirname "$0")" || exit
NATIVE=
. ../common.sh
../linux/build.sh
build
linux=$top/x86-examples/linux/work
mkdir -p work
cc -O2 -s -static -nostdlib -nostdinc -I"$linux/root/linux-7.0/tools/include/nolibc" \
  -I"$linux/kernel/usr/include" -include nolibc.h -o work/vmm vmm.c
pack() { "$linux/kernel/usr/gen_init_cpio" -t 0 - > "$1"; }
pack work/guest << END
dir /bin 755 0 0
dir /proc 755 0 0
file /bin/busybox $linux/root/usr/bin/busybox 755 0 0
file /init init 755 0 0
END
pack work/host << END
nod /dev/kvm 600 0 0 c 10 232
file /init work/vmm 755 0 0
file /vmlinux $linux/vmlinux 644 0 0
file /initrd work/guest 644 0 0
END
echo "Booting."
# The options skip work that this run doesn't need, and give the guest's memory large pages.
status "$runner" --boot "$linux/vmlinux" --initrd work/host --append \
  'loglevel=6 retain_initrd thp_anon=2M:always kvm_intel.nested=0 kvm_amd.nested=0' "$@" < /dev/null |
  tee work/console
# Kernel messages are left out, because they have times and name the compiler. Messages that
# report trouble stay, so that the run fails. Reboot messages stay too, without their times.
sed -E "s/\r//; s/\[.{12}\] (reboot:)/\1/; /$trouble/!{/\[ /d}" work/console | compare
