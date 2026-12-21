#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Builds work/vmlinux, and work/initrd with busybox and ./init.
cd "$(dirname "$0")" || exit
. ../common.sh
need bc bison flex gcc make strip
echo '#include <gelf.h>' | gcc -E - > /dev/null 2>&1 || { echo "Install the headers of libelf first."; exit 1; }
exec 9< .
flock 9  # ../kvm may build at the same time
unpack
export KBUILD_BUILD_USER=user KBUILD_BUILD_HOST=x86 KBUILD_BUILD_VERSION=1
export KBUILD_BUILD_TIMESTAMP='Thu Jan  1 00:00:00 UTC 2026'
kernel() { make -sC "$root/linux-7.0" O="$work/kernel" -j"$(nproc)" "$@"; }
if ! cmp -s kernel.config "$root/built" || [ ! -e "$work/vmlinux" ] || [ ! -e "$work/kernel" ]; then
  echo "Building Linux."
  kernel KCONFIG_ALLCONFIG="$here/kernel.config" allnoconfig
  kernel vmlinux headers LDFLAGS_vmlinux='-z max-page-size=4096'
  strip -o "$work/vmlinux" "$work/kernel/vmlinux"
  cp kernel.config "$root/built"
fi
"$work/kernel/usr/gen_init_cpio" -t 0 - > "$work/initrd.new" << END
dir /bin 755 0 0
dir /dev 755 0 0
dir /proc 755 0 0
nod /dev/console 600 0 0 c 5 1
file /bin/busybox $root/usr/bin/busybox 755 0 0
slink /bin/sh busybox 777 0 0
file /init $here/init 755 0 0
END
mv "$work/initrd.new" "$work/initrd"
