# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The environment that the rules run the compiler in."""

# By default libc grows each thread's heap a page at a time, and the threads then queue in the kernel.
# This grows them by 64 MiB, in transparent huge pages, and lets each thread keep more freed blocks.
# TODO(allocator): remove this once the compiler has an allocator of its own.
MALLOC_TUNING = {"GLIBC_TUNABLES": "glibc.malloc.top_pad=67108864:glibc.malloc.hugetlb=1:glibc.malloc.tcache_count=1000"}
