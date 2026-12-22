# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The headers of a static program: the whole file as code at 0x400000, and a page of zeros at DATA.
        .intel_syntax noprefix
        .set BASE, 0x400000
        .set DATA, 0x600000
file:   .byte 0x7F, 'E', 'L', 'F', 2, 1, 1, 0   # 64-bit, little-endian, version 1
        .quad 0
        .short 2, 62                            # fixed addresses, x86-64
        .long 1
        .quad BASE + start - file               # entry
        .quad headers - file, 0                 # program headers, no section headers
        .long 0
        .short 64, 56, 2, 0, 0, 0               # header sizes, two program headers
headers:
        .long 1, 5                              # load, read and execute
        .quad 0, BASE, BASE, end - file, end - file, 4096
        .long 1, 6                              # load, read and write
        .quad 0, DATA, DATA, 0, 4096, 4096
