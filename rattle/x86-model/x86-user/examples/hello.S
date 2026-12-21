# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Prints a greeting. Exits with 0, or with 1 if a write takes nothing.
        .include "elf.inc"
start:  lea rsi, [rip + text]
        mov edx, offset end - text
        mov edi, 1                              # standard output, and the status on failure
again:  mov eax, 1                              # write
        syscall
        test rax, rax
        jle exit
        add rsi, rax
        sub rdx, rax
        jnz again
        xor edi, edi
exit:   mov eax, 231                            # exit_group
        syscall
text:   .ascii "Hello, world!\n"
end:
