# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Copies standard input to standard output. Exits with 0, or with 1 if a call fails.
        .include "elf.inc"
start:  xor edi, edi                            # standard input, and the status at its end
        mov esi, DATA
        mov edx, 4096
        xor eax, eax                            # read
        syscall
        test rax, rax
        jz exit
        mov edi, 1                              # standard output, and the status on failure
        js exit
        mov rdx, rax
again:  mov eax, 1                              # write
        syscall
        test rax, rax
        jle exit
        add rsi, rax
        sub rdx, rax
        jnz again
        jmp start
exit:   mov eax, 231                            # exit_group
        syscall
end:
