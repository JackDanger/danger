# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Each of two threads increments a counter ten times. Exits with the count: 20, or 0 if clone fails.
        .include "elf.inc"
        .set COUNTER, DATA
        .set DONE, DATA + 64
start:  mov edi, 0x10F00                        # share memory, files and handlers; be a thread
        mov esi, DATA + 4096                    # the new thread's stack
        mov eax, 56                             # clone
        syscall
        test rax, rax
        js exit
        mov ecx, 10
count:  lock inc dword ptr ds:[COUNTER]
        dec ecx
        jnz count
        mov edi, DONE
        test rax, rax
        jz child
        xor esi, esi                            # wait while DONE is zero, with no time limit
        xor edx, edx
        xor r10d, r10d
join:   cmp dword ptr [rdi], 0
        jne exit
        mov eax, 202                            # futex
        syscall
        jmp join
exit:   mov edi, ds:[COUNTER]
        mov eax, 231                            # exit_group
        syscall
child:  mov dword ptr [rdi], 1
        mov esi, 1                              # wake one waiter
        mov edx, 1
        mov eax, 202                            # futex
        syscall
        xor edi, edi
        mov eax, 60                             # exit this thread
        syscall
end:
