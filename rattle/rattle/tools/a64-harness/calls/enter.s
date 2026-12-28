// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// rattle_enter(fn, r): calls image code as a Rattle caller would (INTERFACES.md sections 2 and 6).
// x0-x8 and x27 come from r, x28 = 0, and the three stack words go at sp. If r->sp_top is not 0,
// the call runs on that stack. It records x0, x6, sp, x29 and x23 after the call.
	.text
	.globl _rattle_enter
	.p2align 2
_rattle_enter:
	stp	x29, x30, [sp, #-16]!
	mov	x29, sp
	stp	x19, x20, [sp, #-16]!
	stp	x21, x22, [sp, #-16]!
	stp	x23, x24, [sp, #-16]!
	stp	x27, x28, [sp, #-16]!
	mov	x19, x0
	mov	x20, x1
	mov	x21, sp
	ldr	x9, [x20, #104]
	cbz	x9, 1f
	mov	sp, x9
1:	sub	sp, sp, #32
	ldr	x9, [x20, #80]
	str	x9, [sp, #0]
	ldr	x9, [x20, #88]
	str	x9, [sp, #8]
	ldr	x9, [x20, #96]
	str	x9, [sp, #16]
	mov	x22, sp
	str	x22, [x20, #136]
	str	x29, [x20, #144]
	movz	x23, #0x2323
	ldr	x27, [x20, #72]
	mov	x28, #0
	ldp	x0, x1, [x20, #0]
	ldp	x2, x3, [x20, #16]
	ldp	x4, x5, [x20, #32]
	ldp	x6, x7, [x20, #48]
	ldr	x8, [x20, #64]
	blr	x19
	str	x0, [x20, #112]
	str	x6, [x20, #120]
	mov	x9, sp
	str	x9, [x20, #128]
	str	x29, [x20, #152]
	str	x23, [x20, #160]
	mov	sp, x21
	ldp	x27, x28, [sp], #16
	ldp	x23, x24, [sp], #16
	ldp	x21, x22, [sp], #16
	ldp	x19, x20, [sp], #16
	ldp	x29, x30, [sp], #16
	ret
