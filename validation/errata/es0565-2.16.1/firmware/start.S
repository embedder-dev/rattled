	.syntax unified
	.cpu cortex-m33
	.thumb

	.section .vectors, "a"
	.global vectors
vectors:
	.word __msp_top
	.word reset + 1
	.rept 14
	.word fault + 1
	.endr

	.text
	.thumb_func
	.global reset
reset:
	ldr r0, =__msp_top
	msr msp, r0
	ldr r0, =0xe000ed08
	ldr r1, =vectors
	str r1, [r0]
	ldr r0, =__bss_start
	ldr r1, =__bss_end
	movs r2, #0
1:	cmp r0, r1
	itt lo
	strlo r2, [r0], #4
	blo 1b
	bl repro_main
2:	b 2b

	.thumb_func
fault:
	bkpt #0x44
	b fault
	.ltorg
