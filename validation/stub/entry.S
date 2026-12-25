	.syntax unified
	.cpu cortex-m33
	.fpu fpv5-sp-d16
	.thumb

#include "abi.h"

	.section .vectors, "a"
	.global vectors
vectors:
	.word __msp_top
	.word reset + 1
	.word capture + 1 /* NMI */
	.word capture + 1 /* HardFault */
	.word capture + 1 /* MemManage */
	.word capture + 1 /* BusFault */
	.word capture + 1 /* UsageFault */
	.word capture + 1 /* SecureFault */
	.word 0, 0, 0
	.word capture + 1 /* SVCall */
	.word capture + 1 /* DebugMonitor */
	.word 0
	.word capture + 1 /* PendSV */
	.word capture + 1 /* SysTick */

	.text
	.thumb_func
	.global reset
reset:
	ldr r0, =__msp_top
	msr msp, r0
	ldr r0, =__bss_start
	ldr r1, =__bss_end
	movs r2, #0
2:	cmp r0, r1
	itt lo
	strlo r2, [r0], #4
	blo 2b
	bl stub_main
1:	b 1b
	.ltorg

/* void run_case(const struct case_in *c): loads the case's state and branches to the slot.
   It comes back through case_exit, after capture has rebuilt a frame that returns there. */
	.thumb_func
	.global run_case
run_case:
	push {r4-r11, lr}
	ldr r1, =saved_msp
	mov r2, sp
	str r2, [r1]
	ldr r1, =CASE_SP
	msr psp, r1
	add r1, r0, #OFF_CASE_S
	vldm r1, {s0-s31}
	ldr r1, [r0, #OFF_CASE_FPSCR]
	vmsr fpscr, r1
	mrs r1, control
	orr r1, r1, #2
	msr control, r1
	isb
	ldr r1, [r0, #OFF_CASE_APSR]
	msr APSR_nzcvqg, r1
	ldr lr, [r0, #OFF_CASE_LR]
	add r0, r0, #OFF_CASE_R
	ldm r0, {r0-r12}
	ldr pc, =CODE_BASE + 1
	.ltorg

/* Every exception the case can raise lands here, on the main stack in Handler mode. */
	.thumb_func
	.global capture
capture:
	ldr r0, =current_out
	ldr r0, [r0]
	add r1, r0, #OFF_OUT_R4
	stm r1, {r4-r11}
	add r1, r0, #OFF_OUT_S
	vstm r1, {s0-s31}
	vmrs r1, fpscr
	str r1, [r0, #OFF_OUT_FPSCR]
	mrs r1, ipsr
	str r1, [r0, #OFF_OUT_EXCEPTION]
	mov r4, lr
	mov r1, lr
	mrs r2, psp
	bl capture_frame
	ldr r1, =SCRATCH_FRAME
	msr psp, r1
	orr r4, r4, #0x10
	bx r4
	.ltorg

/* Thread mode, process stack, after the rebuilt frame unstacks: back to the main stack and
   the caller of run_case. */
	.thumb_func
	.global case_exit
case_exit:
	movs r0, #0
	msr control, r0
	isb
	msr basepri, r0
	cpsie i
	cpsie f
	ldr r1, =saved_msp
	ldr r1, [r1]
	mov sp, r1
	pop {r4-r11, pc}
	.ltorg

	.bss
	.align 2
saved_msp:
	.space 4
