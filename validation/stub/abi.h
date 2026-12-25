#ifndef STUB_ABI_H
#define STUB_ABI_H


/* Kept in step with format/profiles/armv8m-main-v0.json and vcase/abi.py (tests check both). */
#define CODE_SLOT_BASE 0x20004000
#define CODE_SLOT_SIZE 512
#define CODE_BASE 0x20004100
#define DATA_BASE 0x20005000
#define DATA_SIZE 256
#define CASE_SP 0x20006000
#define SCRATCH_FRAME 0x20006800
#define MAX_CODE_HALFWORDS 8

#define FILL_HALFWORD 0xdfef
#define END_HALFWORD 0xdfee

#define TABLE_MAGIC 0x31425443 /* "CTB1" */
#define CASE_MAGIC 0x45534143  /* "CASE" */
#define RESULT_MAGIC 0x544c5352 /* "RSLT" */

#define STOP_END 1
#define STOP_ESCAPE 2
#define STOP_SVC 3
#define STOP_FAULT 4
#define STOP_TIMEOUT 5

/* SysTick ends a case that runs this long, so a runaway case can't stall the batch. */
#define WATCHDOG_CYCLES 0x100000

#ifndef __ASSEMBLER__
#include <stdint.h>

struct case_in {
	uint32_t magic;
	uint32_t flags;
	uint32_t r[13];
	uint32_t lr;
	uint32_t apsr;
	uint32_t fpscr;
	uint32_t s[32];
	uint32_t code_halfwords;
	uint16_t code[MAX_CODE_HALFWORDS];
	uint32_t mem_len;
	uint8_t mem[DATA_SIZE];
};

struct case_out {
	uint32_t magic;
	uint32_t stop;
	uint32_t exception;
	uint32_t r[13];
	uint32_t lr;
	uint32_t sp;
	uint32_t pc;
	uint32_t xpsr;
	uint32_t fpscr;
	uint32_t s[32];
	uint32_t cfsr;
	uint32_t hfsr;
	uint32_t mmfar;
	uint32_t bfar;
	uint32_t frame_valid;
	uint32_t exc_return;
	uint32_t fp_from_frame;
	uint8_t mem[DATA_SIZE];
};

struct table {
	uint32_t magic;
	uint32_t version;
	uint32_t count;
	uint32_t case_size;
	struct case_in cases[];
};

struct results {
	uint32_t magic;
	uint32_t version;
	uint32_t count;
	uint32_t result_size;
	struct case_out out[];
};

#endif

#define OFF_CASE_R 8
#define OFF_CASE_LR 60
#define OFF_CASE_APSR 64
#define OFF_CASE_FPSCR 68
#define OFF_CASE_S 72
#define OFF_OUT_EXCEPTION 8
#define OFF_OUT_R4 28
#define OFF_OUT_FPSCR 80
#define OFF_OUT_S 84

#endif
