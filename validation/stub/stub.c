#include "abi.h"
#include "platform.h"

#define REG(a) (*(volatile uint32_t *)(a))
#define SHCSR 0xe000ed24u
#define CFSR 0xe000ed28u
#define HFSR 0xe000ed2cu
#define MMFAR 0xe000ed34u
#define BFAR 0xe000ed38u
#define CPACR 0xe000ed88u
#define FPCCR 0xe000ef34u
#define CCR 0xe000ed14u
#define SYST_CSR 0xe000e010u
#define SYST_RVR 0xe000e014u
#define SYST_CVR 0xe000e018u
#define SHCSR_PENDED ((1u << 12) | (1u << 13) | (1u << 14) | (1u << 15) | (1u << 20))

#define CFSR_MMARVALID (1u << 7)
#define CFSR_BFARVALID (1u << 15)
#define CFSR_STACKING ((1u << 4) | (1u << 5) | (1u << 12) | (1u << 13))

_Static_assert(__builtin_offsetof(struct case_in, r) == OFF_CASE_R, "case_in.r");
_Static_assert(__builtin_offsetof(struct case_in, lr) == OFF_CASE_LR, "case_in.lr");
_Static_assert(__builtin_offsetof(struct case_in, apsr) == OFF_CASE_APSR, "case_in.apsr");
_Static_assert(__builtin_offsetof(struct case_in, fpscr) == OFF_CASE_FPSCR, "case_in.fpscr");
_Static_assert(__builtin_offsetof(struct case_in, s) == OFF_CASE_S, "case_in.s");
_Static_assert(__builtin_offsetof(struct case_out, exception) == OFF_OUT_EXCEPTION, "case_out.exception");
_Static_assert(__builtin_offsetof(struct case_out, r[4]) == OFF_OUT_R4, "case_out.r4");
_Static_assert(__builtin_offsetof(struct case_out, fpscr) == OFF_OUT_FPSCR, "case_out.fpscr");
_Static_assert(__builtin_offsetof(struct case_out, s) == OFF_OUT_S, "case_out.s");
_Static_assert(sizeof(struct case_in) == 480, "case_in size");
_Static_assert(sizeof(struct case_out) == 496, "case_out size");

struct case_out *volatile current_out;

void run_case(const struct case_in *c);
void case_exit(void);

static void copy_bytes(volatile uint8_t *dst, const volatile uint8_t *src, uint32_t n)
{
	for (uint32_t i = 0; i < n; i++)
		dst[i] = src[i];
}

void capture_frame(struct case_out *out, uint32_t exc_return, uint32_t psp)
{
	uint32_t cfsr = REG(CFSR);
	uint32_t hfsr = REG(HFSR);
	uint32_t exception = out->exception & 0x1ffu;

	out->magic = RESULT_MAGIC;
	out->exception = exception;
	out->exc_return = exc_return;
	out->cfsr = cfsr;
	out->hfsr = hfsr;
	out->mmfar = (cfsr & CFSR_MMARVALID) ? REG(MMFAR) : 0;
	out->bfar = (cfsr & CFSR_BFARVALID) ? REG(BFAR) : 0;
	REG(CFSR) = cfsr;
	REG(HFSR) = hfsr;
	REG(SHCSR) &= ~SHCSR_PENDED;
	REG(SYST_CSR) = 0;

	out->frame_valid = (cfsr & CFSR_STACKING) == 0;
	if (out->frame_valid) {
		const volatile uint32_t *frame = (const volatile uint32_t *)psp;
		uint32_t xpsr = frame[7];
		uint32_t size = (exc_return & 0x10u) ? 0x20u : 0x68u;
		out->r[0] = frame[0];
		out->r[1] = frame[1];
		out->r[2] = frame[2];
		out->r[3] = frame[3];
		out->r[12] = frame[4];
		out->lr = frame[5];
		out->pc = frame[6];
		out->xpsr = xpsr & ~(1u << 9);
		out->sp = psp + size + ((xpsr & (1u << 9)) ? 4u : 0u);
		out->fp_from_frame = (exc_return & 0x10u) == 0;
		if (out->fp_from_frame) {
			for (int i = 0; i < 16; i++)
				out->s[i] = frame[8 + i];
			out->fpscr = frame[24];
		}
	}

	if (exception == 11 && out->frame_valid) {
		uint16_t svc = *(const volatile uint16_t *)(out->pc - 2u);
		out->stop = svc == END_HALFWORD ? STOP_END : svc == FILL_HALFWORD ? STOP_ESCAPE : STOP_SVC;
	} else if (exception == 11) {
		out->stop = STOP_SVC;
	} else if (exception == 15) {
		out->stop = STOP_TIMEOUT;
	} else {
		out->stop = STOP_FAULT;
	}

	volatile uint32_t *fresh = (volatile uint32_t *)SCRATCH_FRAME;
	for (int i = 0; i < 6; i++)
		fresh[i] = 0;
	fresh[6] = (uint32_t)case_exit & ~1u;
	fresh[7] = 1u << 24;
}

static void prepare(const struct case_in *c)
{
	volatile uint16_t *slot = (volatile uint16_t *)CODE_SLOT_BASE;
	for (uint32_t i = 0; i < CODE_SLOT_SIZE / 2; i++)
		slot[i] = FILL_HALFWORD;
	volatile uint16_t *code = (volatile uint16_t *)CODE_BASE;
	uint32_t n = c->code_halfwords;
	for (uint32_t i = 0; i < n; i++)
		code[i] = c->code[i];
	code[n] = END_HALFWORD;

	volatile uint8_t *data = (volatile uint8_t *)DATA_BASE;
	for (uint32_t i = 0; i < DATA_SIZE; i++)
		data[i] = i < c->mem_len ? c->mem[i] : 0;

	platform_sync_code();
}

void stub_main(void)
{
	REG(CPACR) |= 0xfu << 20;
	REG(FPCCR) = (REG(FPCCR) | (1u << 31)) & ~(1u << 30);
	REG(SHCSR) |= (1u << 16) | (1u << 17) | (1u << 18) | (1u << 19);
	REG(CCR) &= ~((1u << 4) | (1u << 3));
	__asm volatile("dsb\n\tisb" ::: "memory");

	platform_init();
	const struct table *t = platform_table();
	struct results *res = platform_results();
	res->magic = 0;
	res->version = 0;
	res->count = 0;
	res->result_size = sizeof(struct case_out);
	if (t->magic != TABLE_MAGIC || t->case_size != sizeof(struct case_in)) {
		platform_done(res, 0);
		return;
	}
	for (uint32_t i = 0; i < t->count; i++) {
		const struct case_in *c = &t->cases[i];
		struct case_out *out = &res->out[i];
		for (uint32_t w = 0; w < sizeof(*out) / 4; w++)
			((volatile uint32_t *)out)[w] = 0;
		if (c->magic != CASE_MAGIC || c->code_halfwords > MAX_CODE_HALFWORDS || c->mem_len > DATA_SIZE)
			continue;
		prepare(c);
		current_out = out;
		REG(SYST_RVR) = WATCHDOG_CYCLES - 1u;
		REG(SYST_CVR) = 0;
		REG(SYST_CSR) = 7;
		run_case(c);
		copy_bytes(out->mem, (const volatile uint8_t *)DATA_BASE, DATA_SIZE);
		res->count = i + 1;
	}
	res->magic = RESULT_MAGIC;
	res->count = t->count;
	platform_done(res, sizeof(struct results) + t->count * sizeof(struct case_out));
}
