#include "../platform.h"

/* QEMU mps2-an505: the stub runs in Secure state from SSRAM1 (0x10000000). The case table is
   loaded at 0x38000000 (SSRAM2, Secure alias) and results go to a host file over semihosting. */

#define TABLE_ADDR 0x38000000u
#define RESULTS_ADDR 0x38100000u

static uint32_t semihost(uint32_t op, const void *arg)
{
	register uint32_t r0 __asm("r0") = op;
	register const void *r1 __asm("r1") = arg;
	__asm volatile("bkpt 0xab" : "+r"(r0) : "r"(r1) : "memory");
	return r0;
}

void platform_init(void) {}

void platform_sync_code(void)
{
	__asm volatile("dsb\n\tisb" ::: "memory");
}

const struct table *platform_table(void)
{
	return (const struct table *)TABLE_ADDR;
}

struct results *platform_results(void)
{
	return (struct results *)RESULTS_ADDR;
}

void platform_done(struct results *res, uint32_t bytes)
{
	static const char name[] = "results.bin";
	uint32_t open_args[3] = {(uint32_t)name, 5, sizeof(name) - 1};
	uint32_t fd = semihost(0x01, open_args);
	if (fd != 0xffffffffu) {
		uint32_t write_args[3] = {fd, (uint32_t)res, bytes};
		semihost(0x05, write_args);
		semihost(0x02, &fd);
	}
	semihost(0x18, (const void *)0x20026u);
	for (;;)
		;
}
