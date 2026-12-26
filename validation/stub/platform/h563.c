#include "../platform.h"

/* STM32H563 (NUCLEO-H563ZI), loaded into SRAM1 over SWD; nothing is written to flash. The driver
   loads the stub at 0x20008000 and the case table at 0x20010000, starts it at reset, and waits for
   the bkpt at the end, then reads the result block at 0x20028000. Reset defaults are kept:
   HSI at 32 MHz, ICACHE off, TrustZone off (TZEN=0). */

#define TABLE_ADDR 0x20010000u
#define RESULTS_ADDR 0x20028000u
#define VTOR 0xe000ed08u
#define ACTLR 0xe000e008u
#define ACTLR_DISDEFWBUF (1u << 1)
#define ICACHE_CR 0x40030400u
#define ICACHE_SR 0x40030404u
#define ICACHE_EN (1u << 0)
#define ICACHE_CACHEINV (1u << 1)
#define ICACHE_BUSYF (1u << 0)

#define REG(a) (*(volatile uint32_t *)(a))

extern const uint32_t vectors[];

void platform_init(void)
{
	REG(VTOR) = (uint32_t)vectors;
	REG(ACTLR) |= ACTLR_DISDEFWBUF;
	__asm volatile("dsb\n\tisb" ::: "memory");
}

void platform_sync_code(void)
{
	if (REG(ICACHE_CR) & ICACHE_EN) {
		REG(ICACHE_CR) |= ICACHE_CACHEINV;
		while (REG(ICACHE_SR) & ICACHE_BUSYF)
			;
	}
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
	(void)res;
	(void)bytes;
	for (;;)
		__asm volatile("bkpt #0x42");
}
