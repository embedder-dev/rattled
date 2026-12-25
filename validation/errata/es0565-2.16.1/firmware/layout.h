#ifndef REPRO_LAYOUT_H
#define REPRO_LAYOUT_H

/* Kept in step with ../sweep.py (its tests check it). */
#define TABLE_ADDR 0x20020000
#define TABLE_MAX 0x10000
#define RESULTS_ADDR 0x20050000
#define RESULTS_MAX 0x50000
#define WAVE_ADDR 0x20010000
#define WAVE_WORDS 16384

#define TABLE_MAGIC 0x31314731 /* "1G11" */
#define RESULT_MAGIC 0x31314752 /* "RG11" */
#define CELL_MAGIC 0x4c4c4543   /* "CELL" */

#define TICKS_PER_BIT 32
#define CLOCKS_PER_TICK 9
#define IDLE_BITS_BEFORE_PAIR 2
#define IDLE_BITS_AT_START 8
#define PAIRS_PER_BLOCK 20
#define CAPTURE_EDGES 64

#define CELL_OVER8 (1u << 0)
#define CELL_ONEBIT (1u << 1)
#define CELL_FILTER (1u << 2)

#define RX_PE (1u << 8)
#define RX_FE (1u << 9)
#define RX_NE (1u << 10)
#define RX_ORE (1u << 11)

#ifndef __ASSEMBLER__
#include <stdint.h>

struct cell {
	uint8_t offset;  /* glitch start, in ticks from the start of frame A's stop bit */
	uint8_t width;   /* glitch width in ticks; 0 = no glitch */
	uint8_t gap;     /* idle ticks between frame A's stop bit and frame B's start bit */
	uint8_t flags;   /* CELL_* */
	uint16_t pairs;
	uint16_t filter; /* with CELL_FILTER: low pulses shorter than this many ticks are removed */
	uint32_t seed;
};

/* Wiring. WIRED: PG14 drives PD6 (USART2_RX) through a resistor, and PE11 (TIM1_CH2) captures
   PG14's edges. MUX: no wires. PD6 is held high (pull-up, ODR high) and the DMA writes GPIOD_MODER,
   switching PD6 between AF7, where USART2 hears the high pin, and output, where USART2's RX input
   reads 0 (measured on this part, 20 Dec 2026). The line USART2 sees is the waveform; the pin itself
   stays high, and nothing is captured. */
#define WIRING_WIRED 0
#define WIRING_MUX 2

struct table {
	uint32_t magic;
	uint32_t version;
	uint32_t count;
	uint32_t cell_size;
	uint32_t wiring;
	struct cell cells[];
};

/* Results are a sequence of records, one per cell:
     cell_out, then nbytes words of rx (data | RX_* flags | word index << 12 | block << 26),
     then edges half-words of captured edge times (TIM1, 16-bit, both edges), padded to 4 bytes. */
struct cell_out {
	uint32_t magic;
	uint32_t index;
	uint32_t nbytes;
	uint32_t edges;
	uint32_t overflow;
	uint32_t dma_errors;
};

struct results {
	uint32_t magic;
	uint32_t version;
	uint32_t count;
	uint32_t bytes;
	uint32_t sysclk_hz_hint;
	uint32_t rcc_cr;
	uint32_t rcc_cfgr2;
	uint32_t rcc_ccipr1;
};
#endif

#endif
