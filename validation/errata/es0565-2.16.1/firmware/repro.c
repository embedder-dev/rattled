#include "layout.h"

#define REG(a) (*(volatile uint32_t *)(a))

#define RCC 0x44020c00u
#define RCC_CR (RCC + 0x00u)
#define RCC_CFGR2 (RCC + 0x20u)
#define RCC_AHB1ENR (RCC + 0x88u)
#define RCC_AHB2ENR (RCC + 0x8cu)
#define RCC_APB1LENR (RCC + 0x9cu)
#define RCC_APB2ENR (RCC + 0xa4u)
#define RCC_CCIPR1 (RCC + 0xd8u)

#define GPIOD 0x42020c00u
#define GPIOE 0x42021000u
#define GPIOG 0x42021800u
#define GPIO_MODER 0x00u
#define GPIO_OSPEEDR 0x08u
#define GPIO_PUPDR 0x0cu
#define GPIO_BSRR 0x18u
#define GPIO_AFRL 0x20u
#define GPIO_AFRH 0x24u

#define USART2 0x40004400u
#define USART_CR1 (USART2 + 0x00u)
#define USART_CR2 (USART2 + 0x04u)
#define USART_CR3 (USART2 + 0x08u)
#define USART_BRR (USART2 + 0x0cu)
#define USART_RQR (USART2 + 0x18u)
#define USART_ISR (USART2 + 0x1cu)
#define USART_ICR (USART2 + 0x20u)
#define USART_RDR (USART2 + 0x24u)

#define TIM2 0x40000000u
#define TIM1 0x40012c00u
#define TIM_CR1 0x00u
#define TIM_DIER 0x0cu
#define TIM_SR 0x10u
#define TIM_EGR 0x14u
#define TIM_CCMR1 0x18u
#define TIM_CCER 0x20u
#define TIM_CNT 0x24u
#define TIM_PSC 0x28u
#define TIM_ARR 0x2cu
#define TIM_CCR2 0x38u

#define GPDMA1 0x40020000u
#define CH(n) (GPDMA1 + 0x50u + 0x80u * (n))
#define CH_CLBAR 0x00u
#define CH_CFCR 0x0cu
#define CH_CSR 0x10u
#define CH_CCR 0x14u
#define CH_CTR1 0x40u
#define CH_CTR2 0x44u
#define CH_CBR1 0x48u
#define CH_CSAR 0x4cu
#define CH_CDAR 0x50u
#define CH_CLLR 0x7cu

#define REQ_TIM2_UP 76u
#define REQ_TIM1_CH2 59u

/* What the DMA writes, and where: BSRR words for PG14 when wired, GPIOD_MODER words when muxed. */
static uint32_t wave_dest = 0x42021818u; /* GPIOG_BSRR */
static uint32_t wave_high = 1u << 14;
static uint32_t wave_low = 1u << 30;

#define BAUD_DIV (TICKS_PER_BIT * CLOCKS_PER_TICK)

static uint32_t rng_state;

static uint32_t xorshift32(void)
{
	uint32_t x = rng_state;
	x ^= x << 13;
	x ^= x >> 17;
	x ^= x << 5;
	rng_state = x;
	return x;
}

static const uint8_t patterns[] = {0x55, 0xaa, 0x00, 0xff, 0x80, 0x01};

/* Byte i of a cell: the six fixed patterns, then seeded random bytes. The host repeats this. */
static uint8_t data_byte(uint32_t i)
{
	if (i < sizeof(patterns))
		return patterns[i];
	return (uint8_t)xorshift32();
}

static volatile uint32_t *const wave = (volatile uint32_t *)WAVE_ADDR;
static uint32_t wave_len;

static void level(uint32_t ticks, int high)
{
	for (uint32_t i = 0; i < ticks && wave_len < WAVE_WORDS; i++)
		wave[wave_len++] = high ? wave_high : wave_low;
}

static void frame(uint8_t data, const struct cell *c, int glitch)
{
	level(TICKS_PER_BIT, 0);
	for (int b = 0; b < 8; b++)
		level(TICKS_PER_BIT, (data >> b) & 1);
	uint32_t start = wave_len;
	level(TICKS_PER_BIT, 1);
	if (glitch && c->width && !(c->flags & CELL_FILTER && c->width < c->filter)) {
		for (uint32_t i = 0; i < c->width; i++) {
			uint32_t at = start + c->offset + i;
			if (at < wave_len)
				wave[at] = wave_low;
		}
	}
}

static uint32_t build_block(const struct cell *c, uint32_t first_byte, uint32_t pairs)
{
	wave_len = 0;
	for (uint32_t p = 0; p < pairs; p++) {
		level(IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT, 1);
		frame(data_byte(first_byte + 2 * p), c, 1);
		level(c->gap, 1);
		frame(data_byte(first_byte + 2 * p + 1), c, 0);
	}
	level(IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT, 1);
	return wave_len;
}

static void gpio_mode(uint32_t port, uint32_t pin, uint32_t mode)
{
	REG(port + GPIO_MODER) = (REG(port + GPIO_MODER) & ~(3u << (2 * pin))) | (mode << (2 * pin));
}

static void gpio_af(uint32_t port, uint32_t pin, uint32_t af)
{
	uint32_t reg = port + (pin < 8 ? GPIO_AFRL : GPIO_AFRH);
	uint32_t shift = 4 * (pin & 7);
	REG(reg) = (REG(reg) & ~(0xfu << shift)) | (af << shift);
}

static void setup(uint32_t wiring)
{
	REG(RCC_AHB1ENR) |= 1u << 0;                            /* GPDMA1 */
	REG(RCC_AHB2ENR) |= (1u << 3) | (1u << 4) | (1u << 6) | (1u << 31); /* GPIOD, E, G, SRAM3 */
	REG(RCC_APB1LENR) |= (1u << 0) | (1u << 17);           /* TIM2, USART2 */
	REG(RCC_APB2ENR) |= 1u << 11;                           /* TIM1 */
	__asm volatile("dsb" ::: "memory");

	gpio_af(GPIOD, 6, 7); /* PD6 USART2_RX */
	gpio_mode(GPIOD, 6, 2);
	if (wiring == WIRING_MUX) {
		REG(GPIOD + GPIO_PUPDR) = (REG(GPIOD + GPIO_PUPDR) & ~(3u << 12)) | (1u << 12);
		REG(GPIOD + GPIO_BSRR) = 1u << 6;
		wave_dest = GPIOD + GPIO_MODER;
		wave_high = REG(GPIOD + GPIO_MODER);
		wave_low = (wave_high & ~(3u << 12)) | (1u << 12);
	} else {
		REG(GPIOG + GPIO_BSRR) = wave_high;
		REG(GPIOG + GPIO_OSPEEDR) |= 3u << (2 * 14);
		gpio_mode(GPIOG, 14, 1);
		gpio_af(GPIOE, 11, 1); /* PE11 TIM1_CH2 */
		gpio_mode(GPIOE, 11, 2);
	}

	REG(TIM2 + TIM_PSC) = 0;
	REG(TIM2 + TIM_ARR) = CLOCKS_PER_TICK - 1;
	REG(TIM2 + TIM_DIER) = 1u << 8; /* UDE */

	REG(TIM1 + TIM_PSC) = 0;
	REG(TIM1 + TIM_ARR) = 0xffff;
	REG(TIM1 + TIM_CCMR1) = 1u << 8;                  /* CC2S = TI2 */
	REG(TIM1 + TIM_CCER) = (1u << 4) | (1u << 5) | (1u << 7); /* CC2E, both edges */
	REG(TIM1 + TIM_DIER) = 1u << 10;                  /* CC2DE */
	REG(TIM1 + TIM_EGR) = 1;
	REG(TIM1 + TIM_CR1) = 1;
}

static void usart_config(const struct cell *c)
{
	REG(USART_CR1) = 0;
	if (c->flags & CELL_OVER8) {
		uint32_t div = 2 * BAUD_DIV;
		REG(USART_BRR) = (div & 0xfff0u) | ((div & 0xfu) >> 1);
	} else {
		REG(USART_BRR) = BAUD_DIV;
	}
	REG(USART_CR2) = 0;
	REG(USART_CR3) = (c->flags & CELL_ONEBIT) ? (1u << 11) : 0;
	REG(USART_CR1) = ((c->flags & CELL_OVER8) ? (1u << 15) : 0) | (1u << 2) | (1u << 0);
	REG(USART_RQR) = 1u << 3; /* flush RX */
	REG(USART_ICR) = 0x1fu;
}

static void dma_reset(uint32_t ch)
{
	REG(CH(ch) + CH_CCR) = 0;
	REG(CH(ch) + CH_CFCR) = 0x7f00u;
}

static void capture_start(volatile uint16_t *edges)
{
	dma_reset(1);
	REG(CH(1) + CH_CLBAR) = 0;
	REG(CH(1) + CH_CLLR) = 0;
	REG(CH(1) + CH_CTR1) = (1u << 0) | (1u << 16) | (1u << 19); /* 16-bit in and out, DINC */
	REG(CH(1) + CH_CTR2) = REQ_TIM1_CH2;
	REG(CH(1) + CH_CBR1) = CAPTURE_EDGES * 2;
	REG(CH(1) + CH_CSAR) = TIM1 + TIM_CCR2;
	REG(CH(1) + CH_CDAR) = (uint32_t)edges;
	(void)REG(TIM1 + TIM_CCR2);
	REG(TIM1 + TIM_SR) = 0;
	REG(CH(1) + CH_CCR) = 1;
}

static uint32_t capture_stop(void)
{
	REG(CH(1) + CH_CCR) = 0;
	return CAPTURE_EDGES - (REG(CH(1) + CH_CBR1) & 0xffffu) / 2;
}

static void play(uint32_t words)
{
	dma_reset(0);
	REG(CH(0) + CH_CLBAR) = 0;
	REG(CH(0) + CH_CLLR) = 0;
	REG(CH(0) + CH_CTR1) = (2u << 0) | (1u << 3) | (2u << 16); /* 32-bit, SINC, 32-bit */
	REG(CH(0) + CH_CTR2) = REQ_TIM2_UP | (1u << 10);           /* DREQ: paced at the destination */
	REG(CH(0) + CH_CBR1) = words * 4;
	REG(CH(0) + CH_CSAR) = WAVE_ADDR;
	REG(CH(0) + CH_CDAR) = wave_dest;
	REG(CH(0) + CH_CCR) = (3u << 22) | 1u;
	REG(TIM2 + TIM_CNT) = 0;
	REG(TIM2 + TIM_CR1) = 1;
}

static int playing(void)
{
	return (REG(CH(0) + CH_CSR) & (1u << 8)) == 0 && (REG(CH(0) + CH_CSR) & 0x1c00u) == 0;
}

static uint32_t remaining_words(void)
{
	return (REG(CH(0) + CH_CBR1) & 0xffffu) / 4;
}

static uint32_t receive(uint32_t *rx, uint32_t n, uint32_t cap, uint32_t pos)
{
	uint32_t isr = REG(USART_ISR);
	if (isr & (1u << 5)) {
		uint32_t flags = 0;
		if (isr & (1u << 0))
			flags |= RX_PE;
		if (isr & (1u << 1))
			flags |= RX_FE;
		if (isr & (1u << 2))
			flags |= RX_NE;
		if (isr & (1u << 3))
			flags |= RX_ORE;
		uint32_t data = REG(USART_RDR) & 0xffu;
		REG(USART_ICR) = 0xfu;
		if (n < cap)
			rx[n] = data | flags | pos;
		return n + 1;
	}
	if (isr & (1u << 3))
		REG(USART_ICR) = 1u << 3;
	return n;
}

static void run_cell(const struct cell *c, uint32_t index, struct cell_out *out, uint32_t room)
{
	uint32_t *rx = (uint32_t *)(out + 1);
	uint32_t cap = 2u * c->pairs + 64u;
	if ((cap * 4 + sizeof(*out) + CAPTURE_EDGES * 2) > room)
		cap = (room - sizeof(*out) - CAPTURE_EDGES * 2) / 4;
	volatile uint16_t *edges = (volatile uint16_t *)(rx + cap);
	uint32_t n = 0, dma_errors = 0;

	usart_config(c);
	dma_reset(0);
	REG(wave_dest) = wave_high;
	for (volatile uint32_t i = 0; i < IDLE_BITS_AT_START * BAUD_DIV; i++)
		;
	capture_start(edges);

	uint32_t blocks = (c->pairs + PAIRS_PER_BLOCK - 1) / PAIRS_PER_BLOCK;
	for (uint32_t b = 0; b < blocks; b++) {
		uint32_t pairs = c->pairs - b * PAIRS_PER_BLOCK;
		if (pairs > PAIRS_PER_BLOCK)
			pairs = PAIRS_PER_BLOCK;
		rng_state = c->seed ? c->seed : 1;
		for (uint32_t skip = 0; skip < 2 * b * PAIRS_PER_BLOCK; skip++)
			(void)data_byte(skip);
		uint32_t words = build_block(c, 2 * b * PAIRS_PER_BLOCK, pairs);
		play(words);
		while (playing())
			n = receive(rx, n, cap, ((words - remaining_words()) << 12) | (b << 26));
		REG(TIM2 + TIM_CR1) = 0;
		if (REG(CH(0) + CH_CSR) & 0x1c00u)
			dma_errors++;
		for (volatile uint32_t i = 0; i < 20000; i++)
			n = receive(rx, n, cap, (words << 12) | (b << 26));
	}
	uint32_t got_edges = capture_stop();

	out->magic = CELL_MAGIC;
	out->index = index;
	out->nbytes = n < cap ? n : cap;
	out->edges = got_edges;
	out->overflow = n > cap ? n - cap : 0;
	out->dma_errors = dma_errors;
	uint32_t *dst_rx = (uint32_t *)(out + 1);
	volatile uint16_t *dst_edges = (volatile uint16_t *)(dst_rx + out->nbytes);
	for (uint32_t i = 0; i < got_edges; i++)
		dst_edges[i] = edges[i];
}

static uint32_t record_size(const struct cell_out *out)
{
	return sizeof(*out) + out->nbytes * 4 + ((out->edges * 2 + 3u) & ~3u);
}

void repro_main(void)
{
	const struct table *t = (const struct table *)TABLE_ADDR;
	struct results *res = (struct results *)RESULTS_ADDR;
	setup(t->magic == TABLE_MAGIC ? t->wiring : WIRING_WIRED);
	res->magic = 0;
	res->version = 0;
	res->count = 0;
	res->bytes = sizeof(*res);
	res->rcc_cr = REG(RCC_CR);
	res->rcc_cfgr2 = REG(RCC_CFGR2);
	res->rcc_ccipr1 = REG(RCC_CCIPR1);
	res->sysclk_hz_hint = 0;
	if (t->magic == TABLE_MAGIC && t->cell_size == sizeof(struct cell)) {
		uint8_t *p = (uint8_t *)(res + 1);
		for (uint32_t i = 0; i < t->count; i++) {
			uint32_t used = (uint32_t)(p - (uint8_t *)res);
			if (used + 1024 > RESULTS_MAX)
				break;
			struct cell_out *out = (struct cell_out *)p;
			run_cell(&t->cells[i], i, out, RESULTS_MAX - used);
			p += record_size(out);
			res->count = i + 1;
		}
		res->bytes = (uint32_t)(p - (uint8_t *)res);
		res->magic = RESULT_MAGIC;
	}
	for (;;)
		__asm volatile("bkpt #0x43");
}
