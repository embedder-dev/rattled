#ifndef STUB_PLATFORM_H
#define STUB_PLATFORM_H

#include "abi.h"

void platform_init(void);
void platform_sync_code(void);
const struct table *platform_table(void);
struct results *platform_results(void);
void platform_done(struct results *res, uint32_t bytes);

#endif
