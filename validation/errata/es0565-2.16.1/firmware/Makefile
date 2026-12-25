# Builds the ES0565 2.16.1 reproducer for the STM32H563, to run from SRAM.
CC = arm-none-eabi-gcc
CFLAGS = -mcpu=cortex-m33 -mthumb -mfloat-abi=soft -O2 -g -ffreestanding -nostdlib -Wall -Wextra -Werror -fno-builtin

build/repro.elf: start.S repro.c layout.h link.ld
	@mkdir -p build
	$(CC) $(CFLAGS) -T link.ld -o $@ start.S repro.c -lgcc

clean:
	rm -rf build
