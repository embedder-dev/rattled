# Builds the batch stub for one platform: make PLATFORM=qemu-an505
PLATFORM ?= qemu-an505
CC = arm-none-eabi-gcc
CFLAGS = -mcpu=cortex-m33 -mthumb -mfloat-abi=soft -Os -g -ffreestanding -nostdlib -Wall -Wextra -Werror -fno-builtin
OUT ?= build/$(PLATFORM)

$(OUT)/stub.elf: entry.S stub.c platform/$(PLATFORM).c platform/$(PLATFORM).ld abi.h platform.h
	@mkdir -p $(OUT)
	$(CC) $(CFLAGS) -T platform/$(PLATFORM).ld -o $@ entry.S stub.c platform/$(PLATFORM).c -lgcc

clean:
	rm -rf build
