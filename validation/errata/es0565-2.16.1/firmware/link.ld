/* Loaded into SRAM1 over SWD; nothing goes to flash. The waveform buffer is at 0x20010000, the
   sweep table at 0x20020000 and the results in SRAM3 at 0x20050000 (layout.h). */
MEMORY
{
	CODE (rwx) : ORIGIN = 0x20000000, LENGTH = 48K
	RAM (rw) : ORIGIN = 0x2000c000, LENGTH = 16K
}

ENTRY(reset)

SECTIONS
{
	.text : {
		KEEP(*(.vectors))
		*(.text*)
		*(.rodata*)
	} > CODE
	.data : { *(.data*) } > RAM
	.bss (NOLOAD) : { __bss_start = .; *(.bss*) *(COMMON) __bss_end = .; } > RAM
	__msp_top = ORIGIN(RAM) + LENGTH(RAM);
}
