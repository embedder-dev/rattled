/* Everything in SRAM1. 0x20004000 to 0x20007000 belongs to the case profile (slot, data window,
   case stack, scratch frame); the table is at 0x20010000 and the results at 0x20028000. */
MEMORY
{
	CODE (rwx) : ORIGIN = 0x20008000, LENGTH = 24K
	RAM (rw) : ORIGIN = 0x2000e000, LENGTH = 8K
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
