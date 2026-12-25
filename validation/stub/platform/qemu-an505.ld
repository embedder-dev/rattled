MEMORY
{
	CODE (rx) : ORIGIN = 0x10000000, LENGTH = 512K
	RAM (rw) : ORIGIN = 0x381f0000, LENGTH = 64K
}

ENTRY(reset)

SECTIONS
{
	.text : {
		KEEP(*(.vectors))
		*(.text*)
		*(.rodata*)
	} > CODE
	.data : { *(.data*) } > RAM AT > CODE
	.bss (NOLOAD) : { __bss_start = .; *(.bss*) *(COMMON) __bss_end = .; } > RAM
	__msp_top = ORIGIN(RAM) + LENGTH(RAM);
}
