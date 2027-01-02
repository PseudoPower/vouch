/* Linker script for Vouch Pilot RV32IMC .cart image, matching cartos/sdk/cart/cart.ld.
 *
 *   0x10000000  code and constants (.text, .rodata)
 *   0x20000000  stack | event copy, 96 B | .data | .bss | application state
 */
OUTPUT_ARCH(riscv)
ENTRY(_start)

PHDRS
{
    ro PT_LOAD FLAGS(5);
    rw PT_LOAD FLAGS(6);
}

SECTIONS
{
    . = 0x10000000;
    .text : {
        KEEP(*(.text.start))
        *(.text .text.*)
    } :ro
    .rodata : {
        *(.rodata .rodata.* .srodata .srodata.*)
        *(.data.rel.ro .data.rel.ro.*)
        . = ALIGN(4);
    } :ro
    .init_array : {
        KEEP(*(.preinit_array .preinit_array.* .init_array .init_array.* .ctors .ctors.*))
        KEEP(*(.fini_array .fini_array.* .dtors .dtors.*))
    } :ro

    . = 0x20000000 + __cart_stack_bytes + 96;
    .data : {
        *(.data .data.* .sdata .sdata.*)
    } :rw
    .bss : {
        *(.bss .bss.* .sbss .sbss.* COMMON)
    } :rw
    . = ALIGN(16);
    __cart_state = .;

    .riscv.attributes 0 : { KEEP(*(.riscv.attributes)) }
    /DISCARD/ : { *(.comment) *(.note .note.*) *(.eh_frame .eh_frame.*) *(.eh_frame_hdr) }
}
