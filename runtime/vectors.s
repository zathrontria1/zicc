.setcpu "65816"
.import __reset_entry, __vector_nmi, __vector_irq, __vector_brk, __vector_cop
.export __unused_interrupt

.ifdef HIROM
.segment "VECTOR_STUBS"
.export __reset_vector, __nmi_vector, __irq_vector, __brk_vector, __cop_vector
__reset_vector: jml __reset_entry
__nmi_vector: jml __vector_nmi
__irq_vector: jml __vector_irq
__brk_vector: jml __vector_brk
__cop_vector: jml __vector_cop
.else
.segment "CODE"
.endif
; Vector entry is always through bank $00. This byte is also in that mirror
__unused_interrupt:
    rti

.ifdef HIROM
RESET_TARGET = __reset_vector
NMI_TARGET = __nmi_vector
IRQ_TARGET = __irq_vector
BRK_TARGET = __brk_vector
COP_TARGET = __cop_vector
.else
RESET_TARGET = __reset_entry
NMI_TARGET = __vector_nmi
IRQ_TARGET = __vector_irq
BRK_TARGET = __vector_brk
COP_TARGET = __vector_cop
.endif
.segment "VECTORS"
; Native mode: reserved, reserved, COP, BRK, ABORT, NMI, reserved, IRQ
.addr .loword(__unused_interrupt), .loword(__unused_interrupt)
.addr .loword(COP_TARGET), .loword(BRK_TARGET)
.addr .loword(__unused_interrupt), .loword(NMI_TARGET)
.addr .loword(__unused_interrupt), .loword(IRQ_TARGET)
; Emulation: reserved, reserved, COP, reserved, ABORT, NMI, RESET, IRQ/BRK
.addr .loword(__unused_interrupt), .loword(__unused_interrupt)
.addr .loword(__unused_interrupt), .loword(__unused_interrupt)
.addr .loword(__unused_interrupt), .loword(__unused_interrupt)
.addr .loword(RESET_TARGET), .loword(__unused_interrupt)
