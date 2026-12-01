; Decimal conversion workspace, shared by the assembly routines
.setcpu "65816"
.export __decimal__dec_digits, __decimal__dec_n, __decimal__dec_scale
.export __decimal__dec_output
.export __runtime_runtime_bss_size := 284
.segment "RUNTIME_BSS"
__decimal__dec_digits: .res 200
.align 2
__decimal__dec_n: .res 2
.align 2
__decimal__dec_scale: .res 2
__decimal__dec_output: .res 80
.assert __decimal__dec_digits >= $7F0000 .and __decimal__dec_output + 80 <= $800000, lderror, "decimal workspace exceeds bank $7F"
