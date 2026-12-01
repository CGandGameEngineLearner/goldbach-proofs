module
public import LadderCheck
public import LadderToQuadrillion_L0_28
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3584 : Covers 640666568753157 642365682082817 := ranges rs3584 642265353551873 (prime_of_thm2B (R := 153127993) (k := 2133048) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3600 : Covers 639065099599877 640766897284097 := ranges rs3600 640666568753153 (prime_of_thm2B (R := 152746813) (k := 1751868) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3616 : Covers 637468328067077 639165428130817 := ranges rs3616 639065099599873 (prime_of_thm2B (R := 152364993) (k := 1370048) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3632 : Covers 635870172413957 637568656598017 := ranges rs3632 637468328067073 (prime_of_thm2B (R := 151984293) (k := 989348) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3648 : Covers 634272058703877 635970500944897 := ranges rs3648 635870172413953 (prime_of_thm2B (R := 151603263) (k := 608318) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3664 : Covers 632676377690117 634372387234817 := ranges rs3664 634272058703873 (prime_of_thm2B (R := 151222243) (k := 227298) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3680 : Covers 631080612790277 632776706221057 := ranges rs3680 632676377690113 (prime_of_thm2B (R := 150841803) (k := 8235466) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3696 : Covers 629484009029637 631180941321217 := ranges rs3696 631080612790273 (prime_of_thm2B (R := 150461343) (k := 7855006) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
