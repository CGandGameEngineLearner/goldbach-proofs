module
public import LadderCheck
public import LadderToQuadrillion_L0_40
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5120 : Covers 487359472730117 489054307869697 := ranges rs5120 488953979338753 (prime_of_thm2B (R := 116575713) (k := 7523808) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5136 : Covers 485762323709957 487459801261057 := ranges rs5136 487359472730113 (prime_of_thm2B (R := 116195553) (k := 7143648) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5152 : Covers 484164461658117 485862652240897 := ranges rs5152 485762323709953 (prime_of_thm2B (R := 115814763) (k := 6762858) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5168 : Covers 482569787277317 484264790189057 := ranges rs5168 484164461658113 (prime_of_thm2B (R := 115433803) (k := 6381898) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5184 : Covers 480971379965957 482670115808257 := ranges rs5184 482569787277313 (prime_of_thm2B (R := 115053603) (k := 6001698) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5200 : Covers 479374734262277 481071708496897 := ranges rs5200 480971379965953 (prime_of_thm2B (R := 114672513) (k := 5620608) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5216 : Covers 477777711071237 479475062793217 := ranges rs5216 479374734262273 (prime_of_thm2B (R := 114291843) (k := 5239938) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5232 : Covers 476185008013317 477878039602177 := ranges rs5232 477777711071233 (prime_of_thm2B (R := 113911083) (k := 4859178) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
