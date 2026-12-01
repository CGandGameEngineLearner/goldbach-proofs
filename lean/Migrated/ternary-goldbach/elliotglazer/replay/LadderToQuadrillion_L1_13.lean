module
public import LadderCheck
public import LadderToQuadrillion_L0_13
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1664 : Covers 832317236969477 834013330400257 := ranges rs1664 833913001869313 (prime_of_thm2B (R := 198820353) (k := 5882368) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1680 : Covers 830723023962117 832417565500417 := ranges rs1680 832317236969473 (prime_of_thm2B (R := 198439893) (k := 5501908) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1696 : Covers 829125874941957 830823352493057 := ranges rs1696 830723023962113 (prime_of_thm2B (R := 198059803) (k := 5121818) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1712 : Covers 827529103409157 829226203472897 := ranges rs1712 829125874941953 (prime_of_thm2B (R := 197679013) (k := 4741028) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1728 : Covers 825929899180037 827629431940097 := ranges rs1728 827529103409153 (prime_of_thm2B (R := 197298313) (k := 4360328) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1744 : Covers 824331240210437 826030227710977 := ranges rs1744 825929899180033 (prime_of_thm2B (R := 196917033) (k := 3979048) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1760 : Covers 822732245696517 824431568741377 := ranges rs1760 824331240210433 (prime_of_thm2B (R := 196535883) (k := 3597898) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1776 : Covers 821139249037317 822832574227457 := ranges rs1776 822732245696513 (prime_of_thm2B (R := 196154653) (k := 3216668) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
