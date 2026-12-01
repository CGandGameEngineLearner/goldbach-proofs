module
public import LadderCheck
public import LadderToQuadrillion_L0_25
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3200 : Covers 679005904699397 680703675851777 := ranges rs3200 680603347320833 (prime_of_thm2B (R := 162268483) (k := 2884930) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3216 : Covers 677410013970437 679106233230337 := ranges rs3216 679005904699393 (prime_of_thm2B (R := 161887623) (k := 2504070) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3232 : Covers 675810348367877 677510342501377 := ranges rs3232 677410013970433 (prime_of_thm2B (R := 161507133) (k := 2123580) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3248 : Covers 674211479683077 675910676898817 := ranges rs3248 675810348367873 (prime_of_thm2B (R := 161125743) (k := 1742190) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3264 : Covers 672612275453957 674311808214017 := ranges rs3264 674211479683073 (prime_of_thm2B (R := 160744543) (k := 1360990) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3280 : Covers 671014161743877 672712603984897 := ranges rs3280 672612275453953 (prime_of_thm2B (R := 160363263) (k := 979710) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3296 : Covers 669418354900997 671114490274817 := ranges rs3296 671014161743873 (prime_of_thm2B (R := 159982243) (k := 598690) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3312 : Covers 667822464172037 669518683431937 := ranges rs3312 669418354900993 (prime_of_thm2B (R := 159601773) (k := 218220) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
