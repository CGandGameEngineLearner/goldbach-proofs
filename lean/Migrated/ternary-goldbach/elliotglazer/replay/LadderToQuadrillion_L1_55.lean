module
public import LadderCheck
public import LadderToQuadrillion_L0_55
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7040 : Covers 295679821873157 297378557715457 := ranges rs7040 297278229184513 (prime_of_thm2B (R := 70876653) (k := 3767788) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7056 : Covers 294080659587077 295780150404097 := ranges rs7056 295679821873153 (prime_of_thm2B (R := 70495563) (k := 3386698) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7072 : Covers 292484684972037 294180988118017 := ranges rs7072 294080659587073 (prime_of_thm2B (R := 70114293) (k := 3005428) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7088 : Covers 290892694945797 292585013502977 := ranges rs7088 292484684972033 (prime_of_thm2B (R := 69733783) (k := 2624918) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7104 : Covers 289295420096517 290993023476737 := ranges rs7104 290892694945793 (prime_of_thm2B (R := 69354223) (k := 2245358) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7120 : Covers 287702045949957 289395748627457 := ranges rs7120 289295420096513 (prime_of_thm2B (R := 68973403) (k := 1864538) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7136 : Covers 286103345037317 287802374480897 := ranges rs7136 287702045949953 (prime_of_thm2B (R := 68593513) (k := 1484648) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7152 : Covers 284506489618437 286203673568257 := ranges rs7152 286103345037313 (prime_of_thm2B (R := 68212353) (k := 1103488) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
