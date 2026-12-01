module
public import LadderCheck
public import LadderToQuadrillion_L0_77
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9856 : Covers 14539693228037 16240316507137 := ranges rs9856 16139987976193 (prime_of_thm2B (R := 3848073) (k := 3848073) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9872 : Covers 12940321226757 14640021758977 := ranges rs9872 14539693228033 (prime_of_thm2B (R := 3466533) (k := 3466533) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9888 : Covers 11343549693957 13040649757697 := ranges rs9888 12940321226753 (prime_of_thm2B (R := 3085213) (k := 3085213) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9904 : Covers 9743213002757 11443878224897 := ranges rs9904 11343549693953 (prime_of_thm2B (R := 2704513) (k := 2704513) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9920 : Covers 8142037450757 9843541533697 := ranges rs9920 9743213002753 (prime_of_thm2B (R := 2322963) (k := 2322963) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9936 : Covers 6543420424197 8242365981697 := ranges rs9936 8142037450753 (prime_of_thm2B (R := 1941213) (k := 1941213) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9952 : Covers 4945013112837 6643748955137 := ranges rs9952 6543420424193 (prime_of_thm2B (R := 1560073) (k := 1560073) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9968 : Covers 3348996554757 5045341643777 := ranges rs9968 4945013112833 (prime_of_thm2B (R := 1178983) (k := 1178983) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
