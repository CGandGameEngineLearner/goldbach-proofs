module
public import LadderCheck
public import LadderToQuadrillion_L0_14
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1792 : Covers 819542351675397 821239577568257 := ranges rs1792 821139249037313 (prime_of_thm2B (R := 195774853) (k := 2836868) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1808 : Covers 817945034883077 819642680206337 := ranges rs1808 819542351675393 (prime_of_thm2B (R := 195394123) (k := 2456138) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1824 : Covers 816350192730117 818045363414017 := ranges rs1824 817945034883073 (prime_of_thm2B (R := 195013293) (k := 2075308) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1840 : Covers 814751743475717 816450521261057 := ranges rs1840 816350192730113 (prime_of_thm2B (R := 194633053) (k := 1695068) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1856 : Covers 813154091139077 814852072006657 := ranges rs1856 814751743475713 (prime_of_thm2B (R := 194251953) (k := 1313968) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1872 : Covers 811556480745477 813254419670017 := ranges rs1872 813154091139073 (prime_of_thm2B (R := 193871043) (k := 933058) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1888 : Covers 809959415611397 811656809276417 := ranges rs1888 811556480745473 (prime_of_thm2B (R := 193490143) (k := 552158) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1904 : Covers 808360630812677 810059744142337 := ranges rs1904 809959415611393 (prime_of_thm2B (R := 193109373) (k := 171388) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
