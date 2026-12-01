import GoldbachBand04Common
import GoldbachBand04Shard2_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_0 : Covered 32682796034 32686990338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_1 : Covered 32686990338 32691184642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_2 : Covered 32691184642 32695378946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_3 : Covered 32695378946 32699573250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_4 : Covered 32699573250 32703767554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_5 : Covered 32703767554 32707961858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_6 : Covered 32707961858 32712156162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_7 : Covered 32712156162 32716350466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
