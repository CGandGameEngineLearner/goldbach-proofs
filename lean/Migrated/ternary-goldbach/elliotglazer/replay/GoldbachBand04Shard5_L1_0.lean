import GoldbachBand04Common
import GoldbachBand04Shard5_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_0 : Covered 34293408770 34297603074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_1 : Covered 34297603074 34301797378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_2 : Covered 34301797378 34305991682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_3 : Covered 34305991682 34310185986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_4 : Covered 34310185986 34314380290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_5 : Covered 34314380290 34318574594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_6 : Covered 34318574594 34322768898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_7 : Covered 34322768898 34326963202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
