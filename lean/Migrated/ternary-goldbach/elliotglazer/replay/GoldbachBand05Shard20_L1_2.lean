import GoldbachBand05Common
import GoldbachBand05Shard20_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_16 : Covered 56909095938 56913290242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_17 : Covered 56913290242 56917484546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_18 : Covered 56917484546 56921678850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_19 : Covered 56921678850 56925873154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_20 : Covered 56925873154 56930067458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_21 : Covered 56930067458 56934261762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_22 : Covered 56934261762 56938456066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_23 : Covered 56938456066 56942650370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
