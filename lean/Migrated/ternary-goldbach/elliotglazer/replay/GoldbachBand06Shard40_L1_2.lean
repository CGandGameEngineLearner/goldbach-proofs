import GoldbachBand06Common
import GoldbachBand06Shard40_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_16 : Covered 89121350658 89125544962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_17 : Covered 89125544962 89129739266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_18 : Covered 89129739266 89133933570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_19 : Covered 89133933570 89138127874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_20 : Covered 89138127874 89142322178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_21 : Covered 89142322178 89146516482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_22 : Covered 89146516482 89150710786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_23 : Covered 89150710786 89154905090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
