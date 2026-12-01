import GoldbachBand05Common
import GoldbachBand05Shard21_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_16 : Covered 57445966850 57450161154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_17 : Covered 57450161154 57454355458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_18 : Covered 57454355458 57458549762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_19 : Covered 57458549762 57462744066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_20 : Covered 57462744066 57466938370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_21 : Covered 57466938370 57471132674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_22 : Covered 57471132674 57475326978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_23 : Covered 57475326978 57479521282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
