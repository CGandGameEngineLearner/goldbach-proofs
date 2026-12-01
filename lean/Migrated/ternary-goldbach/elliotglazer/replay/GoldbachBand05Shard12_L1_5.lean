import GoldbachBand05Common
import GoldbachBand05Shard12_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_40 : Covered 52714791938 52718986242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_41 : Covered 52718986242 52723180546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_42 : Covered 52723180546 52727374850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_43 : Covered 52727374850 52731569154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_44 : Covered 52731569154 52735763458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_45 : Covered 52735763458 52739957762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_46 : Covered 52739957762 52744152066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_47 : Covered 52744152066 52748346370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
