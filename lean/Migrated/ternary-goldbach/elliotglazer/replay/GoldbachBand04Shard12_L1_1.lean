import GoldbachBand04Common
import GoldbachBand04Shard12_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_8 : Covered 38085059586 38089253890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_9 : Covered 38089253890 38093448194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_10 : Covered 38093448194 38097642498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_11 : Covered 38097642498 38101836802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_12 : Covered 38101836802 38106031106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_13 : Covered 38106031106 38110225410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_14 : Covered 38110225410 38114419714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_15 : Covered 38114419714 38118614018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
