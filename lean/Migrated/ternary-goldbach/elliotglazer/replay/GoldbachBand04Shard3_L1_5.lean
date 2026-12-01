import GoldbachBand04Common
import GoldbachBand04Shard3_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_40 : Covered 33387439106 33391633410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_41 : Covered 33391633410 33395827714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_42 : Covered 33395827714 33400022018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_43 : Covered 33400022018 33404216322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_44 : Covered 33404216322 33408410626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_45 : Covered 33408410626 33412604930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_46 : Covered 33412604930 33416799234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_47 : Covered 33416799234 33420993538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
