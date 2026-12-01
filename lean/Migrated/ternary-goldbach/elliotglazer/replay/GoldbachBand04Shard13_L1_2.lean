import GoldbachBand04Common
import GoldbachBand04Shard13_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_16 : Covered 38655484930 38659679234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_17 : Covered 38659679234 38663873538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_18 : Covered 38663873538 38668067842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_19 : Covered 38668067842 38672262146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_20 : Covered 38672262146 38676456450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_21 : Covered 38676456450 38680650754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_22 : Covered 38680650754 38684845058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_23 : Covered 38684845058 38689039362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
