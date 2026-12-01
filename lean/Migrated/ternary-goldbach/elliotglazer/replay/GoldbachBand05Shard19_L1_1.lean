import GoldbachBand05Common
import GoldbachBand05Shard19_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_8 : Covered 56338670594 56342864898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_9 : Covered 56342864898 56347059202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_10 : Covered 56347059202 56351253506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_11 : Covered 56351253506 56355447810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_12 : Covered 56355447810 56359642114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_13 : Covered 56359642114 56363836418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_14 : Covered 56363836418 56368030722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_15 : Covered 56368030722 56372225026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
