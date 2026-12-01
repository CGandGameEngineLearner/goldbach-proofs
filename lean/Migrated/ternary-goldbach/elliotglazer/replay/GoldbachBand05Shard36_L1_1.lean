import GoldbachBand05Common
import GoldbachBand05Shard36_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_8 : Covered 65465476098 65469670402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_9 : Covered 65469670402 65473864706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_10 : Covered 65473864706 65478059010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_11 : Covered 65478059010 65482253314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_12 : Covered 65482253314 65486447618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_13 : Covered 65486447618 65490641922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_14 : Covered 65490641922 65494836226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_15 : Covered 65494836226 65499030530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
