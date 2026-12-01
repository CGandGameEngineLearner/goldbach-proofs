import GoldbachBand05Common
import GoldbachBand05Shard38_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_0 : Covered 66505663490 66509857794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_1 : Covered 66509857794 66514052098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_2 : Covered 66514052098 66518246402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_3 : Covered 66518246402 66522440706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_4 : Covered 66522440706 66526635010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_5 : Covered 66526635010 66530829314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_6 : Covered 66530829314 66535023618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_7 : Covered 66535023618 66539217922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
