import GoldbachBand06Common
import GoldbachBand06Shard38_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_8 : Covered 88014054402 88018248706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_9 : Covered 88018248706 88022443010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_10 : Covered 88022443010 88026637314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_11 : Covered 88026637314 88030831618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_12 : Covered 88030831618 88035025922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_13 : Covered 88035025922 88039220226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_14 : Covered 88039220226 88043414530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_15 : Covered 88043414530 88047608834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
