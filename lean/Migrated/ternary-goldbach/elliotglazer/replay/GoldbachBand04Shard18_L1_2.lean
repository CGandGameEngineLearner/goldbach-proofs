import GoldbachBand04Common
import GoldbachBand04Shard18_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_16 : Covered 41339839490 41344033794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_17 : Covered 41344033794 41348228098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_18 : Covered 41348228098 41352422402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_19 : Covered 41352422402 41356616706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_20 : Covered 41356616706 41360811010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_21 : Covered 41360811010 41365005314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_22 : Covered 41365005314 41369199618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_23 : Covered 41369199618 41373393922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
