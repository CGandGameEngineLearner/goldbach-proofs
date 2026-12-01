import GoldbachBand05Common
import GoldbachBand05Shard10_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_80 : Covered 51808822274 51813016578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_81 : Covered 51813016578 51817210882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_82 : Covered 51817210882 51821405186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_83 : Covered 51821405186 51825599490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_84 : Covered 51825599490 51829793794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_85 : Covered 51829793794 51833988098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_86 : Covered 51833988098 51838182402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_87 : Covered 51838182402 51842376706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
