import GoldbachBand05Common
import GoldbachBand05Shard18_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_80 : Covered 56103789570 56107983874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_81 : Covered 56107983874 56112178178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_82 : Covered 56112178178 56116372482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_83 : Covered 56116372482 56120566786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_84 : Covered 56120566786 56124761090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_85 : Covered 56124761090 56128955394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_86 : Covered 56128955394 56133149698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_87 : Covered 56133149698 56137344002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
