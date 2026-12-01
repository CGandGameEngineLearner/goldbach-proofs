import GoldbachBand05Common
import GoldbachBand05Shard36_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr36_80 : Covered 65767465986 65771660290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_81 : Covered 65771660290 65775854594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_82 : Covered 65775854594 65780048898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_83 : Covered 65780048898 65784243202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_84 : Covered 65784243202 65788437506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_85 : Covered 65788437506 65792631810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_86 : Covered 65792631810 65796826114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr36_87 : Covered 65796826114 65801020418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r36_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
