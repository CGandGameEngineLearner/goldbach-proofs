import GoldbachBand02Common
import GoldbachBand02Shard2_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_80 : Covered 16912212994 16916407298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_81 : Covered 16916407298 16920601602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_82 : Covered 16920601602 16924795906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_83 : Covered 16924795906 16928990210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_84 : Covered 16928990210 16933184514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_85 : Covered 16933184514 16937378818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_86 : Covered 16937378818 16941573122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_87 : Covered 16941573122 16945767426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
