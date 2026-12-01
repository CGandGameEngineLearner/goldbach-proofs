import GoldbachBand05Common
import GoldbachBand05Shard9_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_8 : Covered 50969961474 50974155778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_9 : Covered 50974155778 50978350082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_10 : Covered 50978350082 50982544386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_11 : Covered 50982544386 50986738690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_12 : Covered 50986738690 50990932994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_13 : Covered 50990932994 50995127298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_14 : Covered 50995127298 50999321602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_15 : Covered 50999321602 51003515906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
