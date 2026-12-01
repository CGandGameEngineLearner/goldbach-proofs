import GoldbachBand05Common
import GoldbachBand05Shard32_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_80 : Covered 63619982338 63624176642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_81 : Covered 63624176642 63628370946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_82 : Covered 63628370946 63632565250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_83 : Covered 63632565250 63636759554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_84 : Covered 63636759554 63640953858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_85 : Covered 63640953858 63645148162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_86 : Covered 63645148162 63649342466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_87 : Covered 63649342466 63653536770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
