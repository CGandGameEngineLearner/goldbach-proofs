import GoldbachBand05Common
import GoldbachBand05Shard23_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_80 : Covered 58788144130 58792338434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_81 : Covered 58792338434 58796532738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_82 : Covered 58796532738 58800727042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_83 : Covered 58800727042 58804921346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_84 : Covered 58804921346 58809115650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_85 : Covered 58809115650 58813309954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_86 : Covered 58813309954 58817504258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_87 : Covered 58817504258 58821698562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
