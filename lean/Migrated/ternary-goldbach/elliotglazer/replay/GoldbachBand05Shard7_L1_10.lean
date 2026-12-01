import GoldbachBand05Common
import GoldbachBand05Shard7_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_80 : Covered 50198209538 50202403842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_81 : Covered 50202403842 50206598146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_82 : Covered 50206598146 50210792450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_83 : Covered 50210792450 50214986754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_84 : Covered 50214986754 50219181058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_85 : Covered 50219181058 50223375362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_86 : Covered 50223375362 50227569666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_87 : Covered 50227569666 50231763970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
