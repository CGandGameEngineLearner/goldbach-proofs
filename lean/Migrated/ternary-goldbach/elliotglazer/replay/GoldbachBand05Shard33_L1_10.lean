import GoldbachBand05Common
import GoldbachBand05Shard33_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_80 : Covered 64156853250 64161047554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_81 : Covered 64161047554 64165241858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_82 : Covered 64165241858 64169436162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_83 : Covered 64169436162 64173630466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_84 : Covered 64173630466 64177824770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_85 : Covered 64177824770 64182019074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_86 : Covered 64182019074 64186213378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_87 : Covered 64186213378 64190407682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
