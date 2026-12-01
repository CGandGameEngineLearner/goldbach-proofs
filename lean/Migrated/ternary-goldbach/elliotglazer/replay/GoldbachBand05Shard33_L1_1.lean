import GoldbachBand05Common
import GoldbachBand05Shard33_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_8 : Covered 63854863362 63859057666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_9 : Covered 63859057666 63863251970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_10 : Covered 63863251970 63867446274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_11 : Covered 63867446274 63871640578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_12 : Covered 63871640578 63875834882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_13 : Covered 63875834882 63880029186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_14 : Covered 63880029186 63884223490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_15 : Covered 63884223490 63888417794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
