import GoldbachBand05Common
import GoldbachBand05Shard22_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_40 : Covered 58083501058 58087695362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_41 : Covered 58087695362 58091889666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_42 : Covered 58091889666 58096083970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_43 : Covered 58096083970 58100278274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_44 : Covered 58100278274 58104472578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_45 : Covered 58104472578 58108666882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_46 : Covered 58108666882 58112861186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_47 : Covered 58112861186 58117055490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
