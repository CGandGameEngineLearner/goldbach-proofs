import GoldbachBand05Common
import GoldbachBand05Shard32_L0_14
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_112 : Covered 63754200066 63758394370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_113 : Covered 63758394370 63762588674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_113 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_114 : Covered 63762588674 63766782978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_114 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_115 : Covered 63766782978 63770977282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_115 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_116 : Covered 63770977282 63775171586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_116 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_117 : Covered 63775171586 63779365890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_117 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_118 : Covered 63779365890 63783560194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_118 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_119 : Covered 63783560194 63787754498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_119 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
