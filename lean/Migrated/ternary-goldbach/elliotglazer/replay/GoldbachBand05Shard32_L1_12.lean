import GoldbachBand05Common
import GoldbachBand05Shard32_L0_12
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_96 : Covered 63687091202 63691285506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_97 : Covered 63691285506 63695479810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_98 : Covered 63695479810 63699674114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_99 : Covered 63699674114 63703868418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_100 : Covered 63703868418 63708062722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_101 : Covered 63708062722 63712257026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_102 : Covered 63712257026 63716451330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_103 : Covered 63716451330 63720645634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
