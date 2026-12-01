import GoldbachBand05Common
import GoldbachBand05Shard30_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_80 : Covered 62546240514 62550434818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_81 : Covered 62550434818 62554629122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_82 : Covered 62554629122 62558823426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_83 : Covered 62558823426 62563017730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_84 : Covered 62563017730 62567212034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_85 : Covered 62567212034 62571406338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_86 : Covered 62571406338 62575600642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_87 : Covered 62575600642 62579794946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
