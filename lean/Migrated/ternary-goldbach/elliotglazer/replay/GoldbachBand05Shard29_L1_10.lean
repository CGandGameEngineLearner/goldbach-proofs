import GoldbachBand05Common
import GoldbachBand05Shard29_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr29_80 : Covered 62009369602 62013563906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_81 : Covered 62013563906 62017758210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_82 : Covered 62017758210 62021952514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_83 : Covered 62021952514 62026146818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_84 : Covered 62026146818 62030341122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_85 : Covered 62030341122 62034535426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_86 : Covered 62034535426 62038729730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_87 : Covered 62038729730 62042924034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
