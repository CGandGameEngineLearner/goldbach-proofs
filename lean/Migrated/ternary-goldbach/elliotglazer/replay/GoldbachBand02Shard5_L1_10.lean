import GoldbachBand02Common
import GoldbachBand02Shard5_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_80 : Covered 18522825730 18527020034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_81 : Covered 18527020034 18531214338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_82 : Covered 18531214338 18535408642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_83 : Covered 18535408642 18539602946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_84 : Covered 18539602946 18543797250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_85 : Covered 18543797250 18547991554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_86 : Covered 18547991554 18552185858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_87 : Covered 18552185858 18556380162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
