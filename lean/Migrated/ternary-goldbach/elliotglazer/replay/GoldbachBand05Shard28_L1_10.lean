import GoldbachBand05Common
import GoldbachBand05Shard28_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_80 : Covered 61472498690 61476692994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_81 : Covered 61476692994 61480887298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_82 : Covered 61480887298 61485081602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_83 : Covered 61485081602 61489275906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_84 : Covered 61489275906 61493470210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_85 : Covered 61493470210 61497664514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_86 : Covered 61497664514 61501858818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_87 : Covered 61501858818 61506053122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
