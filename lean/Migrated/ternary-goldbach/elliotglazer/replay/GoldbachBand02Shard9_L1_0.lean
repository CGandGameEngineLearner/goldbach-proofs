import GoldbachBand02Common
import GoldbachBand02Shard9_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_0 : Covered 20334765058 20338959362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_1 : Covered 20338959362 20343153666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_2 : Covered 20343153666 20347347970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_3 : Covered 20347347970 20351542274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_4 : Covered 20351542274 20355736578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_5 : Covered 20355736578 20359930882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_6 : Covered 20359930882 20364125186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_7 : Covered 20364125186 20368319490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
