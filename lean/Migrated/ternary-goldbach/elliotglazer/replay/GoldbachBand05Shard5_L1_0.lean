import GoldbachBand05Common
import GoldbachBand05Shard5_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_0 : Covered 48788923394 48793117698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_1 : Covered 48793117698 48797312002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_2 : Covered 48797312002 48801506306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_3 : Covered 48801506306 48805700610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_4 : Covered 48805700610 48809894914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_5 : Covered 48809894914 48814089218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_6 : Covered 48814089218 48818283522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_7 : Covered 48818283522 48822477826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
