import GoldbachBand02Common
import GoldbachBand02Shard5_L0_15
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_120 : Covered 18690597890 18694792194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_121 : Covered 18694792194 18698986498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_122 : Covered 18698986498 18703180802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_123 : Covered 18703180802 18707375106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_124 : Covered 18707375106 18711569410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_125 : Covered 18711569410 18715763714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_126 : Covered 18715763714 18719958018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_127 : Covered 18719958018 18724152322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
