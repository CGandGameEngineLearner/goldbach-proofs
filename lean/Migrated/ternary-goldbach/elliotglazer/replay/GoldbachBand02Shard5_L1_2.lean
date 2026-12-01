import GoldbachBand02Common
import GoldbachBand02Shard5_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_16 : Covered 18254390274 18258584578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_17 : Covered 18258584578 18262778882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_18 : Covered 18262778882 18266973186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_19 : Covered 18266973186 18271167490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_20 : Covered 18271167490 18275361794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_21 : Covered 18275361794 18279556098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_22 : Covered 18279556098 18283750402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_23 : Covered 18283750402 18287944706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
