import GoldbachBand06Common
import GoldbachBand06Shard5_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_80 : Covered 70599304194 70603498498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_81 : Covered 70603498498 70607692802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_82 : Covered 70607692802 70611887106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_83 : Covered 70611887106 70616081410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_84 : Covered 70616081410 70620275714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_85 : Covered 70620275714 70624470018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_86 : Covered 70624470018 70628664322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_87 : Covered 70628664322 70632858626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
