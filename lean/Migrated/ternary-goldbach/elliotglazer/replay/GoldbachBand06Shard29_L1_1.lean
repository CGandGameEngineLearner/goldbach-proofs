import GoldbachBand06Common
import GoldbachBand06Shard29_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr29_8 : Covered 83182216194 83186410498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_9 : Covered 83186410498 83190604802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_10 : Covered 83190604802 83194799106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_11 : Covered 83194799106 83198993410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_12 : Covered 83198993410 83203187714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_13 : Covered 83203187714 83207382018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_14 : Covered 83207382018 83211576322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr29_15 : Covered 83211576322 83215770626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r29_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
