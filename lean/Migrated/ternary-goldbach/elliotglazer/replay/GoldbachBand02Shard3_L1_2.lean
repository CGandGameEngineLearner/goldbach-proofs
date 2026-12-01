import GoldbachBand02Common
import GoldbachBand02Shard3_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_16 : Covered 17180648450 17184842754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_17 : Covered 17184842754 17189037058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_18 : Covered 17189037058 17193231362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_19 : Covered 17193231362 17197425666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_20 : Covered 17197425666 17201619970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_21 : Covered 17201619970 17205814274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_22 : Covered 17205814274 17210008578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_23 : Covered 17210008578 17214202882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
