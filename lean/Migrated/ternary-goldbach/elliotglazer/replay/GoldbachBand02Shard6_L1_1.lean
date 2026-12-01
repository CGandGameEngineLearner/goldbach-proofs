import GoldbachBand02Common
import GoldbachBand02Shard6_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_8 : Covered 18757706754 18761901058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_9 : Covered 18761901058 18766095362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_10 : Covered 18766095362 18770289666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_11 : Covered 18770289666 18774483970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_12 : Covered 18774483970 18778678274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_13 : Covered 18778678274 18782872578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_14 : Covered 18782872578 18787066882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_15 : Covered 18787066882 18791261186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
