import GoldbachBand06Common
import GoldbachBand06Shard22_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_0 : Covered 79390565378 79394759682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_1 : Covered 79394759682 79398953986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_2 : Covered 79398953986 79403148290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_3 : Covered 79403148290 79407342594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_4 : Covered 79407342594 79411536898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_5 : Covered 79411536898 79415731202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_6 : Covered 79415731202 79419925506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_7 : Covered 79419925506 79424119810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
