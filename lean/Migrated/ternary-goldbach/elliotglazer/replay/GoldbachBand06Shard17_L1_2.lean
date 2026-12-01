import GoldbachBand06Common
import GoldbachBand06Shard17_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_16 : Covered 76773319682 76777513986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_17 : Covered 76777513986 76781708290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_18 : Covered 76781708290 76785902594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_19 : Covered 76785902594 76790096898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_20 : Covered 76790096898 76794291202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_21 : Covered 76794291202 76798485506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_22 : Covered 76798485506 76802679810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_23 : Covered 76802679810 76806874114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
