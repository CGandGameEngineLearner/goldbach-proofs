import GoldbachBand03Common
import GoldbachBand03Shard17_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_64 : Covered 31340618754 31344813058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_65 : Covered 31344813058 31349007362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_66 : Covered 31349007362 31353201666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_67 : Covered 31353201666 31357395970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_68 : Covered 31357395970 31361590274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_69 : Covered 31361590274 31365784578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_70 : Covered 31365784578 31369978882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_71 : Covered 31369978882 31374173186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
