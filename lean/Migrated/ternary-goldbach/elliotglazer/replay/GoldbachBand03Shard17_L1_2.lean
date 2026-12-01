import GoldbachBand03Common
import GoldbachBand03Shard17_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_16 : Covered 31139292162 31143486466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_17 : Covered 31143486466 31147680770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_18 : Covered 31147680770 31151875074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_19 : Covered 31151875074 31156069378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_20 : Covered 31156069378 31160263682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_21 : Covered 31160263682 31164457986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_22 : Covered 31164457986 31168652290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_23 : Covered 31168652290 31172846594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
