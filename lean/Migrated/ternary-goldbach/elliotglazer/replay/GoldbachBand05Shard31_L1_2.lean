import GoldbachBand05Common
import GoldbachBand05Shard31_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_16 : Covered 62814675970 62818870274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_17 : Covered 62818870274 62823064578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_18 : Covered 62823064578 62827258882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_19 : Covered 62827258882 62831453186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_20 : Covered 62831453186 62835647490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_21 : Covered 62835647490 62839841794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_22 : Covered 62839841794 62844036098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_23 : Covered 62844036098 62848230402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
