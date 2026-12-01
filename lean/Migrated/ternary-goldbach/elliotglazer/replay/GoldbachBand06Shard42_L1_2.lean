import GoldbachBand06Common
import GoldbachBand06Shard42_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_16 : Covered 90195092482 90199286786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_17 : Covered 90199286786 90203481090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_18 : Covered 90203481090 90207675394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_19 : Covered 90207675394 90211869698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_20 : Covered 90211869698 90216064002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_21 : Covered 90216064002 90220258306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_22 : Covered 90220258306 90224452610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_23 : Covered 90224452610 90228646914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
