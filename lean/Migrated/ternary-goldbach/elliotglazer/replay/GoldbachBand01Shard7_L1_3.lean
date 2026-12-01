import GoldbachBand01Common
import GoldbachBand01Shard7_L0_3
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_24 : Covered 15066719234 15070913538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_25 : Covered 15070913538 15075107842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_26 : Covered 15075107842 15079302146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_27 : Covered 15079302146 15083496450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_28 : Covered 15083496450 15087690754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_29 : Covered 15087690754 15091885058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_30 : Covered 15091885058 15096079362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_31 : Covered 15096079362 15100273666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
