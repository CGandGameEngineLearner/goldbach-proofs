import GoldbachBand03Common
import GoldbachBand03Shard4_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_32 : Covered 24227079170 24231273474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_33 : Covered 24231273474 24235467778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_34 : Covered 24235467778 24239662082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_35 : Covered 24239662082 24243856386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_36 : Covered 24243856386 24248050690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_37 : Covered 24248050690 24252244994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_38 : Covered 24252244994 24256439298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_39 : Covered 24256439298 24260633602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
