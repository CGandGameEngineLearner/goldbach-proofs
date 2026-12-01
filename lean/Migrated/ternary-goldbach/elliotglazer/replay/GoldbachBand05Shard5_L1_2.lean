import GoldbachBand05Common
import GoldbachBand05Shard5_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_16 : Covered 48856032258 48860226562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_17 : Covered 48860226562 48864420866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_18 : Covered 48864420866 48868615170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_19 : Covered 48868615170 48872809474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_20 : Covered 48872809474 48877003778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_21 : Covered 48877003778 48881198082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_22 : Covered 48881198082 48885392386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_23 : Covered 48885392386 48889586690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
