import GoldbachBand03Common
import GoldbachBand03Shard4_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_16 : Covered 24159970306 24164164610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_17 : Covered 24164164610 24168358914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_18 : Covered 24168358914 24172553218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_19 : Covered 24172553218 24176747522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_20 : Covered 24176747522 24180941826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_21 : Covered 24180941826 24185136130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_22 : Covered 24185136130 24189330434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_23 : Covered 24189330434 24193524738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
