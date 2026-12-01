import GoldbachBand05Common
import GoldbachBand05Shard6_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_16 : Covered 49392903170 49397097474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_17 : Covered 49397097474 49401291778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_18 : Covered 49401291778 49405486082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_19 : Covered 49405486082 49409680386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_20 : Covered 49409680386 49413874690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_21 : Covered 49413874690 49418068994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_22 : Covered 49418068994 49422263298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_23 : Covered 49422263298 49426457602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
