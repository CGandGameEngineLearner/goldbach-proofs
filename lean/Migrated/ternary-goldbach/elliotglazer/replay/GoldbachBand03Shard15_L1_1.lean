import GoldbachBand03Common
import GoldbachBand03Shard15_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_8 : Covered 30031995906 30036190210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_9 : Covered 30036190210 30040384514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_10 : Covered 30040384514 30044578818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_11 : Covered 30044578818 30048773122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_12 : Covered 30048773122 30052967426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_13 : Covered 30052967426 30057161730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_14 : Covered 30057161730 30061356034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_15 : Covered 30061356034 30065550338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
