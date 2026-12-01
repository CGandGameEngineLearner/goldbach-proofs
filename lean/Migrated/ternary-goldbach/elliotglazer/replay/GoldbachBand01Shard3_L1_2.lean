import GoldbachBand01Common
import GoldbachBand01Shard3_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_16 : Covered 12885681154 12889875458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_17 : Covered 12889875458 12894069762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_18 : Covered 12894069762 12898264066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_19 : Covered 12898264066 12902458370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_20 : Covered 12902458370 12906652674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_21 : Covered 12906652674 12910846978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_22 : Covered 12910846978 12915041282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_23 : Covered 12915041282 12919235586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
