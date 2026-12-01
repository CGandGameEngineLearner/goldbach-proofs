import GoldbachBand01Common
import GoldbachBand01Shard4_L0_2
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_16 : Covered 13422552066 13426746370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_17 : Covered 13426746370 13430940674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_18 : Covered 13430940674 13435134978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_19 : Covered 13435134978 13439329282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_20 : Covered 13439329282 13443523586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_21 : Covered 13443523586 13447717890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_22 : Covered 13447717890 13451912194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_23 : Covered 13451912194 13456106498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
