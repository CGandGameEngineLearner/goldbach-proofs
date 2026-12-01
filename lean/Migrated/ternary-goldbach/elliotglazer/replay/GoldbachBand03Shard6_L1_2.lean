import GoldbachBand03Common
import GoldbachBand03Shard6_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_16 : Covered 25233712130 25237906434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_17 : Covered 25237906434 25242100738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_18 : Covered 25242100738 25246295042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_19 : Covered 25246295042 25250489346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_20 : Covered 25250489346 25254683650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_21 : Covered 25254683650 25258877954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_22 : Covered 25258877954 25263072258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_23 : Covered 25263072258 25267266562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
