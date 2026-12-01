import GoldbachBand06Common
import GoldbachBand06Shard4_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_16 : Covered 69793997826 69798192130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_17 : Covered 69798192130 69802386434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_18 : Covered 69802386434 69806580738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_19 : Covered 69806580738 69810775042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_20 : Covered 69810775042 69814969346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_21 : Covered 69814969346 69819163650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_22 : Covered 69819163650 69823357954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_23 : Covered 69823357954 69827552258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
