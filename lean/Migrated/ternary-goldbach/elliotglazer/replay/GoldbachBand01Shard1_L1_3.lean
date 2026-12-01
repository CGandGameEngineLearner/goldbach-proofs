import GoldbachBand01Common
import GoldbachBand01Shard1_L0_3
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_24 : Covered 11845493762 11849688066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_25 : Covered 11849688066 11853882370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_26 : Covered 11853882370 11858076674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_27 : Covered 11858076674 11862270978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_28 : Covered 11862270978 11866465282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_29 : Covered 11866465282 11870659586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_30 : Covered 11870659586 11874853890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_31 : Covered 11874853890 11879048194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
