import GoldbachBand06Common
import GoldbachBand06Shard13_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_0 : Covered 74558727170 74562921474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_1 : Covered 74562921474 74567115778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_2 : Covered 74567115778 74571310082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_3 : Covered 74571310082 74575504386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_4 : Covered 74575504386 74579698690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_5 : Covered 74579698690 74583892994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_6 : Covered 74583892994 74588087298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_7 : Covered 74588087298 74592281602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
