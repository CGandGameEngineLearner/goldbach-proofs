import GoldbachBand02Common
import GoldbachBand02Shard1_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_0 : Covered 16039797762 16043992066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_1 : Covered 16043992066 16048186370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_2 : Covered 16048186370 16052380674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_3 : Covered 16052380674 16056574978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_4 : Covered 16056574978 16060769282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_5 : Covered 16060769282 16064963586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_6 : Covered 16064963586 16069157890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_7 : Covered 16069157890 16073352194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
