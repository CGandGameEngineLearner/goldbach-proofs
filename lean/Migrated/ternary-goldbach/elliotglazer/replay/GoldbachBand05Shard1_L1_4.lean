import GoldbachBand05Common
import GoldbachBand05Shard1_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_32 : Covered 46775657474 46779851778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_33 : Covered 46779851778 46784046082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_34 : Covered 46784046082 46788240386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_35 : Covered 46788240386 46792434690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_36 : Covered 46792434690 46796628994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_37 : Covered 46796628994 46800823298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_38 : Covered 46800823298 46805017602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_39 : Covered 46805017602 46809211906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
