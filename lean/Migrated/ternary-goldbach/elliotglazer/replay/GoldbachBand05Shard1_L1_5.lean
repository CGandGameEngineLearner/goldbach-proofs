import GoldbachBand05Common
import GoldbachBand05Shard1_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_40 : Covered 46809211906 46813406210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_41 : Covered 46813406210 46817600514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_42 : Covered 46817600514 46821794818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_43 : Covered 46821794818 46825989122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_44 : Covered 46825989122 46830183426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_45 : Covered 46830183426 46834377730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_46 : Covered 46834377730 46838572034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_47 : Covered 46838572034 46842766338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
