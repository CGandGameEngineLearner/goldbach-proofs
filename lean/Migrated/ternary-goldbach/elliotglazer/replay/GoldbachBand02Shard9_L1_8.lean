import GoldbachBand02Common
import GoldbachBand02Shard9_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_64 : Covered 20603200514 20607394818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_65 : Covered 20607394818 20611589122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_66 : Covered 20611589122 20615783426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_67 : Covered 20615783426 20619977730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_68 : Covered 20619977730 20624172034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_69 : Covered 20624172034 20628366338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_70 : Covered 20628366338 20632560642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_71 : Covered 20632560642 20636754946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
