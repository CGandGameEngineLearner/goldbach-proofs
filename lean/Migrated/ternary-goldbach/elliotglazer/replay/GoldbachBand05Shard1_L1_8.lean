import GoldbachBand05Common
import GoldbachBand05Shard1_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_64 : Covered 46909875202 46914069506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_65 : Covered 46914069506 46918263810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_66 : Covered 46918263810 46922458114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_67 : Covered 46922458114 46926652418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_68 : Covered 46926652418 46930846722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_69 : Covered 46930846722 46935041026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_70 : Covered 46935041026 46939235330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_71 : Covered 46939235330 46943429634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
