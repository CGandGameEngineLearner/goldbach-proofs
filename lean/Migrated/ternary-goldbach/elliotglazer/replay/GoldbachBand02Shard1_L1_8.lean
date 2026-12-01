import GoldbachBand02Common
import GoldbachBand02Shard1_L0_8
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_64 : Covered 16308233218 16312427522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_65 : Covered 16312427522 16316621826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_66 : Covered 16316621826 16320816130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_67 : Covered 16320816130 16325010434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_68 : Covered 16325010434 16329204738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_69 : Covered 16329204738 16333399042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_70 : Covered 16333399042 16337593346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_71 : Covered 16337593346 16341787650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
