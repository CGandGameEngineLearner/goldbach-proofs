import GoldbachBand06Common
import GoldbachBand06Shard1_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_64 : Covered 68384711682 68388905986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_65 : Covered 68388905986 68393100290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_66 : Covered 68393100290 68397294594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_67 : Covered 68397294594 68401488898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_68 : Covered 68401488898 68405683202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_69 : Covered 68405683202 68409877506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_70 : Covered 68409877506 68414071810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_71 : Covered 68414071810 68418266114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
