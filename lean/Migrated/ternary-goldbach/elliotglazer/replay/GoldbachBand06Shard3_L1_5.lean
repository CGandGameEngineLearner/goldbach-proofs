import GoldbachBand06Common
import GoldbachBand06Shard3_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_40 : Covered 69357790210 69361984514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_41 : Covered 69361984514 69366178818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_42 : Covered 69366178818 69370373122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_43 : Covered 69370373122 69374567426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_44 : Covered 69374567426 69378761730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_45 : Covered 69378761730 69382956034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_46 : Covered 69382956034 69387150338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_47 : Covered 69387150338 69391344642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
