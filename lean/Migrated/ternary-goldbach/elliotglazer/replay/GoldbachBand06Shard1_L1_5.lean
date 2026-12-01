import GoldbachBand06Common
import GoldbachBand06Shard1_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_40 : Covered 68284048386 68288242690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_41 : Covered 68288242690 68292436994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_42 : Covered 68292436994 68296631298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_43 : Covered 68296631298 68300825602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_44 : Covered 68300825602 68305019906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_45 : Covered 68305019906 68309214210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_46 : Covered 68309214210 68313408514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_47 : Covered 68313408514 68317602818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
