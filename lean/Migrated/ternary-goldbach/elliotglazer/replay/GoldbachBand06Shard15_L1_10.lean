import GoldbachBand06Common
import GoldbachBand06Shard15_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_80 : Covered 75968013314 75972207618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_81 : Covered 75972207618 75976401922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_82 : Covered 75976401922 75980596226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_83 : Covered 75980596226 75984790530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_84 : Covered 75984790530 75988984834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_85 : Covered 75988984834 75993179138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_86 : Covered 75993179138 75997373442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_87 : Covered 75997373442 76001567746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
