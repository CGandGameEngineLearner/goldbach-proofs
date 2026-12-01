import GoldbachBand03Common
import GoldbachBand03Shard15_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_80 : Covered 30333985794 30338180098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_81 : Covered 30338180098 30342374402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_82 : Covered 30342374402 30346568706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_83 : Covered 30346568706 30350763010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_84 : Covered 30350763010 30354957314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_85 : Covered 30354957314 30359151618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_86 : Covered 30359151618 30363345922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_87 : Covered 30363345922 30367540226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
