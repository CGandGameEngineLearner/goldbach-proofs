import GoldbachBand06Common
import GoldbachBand06Shard4_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_64 : Covered 69995324418 69999518722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_65 : Covered 69999518722 70003713026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_66 : Covered 70003713026 70007907330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_67 : Covered 70007907330 70012101634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_68 : Covered 70012101634 70016295938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_69 : Covered 70016295938 70020490242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_70 : Covered 70020490242 70024684546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_71 : Covered 70024684546 70028878850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
