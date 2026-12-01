import GoldbachBand06Common
import GoldbachBand06Shard32_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_80 : Covered 85094818818 85099013122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_81 : Covered 85099013122 85103207426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_82 : Covered 85103207426 85107401730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_83 : Covered 85107401730 85111596034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_84 : Covered 85111596034 85115790338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_85 : Covered 85115790338 85119984642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_86 : Covered 85119984642 85124178946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_87 : Covered 85124178946 85128373250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
