import GoldbachBand05Common
import GoldbachBand05Shard13_L0_13
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_104 : Covered 53520098306 53524292610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_105 : Covered 53524292610 53528486914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_105 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_106 : Covered 53528486914 53532681218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_106 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_107 : Covered 53532681218 53536875522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_107 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_108 : Covered 53536875522 53541069826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_108 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_109 : Covered 53541069826 53545264130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_109 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_110 : Covered 53545264130 53549458434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_110 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_111 : Covered 53549458434 53553652738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_111 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
