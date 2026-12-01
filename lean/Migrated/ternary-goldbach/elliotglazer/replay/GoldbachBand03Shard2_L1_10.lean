import GoldbachBand03Common
import GoldbachBand03Shard2_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_80 : Covered 23354663938 23358858242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_81 : Covered 23358858242 23363052546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_82 : Covered 23363052546 23367246850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_83 : Covered 23367246850 23371441154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_84 : Covered 23371441154 23375635458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_85 : Covered 23375635458 23379829762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_86 : Covered 23379829762 23384024066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_87 : Covered 23384024066 23388218370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
