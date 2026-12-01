import GoldbachBand01Common
import GoldbachBand01Shard3_L0_10
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_80 : Covered 13154116610 13158310914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_81 : Covered 13158310914 13162505218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_82 : Covered 13162505218 13166699522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_83 : Covered 13166699522 13170893826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_84 : Covered 13170893826 13175088130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_85 : Covered 13175088130 13179282434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_86 : Covered 13179282434 13183476738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_87 : Covered 13183476738 13187671042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
