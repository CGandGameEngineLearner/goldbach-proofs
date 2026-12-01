import GoldbachBand01Common
import GoldbachBand01Shard4_L0_10
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_80 : Covered 13690987522 13695181826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_81 : Covered 13695181826 13699376130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_82 : Covered 13699376130 13703570434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_83 : Covered 13703570434 13707764738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_84 : Covered 13707764738 13711959042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_85 : Covered 13711959042 13716153346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_86 : Covered 13716153346 13720347650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_87 : Covered 13720347650 13724541954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
