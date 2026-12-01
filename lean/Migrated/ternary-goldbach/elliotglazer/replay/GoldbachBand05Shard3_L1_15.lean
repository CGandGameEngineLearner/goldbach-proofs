import GoldbachBand05Common
import GoldbachBand05Shard3_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_120 : Covered 48218498050 48222692354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_121 : Covered 48222692354 48226886658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_122 : Covered 48226886658 48231080962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_123 : Covered 48231080962 48235275266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_124 : Covered 48235275266 48239469570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_125 : Covered 48239469570 48243663874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_126 : Covered 48243663874 48247858178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_127 : Covered 48247858178 48252052482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
