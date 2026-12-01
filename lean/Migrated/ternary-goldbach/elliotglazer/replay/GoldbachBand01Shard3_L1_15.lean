import GoldbachBand01Common
import GoldbachBand01Shard3_L0_15
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_120 : Covered 13321888770 13326083074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_121 : Covered 13326083074 13330277378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_122 : Covered 13330277378 13334471682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_123 : Covered 13334471682 13338665986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_124 : Covered 13338665986 13342860290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_125 : Covered 13342860290 13347054594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_126 : Covered 13347054594 13351248898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_127 : Covered 13351248898 13355443202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
