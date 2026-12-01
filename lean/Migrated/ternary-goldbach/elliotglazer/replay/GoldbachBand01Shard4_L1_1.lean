import GoldbachBand01Common
import GoldbachBand01Shard4_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_8 : Covered 13388997634 13393191938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_9 : Covered 13393191938 13397386242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_10 : Covered 13397386242 13401580546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_11 : Covered 13401580546 13405774850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_12 : Covered 13405774850 13409969154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_13 : Covered 13409969154 13414163458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_14 : Covered 13414163458 13418357762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_15 : Covered 13418357762 13422552066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
