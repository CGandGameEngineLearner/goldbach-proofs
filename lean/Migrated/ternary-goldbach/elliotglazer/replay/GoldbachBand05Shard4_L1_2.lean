import GoldbachBand05Common
import GoldbachBand05Shard4_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_16 : Covered 48319161346 48323355650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_17 : Covered 48323355650 48327549954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_18 : Covered 48327549954 48331744258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_19 : Covered 48331744258 48335938562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_20 : Covered 48335938562 48340132866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_21 : Covered 48340132866 48344327170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_22 : Covered 48344327170 48348521474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_23 : Covered 48348521474 48352715778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
