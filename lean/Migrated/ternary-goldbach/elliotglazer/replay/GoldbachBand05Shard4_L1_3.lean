import GoldbachBand05Common
import GoldbachBand05Shard4_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_24 : Covered 48352715778 48356910082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_25 : Covered 48356910082 48361104386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_26 : Covered 48361104386 48365298690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_27 : Covered 48365298690 48369492994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_28 : Covered 48369492994 48373687298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_29 : Covered 48373687298 48377881602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_30 : Covered 48377881602 48382075906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_31 : Covered 48382075906 48386270210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
