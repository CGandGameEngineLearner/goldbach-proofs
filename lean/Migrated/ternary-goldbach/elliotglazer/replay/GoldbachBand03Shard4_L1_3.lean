import GoldbachBand03Common
import GoldbachBand03Shard4_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_24 : Covered 24193524738 24197719042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_25 : Covered 24197719042 24201913346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_26 : Covered 24201913346 24206107650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_27 : Covered 24206107650 24210301954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_28 : Covered 24210301954 24214496258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_29 : Covered 24214496258 24218690562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_30 : Covered 24218690562 24222884866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_31 : Covered 24222884866 24227079170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
