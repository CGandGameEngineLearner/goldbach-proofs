import GoldbachBand06Common
import GoldbachBand06Shard52_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr52_32 : Covered 95630910466 95635104770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_33 : Covered 95635104770 95639299074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_34 : Covered 95639299074 95643493378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_35 : Covered 95643493378 95647687682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_36 : Covered 95647687682 95651881986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_37 : Covered 95651881986 95656076290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_38 : Covered 95656076290 95660270594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_39 : Covered 95660270594 95664464898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
