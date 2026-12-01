import GoldbachBand05Common
import GoldbachBand05Shard8_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_8 : Covered 50433090562 50437284866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_9 : Covered 50437284866 50441479170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_10 : Covered 50441479170 50445673474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_11 : Covered 50445673474 50449867778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_12 : Covered 50449867778 50454062082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_13 : Covered 50454062082 50458256386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_14 : Covered 50458256386 50462450690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_15 : Covered 50462450690 50466644994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
