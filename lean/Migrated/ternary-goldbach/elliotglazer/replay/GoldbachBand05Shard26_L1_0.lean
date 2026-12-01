import GoldbachBand05Common
import GoldbachBand05Shard26_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr26_0 : Covered 60063212546 60067406850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_1 : Covered 60067406850 60071601154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_2 : Covered 60071601154 60075795458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_3 : Covered 60075795458 60079989762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_4 : Covered 60079989762 60084184066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_5 : Covered 60084184066 60088378370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_6 : Covered 60088378370 60092572674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr26_7 : Covered 60092572674 60096766978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r26_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
