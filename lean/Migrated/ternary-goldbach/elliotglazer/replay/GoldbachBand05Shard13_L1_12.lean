import GoldbachBand05Common
import GoldbachBand05Shard13_L0_12
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_96 : Covered 53486543874 53490738178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_97 : Covered 53490738178 53494932482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_98 : Covered 53494932482 53499126786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_99 : Covered 53499126786 53503321090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_100 : Covered 53503321090 53507515394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_101 : Covered 53507515394 53511709698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_102 : Covered 53511709698 53515904002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_103 : Covered 53515904002 53520098306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
