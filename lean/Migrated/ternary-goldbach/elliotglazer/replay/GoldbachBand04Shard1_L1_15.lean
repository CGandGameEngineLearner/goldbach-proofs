import GoldbachBand04Common
import GoldbachBand04Shard1_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_120 : Covered 32649241602 32653435906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_121 : Covered 32653435906 32657630210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_122 : Covered 32657630210 32661824514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_123 : Covered 32661824514 32666018818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_124 : Covered 32666018818 32670213122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_125 : Covered 32670213122 32674407426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_126 : Covered 32674407426 32678601730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_127 : Covered 32678601730 32682796034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
