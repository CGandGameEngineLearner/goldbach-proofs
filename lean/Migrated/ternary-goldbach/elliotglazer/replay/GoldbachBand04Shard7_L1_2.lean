import GoldbachBand04Common
import GoldbachBand04Shard7_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_16 : Covered 35434259458 35438453762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_17 : Covered 35438453762 35442648066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_18 : Covered 35442648066 35446842370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_19 : Covered 35446842370 35451036674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_20 : Covered 35451036674 35455230978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_21 : Covered 35455230978 35459425282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_22 : Covered 35459425282 35463619586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_23 : Covered 35463619586 35467813890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
