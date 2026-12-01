import GoldbachBand06Common
import GoldbachBand06Shard24_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_8 : Covered 80497861634 80502055938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_9 : Covered 80502055938 80506250242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_10 : Covered 80506250242 80510444546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_11 : Covered 80510444546 80514638850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_12 : Covered 80514638850 80518833154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_13 : Covered 80518833154 80523027458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_14 : Covered 80523027458 80527221762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_15 : Covered 80527221762 80531416066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
