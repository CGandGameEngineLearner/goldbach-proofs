import GoldbachBand05Common
import GoldbachBand05Shard24_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_8 : Covered 59023025154 59027219458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_9 : Covered 59027219458 59031413762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_10 : Covered 59031413762 59035608066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_11 : Covered 59035608066 59039802370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_12 : Covered 59039802370 59043996674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_13 : Covered 59043996674 59048190978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_14 : Covered 59048190978 59052385282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_15 : Covered 59052385282 59056579586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
