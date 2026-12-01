import GoldbachBand04Common
import GoldbachBand04Shard24_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_8 : Covered 44527510530 44531704834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_9 : Covered 44531704834 44535899138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_10 : Covered 44535899138 44540093442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_11 : Covered 44540093442 44544287746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_12 : Covered 44544287746 44548482050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_13 : Covered 44548482050 44552676354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_14 : Covered 44552676354 44556870658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_15 : Covered 44556870658 44561064962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
