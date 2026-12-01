import GoldbachBand04Common
import GoldbachBand04Shard6_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_8 : Covered 34863834114 34868028418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_9 : Covered 34868028418 34872222722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_10 : Covered 34872222722 34876417026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_11 : Covered 34876417026 34880611330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_12 : Covered 34880611330 34884805634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_13 : Covered 34884805634 34888999938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_14 : Covered 34888999938 34893194242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_15 : Covered 34893194242 34897388546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
