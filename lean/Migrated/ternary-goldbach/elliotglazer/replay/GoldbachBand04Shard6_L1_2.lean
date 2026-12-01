import GoldbachBand04Common
import GoldbachBand04Shard6_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_16 : Covered 34897388546 34901582850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_17 : Covered 34901582850 34905777154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_18 : Covered 34905777154 34909971458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_19 : Covered 34909971458 34914165762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_20 : Covered 34914165762 34918360066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_21 : Covered 34918360066 34922554370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_22 : Covered 34922554370 34926748674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_23 : Covered 34926748674 34930942978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
