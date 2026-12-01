import GoldbachBand06Common
import GoldbachBand06Shard38_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr38_16 : Covered 88047608834 88051803138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_17 : Covered 88051803138 88055997442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_18 : Covered 88055997442 88060191746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_19 : Covered 88060191746 88064386050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_20 : Covered 88064386050 88068580354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_21 : Covered 88068580354 88072774658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_22 : Covered 88072774658 88076968962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr38_23 : Covered 88076968962 88081163266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r38_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
